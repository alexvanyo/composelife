/-
 * Copyright 2026 The Android Open Source Project
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 -/

import Jvm.Proofs
import KotlinJvmBytecode
import models.UiUtilModel
import theorems.UiUtilModelTheorems

namespace UiCommon.KotlinJvmVerification
open UiCommon.KotlinJvmBytecode
open UiCommon.KotlinModel

set_option maxRecDepth 4000

/-- Category-1 extension for `UiUtil` JVM verification (boxed `java.lang.Double`). -/
inductive UtilExt where
  | boxedDouble (d : Float)
  deriving Repr, Inhabited

private abbrev UtilVal := Jvm.JvmVal UtilExt
private abbrev UtilState := Jvm.JvmState UtilExt Unit

private def initUtilState (slots : List (Nat × UtilVal)) (jh : Jvm.JvmHeap UtilExt := {}) : UtilState :=
  Jvm.initJvmState slots (.i32 0) () jh

private def wiLerpCls : String := "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt$lerp$1"
private def padPlusCls : String := "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt$plus$1"
private def nnLongCls : String := "com/alexvanyo/composelife/ui/util/NonNegativeLong"
private def nnDoubleCls : String := "com/alexvanyo/composelife/ui/util/NonNegativeDouble"

private def utilIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == wiLerpCls && sup == "androidx/compose/foundation/layout/WindowInsets") ||
  (sub == padPlusCls && sup == "androidx/compose/foundation/layout/PaddingValues") ||
  (sub == nnLongCls && sup == "androidx/compose/foundation/text/input/InputTransformation") ||
  (sub == nnDoubleCls && sup == "androidx/compose/foundation/text/input/InputTransformation") ||
  sup == "java/lang/Object"

def utilGetField? (h : Jvm.JvmHeap UtilExt) (addr : Nat) (cls field : String) : Option UtilVal :=
  match h.get? addr with
  | some obj => obj.getField? utilIsSubtype cls field
  | none => none

private def utilSetField? (h : Jvm.JvmHeap UtilExt) (addr : Nat) (cls field : String) (v : UtilVal) :
    Option (Jvm.JvmHeap UtilExt) :=
  match h.get? addr with
  | some obj =>
    match obj.setField utilIsSubtype cls field v with
    | some obj' => some (h.set addr obj')
    | none => none
  | none => none

/--
Base hooks for `WindowInsetsLerpKt`, `PaddingValuesExtensionsKt`, `NonNegativeLong`, and `NonNegativeDouble`
(without dispatching the lifted `$lerp$1.<init>` / `$plus$1.<init>` constructors).
- `insetsStart`/`insetsStop` model `WindowInsets.get{Left,Top,Right,Bottom}` for `"start"` vs `"stop"` (failing closed on unknown tags or null `Density`/`LayoutDirection`).
- `padA`/`padB` model `PaddingValues.calculate{Left,Top,Right,Bottom}Padding` for `"a"` vs `"b"` (failing closed on unknown tags or null `LayoutDirection`).
- `lerpInt` models `MathHelpersKt.lerp(IIF)I`.
- `parseLong` / `parseDouble` model `StringsKt.toLongOrNull` / `StringsKt.toDoubleOrNull` (boxed as cat-1 `.boxedLong` / `.ext (.boxedDouble _)`).
- `TextFieldBuffer` is a heap instance storing `"text"` (`.str s`) and `"reverted"` (`.i32 0` or `1`).
-/
def mkUiUtilBaseHooks
    (insetsStart insetsStop : UInt32 × UInt32 × UInt32 × UInt32 := (0, 0, 0, 0))
    (padA padB : Float32 × Float32 × Float32 × Float32 := (0.0, 0.0, 0.0, 0.0))
    (lerpInt : UInt32 → UInt32 → Float32 → UInt32 := fun a _ _ => a)
    (parseLong : String → Option UInt64 := fun _ => none)
    (parseDouble : String → Option Float := fun _ => none) :
    Jvm.JvmHooks UtilExt Unit where
  beqExt
    | .boxedDouble a, .boxedDouble b => (a.isNaN && b.isNaN) || a.toBits == b.toBits
  isSubtypeOf := utilIsSubtype
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/foundation/text/input/InputTransformation",
        .allocRef "com/alexvanyo/composelife/ui/util/NonNegativeLong" => some v
    | "androidx/compose/foundation/text/input/InputTransformation",
        .allocRef "com/alexvanyo/composelife/ui/util/NonNegativeDouble" => some v
    | _, _ =>
      Jvm.defaultCheckCast (fun cls' u =>
        match cls', u with
        | "java/lang/Double", .boxedDouble _
        | "java/lang/Number", .boxedDouble _
        | "java/lang/Object", .boxedDouble _ => some (.ext u)
        | _, _ => none) cls v
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/text/input/KeyboardType", "Companion" =>
      some (.allocRef "androidx/compose/ui/text/input/KeyboardType$Companion")
    | "com/alexvanyo/composelife/ui/util/NonNegativeLong", "INSTANCE" =>
      some (.allocRef nnLongCls)
    | "com/alexvanyo/composelife/ui/util/NonNegativeDouble", "INSTANCE" =>
      some (.allocRef nnDoubleCls)
    | _, _ => none
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/NonNegativeLong", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/NonNegativeDouble", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/foundation/text/input/InputTransformation", "applySemantics",
        "(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)V", _ :: recv :: rest =>
      if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/foundation/text/KeyboardOptions", "<init>",
        "(ILjava/lang/Boolean;IILandroidx/compose/ui/text/input/PlatformImeOptions;Ljava/lang/Boolean;Landroidx/compose/ui/text/intl/LocaleList;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: maskV :: _ :: _ :: _ :: _ :: kt :: _ :: _ :: .heapRef addr :: rest =>
      if !marker.isNull then .inr none
      else match maskV.asI32?, kt.asI32? with
      | some mask, some ktVal =>
        -- Bit 2 (4) selects the default `KeyboardType.Unspecified` (0) instead of `kt`.
        let effKt : UtilVal := if (mask &&& 4) != 0 then .i32 0 else .i32 ktVal
        match utilSetField? st.jvmHeap addr "androidx/compose/foundation/text/KeyboardOptions" "keyboardType" effKt with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/text/input/KeyboardType$Companion", "getNumber-PjHm6EE", "()I",
        .allocRef "androidx/compose/ui/text/input/KeyboardType$Companion" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
    | "androidx/compose/ui/text/input/KeyboardType$Companion", "getDecimal-PjHm6EE", "()I",
        .allocRef "androidx/compose/ui/text/input/KeyboardType$Companion" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 8 :: rest })
    | "androidx/compose/foundation/text/input/TextFieldBuffer", "asCharSequence", "()Ljava/lang/CharSequence;",
        .heapRef bufAddr :: rest =>
      match utilGetField? st.jvmHeap bufAddr "TextFieldBuffer" "text" with
      | some s => .inl (some { st with pc := st.pc + 1, stack := s :: rest })
      | none => .inr none
    | "androidx/compose/foundation/text/input/TextFieldBuffer", "revertAllChanges", "()V",
        .heapRef bufAddr :: rest =>
      match utilSetField? st.jvmHeap bufAddr "TextFieldBuffer" "reverted" (.i32 1) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "java/lang/Long", "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "java/lang/Double", "doubleValue", "()D", .ext (.boxedDouble d) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 d :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/foundation/layout/WindowInsets", "getLeft",
        "(Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;)I",
        ld :: d :: .allocRef tag :: rest =>
      if d.isNull || ld.isNull then .inr none
      else match tag with
      | "start" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStart.1 :: rest })
      | "stop" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStop.1 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/WindowInsets", "getTop",
        "(Landroidx/compose/ui/unit/Density;)I", d :: .allocRef tag :: rest =>
      if d.isNull then .inr none
      else match tag with
      | "start" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStart.2.1 :: rest })
      | "stop" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStop.2.1 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/WindowInsets", "getRight",
        "(Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;)I",
        ld :: d :: .allocRef tag :: rest =>
      if d.isNull || ld.isNull then .inr none
      else match tag with
      | "start" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStart.2.2.1 :: rest })
      | "stop" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStop.2.2.1 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/WindowInsets", "getBottom",
        "(Landroidx/compose/ui/unit/Density;)I", d :: .allocRef tag :: rest =>
      if d.isNull then .inr none
      else match tag with
      | "start" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStart.2.2.2 :: rest })
      | "stop" => .inl (some { st with pc := st.pc + 1, stack := .i32 insetsStop.2.2.2 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/PaddingValues", "calculateLeftPadding-u2uoSUM",
        "(Landroidx/compose/ui/unit/LayoutDirection;)F", ld :: .allocRef tag :: rest =>
      if ld.isNull then .inr none
      else match tag with
      | "a" => .inl (some { st with pc := st.pc + 1, stack := .f32 padA.1 :: rest })
      | "b" => .inl (some { st with pc := st.pc + 1, stack := .f32 padB.1 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/PaddingValues", "calculateTopPadding-D9Ej5fM",
        "()F", .allocRef tag :: rest =>
      match tag with
      | "a" => .inl (some { st with pc := st.pc + 1, stack := .f32 padA.2.1 :: rest })
      | "b" => .inl (some { st with pc := st.pc + 1, stack := .f32 padB.2.1 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/PaddingValues", "calculateRightPadding-u2uoSUM",
        "(Landroidx/compose/ui/unit/LayoutDirection;)F", ld :: .allocRef tag :: rest =>
      if ld.isNull then .inr none
      else match tag with
      | "a" => .inl (some { st with pc := st.pc + 1, stack := .f32 padA.2.2.1 :: rest })
      | "b" => .inl (some { st with pc := st.pc + 1, stack := .f32 padB.2.2.1 :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/PaddingValues", "calculateBottomPadding-D9Ej5fM",
        "()F", .allocRef tag :: rest =>
      match tag with
      | "a" => .inl (some { st with pc := st.pc + 1, stack := .f32 padA.2.2.2 :: rest })
      | "b" => .inl (some { st with pc := st.pc + 1, stack := .f32 padB.2.2.2 :: rest })
      | _ => .inr none
    | "java/lang/CharSequence", "length", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat s.length) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/util/MathHelpersKt", "lerp", "(IIF)I", f :: b :: a :: rest =>
      match a.asI32?, b.asI32?, f.asF32? with
      | some va, some vb, some vf =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (lerpInt va vb vf) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/unit/Dp", "constructor-impl", "(F)F", v :: rest =>
      match v.asF32? with
      | some vf => .inl (some { st with pc := st.pc + 1, stack := .f32 vf :: rest })
      | none => .inr none
    | "kotlin/text/StringsKt", "toLongOrNull", "(Ljava/lang/String;)Ljava/lang/Long;", .str s :: rest =>
      let v : UtilVal := match parseLong s with | some l => .boxedLong l | none => .null
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "kotlin/text/StringsKt", "toDoubleOrNull", "(Ljava/lang/String;)Ljava/lang/Double;", .str s :: rest =>
      let v : UtilVal := match parseDouble s with | some d => .ext (.boxedDouble d) | none => .null
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "java/lang/Double", "isNaN", "(D)Z", d :: rest =>
      match d.asF64? with
      | some vd => .inl (some { st with pc := st.pc + 1, stack := .i32 (if vd.isNaN then 1 else 0) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/TrimWhitespaceKt", "trimWhitespace",
        "(Landroidx/compose/foundation/text/input/InputTransformation;)Landroidx/compose/foundation/text/input/InputTransformation;",
        x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair (.str "trim") x :: rest })
    | "androidx/compose/foundation/text/input/InputTransformationKt", "then",
        "(Landroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/foundation/text/input/InputTransformation;)Landroidx/compose/foundation/text/input/InputTransformation;",
        b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | _, _, _, _ => .inr none

/-- Full hooks for `UiUtil`: dispatches `WindowInsetsLerpKt$lerp$1.<init>` and
    `PaddingValuesExtensionsKt$plus$1.<init>` to their lifted `_init_prog` bytecode. -/
def mkUiUtilHooks
    (insetsStart insetsStop : UInt32 × UInt32 × UInt32 × UInt32 := (0, 0, 0, 0))
    (padA padB : Float32 × Float32 × Float32 × Float32 := (0.0, 0.0, 0.0, 0.0))
    (lerpInt : UInt32 → UInt32 → Float32 → UInt32 := fun a _ _ => a)
    (parseLong : String → Option UInt64 := fun _ => none)
    (parseDouble : String → Option Float := fun _ => none) :
    Jvm.JvmHooks UtilExt Unit :=
  let base := mkUiUtilBaseHooks insetsStart insetsStop padA padB lerpInt parseLong parseDouble
  { base with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt$lerp$1", "<init>",
          "(Landroidx/compose/foundation/layout/WindowInsets;Landroidx/compose/foundation/layout/WindowInsets;F)V",
          frac :: stop :: start :: .heapRef addr :: rest =>
        match Jvm.runJvmRes base 20 WindowInsetsLerpKt_lerp_1_init_prog
            (initUtilState [(0, .heapRef addr), (1, start), (2, stop), (3, frac)] st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt$plus$1", "<init>",
          "(Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/layout/PaddingValues;)V",
          other :: self :: .heapRef addr :: rest =>
        match Jvm.runJvmRes base 20 PaddingValuesExtensionsKt_plus_1_init_prog
            (initUtilState [(0, .heapRef addr), (1, self), (2, other)] st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | _, _, _, _ => base.stepInvokeSpecial st cls method desc }

abbrev uiUtilHooks : Jvm.JvmHooks UtilExt Unit := mkUiUtilHooks

/-! ### WindowInsetsLerpKt -/

theorem windowInsetsLerp_lerp_equiv (frac : Float32) :
    ∃ addr endSt,
      Jvm.runJvmRes uiUtilHooks 20 WindowInsetsLerpKt_lerp_prog
        (initUtilState [(0, .allocRef "start"), (1, .allocRef "stop"), (2, .f32 frac)]) =
        some (.heapRef addr, endSt) ∧
      utilGetField? endSt.jvmHeap addr wiLerpCls "$fraction" = some (.f32 frac) :=
  ⟨0, _, rfl, rfl⟩

theorem windowInsetsLerp_1_init_equiv (frac : Float32) :
    let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance wiLerpCls [])
    ∃ endSt,
      Jvm.runJvmRes uiUtilHooks 20 WindowInsetsLerpKt_lerp_1_init_prog
        (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "start"), (2, .allocRef "stop"), (3, .f32 frac)] alloc.2) =
        some (.unit, endSt) ∧
      utilGetField? endSt.jvmHeap alloc.1 wiLerpCls "$fraction" = some (.f32 frac) :=
  ⟨_, rfl, rfl⟩

theorem windowInsetsLerp_1_sides_equiv
    (s t : UInt32 × UInt32 × UInt32 × UInt32)
    (lerpInt : UInt32 → UInt32 → Float32 → UInt32) (frac : Float32) :
    let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance wiLerpCls
      [("$start", .allocRef "start"), ("$stop", .allocRef "stop"), ("$fraction", .f32 frac)])
    let hooks := mkUiUtilHooks (insetsStart := s) (insetsStop := t) (lerpInt := lerpInt)
    Jvm.runJvm hooks 25 WindowInsetsLerpKt_lerp_1_getLeft_prog
      (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "D"), (2, .allocRef "LD")] alloc.2) =
      some (.i32 (lerpInt s.1 t.1 frac)) ∧
    Jvm.runJvm hooks 25 WindowInsetsLerpKt_lerp_1_getTop_prog
      (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "D")] alloc.2) =
      some (.i32 (lerpInt s.2.1 t.2.1 frac)) ∧
    Jvm.runJvm hooks 25 WindowInsetsLerpKt_lerp_1_getRight_prog
      (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "D"), (2, .allocRef "LD")] alloc.2) =
      some (.i32 (lerpInt s.2.2.1 t.2.2.1 frac)) ∧
    Jvm.runJvm hooks 25 WindowInsetsLerpKt_lerp_1_getBottom_prog
      (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "D")] alloc.2) =
      some (.i32 (lerpInt s.2.2.2 t.2.2.2 frac)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### PaddingValuesExtensionsKt -/

theorem paddingValues_plus_equiv :
    ∃ addr endSt,
      Jvm.runJvmRes uiUtilHooks 20 PaddingValuesExtensionsKt_plus_prog
        (initUtilState [(0, .allocRef "a"), (1, .allocRef "b")]) = some (.heapRef addr, endSt) ∧
      utilGetField? endSt.jvmHeap addr padPlusCls "$this_plus" = some (.allocRef "a") :=
  ⟨0, _, rfl, rfl⟩

theorem paddingValues_plus_1_init_equiv :
    let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance padPlusCls [])
    ∃ endSt,
      Jvm.runJvmRes uiUtilHooks 20 PaddingValuesExtensionsKt_plus_1_init_prog
        (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "a"), (2, .allocRef "b")] alloc.2) =
        some (.unit, endSt) ∧
      utilGetField? endSt.jvmHeap alloc.1 padPlusCls "$other" = some (.allocRef "b") :=
  ⟨_, rfl, rfl⟩

theorem paddingValues_plus_1_sides_equiv (a b : Float32 × Float32 × Float32 × Float32) :
    let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance padPlusCls
      [("$this_plus", .allocRef "a"), ("$other", .allocRef "b")])
    let hooks := mkUiUtilHooks (padA := a) (padB := b)
    Jvm.runJvm hooks 30 PaddingValuesExtensionsKt_plus_1_calculateLeftPadding_prog
      (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "LD")] alloc.2) = some (.f32 (a.1 + b.1 + (0.0 : Float32))) ∧
    Jvm.runJvm hooks 30 PaddingValuesExtensionsKt_plus_1_calculateTopPadding_prog
      (initUtilState [(0, .heapRef alloc.1)] alloc.2) = some (.f32 (a.2.1 + b.2.1 + (0.0 : Float32))) ∧
    Jvm.runJvm hooks 30 PaddingValuesExtensionsKt_plus_1_calculateRightPadding_prog
      (initUtilState [(0, .heapRef alloc.1), (1, .allocRef "LD")] alloc.2) = some (.f32 (a.2.2.1 + b.2.2.1 + (0.0 : Float32))) ∧
    Jvm.runJvm hooks 30 PaddingValuesExtensionsKt_plus_1_calculateBottomPadding_prog
      (initUtilState [(0, .heapRef alloc.1)] alloc.2) = some (.f32 (a.2.2.2 + b.2.2.2 + (0.0 : Float32))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### NonNegativeLong & NonNegativeDouble -/

theorem nonNegativeLong_basics_equiv :
    Jvm.runJvm uiUtilHooks 10 NonNegativeLong_init_prog (initUtilState [(0, .allocRef nnLongCls)]) = some .unit ∧
    Jvm.runJvm uiUtilHooks 10 NonNegativeLong_applySemantics_prog
      (initUtilState [(0, .allocRef nnLongCls), (1, .allocRef "S")]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes uiUtilHooks 30 NonNegativeLong_clinit_prog (initUtilState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? nnLongCls "keyboardOptions" = some (.heapRef 1) ∧
      utilGetField? endSt.jvmHeap 1 "androidx/compose/foundation/text/KeyboardOptions" "keyboardType" =
        some (.i32 3)) ∧
    (let h := ({} : Jvm.JvmHeap UtilExt).setStatic nnLongCls "keyboardOptions" (.allocRef "KO")
     Jvm.runJvm uiUtilHooks 10 NonNegativeLong_getKeyboardOptions_prog (initUtilState [] h) = some (.allocRef "KO")) ∧
    Jvm.runJvm uiUtilHooks 15 NonNegativeLongKt_nonNegativeLong_prog
      (initUtilState [(0, .allocRef "T")]) =
      some (.pair (.pair (.str "trim") (.allocRef "T")) (.allocRef nnLongCls)) :=
  ⟨rfl, rfl, ⟨_, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Symbolic + boundary verification of `NonNegativeLong.transformInput`:
    accepts empty string, accepts any non-negative `UInt64` (including `0L` and `Long.MAX_VALUE`),
    and reverts on unparseable strings or negative signed `Int64` values (including `-1L` and `Long.MIN_VALUE`). -/
theorem nonNegativeLong_transformInput_symbolic (v : UInt64) :
    let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "x"), ("reverted", .i32 0)])
    ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => some v)) 40 NonNegativeLong_transformInput_prog
      (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef alloc.1)] alloc.2) = some (.unit, endSt) ∧
      utilGetField? endSt.jvmHeap alloc.1 "TextFieldBuffer" "reverted" =
        some (.i32 (if v.toBitVec.slt 0#64 then 1 else 0)) := by
  dsimp only
  let hooks := mkUiUtilHooks (parseLong := fun _ => some v)
  let h0 := (({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "x"), ("reverted", .i32 0)])).2
  let locs : Nat → Jvm.JvmVal UtilExt :=
    Jvm.setLocal (Jvm.setLocal (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef 0)] h0).locals 2 (.str "x")) 3 (.boxedLong v)
  have hprefix :
      Jvm.runJvmRes hooks 40 NonNegativeLong_transformInput_prog
        (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef 0)] h0) =
      Jvm.runJvmRes hooks 19 NonNegativeLong_transformInput_prog
        ⟨22, [.i64 0, .i64 v], locs, h0, ()⟩ := rfl
  change ∃ endSt, Jvm.runJvmRes hooks 40 NonNegativeLong_transformInput_prog
      (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef 0)] h0) = some (.unit, endSt) ∧
      utilGetField? endSt.jvmHeap 0 "TextFieldBuffer" "reverted" =
        some (.i32 (if v.toBitVec.slt 0#64 then 1 else 0))
  rw [hprefix]
  have h22 : NonNegativeLong_transformInput_prog[22]? = some .lcmp := rfl
  have hlcmp : ∀ (a b : UInt64),
      Jvm.stepInstr hooks .lcmp ⟨22, [.i64 b, .i64 a], locs, h0, ()⟩ =
      .inl (some ⟨23, [.i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1)], locs, h0, ()⟩) :=
    fun _ _ => rfl
  have h0bv : (0 : UInt64).toBitVec = 0#64 := rfl
  by_cases hzero : v = 0
  · subst hzero
    exact ⟨_, rfl, rfl⟩
  · have hbeq0 : (v == 0) = false := beq_eq_false_iff_ne.mpr hzero
    by_cases hneg : v.toBitVec.slt 0#64 = true
    · simp only [hneg, ↓reduceIte]
      have hstep :
          Jvm.runJvmRes hooks 19 NonNegativeLong_transformInput_prog ⟨22, [.i64 0, .i64 v], locs, h0, ()⟩ =
          Jvm.runJvmRes hooks 18 NonNegativeLong_transformInput_prog ⟨23, [.i32 4294967295], locs, h0, ()⟩ := by
        conv => lhs; unfold Jvm.runJvmRes
        rw [h22]; dsimp only; rw [hlcmp v 0]
        simp only [hbeq0, h0bv, hneg, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact ⟨_, rfl, rfl⟩
    · have hge : v.toBitVec.slt 0#64 = false := Bool.eq_false_iff.mpr hneg
      simp only [hge, Bool.false_eq_true, ↓reduceIte]
      have hstep :
          Jvm.runJvmRes hooks 19 NonNegativeLong_transformInput_prog ⟨22, [.i64 0, .i64 v], locs, h0, ()⟩ =
          Jvm.runJvmRes hooks 18 NonNegativeLong_transformInput_prog ⟨23, [.i32 1], locs, h0, ()⟩ := by
        conv => lhs; unfold Jvm.runJvmRes
        rw [h22]; dsimp only; rw [hlcmp v 0]
        simp only [hbeq0, h0bv, hge, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact ⟨_, rfl, rfl⟩

theorem nonNegativeLong_transformInput_equiv :
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str ""), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes uiUtilHooks 40 NonNegativeLong_transformInput_prog
       (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "abc"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => none)) 40 NonNegativeLong_transformInput_prog
       (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "-1"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => some ((-1 : Int64).toUInt64))) 40 NonNegativeLong_transformInput_prog
       (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "-9223372036854775808"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => some 0x8000000000000000)) 40 NonNegativeLong_transformInput_prog
       (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "0"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => some 0)) 40 NonNegativeLong_transformInput_prog
       (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "42"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => some 42)) 40 NonNegativeLong_transformInput_prog
       (initUtilState [(0, .allocRef nnLongCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem nonNegativeDouble_basics_equiv :
    Jvm.runJvm uiUtilHooks 10 NonNegativeDouble_init_prog (initUtilState [(0, .allocRef nnDoubleCls)]) = some .unit ∧
    Jvm.runJvm uiUtilHooks 10 NonNegativeDouble_applySemantics_prog
      (initUtilState [(0, .allocRef nnDoubleCls), (1, .allocRef "S")]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes uiUtilHooks 30 NonNegativeDouble_clinit_prog (initUtilState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? nnDoubleCls "keyboardOptions" = some (.heapRef 1) ∧
      utilGetField? endSt.jvmHeap 1 "androidx/compose/foundation/text/KeyboardOptions" "keyboardType" =
        some (.i32 8)) ∧
    (let h := ({} : Jvm.JvmHeap UtilExt).setStatic nnDoubleCls "keyboardOptions" (.allocRef "KO")
     Jvm.runJvm uiUtilHooks 10 NonNegativeDouble_getKeyboardOptions_prog (initUtilState [] h) = some (.allocRef "KO")) ∧
    Jvm.runJvm uiUtilHooks 15 NonNegativeDoubleKt_nonNegativeDouble_prog
      (initUtilState [(0, .allocRef "T")]) =
      some (.pair (.pair (.str "trim") (.allocRef "T")) (.allocRef nnDoubleCls)) :=
  ⟨rfl, rfl, ⟨_, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Symbolic universal verification of `NonNegativeDouble.transformInput` over arbitrary `(d : Float)`:
    reverts iff `d.isNaN || d < 0.0` (guarding the `NonNegativeDouble.kt:37` NaN rejection fix for ALL IEEE-754 doubles). -/
theorem nonNegativeDouble_transformInput_symbolic (d : Float) :
    let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "x"), ("reverted", .i32 0)])
    ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some d)) 50 NonNegativeDouble_transformInput_prog
      (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef alloc.1)] alloc.2) = some (.unit, endSt) ∧
      utilGetField? endSt.jvmHeap alloc.1 "TextFieldBuffer" "reverted" =
        some (.i32 (if d.isNaN || decide (d < 0.0) then 1 else 0)) := by
  dsimp only
  let hooks := mkUiUtilHooks (parseDouble := fun _ => some d)
  let h0 := (({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "x"), ("reverted", .i32 0)])).2
  let locs : Nat → Jvm.JvmVal UtilExt :=
    Jvm.setLocal (Jvm.setLocal (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef 0)] h0).locals 2 (.str "x")) 3
      (.ext (.boxedDouble d))
  have h0to21 :
      Jvm.runJvmRes hooks 50 NonNegativeDouble_transformInput_prog
        (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef 0)] h0) =
      Jvm.runJvmRes hooks 29 NonNegativeDouble_transformInput_prog
        ⟨21, [.f64 d], locs, h0, ()⟩ := rfl
  change ∃ endSt, Jvm.runJvmRes hooks 50 NonNegativeDouble_transformInput_prog
      (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef 0)] h0) = some (.unit, endSt) ∧
      utilGetField? endSt.jvmHeap 0 "TextFieldBuffer" "reverted" =
        some (.i32 (if d.isNaN || decide (d < 0.0) then 1 else 0))
  rw [h0to21]
  have h21 : NonNegativeDouble_transformInput_prog[21]? =
      some (.invokestatic "java/lang/Double" "isNaN" "(D)Z") := rfl
  have hisNaN : Jvm.stepInstr hooks (.invokestatic "java/lang/Double" "isNaN" "(D)Z") ⟨21, [.f64 d], locs, h0, ()⟩ =
      .inl (some ⟨22, [.i32 (if d.isNaN then 1 else 0)], locs, h0, ()⟩) := rfl
  by_cases hnan : d.isNaN = true
  · simp only [hnan, Bool.true_or, ↓reduceIte]
    have hstep21 :
        Jvm.runJvmRes hooks 29 NonNegativeDouble_transformInput_prog ⟨21, [.f64 d], locs, h0, ()⟩ =
        Jvm.runJvmRes hooks 28 NonNegativeDouble_transformInput_prog ⟨22, [.i32 1], locs, h0, ()⟩ := by
      conv => lhs; unfold Jvm.runJvmRes
      rw [h21]; dsimp only; rw [hisNaN]; simp only [hnan, ↓reduceIte]
    rw [hstep21]
    exact ⟨_, rfl, rfl⟩
  · have hnanF : d.isNaN = false := Bool.eq_false_iff.mpr hnan
    have h21to26 :
        Jvm.runJvmRes hooks 29 NonNegativeDouble_transformInput_prog ⟨21, [.f64 d], locs, h0, ()⟩ =
        Jvm.runJvmRes hooks 24 NonNegativeDouble_transformInput_prog ⟨26, [.f64 0.0, .f64 d], locs, h0, ()⟩ := by
      have hstep21 :
          Jvm.runJvmRes hooks 29 NonNegativeDouble_transformInput_prog ⟨21, [.f64 d], locs, h0, ()⟩ =
          Jvm.runJvmRes hooks 28 NonNegativeDouble_transformInput_prog ⟨22, [.i32 0], locs, h0, ()⟩ := by
        conv => lhs; unfold Jvm.runJvmRes
        rw [h21]; dsimp only; rw [hisNaN]; simp only [hnanF, Bool.false_eq_true, ↓reduceIte]
      rw [hstep21]; rfl
    rw [h21to26]
    have h26 : NonNegativeDouble_transformInput_prog[26]? = some .dcmpg := rfl
    have hdcmpg : Jvm.stepInstr hooks .dcmpg ⟨26, [.f64 0.0, .f64 d], locs, h0, ()⟩ =
        .inl (some ⟨27, [.i32 (if d < 0.0 then 4294967295 else if d == 0.0 then 0 else 1)], locs, h0, ()⟩) := rfl
    by_cases hlt : d < 0.0
    · simp only [hnanF, Bool.false_or, decide_eq_true hlt, ↓reduceIte]
      have hstep26 :
          Jvm.runJvmRes hooks 24 NonNegativeDouble_transformInput_prog ⟨26, [.f64 0.0, .f64 d], locs, h0, ()⟩ =
          Jvm.runJvmRes hooks 23 NonNegativeDouble_transformInput_prog ⟨27, [.i32 4294967295], locs, h0, ()⟩ := by
        conv => lhs; unfold Jvm.runJvmRes
        rw [h26]; dsimp only; rw [hdcmpg]; simp only [hlt, ↓reduceIte]
      rw [hstep26]
      exact ⟨_, rfl, rfl⟩
    · simp only [hnanF, Bool.false_or, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (d == 0.0) = true
      · have hstep26 :
            Jvm.runJvmRes hooks 24 NonNegativeDouble_transformInput_prog ⟨26, [.f64 0.0, .f64 d], locs, h0, ()⟩ =
            Jvm.runJvmRes hooks 23 NonNegativeDouble_transformInput_prog ⟨27, [.i32 0], locs, h0, ()⟩ := by
          conv => lhs; unfold Jvm.runJvmRes
          rw [h26]; dsimp only; rw [hdcmpg]; simp only [hlt, heq, ↓reduceIte]
        rw [hstep26]
        exact ⟨_, rfl, rfl⟩
      · have hstep26 :
            Jvm.runJvmRes hooks 24 NonNegativeDouble_transformInput_prog ⟨26, [.f64 0.0, .f64 d], locs, h0, ()⟩ =
            Jvm.runJvmRes hooks 23 NonNegativeDouble_transformInput_prog ⟨27, [.i32 1], locs, h0, ()⟩ := by
          conv => lhs; unfold Jvm.runJvmRes
          rw [h26]; dsimp only; rw [hdcmpg]; simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte]
        rw [hstep26]
        exact ⟨_, rfl, rfl⟩

/-- Boundary verification of `NonNegativeDouble.transformInput` including empty string, unparseable string,
    `NaN`, `-1.5`, `-0.0`, `+Infinity`, `-Infinity`, `0.0`, and `3.5`. -/
theorem nonNegativeDouble_transformInput_equiv :
    (let alloc := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str ""), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes uiUtilHooks 40 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef alloc.1)] alloc.2) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap alloc.1 "TextFieldBuffer" "reverted" = some (.i32 0)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "bad"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => none)) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "NaN"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (0.0 / 0.0))) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "-1.5"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (-1.5))) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "-Infinity"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (-1.0 / 0.0))) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "-0.0"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (Float.ofBits 0x8000000000000000))) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "Infinity"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (1.0 / 0.0))) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) ∧
    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc (.instance "TextFieldBuffer" [("text", .str "3.5"), ("reverted", .i32 0)])
     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some 3.5)) 50 NonNegativeDouble_transformInput_prog
       (initUtilState [(0, .allocRef nnDoubleCls), (1, .heapRef buf)] h) = some (.unit, endSt) ∧
       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiCommon.KotlinJvmVerification
