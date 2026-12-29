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

import Jvm.Semantics
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 24000

/-!
# Direct JVM Bytecode Verification of `GhostElementKt` & `AnimatedContent` Intrinsics Helpers (6 Classes, 50 Methods)

Verifies all 50 lifted desktop JVM bytecode methods across:
1. `GhostElementKt` (4 methods): `LocalGhostElement` defaults to `false` via `compositionLocalOf$default`.
2. `IntrinsicMinMax` (6 methods): `Min`/`Max` enum initialization, `$values`, `values`, `valueOf`, `getEntries`.
3. `IntrinsicWidthHeight` (6 methods): `Width`/`Height` enum initialization, `$values`, `values`, `valueOf`, `getEntries`.
4. `FixedSizeIntrinsicsPlaceable` (3 methods): `<init>` packs `(width, height)` into `IntSize` and calls
   `setMeasuredSize-ozmzZPI`; `get` returns `AlignmentLine.Unspecified` (`0x80000000`); `placeAt` is a no-op.
5. `DefaultIntrinsicMeasurable` (10 methods): all 4 `(IntrinsicWidthHeight, IntrinsicMinMax)` combinations in
   `measure(Constraints)` query the corresponding `IntrinsicMeasurable` method and allocate a
   `FixedSizeIntrinsicsPlaceable` with exact packed dimensions.
6. `IntrinsicsMeasureScope` (21 methods): `MeasureScope` default delegation (`layout` ×3, `isLookingAhead`)
   and all 15 `Density` interface delegations through `$$delegate_0`.
-/

/-! ### Self-Contained Semantics, Domain Heap, and Hooks -/

private abbrev aciClsGhost : String :=
  "com/alexvanyo/composelife/ui/util/GhostElementKt"
private abbrev aciClsMinMax : String :=
  "com/alexvanyo/composelife/ui/util/IntrinsicMinMax"
private abbrev aciClsWidthHeight : String :=
  "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight"
private abbrev aciClsFixedPlaceable : String :=
  "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable"
private abbrev aciClsDefaultMeasurable : String :=
  "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable"
private abbrev aciClsIntrinsicsScope : String :=
  "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope"

private inductive AciExt where
  | compLocal (bsm : String)
  | fn0 (bsm : String)
  | enumEntries (arrAddr : Nat)
  | intrinsicMeasurable (id : Nat)
  | parentData (id : Nat)
  | alignmentLine (id : Nat)
  | density (id : Nat)
  | layoutDir (id : Nat)
  | measureResult (w h : UInt32) (arity : Nat)
  | dpRect (id : Nat)
  | rect (id : Nat)
  | mapObj (id : Nat)
  | fn1 (id : Nat)
  | fn2 (id : Nat)
  deriving Inhabited

private abbrev AciVal := Jvm.JvmVal AciExt

private structure AciHeap where
  parentDataVal : AciVal := .ext (.parentData 0)
  minIntrinsicWidthVal : UInt32 := 10
  maxIntrinsicWidthVal : UInt32 := 20
  minIntrinsicHeightVal : UInt32 := 30
  maxIntrinsicHeightVal : UInt32 := 40
  lastIntrinsicArg : Option UInt32 := none
  isLookingAheadVal : Bool := false
  densityVal : Float32 := Float32.ofBits 0x3f800000
  fontScaleVal : Float32 := Float32.ofBits 0x3f800000
  toPxFloatRes : Float32 := Float32.ofBits 0x40000000
  toPxLongRes : Float32 := Float32.ofBits 0x40400000
  roundToPxFloatRes : UInt32 := 11
  roundToPxLongRes : UInt32 := 12
  toDpIntRes : Float32 := Float32.ofBits 0x40800000
  toDpFloatRes : Float32 := Float32.ofBits 0x40a00000
  toDpLongRes : Float32 := Float32.ofBits 0x40c00000
  toSpIntRes : UInt64 := 101
  toSpFloatRes : UInt64 := 102
  toSpDpRes : UInt64 := 103
  toRectRes : AciVal := .ext (.rect 0)
  toSizeRes : UInt64 := 201
  toDpSizeRes : UInt64 := 202
  deriving Inhabited

private abbrev AciState := Jvm.JvmState AciExt AciHeap

private def aciInitState (slots : List (Nat × AciVal))
    (hp : AciHeap := {}) (jh : Jvm.JvmHeap AciExt := {}) : AciState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def aciBeqExt : AciExt → AciExt → Bool
  | .compLocal a, .compLocal b => a == b
  | .fn0 a, .fn0 b => a == b
  | .enumEntries a, .enumEntries b => a == b
  | .intrinsicMeasurable a, .intrinsicMeasurable b => a == b
  | .parentData a, .parentData b => a == b
  | .alignmentLine a, .alignmentLine b => a == b
  | .density a, .density b => a == b
  | .layoutDir a, .layoutDir b => a == b
  | .measureResult w1 h1 a1, .measureResult w2 h2 a2 => w1 == w2 && h1 == h2 && a1 == a2
  | .dpRect a, .dpRect b => a == b
  | .rect a, .rect b => a == b
  | .mapObj a, .mapObj b => a == b
  | .fn1 a, .fn1 b => a == b
  | .fn2 a, .fn2 b => a == b
  | _, _ => false

private def aciIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable",
      "androidx/compose/ui/layout/Placeable"
  | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax", "java/lang/Enum"
  | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight", "java/lang/Enum" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def aciCheckCast (cls : String) (v : AciVal) : Option AciVal :=
  match cls, v with
  | "[Ljava/lang/Enum;", .heapRef _ => some v
  | "[Lcom/alexvanyo/composelife/ui/util/IntrinsicMinMax;", .heapRef _ => some v
  | "[Lcom/alexvanyo/composelife/ui/util/IntrinsicWidthHeight;", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight", .heapRef _ => some v
  | "androidx/compose/ui/layout/Placeable", .heapRef _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def aciCallVoid (hooks : Jvm.JvmHooks AciExt AciHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AciVal))
    (st : AciState) (rest : List AciVal) :
    Option (Option AciState ⊕ Option AciVal) :=
  let subSt := aciInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def aciCallVal (hooks : Jvm.JvmHooks AciExt AciHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AciVal))
    (st : AciState) (rest : List AciVal) :
    Option (Option AciState ⊕ Option AciVal) :=
  let subSt := aciInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def aciMkHooks
    (runInvokeSpecial : AciState → String → String → String →
      Option (Option AciState ⊕ Option AciVal) := fun _ _ _ _ => none)
    (runInvokeStatic : AciState → String → String → String →
      Option (Option AciState ⊕ Option AciVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks AciExt AciHeap where
  beqExt := aciBeqExt
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := aciIsSubtypeOf
  checkCast := aciCheckCast
  resolveStatic st cls field _desc := st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let initFields : List (String × AciVal) :=
      match cls with
      | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax"
      | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight" =>
        [("name", .null), ("ordinal", .i32 0)]
      | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" =>
        [("measuredSize", .i64 0)]
      | "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable" =>
        [("measurable", .null), ("minMax", .null), ("widthHeight", .null)]
      | "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope" =>
        [("$$delegate_0", .null), ("layoutDirection", .null)]
      | _ => []
    let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, desc with
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    | _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "java/lang/Enum" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;I)V", ord :: name :: .heapRef addr :: rest =>
          let jh1 := st.jvmHeap.writeField addr "name" name
          let jh2 := jh1.writeField addr "ordinal" ord
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/Placeable" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/MeasureScope" =>
        match method, desc, st.stack with
        | "layout", "(IILjava/util/Map;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/layout/MeasureResult;",
            _pb :: _al :: .i32 h :: .i32 w :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h 4) :: rest })
        | "layout",
            "(IILjava/util/Map;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/layout/MeasureResult;",
            _pb :: _r :: _al :: .i32 h :: .i32 w :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h 5) :: rest })
        | "layout",
            "(IILkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function2;Ljava/util/Map;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/layout/MeasureResult;",
            _pb :: _al :: _r2 :: _r1 :: .i32 h :: .i32 w :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h 6) :: rest })
        | "isLookingAhead", "()Z", _recv :: rest =>
          let b : UInt32 := if st.heap.isLookingAheadVal then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, desc, st.stack with
        | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: v :: rest =>
          if v.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/CompositionLocalKt" =>
        match method, desc, st.stack with
        | "compositionLocalOf$default",
            "(Landroidx/compose/runtime/SnapshotMutationPolicy;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
            _marker :: _mask :: .ext (.fn0 bsm) :: _policy :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.compLocal bsm) :: rest })
        | _, _, _ => .inr none
      | "kotlin/enums/EnumEntriesKt" =>
        match method, desc, st.stack with
        | "enumEntries", "([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;", .heapRef arrAddr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.enumEntries arrAddr) :: rest })
        | _, _, _ => .inr none
      | "java/lang/Enum" =>
        match method, desc, st.stack with
        | "valueOf", "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;",
            .str name :: .classRef enumCls :: rest =>
          match st.jvmHeap.getStatic? enumCls name with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/IntSize" =>
        match method, desc, st.stack with
        | "constructor-impl", "(J)J", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/Constraints" =>
        match method, desc, st.stack with
        | "getMaxWidth-impl", "(J)I", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (c >>> 32).toUInt32 :: rest })
        | "getMaxHeight-impl", "(J)I", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 c.toUInt32 :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls with
    | "java/lang/Object" =>
      match method, desc, st.stack with
      | "clone", "()Ljava/lang/Object;", .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.objArray elemCls elems) =>
          let (newAddr, h') := st.jvmHeap.allocFast (.objArray elemCls elems)
          .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
        | _ => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" =>
      match method, desc, st.stack with
      | "setMeasuredSize-ozmzZPI", "(J)V", .i64 sz :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "measuredSize" (.i64 sz)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/ui/layout/IntrinsicMeasurable" =>
      match method, desc, st.stack with
      | "getParentData", "()Ljava/lang/Object;", _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.parentDataVal :: rest })
      | "minIntrinsicWidth", "(I)I", .i32 arg :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.minIntrinsicWidthVal :: rest,
                             heap := { st.heap with lastIntrinsicArg := some arg } })
      | "maxIntrinsicWidth", "(I)I", .i32 arg :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.maxIntrinsicWidthVal :: rest,
                             heap := { st.heap with lastIntrinsicArg := some arg } })
      | "minIntrinsicHeight", "(I)I", .i32 arg :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.minIntrinsicHeightVal :: rest,
                             heap := { st.heap with lastIntrinsicArg := some arg } })
      | "maxIntrinsicHeight", "(I)I", .i32 arg :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.maxIntrinsicHeightVal :: rest,
                             heap := { st.heap with lastIntrinsicArg := some arg } })
      | _, _, _ => .inr none
    | "androidx/compose/ui/unit/Density" =>
      match method, desc, st.stack with
      | "toPx-0680j_4", "(F)F", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.toPxFloatRes :: rest })
      | "toPx--R2X_6o", "(J)F", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.toPxLongRes :: rest })
      | "roundToPx-0680j_4", "(F)I", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.roundToPxFloatRes :: rest })
      | "roundToPx--R2X_6o", "(J)I", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.roundToPxLongRes :: rest })
      | "toDp-u2uoSUM", "(I)F", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.toDpIntRes :: rest })
      | "toDp-u2uoSUM", "(F)F", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.toDpFloatRes :: rest })
      | "toDp-GaN1DYA", "(J)F", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.toDpLongRes :: rest })
      | "toSp-kPz2Gy4", "(I)J", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.toSpIntRes :: rest })
      | "toSp-kPz2Gy4", "(F)J", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.toSpFloatRes :: rest })
      | "toSp-0xMU5do", "(F)J", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.toSpDpRes :: rest })
      | "toRect", "(Landroidx/compose/ui/unit/DpRect;)Landroidx/compose/ui/geometry/Rect;", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.toRectRes :: rest })
      | "toSize-XkaWNTQ", "(J)J", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.toSizeRes :: rest })
      | "toDpSize-k-rfVVM", "(J)J", _ :: _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.toDpSizeRes :: rest })
      | "getDensity", "()F", _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.densityVal :: rest })
      | "getFontScale", "()F", _recv :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.fontScaleVal :: rest })
      | _, _, _ => .inr none
    | _ => .inr none

private def aciHooks0 : Jvm.JvmHooks AciExt AciHeap := aciMkHooks

private def aciHooks1 : Jvm.JvmHooks AciExt AciHeap :=
  aciMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;I)V", ord :: name :: recv :: rest =>
          aciCallVoid aciHooks0 20 IntrinsicMinMax_init_prog [(0, recv), (1, name), (2, ord)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;I)V", ord :: name :: recv :: rest =>
          aciCallVoid aciHooks0 20 IntrinsicWidthHeight_init_prog [(0, recv), (1, name), (2, ord)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" =>
        match method, desc, st.stack with
        | "<init>", "(II)V", h :: w :: recv :: rest =>
          aciCallVoid aciHooks0 40 FixedSizeIntrinsicsPlaceable_init_prog [(0, recv), (1, w), (2, h)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax" =>
        match method, desc, st.stack with
        | "$values", "()[Lcom/alexvanyo/composelife/ui/util/IntrinsicMinMax;", rest =>
          aciCallVal aciHooks0 25 IntrinsicMinMax__values_prog [] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight" =>
        match method, desc, st.stack with
        | "$values", "()[Lcom/alexvanyo/composelife/ui/util/IntrinsicWidthHeight;", rest =>
          aciCallVal aciHooks0 25 IntrinsicWidthHeight__values_prog [] st rest
        | _, _, _ => none
      | _ => none)

/-! ### 1. `GhostElementKt` (4 methods) -/

theorem ghostElementKt_clinit_and_getters_equiv :
    let expectedBsm :=
      "REF_invokeStatic com/alexvanyo/composelife/ui/util/GhostElementKt.LocalGhostElement$lambda$0:()Z"
    (∃ endSt,
      Jvm.runJvmRes aciHooks0 20 GhostElementKt_clinit_prog (aciInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? aciClsGhost "LocalGhostElement" =
        some (.ext (.compLocal expectedBsm)) ∧
      Jvm.runJvm aciHooks0 10 GhostElementKt_getLocalGhostElement_prog
        (aciInitState [] {} endSt.jvmHeap) =
        some (.ext (.compLocal expectedBsm))) ∧
    Jvm.runJvm aciHooks0 10 GhostElementKt_LocalGhostElement_lambda_0_prog (aciInitState []) =
      some (.i32 0) ∧
    Jvm.runJvm aciHooks0 10 GhostElementKt_getLocalGhostElement_annotations_prog (aciInitState []) =
      some .unit := by
  jvm_prove

/-! ### 2. `IntrinsicMinMax` & `IntrinsicWidthHeight` (12 methods) -/

theorem intrinsicMinMax_clinit_and_enum_ops_equiv :
    ∃ endSt,
      Jvm.runJvmRes aciHooks1 50 IntrinsicMinMax_clinit_prog (aciInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? aciClsMinMax "Min" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? aciClsMinMax "Max" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "Min") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "name" = some (.str "Max") ∧
      endSt.jvmHeap.readField? (.heapRef 1) "ordinal" = some (.i32 1) ∧
      endSt.jvmHeap.getStatic? aciClsMinMax "$VALUES" = some (.heapRef 2) ∧
      endSt.jvmHeap.getStatic? aciClsMinMax "$ENTRIES" = some (.ext (.enumEntries 2)) ∧
      Jvm.runJvm aciHooks1 10 IntrinsicMinMax_getEntries_prog (aciInitState [] {} endSt.jvmHeap) =
        some (.ext (.enumEntries 2)) ∧
      Jvm.runJvm aciHooks1 10 IntrinsicMinMax_valueOf_prog
        (aciInitState [(0, .str "Min")] {} endSt.jvmHeap) = some (.heapRef 0) ∧
      Jvm.runJvm aciHooks1 10 IntrinsicMinMax_valueOf_prog
        (aciInitState [(0, .str "Max")] {} endSt.jvmHeap) = some (.heapRef 1) ∧
      (Jvm.runJvmRes aciHooks1 15 IntrinsicMinMax_values_prog (aciInitState [] {} endSt.jvmHeap)).map
        (fun p => (p.1, p.2.jvmHeap.get? 3)) =
        some (.heapRef 3, some (.objArray aciClsMinMax #[.heapRef 0, .heapRef 1])) := by
  jvm_prove

theorem intrinsicMinMax_direct_init_and_values_equiv :
    let jh0 : Jvm.JvmHeap AciExt :=
      { objects := #[
          .instance aciClsMinMax [("name", .null), ("ordinal", .i32 0)],
          .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
          .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)]
        ],
        statics := [(aciClsMinMax, "Min", .heapRef 1), (aciClsMinMax, "Max", .heapRef 2)] }
    (∃ endSt,
      Jvm.runJvmRes aciHooks0 15 IntrinsicMinMax_init_prog
        (aciInitState [(0, .heapRef 0), (1, .str "Min"), (2, .i32 0)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "Min") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 0)) ∧
    (∃ arrSt,
      Jvm.runJvmRes aciHooks0 25 IntrinsicMinMax__values_prog (aciInitState [] {} jh0) =
        some (.heapRef 3, arrSt) ∧
      arrSt.jvmHeap.get? 3 = some (.objArray aciClsMinMax #[.heapRef 1, .heapRef 2])) := by
  jvm_prove

theorem intrinsicWidthHeight_clinit_and_enum_ops_equiv :
    ∃ endSt,
      Jvm.runJvmRes aciHooks1 50 IntrinsicWidthHeight_clinit_prog (aciInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? aciClsWidthHeight "Width" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? aciClsWidthHeight "Height" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "Width") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "name" = some (.str "Height") ∧
      endSt.jvmHeap.readField? (.heapRef 1) "ordinal" = some (.i32 1) ∧
      endSt.jvmHeap.getStatic? aciClsWidthHeight "$VALUES" = some (.heapRef 2) ∧
      endSt.jvmHeap.getStatic? aciClsWidthHeight "$ENTRIES" = some (.ext (.enumEntries 2)) ∧
      Jvm.runJvm aciHooks1 10 IntrinsicWidthHeight_getEntries_prog (aciInitState [] {} endSt.jvmHeap) =
        some (.ext (.enumEntries 2)) ∧
      Jvm.runJvm aciHooks1 10 IntrinsicWidthHeight_valueOf_prog
        (aciInitState [(0, .str "Width")] {} endSt.jvmHeap) = some (.heapRef 0) ∧
      Jvm.runJvm aciHooks1 10 IntrinsicWidthHeight_valueOf_prog
        (aciInitState [(0, .str "Height")] {} endSt.jvmHeap) = some (.heapRef 1) ∧
      (Jvm.runJvmRes aciHooks1 15 IntrinsicWidthHeight_values_prog (aciInitState [] {} endSt.jvmHeap)).map
        (fun p => (p.1, p.2.jvmHeap.get? 3)) =
        some (.heapRef 3, some (.objArray aciClsWidthHeight #[.heapRef 0, .heapRef 1])) := by
  jvm_prove

theorem intrinsicWidthHeight_direct_init_and_values_equiv :
    let jh0 : Jvm.JvmHeap AciExt :=
      { objects := #[
          .instance aciClsWidthHeight [("name", .null), ("ordinal", .i32 0)],
          .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
          .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
        ],
        statics := [(aciClsWidthHeight, "Width", .heapRef 1), (aciClsWidthHeight, "Height", .heapRef 2)] }
    (∃ endSt,
      Jvm.runJvmRes aciHooks0 15 IntrinsicWidthHeight_init_prog
        (aciInitState [(0, .heapRef 0), (1, .str "Width"), (2, .i32 0)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "Width") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 0)) ∧
    (∃ arrSt,
      Jvm.runJvmRes aciHooks0 25 IntrinsicWidthHeight__values_prog (aciInitState [] {} jh0) =
        some (.heapRef 3, arrSt) ∧
      arrSt.jvmHeap.get? 3 = some (.objArray aciClsWidthHeight #[.heapRef 1, .heapRef 2])) := by
  jvm_prove

/-! ### 3. `FixedSizeIntrinsicsPlaceable` (3 methods) -/

/-- Exact IntSize bit-packing formula matching `IntSize(width, height)`. -/
private def packIntSizeU64 (w h : UInt32) : UInt64 :=
  (w.toUInt64 <<< 32) ||| h.toUInt64

private theorem packIntSizeU64_signExtend (w h : UInt32) :
    (UInt64.ofBitVec (w.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      h.toUInt64 =
    packIntSizeU64 w h := by
  unfold packIntSizeU64
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32
  · simp [h32, hi]
  · have hsub : i - 32 < 32 := by omega
    simp [h32, hi, BitVec.getElem_signExtend, hsub]

theorem fixedSizeIntrinsicsPlaceable_init_get_placeAt_equiv (w h : UInt32) (lineId : Nat)
    (pos : UInt64) (zIdx : Float32) :
    let jh0 : Jvm.JvmHeap AciExt :=
      { objects := #[.instance aciClsFixedPlaceable [("measuredSize", .i64 0)]] }
    (∃ endSt,
      Jvm.runJvmRes aciHooks0 40 FixedSizeIntrinsicsPlaceable_init_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 w), (2, .i32 h)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "measuredSize" = some (.i64 (packIntSizeU64 w h))) ∧
    Jvm.runJvm aciHooks0 10 FixedSizeIntrinsicsPlaceable_get_prog
      (aciInitState [(0, .heapRef 0), (1, .ext (.alignmentLine lineId))] {} jh0) =
      some (.i32 2147483648) ∧
    Jvm.runJvm aciHooks0 10 FixedSizeIntrinsicsPlaceable_placeAt_prog
      (aciInitState [(0, .heapRef 0), (1, .i64 pos), (3, .f32 zIdx), (4, .null)] {} jh0) =
      some .unit := by
  have hInit :
      ∃ endSt,
        Jvm.runJvmRes aciHooks0 40 FixedSizeIntrinsicsPlaceable_init_prog
          (aciInitState [(0, .heapRef 0), (1, .i32 w), (2, .i32 h)] {}
            { objects := #[.instance aciClsFixedPlaceable [("measuredSize", .i64 0)]] }) =
          some (.unit, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 0) "measuredSize" =
          some (.i64 ((UInt64.ofBitVec (w.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
            h.toUInt64)) := by
    jvm_prove
  obtain ⟨endSt, hRun, hField⟩ := hInit
  rw [packIntSizeU64_signExtend] at hField
  refine ⟨⟨endSt, hRun, hField⟩, ?_, ?_⟩
  · jvm_prove
  · jvm_prove

/-! ### 4. `DefaultIntrinsicMeasurable` (10 methods) -/

theorem defaultIntrinsicMeasurable_init_getters_and_delegates_equiv
    (mid : Nat) (dim : UInt32) (hp : AciHeap) :
    let jh0 : Jvm.JvmHeap AciExt :=
      { objects := #[
          .instance aciClsDefaultMeasurable
            [("measurable", .null), ("minMax", .null), ("widthHeight", .null)],
          .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
          .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)],
          .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
          .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
        ] }
    ∃ st1,
      Jvm.runJvmRes aciHooks0 30 DefaultIntrinsicMeasurable_init_prog
        (aciInitState
          [(0, .heapRef 0), (1, .ext (.intrinsicMeasurable mid)),
           (2, .heapRef 2), (3, .heapRef 3)] hp jh0) =
        some (.unit, st1) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_getMeasurable_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) =
        some (.ext (.intrinsicMeasurable mid)) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_getMinMax_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) = some (.heapRef 2) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_getWidthHeight_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) = some (.heapRef 3) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_getParentData_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) = some hp.parentDataVal ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_minIntrinsicWidth_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 dim)] hp st1.jvmHeap) =
        some (.i32 hp.minIntrinsicWidthVal) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_maxIntrinsicWidth_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 dim)] hp st1.jvmHeap) =
        some (.i32 hp.maxIntrinsicWidthVal) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_minIntrinsicHeight_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 dim)] hp st1.jvmHeap) =
        some (.i32 hp.minIntrinsicHeightVal) ∧
      Jvm.runJvm aciHooks0 10 DefaultIntrinsicMeasurable_maxIntrinsicHeight_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 dim)] hp st1.jvmHeap) =
        some (.i32 hp.maxIntrinsicHeightVal) := by
  jvm_prove

/-- All 4 `(IntrinsicWidthHeight, IntrinsicMinMax)` combinations in `DefaultIntrinsicMeasurable.measure`
dispatch to the exact `IntrinsicMeasurable` method and allocate a `FixedSizeIntrinsicsPlaceable` with
the exact packed `IntSize`. -/
theorem defaultIntrinsicMeasurable_measure_all_four_modes_equiv
    (mid : Nat) (maxW maxH : UInt32) (hp : AciHeap) :
    let constraints : UInt64 := (maxW.toUInt64 <<< 32) ||| maxH.toUInt64
    let baseStatics : List (String × String × AciVal) :=
      [(aciClsMinMax, "Min", .heapRef 1), (aciClsMinMax, "Max", .heapRef 2),
       (aciClsWidthHeight, "Width", .heapRef 3), (aciClsWidthHeight, "Height", .heapRef 4)]
    let mkHeap (mm wh : Nat) : Jvm.JvmHeap AciExt :=
      { objects := #[
          .instance aciClsDefaultMeasurable
            [("measurable", .ext (.intrinsicMeasurable mid)),
             ("minMax", .heapRef mm), ("widthHeight", .heapRef wh)],
          .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
          .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)],
          .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
          .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
        ],
        statics := baseStatics }
    (∃ stWM,
      Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 constraints)] hp (mkHeap 2 3)) =
        some (.heapRef 5, stWM) ∧
      stWM.heap.lastIntrinsicArg = some maxH ∧
      stWM.jvmHeap.readField? (.heapRef 5) "measuredSize" =
        some (.i64 (packIntSizeU64 hp.maxIntrinsicWidthVal maxH))) ∧
    (∃ stWm,
      Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 constraints)] hp (mkHeap 1 3)) =
        some (.heapRef 5, stWm) ∧
      stWm.heap.lastIntrinsicArg = some maxH ∧
      stWm.jvmHeap.readField? (.heapRef 5) "measuredSize" =
        some (.i64 (packIntSizeU64 hp.minIntrinsicWidthVal maxH))) ∧
    (∃ stHM,
      Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 constraints)] hp (mkHeap 2 4)) =
        some (.heapRef 5, stHM) ∧
      stHM.heap.lastIntrinsicArg = some maxW ∧
      stHM.jvmHeap.readField? (.heapRef 5) "measuredSize" =
        some (.i64 (packIntSizeU64 maxW hp.maxIntrinsicHeightVal))) ∧
    (∃ stHm,
      Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 constraints)] hp (mkHeap 1 4)) =
        some (.heapRef 5, stHm) ∧
      stHm.heap.lastIntrinsicArg = some maxW ∧
      stHm.jvmHeap.readField? (.heapRef 5) "measuredSize" =
        some (.i64 (packIntSizeU64 maxW hp.minIntrinsicHeightVal))) := by
  have hHi : (((maxW.toUInt64 <<< 32) ||| maxH.toUInt64) >>> 32).toUInt32 = maxW := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hadd : 32 + i < 64 := by omega
    have hge : ¬(32 + i < 32) := by omega
    simp [hi, hadd, hge]
  have hLo : ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64).toUInt32 = maxH := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have hRaw :
      (∃ stWM,
        Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
          (aciInitState [(0, .heapRef 0), (1, .i64 ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64))] hp
            { objects := #[
                .instance aciClsDefaultMeasurable
                  [("measurable", .ext (.intrinsicMeasurable mid)),
                   ("minMax", .heapRef 2), ("widthHeight", .heapRef 3)],
                .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
                .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)],
                .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
                .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
              ],
              statics := [(aciClsMinMax, "Min", .heapRef 1), (aciClsMinMax, "Max", .heapRef 2),
                          (aciClsWidthHeight, "Width", .heapRef 3), (aciClsWidthHeight, "Height", .heapRef 4)] }) =
          some (.heapRef 5, stWM) ∧
        stWM.heap.lastIntrinsicArg = some (((maxW.toUInt64 <<< 32) ||| maxH.toUInt64).toUInt32) ∧
        stWM.jvmHeap.readField? (.heapRef 5) "measuredSize" =
          some (.i64 ((UInt64.ofBitVec (hp.maxIntrinsicWidthVal.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
            ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64).toUInt32.toUInt64))) ∧
      (∃ stWm,
        Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
          (aciInitState [(0, .heapRef 0), (1, .i64 ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64))] hp
            { objects := #[
                .instance aciClsDefaultMeasurable
                  [("measurable", .ext (.intrinsicMeasurable mid)),
                   ("minMax", .heapRef 1), ("widthHeight", .heapRef 3)],
                .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
                .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)],
                .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
                .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
              ],
              statics := [(aciClsMinMax, "Min", .heapRef 1), (aciClsMinMax, "Max", .heapRef 2),
                          (aciClsWidthHeight, "Width", .heapRef 3), (aciClsWidthHeight, "Height", .heapRef 4)] }) =
          some (.heapRef 5, stWm) ∧
        stWm.heap.lastIntrinsicArg = some (((maxW.toUInt64 <<< 32) ||| maxH.toUInt64).toUInt32) ∧
        stWm.jvmHeap.readField? (.heapRef 5) "measuredSize" =
          some (.i64 ((UInt64.ofBitVec (hp.minIntrinsicWidthVal.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
            ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64).toUInt32.toUInt64))) ∧
      (∃ stHM,
        Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
          (aciInitState [(0, .heapRef 0), (1, .i64 ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64))] hp
            { objects := #[
                .instance aciClsDefaultMeasurable
                  [("measurable", .ext (.intrinsicMeasurable mid)),
                   ("minMax", .heapRef 2), ("widthHeight", .heapRef 4)],
                .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
                .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)],
                .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
                .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
              ],
              statics := [(aciClsMinMax, "Min", .heapRef 1), (aciClsMinMax, "Max", .heapRef 2),
                          (aciClsWidthHeight, "Width", .heapRef 3), (aciClsWidthHeight, "Height", .heapRef 4)] }) =
          some (.heapRef 5, stHM) ∧
        stHM.heap.lastIntrinsicArg = some ((((maxW.toUInt64 <<< 32) ||| maxH.toUInt64) >>> 32).toUInt32) ∧
        stHM.jvmHeap.readField? (.heapRef 5) "measuredSize" =
          some (.i64 ((UInt64.ofBitVec ((((maxW.toUInt64 <<< 32) ||| maxH.toUInt64) >>> 32).toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
            hp.maxIntrinsicHeightVal.toUInt64))) ∧
      (∃ stHm,
        Jvm.runJvmRes aciHooks1 60 DefaultIntrinsicMeasurable_measure_prog
          (aciInitState [(0, .heapRef 0), (1, .i64 ((maxW.toUInt64 <<< 32) ||| maxH.toUInt64))] hp
            { objects := #[
                .instance aciClsDefaultMeasurable
                  [("measurable", .ext (.intrinsicMeasurable mid)),
                   ("minMax", .heapRef 1), ("widthHeight", .heapRef 4)],
                .instance aciClsMinMax [("name", .str "Min"), ("ordinal", .i32 0)],
                .instance aciClsMinMax [("name", .str "Max"), ("ordinal", .i32 1)],
                .instance aciClsWidthHeight [("name", .str "Width"), ("ordinal", .i32 0)],
                .instance aciClsWidthHeight [("name", .str "Height"), ("ordinal", .i32 1)]
              ],
              statics := [(aciClsMinMax, "Min", .heapRef 1), (aciClsMinMax, "Max", .heapRef 2),
                          (aciClsWidthHeight, "Width", .heapRef 3), (aciClsWidthHeight, "Height", .heapRef 4)] }) =
          some (.heapRef 5, stHm) ∧
        stHm.heap.lastIntrinsicArg = some ((((maxW.toUInt64 <<< 32) ||| maxH.toUInt64) >>> 32).toUInt32) ∧
        stHm.jvmHeap.readField? (.heapRef 5) "measuredSize" =
          some (.i64 ((UInt64.ofBitVec ((((maxW.toUInt64 <<< 32) ||| maxH.toUInt64) >>> 32).toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
            hp.minIntrinsicHeightVal.toUInt64))) := by
    jvm_prove
  simp only [hHi, hLo, packIntSizeU64_signExtend] at hRaw
  exact hRaw

/-! ### 5. `IntrinsicsMeasureScope` (21 methods) -/

theorem intrinsicsMeasureScope_init_layout_and_density_equiv
    (did lid : Nat) (w h iv : UInt32) (fv : Float32) (lv : UInt64) (hp : AciHeap) :
    let jh0 : Jvm.JvmHeap AciExt :=
      { objects := #[.instance aciClsIntrinsicsScope [("$$delegate_0", .null), ("layoutDirection", .null)]] }
    ∃ st1,
      Jvm.runJvmRes aciHooks0 30 IntrinsicsMeasureScope_init_prog
        (aciInitState [(0, .heapRef 0), (1, .ext (.density did)), (2, .ext (.layoutDir lid))] hp jh0) =
        some (.unit, st1) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_getLayoutDirection_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) = some (.ext (.layoutDir lid)) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_layout_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 w), (2, .i32 h), (3, .ext (.mapObj 0)),
                       (4, .ext (.fn1 0))] hp st1.jvmHeap) =
        some (.ext (.measureResult w h 4)) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_layout_1_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 w), (2, .i32 h), (3, .ext (.mapObj 0)),
                       (4, .ext (.fn1 0)), (5, .ext (.fn1 1))] hp st1.jvmHeap) =
        some (.ext (.measureResult w h 5)) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_layout_2_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 w), (2, .i32 h), (3, .ext (.fn1 0)),
                       (4, .ext (.fn2 0)), (5, .ext (.mapObj 0)), (6, .ext (.fn1 1))] hp st1.jvmHeap) =
        some (.ext (.measureResult w h 6)) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_isLookingAhead_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) =
        some (.i32 (if hp.isLookingAheadVal then 1 else 0)) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toPx_prog
        (aciInitState [(0, .heapRef 0), (1, .f32 fv)] hp st1.jvmHeap) = some (.f32 hp.toPxFloatRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toPx_1_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 lv)] hp st1.jvmHeap) = some (.f32 hp.toPxLongRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_roundToPx_prog
        (aciInitState [(0, .heapRef 0), (1, .f32 fv)] hp st1.jvmHeap) = some (.i32 hp.roundToPxFloatRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_roundToPx_1_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 lv)] hp st1.jvmHeap) = some (.i32 hp.roundToPxLongRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toDp_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 iv)] hp st1.jvmHeap) = some (.f32 hp.toDpIntRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toDp_1_prog
        (aciInitState [(0, .heapRef 0), (1, .f32 fv)] hp st1.jvmHeap) = some (.f32 hp.toDpFloatRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toDp_2_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 lv)] hp st1.jvmHeap) = some (.f32 hp.toDpLongRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toSp_prog
        (aciInitState [(0, .heapRef 0), (1, .i32 iv)] hp st1.jvmHeap) = some (.i64 hp.toSpIntRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toSp_1_prog
        (aciInitState [(0, .heapRef 0), (1, .f32 fv)] hp st1.jvmHeap) = some (.i64 hp.toSpFloatRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toSp_2_prog
        (aciInitState [(0, .heapRef 0), (1, .f32 fv)] hp st1.jvmHeap) = some (.i64 hp.toSpDpRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toRect_prog
        (aciInitState [(0, .heapRef 0), (1, .ext (.dpRect 0))] hp st1.jvmHeap) = some hp.toRectRes ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toSize_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 lv)] hp st1.jvmHeap) = some (.i64 hp.toSizeRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_toDpSize_prog
        (aciInitState [(0, .heapRef 0), (1, .i64 lv)] hp st1.jvmHeap) = some (.i64 hp.toDpSizeRes) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_getDensity_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) = some (.f32 hp.densityVal) ∧
      Jvm.runJvm aciHooks0 10 IntrinsicsMeasureScope_getFontScale_prog
        (aciInitState [(0, .heapRef 0)] hp st1.jvmHeap) = some (.f32 hp.fontScaleVal) := by
  jvm_prove

end UiCommon.KotlinJvmVerification
