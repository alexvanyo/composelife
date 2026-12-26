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
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Specification model for `DarkThemeConfigDropdownOption` -/

/-- Pure specification of the 3 `DarkThemeConfigDropdownOption` sealed-enum variants
    in declaration / ordinal order. -/
inductive DarkThemeOptKind where
  | followSystem
  | dark
  | light
  deriving DecidableEq, Repr, Inhabited

def DarkThemeOptKind.all : List DarkThemeOptKind :=
  [.followSystem, .dark, .light]

def DarkThemeOptKind.className : DarkThemeOptKind → String
  | .followSystem => "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$FollowSystem"
  | .dark => "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Dark"
  | .light => "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Light"

def DarkThemeOptKind.toString : DarkThemeOptKind → String
  | .followSystem => "FollowSystem"
  | .dark => "Dark"
  | .light => "Light"

def DarkThemeOptKind.hashCode : DarkThemeOptKind → UInt32
  | .followSystem => 710025956
  | .dark => 70886682
  | .light => 2205103090

def DarkThemeOptKind.displayTextKey : DarkThemeOptKind → String
  | .followSystem => "FollowSystem"
  | .dark => "DarkTheme"
  | .light => "LightTheme"

def DarkThemeOptKind.ordinal : DarkThemeOptKind → UInt32
  | .followSystem => 0
  | .dark => 1
  | .light => 2

def DarkThemeOptKind.sealedName : DarkThemeOptKind → String
  | .followSystem => "DarkThemeConfigDropdownOption_FollowSystem"
  | .dark => "DarkThemeConfigDropdownOption_Dark"
  | .light => "DarkThemeConfigDropdownOption_Light"

/-- Canonical heap address for each `DarkThemeConfigDropdownOption` singleton in `darkOptInitHeap`. -/
def DarkThemeOptKind.heapAddr : DarkThemeOptKind → Nat
  | .followSystem => 1
  | .dark => 2
  | .light => 3

/-- Java `String.hashCode()` for ASCII/BMP strings (`h = h * 31 + c`). -/
private abbrev darkOptJavaStringHashCodeRaw (s : String) : UInt32 :=
  Jvm.javaStringHashCode s

/-- Fast-path equivalent of `darkOptJavaStringHashCodeRaw` for the 3 `DarkThemeConfigDropdownOption`
    sealed-enum names, avoiding repeated kernel `foldl` reduction during symbolic bytecode stepping. -/
def darkOptJavaStringHashCode (s : String) : UInt32 :=
  if s == "DarkThemeConfigDropdownOption_Dark" then (-2141916902 : Int32).toUInt32
  else if s == "DarkThemeConfigDropdownOption_Light" then (-1967298574 : Int32).toUInt32
  else if s == "DarkThemeConfigDropdownOption_FollowSystem" then (-1402900764 : Int32).toUInt32
  else darkOptJavaStringHashCodeRaw s

theorem darkOptJavaStringHashCode_eq_raw (s : String) :
    darkOptJavaStringHashCode s = darkOptJavaStringHashCodeRaw s := by
  unfold darkOptJavaStringHashCode
  split
  · next h => rw [beq_iff_eq] at h; subst h; decide
  · split
    · next h => rw [beq_iff_eq] at h; subst h; decide
    · split
      · next h => rw [beq_iff_eq] at h; subst h; decide
      · rfl

/-! ### Domain extension & hooks for `DarkThemeConfigDropdownOption*` -/

/-- Domain extension for `DarkThemeConfigDropdownOption*` and its `SealedEnum` runtime. -/
inductive DarkOptExt where
  | stringsSingleton
  | paramStr (key : String)
  | lazyThreadSafetyMode (mode : String)
  | fn0 (target : String)
  | lazy (target : String)
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev DarkOptVal := Jvm.JvmVal DarkOptExt

private def darkOptCls : String :=
  "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption"
private def darkOptCompCls : String := darkOptCls ++ "$Companion"
private def darkOptSealedEnumCls : String := darkOptCls ++ "SealedEnum"
private def darkOptValuesLam : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum.values_delegate$lambda$0:()Ljava/util/List;"

private def darkOptIsSubtypeOf (a b : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf a b ||
  ((a == DarkThemeOptKind.followSystem.className ||
    a == DarkThemeOptKind.dark.className ||
    a == DarkThemeOptKind.light.className) &&
    (b == darkOptCls || b == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption")) ||
  (a == darkOptCls && b == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption") ||
  (a == darkOptSealedEnumCls &&
    (b == "com/livefront/sealedenum/SealedEnum" || b == "java/util/Comparator"))

private def darkOptBaseHooks : Jvm.JvmHooks DarkOptExt Unit where
  isSubtypeOf := darkOptIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkCast := Jvm.defaultCheckCast fun _ _ => none
  stepNewClass := fun st cls =>
    let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
      some (.ext .stringsSingleton)
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.ext (.lazyThreadSafetyMode "PUBLICATION"))
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption", "getLeadingIcon",
        "()Lkotlin/jvm/functions/Function2;", .heapRef _ :: rest =>
      -- `DropdownOption.leadingIcon` defaults to `null`.
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let jh' := st.jvmHeap.set addr (.instance objCls (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (darkOptJavaStringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", .str b :: .str a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getFollowSystem",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "FollowSystem") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDarkTheme",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "DarkTheme") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getLightTheme",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "LightTheme") :: rest })
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyThreadSafetyMode _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazy target) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    else .inr none

private def runDarkBaseCall (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × DarkOptVal)) (st : Jvm.JvmState DarkOptExt Unit)
    (rest : List DarkOptVal) :
    Option (Jvm.JvmState DarkOptExt Unit) ⊕ Option DarkOptVal :=
  match Jvm.runJvmResFast darkOptBaseHooks fuel prog 0 prog
      (Jvm.initJvmState slots .null () st.jvmHeap) with
  | some (v, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
  | none => .inr none

private def runDarkBaseInit (prog : List Jvm.JvmInstr) (addr : Nat)
    (st : Jvm.JvmState DarkOptExt Unit) (rest : List DarkOptVal) :
    Option (Jvm.JvmState DarkOptExt Unit) ⊕ Option DarkOptVal :=
  match Jvm.runJvmResFast darkOptBaseHooks 10 prog 0 prog
      (Jvm.initJvmState [(0, .heapRef addr)] .null () st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Full hooks for `DarkThemeConfigDropdownOption*`, dispatching every intra-family call
    (`<init>`, `ordinalOf`, `nameOf`, `valueOf`, `getValues`, `compare`, `access$getLeadingIcon$jd`,
    `SealedEnumKt.getValues`, and lazy `values_delegate$lambda$0`) to the real lifted JVM bytecode. -/
def darkOptHooks : Jvm.JvmHooks DarkOptExt Unit :=
  let h1 : Jvm.JvmHooks DarkOptExt Unit :=
    { darkOptBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$FollowSystem",
            "<init>", "()V", .heapRef addr :: rest =>
          runDarkBaseInit DarkThemeConfigDropdownOption_FollowSystem_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Dark",
            "<init>", "()V", .heapRef addr :: rest =>
          runDarkBaseInit DarkThemeConfigDropdownOption_Dark_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Light",
            "<init>", "()V", .heapRef addr :: rest =>
          runDarkBaseInit DarkThemeConfigDropdownOption_Light_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum",
            "<init>", "()V", .heapRef addr :: rest =>
          runDarkBaseInit DarkThemeConfigDropdownOptionSealedEnum_init_prog addr st rest
        | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast darkOptBaseHooks 40 DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_prog 0
              DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o1)] .null () st.jvmHeap),
            Jvm.runJvmResFast darkOptBaseHooks 40 DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_prog 0
              DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o2)] .null () st.jvmHeap) with
          | some (.i32 n1, _), some (.i32 n2, _) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (n1 - n2) :: rest })
          | _, _ => .inr none
        | _, _, _, _ => darkOptBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .ext (.lazy target) :: rest =>
          if target == darkOptValuesLam then
            runDarkBaseCall 40 DarkThemeConfigDropdownOptionSealedEnum_values_delegate_lambda_0_prog [] st rest
          else .inr none
        | _, _, _, _ => .inr none }
  let h2 : Jvm.JvmHooks DarkOptExt Unit :=
    { h1 with
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum",
            "ordinalOf", "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)I",
            obj :: self :: rest =>
          runDarkBaseCall 40 DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_prog
            [(0, self), (1, obj)] st rest
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum",
            "nameOf", "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)Ljava/lang/String;",
            obj :: self :: rest =>
          runDarkBaseCall 40 DarkThemeConfigDropdownOptionSealedEnum_nameOf_prog
            [(0, self), (1, obj)] st rest
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum",
            "valueOf", "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;",
            name :: self :: rest =>
          runDarkBaseCall 50 DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog
            [(0, self), (1, name)] st rest
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum",
            "getValues", "()Ljava/util/List;", self :: rest =>
          match Jvm.runJvmResFast h1 40 DarkThemeConfigDropdownOptionSealedEnum_getValues_prog 0
              DarkThemeConfigDropdownOptionSealedEnum_getValues_prog
              (Jvm.initJvmState [(0, self)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum",
            "compare",
            "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast h1 40 DarkThemeConfigDropdownOptionSealedEnum_compare_prog 0
              DarkThemeConfigDropdownOptionSealedEnum_compare_prog
              (Jvm.initJvmState [(0, self), (1, o1), (2, o2)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _, _ => h1.stepInvokeVirtual st cls method desc }
  { h2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption",
          "access$getLeadingIcon$jd",
          "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)Lkotlin/jvm/functions/Function2;",
          obj :: rest =>
        match Jvm.runJvmResFast h2 10 DarkThemeConfigDropdownOption_access_getLeadingIcon_jd_prog 0
            DarkThemeConfigDropdownOption_access_getLeadingIcon_jd_prog
            (Jvm.initJvmState [(0, obj)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption_SealedEnumKt",
          "getValues", "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Companion;)Ljava/util/List;",
          comp :: rest =>
        match Jvm.runJvmResFast h2 40 DarkThemeConfigDropdownOption_SealedEnumKt_getValues_prog 0
            DarkThemeConfigDropdownOption_SealedEnumKt_getValues_prog
            (Jvm.initJvmState [(0, comp)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => h2.stepInvokeStatic st cls method desc }

/-- Canonical post-`<clinit>` heap for all `DarkThemeConfigDropdownOption*` classes.
    Addresses: 0 = Companion, 1 = FollowSystem, 2 = Dark, 3 = Light, 4 = SealedEnum. -/
def darkOptInitHeap : Jvm.JvmHeap DarkOptExt :=
  { objects := #[
      .instance darkOptCompCls [],
      .instance DarkThemeOptKind.followSystem.className [],
      .instance DarkThemeOptKind.dark.className [],
      .instance DarkThemeOptKind.light.className [],
      .instance darkOptSealedEnumCls []
    ]
    statics := [
      (darkOptCompCls, "$$INSTANCE", .heapRef 0),
      (darkOptCls, "Companion", .heapRef 0),
      (DarkThemeOptKind.followSystem.className, "INSTANCE", .heapRef 1),
      (DarkThemeOptKind.followSystem.className, "displayText", .ext (.paramStr "FollowSystem")),
      (DarkThemeOptKind.dark.className, "INSTANCE", .heapRef 2),
      (DarkThemeOptKind.dark.className, "displayText", .ext (.paramStr "DarkTheme")),
      (DarkThemeOptKind.light.className, "INSTANCE", .heapRef 3),
      (DarkThemeOptKind.light.className, "displayText", .ext (.paramStr "LightTheme")),
      (darkOptSealedEnumCls, "INSTANCE", .heapRef 4),
      (darkOptSealedEnumCls, "values$delegate", .ext (.lazy darkOptValuesLam))
    ] }

/-! ### 1. Class initializers (`<clinit>`) and constructors (`<init>`) -/

theorem darkThemeDropdownOption_clinits_and_inits_equiv :
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_clinit_prog
      (Jvm.initJvmState [] .null ()
        { objects := #[.instance darkOptCompCls []],
          statics := [(darkOptCompCls, "$$INSTANCE", .heapRef 0)] }) = some (.unit, st) ∧
      st.jvmHeap.getStatic? darkOptCls "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 25 DarkThemeConfigDropdownOption_FollowSystem_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? DarkThemeOptKind.followSystem.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? DarkThemeOptKind.followSystem.className "displayText" =
        some (.ext (.paramStr "FollowSystem"))) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 25 DarkThemeConfigDropdownOption_Dark_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? DarkThemeOptKind.dark.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? DarkThemeOptKind.dark.className "displayText" =
        some (.ext (.paramStr "DarkTheme"))) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 25 DarkThemeConfigDropdownOption_Light_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? DarkThemeOptKind.light.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? DarkThemeOptKind.light.className "displayText" =
        some (.ext (.paramStr "LightTheme"))) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 25 DarkThemeConfigDropdownOptionSealedEnum_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? darkOptSealedEnumCls "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? darkOptSealedEnumCls "values$delegate" = some (.ext (.lazy darkOptValuesLam))) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_FollowSystem_init_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () darkOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Dark_init_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () darkOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Light_init_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () darkOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOptionSealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () darkOptInitHeap) = some (.unit, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 2. `getDisplayText`, `toString`, `hashCode`, `getLeadingIcon`, `DefaultImpls`, and `equals` -/

theorem darkThemeDropdownOption_object_methods_equiv :
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_FollowSystem_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () darkOptInitHeap) =
      some (.ext (.paramStr DarkThemeOptKind.followSystem.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Dark_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () darkOptInitHeap) =
      some (.ext (.paramStr DarkThemeOptKind.dark.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Light_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () darkOptInitHeap) =
      some (.ext (.paramStr DarkThemeOptKind.light.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_FollowSystem_toString_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () darkOptInitHeap) =
      some (.str DarkThemeOptKind.followSystem.toString, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Dark_toString_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () darkOptInitHeap) =
      some (.str DarkThemeOptKind.dark.toString, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Light_toString_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () darkOptInitHeap) =
      some (.str DarkThemeOptKind.light.toString, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_FollowSystem_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () darkOptInitHeap) =
      some (.i32 DarkThemeOptKind.followSystem.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Dark_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () darkOptInitHeap) =
      some (.i32 DarkThemeOptKind.dark.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Light_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () darkOptInitHeap) =
      some (.i32 DarkThemeOptKind.light.hashCode, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

theorem darkThemeDropdownOption_leadingIcon_equiv (k : DarkThemeOptKind) :
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_FollowSystem_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () darkOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Dark_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () darkOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_Light_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () darkOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 10 DarkThemeConfigDropdownOption_access_getLeadingIcon_jd_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () darkOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 15 DarkThemeConfigDropdownOption_DefaultImpls_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () darkOptInitHeap) = some (.null, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · cases k <;> jvm_auto_step

theorem darkThemeDropdownOption_equals_equiv (k : DarkThemeOptKind) (otherTag : Nat) :
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_FollowSystem_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 (if k == .followSystem then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_FollowSystem_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .null)] .null () darkOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_FollowSystem_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .ext (.otherObj otherTag))] .null () darkOptInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_Dark_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 (if k == .dark then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_Dark_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .null)] .null () darkOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_Dark_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .ext (.otherObj otherTag))] .null () darkOptInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_Light_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 (if k == .light then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_Light_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .null)] .null () darkOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_Light_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .ext (.otherObj otherTag))] .null () darkOptInitHeap) =
      some (.i32 0, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 3. `DarkThemeConfigDropdownOptionSealedEnum`, `_SealedEnumKt`, and `DarkThemeConfigUi_desktopKt` -/

theorem darkThemeDropdownOption_sealedEnum_values_equiv :
    (∃ st,
      Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_values_delegate_lambda_0_prog
        (Jvm.initJvmState [] .null () darkOptInitHeap) = some (.heapRef 6, st) ∧
      Jvm.extractListArray? st.jvmHeap 6 = some #[.heapRef 1, .heapRef 2, .heapRef 3]) ∧
    (∃ st,
      Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 4)] .null () darkOptInitHeap) = some (.heapRef 6, st) ∧
      Jvm.extractListArray? st.jvmHeap 6 = some #[.heapRef 1, .heapRef 2, .heapRef 3]) ∧
    (∃ st,
      Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOption_SealedEnumKt_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () darkOptInitHeap) = some (.heapRef 6, st) ∧
      Jvm.extractListArray? st.jvmHeap 6 = some #[.heapRef 1, .heapRef 2, .heapRef 3]) ∧
    (∃ st,
      Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigUi_desktopKt_get_values_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () darkOptInitHeap) = some (.heapRef 6, st) ∧
      Jvm.extractListArray? st.jvmHeap 6 = some #[.heapRef 1, .heapRef 2, .heapRef 3]) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 20 DarkThemeConfigDropdownOption_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () darkOptInitHeap) = some (.heapRef 4, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step

theorem darkThemeDropdownOption_sealedEnum_ordinal_name_equiv (k : DarkThemeOptKind) :
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 k.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 k.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOption_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 k.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.str k.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.str k.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOption_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () darkOptInitHeap) =
      some (.str k.sealedName, st)) := by
  cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals jvm_prove

theorem darkThemeDropdownOption_sealedEnum_valueOf_equiv (k : DarkThemeOptKind) :
    (∃ st, Jvm.runJvmRes darkOptHooks 50 DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .str k.sealedName)] .null () darkOptInitHeap) =
      some (.heapRef k.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 50 DarkThemeConfigDropdownOptionSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .str k.sealedName)] .null () darkOptInitHeap) =
      some (.heapRef k.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 50 DarkThemeConfigDropdownOption_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .str k.sealedName)] .null () darkOptInitHeap) =
      some (.heapRef k.heapAddr, st)) := by
  cases k <;> refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

theorem darkThemeDropdownOption_sealedEnum_compare_equiv (k1 k2 : DarkThemeOptKind) :
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_compare_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k1.heapAddr), (2, .heapRef k2.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 (k1.ordinal - k2.ordinal), st)) ∧
    (∃ st, Jvm.runJvmRes darkOptHooks 40 DarkThemeConfigDropdownOptionSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k1.heapAddr), (2, .heapRef k2.heapAddr)] .null () darkOptInitHeap) =
      some (.i32 (k1.ordinal - k2.ordinal), st)) := by
  cases k1 <;> cases k2 <;> refine ⟨?_, ?_⟩
  all_goals jvm_prove

private def darkOptValueOfLocs (name : String) : Nat → DarkOptVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 4)) 1 (.str name)) 2 (.str name)

private theorem darkOpt_lookupswitch_step_with_handlers {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap)
    (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc : Nat)
    (casesList : List (Int32 × Nat)) (dflt : Nat) (kv : UInt32)
    (s : List (Jvm.JvmVal Ext)) (locs : Nat → Jvm.JvmVal Ext)
    (jh : Jvm.JvmHeap Ext) (hp : Heap) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.lookupswitch casesList dflt :: rest)
      ⟨pc, .i32 kv :: s, locs, jh, hp⟩ =
    let tgt := Jvm.lookupswitchTarget kv casesList dflt
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt
      (prog.drop tgt) ⟨tgt, s, locs, jh, hp⟩ := rfl

private theorem darkOpt_valueOf_step_0_to_7 (name : String) :
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 50
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 0
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .str name)] .null () darkOptInitHeap) =
    let tgt := Jvm.lookupswitchTarget (darkOptJavaStringHashCode name)
      [((-2141916902), 13), ((-1967298574), 18), ((-1402900764), 8)] 32
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 42
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog tgt
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop tgt)
      ⟨tgt, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ := by
  jvm_step_n 7
  rw [darkOpt_lookupswitch_step_with_handlers]
  have hsh : Jvm.javaStringHashCode name = darkOptJavaStringHashCode name := (darkOptJavaStringHashCode_eq_raw name).symm
  dsimp only [Jvm.stepInvokeVirtualGeneric]
  rw [hsh]
  rfl

private theorem darkOpt_valueOf_arm_8_to_32 (name : String)
    (h : (name == "DarkThemeConfigDropdownOption_FollowSystem") = false) :
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 42
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 8
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 8)
      ⟨8, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 37
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 32
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 32)
      ⟨32, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [darkOptValueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem darkOpt_valueOf_arm_13_to_32 (name : String)
    (h : (name == "DarkThemeConfigDropdownOption_Dark") = false) :
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 42
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 13
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 13)
      ⟨13, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 37
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 32
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 32)
      ⟨32, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [darkOptValueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem darkOpt_valueOf_arm_18_to_32 (name : String)
    (h : (name == "DarkThemeConfigDropdownOption_Light") = false) :
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 42
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 18
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 18)
      ⟨18, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 37
      DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 32
      (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 32)
      ⟨32, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [darkOptValueOfLocs, h]
  jvm_step_n 2
  rfl

/-- Shared suffix of `DarkThemeConfigDropdownOptionSealedEnum.valueOf` starting at PC 32
    (`new IllegalArgumentException`, `makeConcatWithConstants`, `<init>`, `athrow`). -/
private theorem darkOpt_valueOf_throw_suffix (name : String) (fuel : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) (fuel + 8)
        DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 32
        (DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog.drop 32)
        ⟨32, [], darkOptValueOfLocs name, darkOptInitHeap, ()⟩ =
        some (.thrown (.heapRef 5), endSt) ∧
      endSt.jvmHeap.get? 5 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  dsimp only [DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog, List.drop]
  jvm_to_fast
  · jvm_auto_step
  · dsimp only [Jvm.JvmHeap.get?, Jvm.JvmHeap.set, Jvm.JvmHeap.alloc, darkOptInitHeap]
    simp only [Array.size_push, String.append_empty, ← String.append_assoc]
    rfl

/-- For any string `name` not matching one of the 3 `DarkThemeConfigDropdownOption` sealed-enum
    names (including hash collisions with any of the 3 `lookupswitch` keys), `valueOf` throws
    `IllegalArgumentException("No sealed enum constant " ++ name)`. -/
theorem darkThemeDropdownOption_sealedEnum_valueOf_invalid_throws (name : String)
    (hFollow : name ≠ "DarkThemeConfigDropdownOption_FollowSystem")
    (hDark : name ≠ "DarkThemeConfigDropdownOption_Dark")
    (hLight : name ≠ "DarkThemeConfigDropdownOption_Light") :
    ∃ endSt,
      Jvm.runJvmResWithHandlers darkOptHooks [] (fun _ _ => none) 50
        DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 4), (1, .str name)] .null () darkOptInitHeap) =
        some (.thrown (.heapRef 5), endSt) ∧
      endSt.jvmHeap.get? 5 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  have h1 : (name == "DarkThemeConfigDropdownOption_Dark") = false := by simp [hDark]
  have h2 : (name == "DarkThemeConfigDropdownOption_Light") = false := by simp [hLight]
  have h3 : (name == "DarkThemeConfigDropdownOption_FollowSystem") = false := by simp [hFollow]
  suffices hFast : ∃ endSt,
      Jvm.runJvmResWithHandlersFast darkOptHooks [] (fun _ _ => none) 50
        DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog 0
        DarkThemeConfigDropdownOptionSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 4), (1, .str name)] .null () darkOptInitHeap) =
        some (.thrown (.heapRef 5), endSt) ∧
      endSt.jvmHeap.get? 5 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) by
    obtain ⟨endSt, hExec, hMsg⟩ := hFast
    exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExec, hMsg⟩
  obtain ⟨stA, hRunA, hMsgA⟩ := darkOpt_valueOf_throw_suffix name 29
  obtain ⟨stB, hRunB, hMsgB⟩ := darkOpt_valueOf_throw_suffix name 34
  rw [darkOpt_valueOf_step_0_to_7]
  dsimp only [Jvm.lookupswitchTarget, List.find?]
  by_cases hc1 : ((-2141916902 : Int32).toUInt32 == darkOptJavaStringHashCode name) = true
  · simp only [hc1]
    exact ⟨stA, (darkOpt_valueOf_arm_13_to_32 name h1).trans hRunA, hMsgA⟩
  · simp only [Bool.not_eq_true] at hc1
    by_cases hc2 : ((-1967298574 : Int32).toUInt32 == darkOptJavaStringHashCode name) = true
    · simp only [hc1, hc2]
      exact ⟨stA, (darkOpt_valueOf_arm_18_to_32 name h2).trans hRunA, hMsgA⟩
    · simp only [Bool.not_eq_true] at hc2
      by_cases hc3 : ((-1402900764 : Int32).toUInt32 == darkOptJavaStringHashCode name) = true
      · simp only [hc1, hc2, hc3]
        exact ⟨stA, (darkOpt_valueOf_arm_8_to_32 name h3).trans hRunA, hMsgA⟩
      · simp only [Bool.not_eq_true] at hc3
        simp only [hc1, hc2, hc3]
        exact ⟨stB, hRunB, hMsgB⟩

end UiSettings.KotlinJvmVerification
