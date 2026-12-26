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

/-! ### Specification model for `AlgorithmImplementationDropdownOption` -/

/-- Pure specification of the 4 `AlgorithmImplementationDropdownOption` sealed-enum variants
    in declaration / ordinal order. -/
inductive AlgorithmOptKind where
  | flatLeanHashLife
  | hashLife
  | leanHashLife
  | naive
  deriving DecidableEq, Repr, Inhabited

def AlgorithmOptKind.all : List AlgorithmOptKind :=
  [.flatLeanHashLife, .hashLife, .leanHashLife, .naive]

def AlgorithmOptKind.className : AlgorithmOptKind → String
  | .flatLeanHashLife => "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$FlatLeanHashLifeAlgorithm"
  | .hashLife => "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$HashLifeAlgorithm"
  | .leanHashLife => "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$LeanHashLifeAlgorithm"
  | .naive => "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$NaiveAlgorithm"

def AlgorithmOptKind.toString : AlgorithmOptKind → String
  | .flatLeanHashLife => "FlatLeanHashLifeAlgorithm"
  | .hashLife => "HashLifeAlgorithm"
  | .leanHashLife => "LeanHashLifeAlgorithm"
  | .naive => "NaiveAlgorithm"

def AlgorithmOptKind.hashCode : AlgorithmOptKind → UInt32
  | .flatLeanHashLife => 496514158
  | .hashLife => 1117257005
  | .leanHashLife => 666563175
  | .naive => 172283362

def AlgorithmOptKind.displayTextKey : AlgorithmOptKind → String
  | .flatLeanHashLife => "FlatLeanHashLifeAlgorithm"
  | .hashLife => "HashLifeAlgorithm"
  | .leanHashLife => "LeanHashLifeAlgorithm"
  | .naive => "NaiveAlgorithm"

def AlgorithmOptKind.ordinal : AlgorithmOptKind → UInt32
  | .flatLeanHashLife => 0
  | .hashLife => 1
  | .leanHashLife => 2
  | .naive => 3

def AlgorithmOptKind.sealedName : AlgorithmOptKind → String
  | .flatLeanHashLife => "AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm"
  | .hashLife => "AlgorithmImplementationDropdownOption_HashLifeAlgorithm"
  | .leanHashLife => "AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm"
  | .naive => "AlgorithmImplementationDropdownOption_NaiveAlgorithm"

/-- Canonical heap address for each `AlgorithmImplementationDropdownOption` singleton in `algOptInitHeap`. -/
def AlgorithmOptKind.heapAddr : AlgorithmOptKind → Nat
  | .flatLeanHashLife => 1
  | .hashLife => 2
  | .leanHashLife => 3
  | .naive => 4

/-- Java `String.hashCode()` for ASCII/BMP strings (`h = h * 31 + c`). -/
private abbrev algOptJavaStringHashCodeRaw (s : String) : UInt32 :=
  Jvm.javaStringHashCode s

/-- Fast-path equivalent of `algOptJavaStringHashCodeRaw` for the 4 `AlgorithmImplementationDropdownOption`
    sealed-enum names, avoiding repeated kernel `foldl` reduction during symbolic bytecode stepping. -/
def algOptJavaStringHashCode (s : String) : UInt32 :=
  if s == "AlgorithmImplementationDropdownOption_HashLifeAlgorithm" then (-300445651 : Int32).toUInt32
  else if s == "AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm" then (322504039 : Int32).toUInt32
  else if s == "AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm" then (634701678 : Int32).toUInt32
  else if s == "AlgorithmImplementationDropdownOption_NaiveAlgorithm" then (1780884194 : Int32).toUInt32
  else algOptJavaStringHashCodeRaw s

theorem algOptJavaStringHashCode_eq_raw (s : String) :
    algOptJavaStringHashCode s = algOptJavaStringHashCodeRaw s := by
  unfold algOptJavaStringHashCode
  split
  · next h => rw [beq_iff_eq] at h; subst h; decide
  · split
    · next h => rw [beq_iff_eq] at h; subst h; decide
    · split
      · next h => rw [beq_iff_eq] at h; subst h; decide
      · split
        · next h => rw [beq_iff_eq] at h; subst h; decide
        · rfl

/-! ### Domain extension & hooks for `AlgorithmImplementationDropdownOption*` -/

/-- Domain extension for `AlgorithmImplementationDropdownOption*` and its `SealedEnum` runtime. -/
inductive AlgOptExt where
  | stringsSingleton
  | paramStr (key : String)
  | lazyThreadSafetyMode (mode : String)
  | fn0 (target : String)
  | lazy (target : String)
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev AlgOptVal := Jvm.JvmVal AlgOptExt

private def algOptCls : String :=
  "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption"
private def algOptCompCls : String := algOptCls ++ "$Companion"
private def algOptSealedEnumCls : String := algOptCls ++ "SealedEnum"
private def algOptValuesLam : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum.values_delegate$lambda$0:()Ljava/util/List;"

private def algOptIsSubtypeOf (a b : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf a b ||
  ((a == AlgorithmOptKind.flatLeanHashLife.className ||
    a == AlgorithmOptKind.hashLife.className ||
    a == AlgorithmOptKind.leanHashLife.className ||
    a == AlgorithmOptKind.naive.className) &&
    (b == algOptCls || b == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption")) ||
  (a == algOptCls && b == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption") ||
  (a == algOptSealedEnumCls &&
    (b == "com/livefront/sealedenum/SealedEnum" || b == "java/util/Comparator"))

private def algOptBaseHooks : Jvm.JvmHooks AlgOptExt Unit where
  isSubtypeOf := algOptIsSubtypeOf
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
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption", "getLeadingIcon",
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
      .inl (some { st with pc := st.pc + 1, stack := .i32 (algOptJavaStringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", .str b :: .str a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getFlatLeanHashLifeAlgorithm",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "FlatLeanHashLifeAlgorithm") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getHashLifeAlgorithm",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "HashLifeAlgorithm") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getLeanHashLifeAlgorithm",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "LeanHashLifeAlgorithm") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getNaiveAlgorithm",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "NaiveAlgorithm") :: rest })
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyThreadSafetyMode _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazy target) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    else .inr none

private def runAlgBaseCall (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × AlgOptVal)) (st : Jvm.JvmState AlgOptExt Unit)
    (rest : List AlgOptVal) :
    Option (Jvm.JvmState AlgOptExt Unit) ⊕ Option AlgOptVal :=
  match Jvm.runJvmResFast algOptBaseHooks fuel prog 0 prog
      (Jvm.initJvmState slots .null () st.jvmHeap) with
  | some (v, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
  | none => .inr none

private def runAlgBaseInit (prog : List Jvm.JvmInstr) (addr : Nat)
    (st : Jvm.JvmState AlgOptExt Unit) (rest : List AlgOptVal) :
    Option (Jvm.JvmState AlgOptExt Unit) ⊕ Option AlgOptVal :=
  match Jvm.runJvmResFast algOptBaseHooks 10 prog 0 prog
      (Jvm.initJvmState [(0, .heapRef addr)] .null () st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Full hooks for `AlgorithmImplementationDropdownOption*`, dispatching every intra-family call
    (`<init>`, `ordinalOf`, `nameOf`, `valueOf`, `getValues`, `compare`, `access$getLeadingIcon$jd`,
    `SealedEnumKt.getValues`, and lazy `values_delegate$lambda$0`) to the real lifted JVM bytecode. -/
def algOptHooks : Jvm.JvmHooks AlgOptExt Unit :=
  let h1 : Jvm.JvmHooks AlgOptExt Unit :=
    { algOptBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$FlatLeanHashLifeAlgorithm",
            "<init>", "()V", .heapRef addr :: rest =>
          runAlgBaseInit AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$HashLifeAlgorithm",
            "<init>", "()V", .heapRef addr :: rest =>
          runAlgBaseInit AlgorithmImplementationDropdownOption_HashLifeAlgorithm_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$LeanHashLifeAlgorithm",
            "<init>", "()V", .heapRef addr :: rest =>
          runAlgBaseInit AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$NaiveAlgorithm",
            "<init>", "()V", .heapRef addr :: rest =>
          runAlgBaseInit AlgorithmImplementationDropdownOption_NaiveAlgorithm_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum",
            "<init>", "()V", .heapRef addr :: rest =>
          runAlgBaseInit AlgorithmImplementationDropdownOptionSealedEnum_init_prog addr st rest
        | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast algOptBaseHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_prog 0
              AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o1)] .null () st.jvmHeap),
            Jvm.runJvmResFast algOptBaseHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_prog 0
              AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o2)] .null () st.jvmHeap) with
          | some (.i32 n1, _), some (.i32 n2, _) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (n1 - n2) :: rest })
          | _, _ => .inr none
        | _, _, _, _ => algOptBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .ext (.lazy target) :: rest =>
          if target == algOptValuesLam then
            runAlgBaseCall 40 AlgorithmImplementationDropdownOptionSealedEnum_values_delegate_lambda_0_prog [] st rest
          else .inr none
        | _, _, _, _ => .inr none }
  let h2 : Jvm.JvmHooks AlgOptExt Unit :=
    { h1 with
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum",
            "ordinalOf", "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)I",
            obj :: self :: rest =>
          runAlgBaseCall 40 AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_prog
            [(0, self), (1, obj)] st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum",
            "nameOf", "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)Ljava/lang/String;",
            obj :: self :: rest =>
          runAlgBaseCall 40 AlgorithmImplementationDropdownOptionSealedEnum_nameOf_prog
            [(0, self), (1, obj)] st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum",
            "valueOf", "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;",
            name :: self :: rest =>
          runAlgBaseCall 50 AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog
            [(0, self), (1, name)] st rest
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum",
            "getValues", "()Ljava/util/List;", self :: rest =>
          match Jvm.runJvmResFast h1 40 AlgorithmImplementationDropdownOptionSealedEnum_getValues_prog 0
              AlgorithmImplementationDropdownOptionSealedEnum_getValues_prog
              (Jvm.initJvmState [(0, self)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum",
            "compare",
            "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast h1 40 AlgorithmImplementationDropdownOptionSealedEnum_compare_prog 0
              AlgorithmImplementationDropdownOptionSealedEnum_compare_prog
              (Jvm.initJvmState [(0, self), (1, o1), (2, o2)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _, _ => h1.stepInvokeVirtual st cls method desc }
  { h2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption",
          "access$getLeadingIcon$jd",
          "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)Lkotlin/jvm/functions/Function2;",
          obj :: rest =>
        match Jvm.runJvmResFast h2 10 AlgorithmImplementationDropdownOption_access_getLeadingIcon_jd_prog 0
            AlgorithmImplementationDropdownOption_access_getLeadingIcon_jd_prog
            (Jvm.initJvmState [(0, obj)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption_SealedEnumKt",
          "getValues", "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$Companion;)Ljava/util/List;",
          comp :: rest =>
        match Jvm.runJvmResFast h2 40 AlgorithmImplementationDropdownOption_SealedEnumKt_getValues_prog 0
            AlgorithmImplementationDropdownOption_SealedEnumKt_getValues_prog
            (Jvm.initJvmState [(0, comp)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => h2.stepInvokeStatic st cls method desc }

/-- Canonical post-`<clinit>` heap for all `AlgorithmImplementationDropdownOption*` classes.
    Addresses: 0 = Companion, 1 = FlatLeanHashLifeAlgorithm, 2 = HashLifeAlgorithm,
    3 = LeanHashLifeAlgorithm, 4 = NaiveAlgorithm, 5 = SealedEnum. -/
def algOptInitHeap : Jvm.JvmHeap AlgOptExt :=
  { objects := #[
      .instance algOptCompCls [],
      .instance AlgorithmOptKind.flatLeanHashLife.className [],
      .instance AlgorithmOptKind.hashLife.className [],
      .instance AlgorithmOptKind.leanHashLife.className [],
      .instance AlgorithmOptKind.naive.className [],
      .instance algOptSealedEnumCls []
    ]
    statics := [
      (algOptCompCls, "$$INSTANCE", .heapRef 0),
      (algOptCls, "Companion", .heapRef 0),
      (AlgorithmOptKind.flatLeanHashLife.className, "INSTANCE", .heapRef 1),
      (AlgorithmOptKind.flatLeanHashLife.className, "displayText", .ext (.paramStr "FlatLeanHashLifeAlgorithm")),
      (AlgorithmOptKind.hashLife.className, "INSTANCE", .heapRef 2),
      (AlgorithmOptKind.hashLife.className, "displayText", .ext (.paramStr "HashLifeAlgorithm")),
      (AlgorithmOptKind.leanHashLife.className, "INSTANCE", .heapRef 3),
      (AlgorithmOptKind.leanHashLife.className, "displayText", .ext (.paramStr "LeanHashLifeAlgorithm")),
      (AlgorithmOptKind.naive.className, "INSTANCE", .heapRef 4),
      (AlgorithmOptKind.naive.className, "displayText", .ext (.paramStr "NaiveAlgorithm")),
      (algOptSealedEnumCls, "INSTANCE", .heapRef 5),
      (algOptSealedEnumCls, "values$delegate", .ext (.lazy algOptValuesLam))
    ] }

/-! ### 1. Class initializers (`<clinit>`) and constructors (`<init>`) -/

theorem algorithmDropdownOption_clinits_and_inits_equiv :
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_clinit_prog
      (Jvm.initJvmState [] .null ()
        { objects := #[.instance algOptCompCls []],
          statics := [(algOptCompCls, "$$INSTANCE", .heapRef 0)] }) = some (.unit, st) ∧
      st.jvmHeap.getStatic? algOptCls "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 25 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.flatLeanHashLife.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.flatLeanHashLife.className "displayText" =
        some (.ext (.paramStr "FlatLeanHashLifeAlgorithm"))) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 25 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.hashLife.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.hashLife.className "displayText" =
        some (.ext (.paramStr "HashLifeAlgorithm"))) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 25 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.leanHashLife.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.leanHashLife.className "displayText" =
        some (.ext (.paramStr "LeanHashLifeAlgorithm"))) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 25 AlgorithmImplementationDropdownOption_NaiveAlgorithm_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.naive.className "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? AlgorithmOptKind.naive.className "displayText" =
        some (.ext (.paramStr "NaiveAlgorithm"))) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 25 AlgorithmImplementationDropdownOptionSealedEnum_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? algOptSealedEnumCls "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? algOptSealedEnumCls "values$delegate" = some (.ext (.lazy algOptValuesLam))) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_init_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () algOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_init_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () algOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_init_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () algOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_NaiveAlgorithm_init_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () algOptInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOptionSealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null () algOptInitHeap) = some (.unit, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 2. `getDisplayText`, `toString`, `hashCode`, `getLeadingIcon`, `DefaultImpls`, and `equals` -/

theorem algorithmDropdownOption_object_methods_equiv :
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () algOptInitHeap) =
      some (.ext (.paramStr AlgorithmOptKind.flatLeanHashLife.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () algOptInitHeap) =
      some (.ext (.paramStr AlgorithmOptKind.hashLife.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () algOptInitHeap) =
      some (.ext (.paramStr AlgorithmOptKind.leanHashLife.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_NaiveAlgorithm_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () algOptInitHeap) =
      some (.ext (.paramStr AlgorithmOptKind.naive.displayTextKey), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_toString_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () algOptInitHeap) =
      some (.str AlgorithmOptKind.flatLeanHashLife.toString, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_toString_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () algOptInitHeap) =
      some (.str AlgorithmOptKind.hashLife.toString, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_toString_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () algOptInitHeap) =
      some (.str AlgorithmOptKind.leanHashLife.toString, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_NaiveAlgorithm_toString_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () algOptInitHeap) =
      some (.str AlgorithmOptKind.naive.toString, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () algOptInitHeap) =
      some (.i32 AlgorithmOptKind.flatLeanHashLife.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () algOptInitHeap) =
      some (.i32 AlgorithmOptKind.hashLife.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () algOptInitHeap) =
      some (.i32 AlgorithmOptKind.leanHashLife.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_NaiveAlgorithm_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () algOptInitHeap) =
      some (.i32 AlgorithmOptKind.naive.hashCode, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

theorem algorithmDropdownOption_leadingIcon_equiv (k : AlgorithmOptKind) :
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () algOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () algOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () algOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_NaiveAlgorithm_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () algOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 10 AlgorithmImplementationDropdownOption_access_getLeadingIcon_jd_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () algOptInitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 15 AlgorithmImplementationDropdownOption_DefaultImpls_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () algOptInitHeap) = some (.null, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · cases k <;> jvm_auto_step

theorem algorithmDropdownOption_equals_equiv (k : AlgorithmOptKind) (otherTag : Nat) :
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 (if k == .flatLeanHashLife then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .null)] .null () algOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .ext (.otherObj otherTag))] .null () algOptInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 (if k == .hashLife then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .null)] .null () algOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_HashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .ext (.otherObj otherTag))] .null () algOptInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 (if k == .leanHashLife then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .null)] .null () algOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .ext (.otherObj otherTag))] .null () algOptInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_NaiveAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 (if k == .naive then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_NaiveAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .null)] .null () algOptInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_NaiveAlgorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .ext (.otherObj otherTag))] .null () algOptInitHeap) =
      some (.i32 0, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 3. `AlgorithmImplementationDropdownOptionSealedEnum`, `_SealedEnumKt`, and `AlgorithmImplementationUi_desktopKt` -/

theorem algorithmDropdownOption_sealedEnum_values_equiv :
    (∃ st,
      Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_values_delegate_lambda_0_prog
        (Jvm.initJvmState [] .null () algOptInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st,
      Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 5)] .null () algOptInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st,
      Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOption_SealedEnumKt_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () algOptInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st,
      Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationUi_desktopKt_get_values_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () algOptInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 20 AlgorithmImplementationDropdownOption_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () algOptInitHeap) = some (.heapRef 5, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step

theorem algorithmDropdownOption_sealedEnum_ordinal_name_equiv (k : AlgorithmOptKind) :
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 k.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 k.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOption_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.i32 k.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.str k.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.str k.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOption_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .heapRef k.heapAddr)] .null () algOptInitHeap) =
      some (.str k.sealedName, st)) := by
  cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals jvm_prove

theorem algorithmDropdownOption_sealedEnum_valueOf_equiv (k : AlgorithmOptKind) :
    (∃ st, Jvm.runJvmRes algOptHooks 50 AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .str k.sealedName)] .null () algOptInitHeap) =
      some (.heapRef k.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 50 AlgorithmImplementationDropdownOptionSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .str k.sealedName)] .null () algOptInitHeap) =
      some (.heapRef k.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 50 AlgorithmImplementationDropdownOption_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .str k.sealedName)] .null () algOptInitHeap) =
      some (.heapRef k.heapAddr, st)) := by
  cases k <;> refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

theorem algorithmDropdownOption_sealedEnum_compare_equiv (k1 k2 : AlgorithmOptKind) :
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_compare_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k1.heapAddr), (2, .heapRef k2.heapAddr)] .null () algOptInitHeap) =
      some (.i32 (k1.ordinal - k2.ordinal), st)) ∧
    (∃ st, Jvm.runJvmRes algOptHooks 40 AlgorithmImplementationDropdownOptionSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k1.heapAddr), (2, .heapRef k2.heapAddr)] .null () algOptInitHeap) =
      some (.i32 (k1.ordinal - k2.ordinal), st)) := by
  cases k1 <;> cases k2 <;> refine ⟨?_, ?_⟩
  all_goals jvm_prove

private def algOptValueOfLocs (name : String) : Nat → AlgOptVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 5)) 1 (.str name)) 2 (.str name)

private theorem algOpt_lookupswitch_step_with_handlers {Ext Heap : Type}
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

private theorem algOpt_valueOf_step_0_to_7 (name : String) :
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 50
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 0
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .str name)] .null () algOptInitHeap) =
    let tgt := Jvm.lookupswitchTarget (algOptJavaStringHashCode name)
      [((-300445651), 18), (322504039, 23), (634701678, 13), (1780884194, 8)] 40
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 42
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog tgt
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop tgt)
      ⟨tgt, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ := by
  jvm_step_n 7
  rw [algOpt_lookupswitch_step_with_handlers]
  have hsh : Jvm.javaStringHashCode name = algOptJavaStringHashCode name := (algOptJavaStringHashCode_eq_raw name).symm
  dsimp only [Jvm.stepInvokeVirtualGeneric]
  rw [hsh]
  rfl

private theorem algOpt_valueOf_arm_8_to_40 (name : String)
    (h : (name == "AlgorithmImplementationDropdownOption_NaiveAlgorithm") = false) :
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 42
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 8
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 8)
      ⟨8, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 37
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 40
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 40)
      ⟨40, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [algOptValueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem algOpt_valueOf_arm_13_to_40 (name : String)
    (h : (name == "AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm") = false) :
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 42
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 13
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 13)
      ⟨13, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 37
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 40
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 40)
      ⟨40, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [algOptValueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem algOpt_valueOf_arm_18_to_40 (name : String)
    (h : (name == "AlgorithmImplementationDropdownOption_HashLifeAlgorithm") = false) :
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 42
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 18
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 18)
      ⟨18, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 37
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 40
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 40)
      ⟨40, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [algOptValueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem algOpt_valueOf_arm_23_to_40 (name : String)
    (h : (name == "AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm") = false) :
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 42
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 23
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 23)
      ⟨23, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 37
      AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 40
      (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 40)
      ⟨40, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ := by
  jvm_step_n 3
  simp only [algOptValueOfLocs, h]
  jvm_step_n 2
  rfl

/-- Shared suffix of `AlgorithmImplementationDropdownOptionSealedEnum.valueOf` starting at PC 40
    (`new IllegalArgumentException`, `makeConcatWithConstants`, `<init>`, `athrow`). -/
private theorem algOpt_valueOf_throw_suffix (name : String) (fuel : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) (fuel + 8)
        AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 40
        (AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog.drop 40)
        ⟨40, [], algOptValueOfLocs name, algOptInitHeap, ()⟩ =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  dsimp only [AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog, List.drop]
  jvm_to_fast
  · jvm_auto_step
  · dsimp only [Jvm.JvmHeap.get?, Jvm.JvmHeap.set, Jvm.JvmHeap.alloc, algOptInitHeap]
    simp only [Array.size_push, String.append_empty, ← String.append_assoc]
    rfl

/-- For any string `name` not matching one of the 4 `AlgorithmImplementationDropdownOption` sealed-enum
    names (including hash collisions with any of the 4 `lookupswitch` keys), `valueOf` throws
    `IllegalArgumentException("No sealed enum constant " ++ name)`. -/
theorem algorithmDropdownOption_sealedEnum_valueOf_invalid_throws (name : String)
    (hFlat : name ≠ "AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm")
    (hHash : name ≠ "AlgorithmImplementationDropdownOption_HashLifeAlgorithm")
    (hLean : name ≠ "AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm")
    (hNaive : name ≠ "AlgorithmImplementationDropdownOption_NaiveAlgorithm") :
    ∃ endSt,
      Jvm.runJvmResWithHandlers algOptHooks [] (fun _ _ => none) 50
        AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 5), (1, .str name)] .null () algOptInitHeap) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  have h1 : (name == "AlgorithmImplementationDropdownOption_HashLifeAlgorithm") = false := by simp [hHash]
  have h2 : (name == "AlgorithmImplementationDropdownOption_LeanHashLifeAlgorithm") = false := by simp [hLean]
  have h3 : (name == "AlgorithmImplementationDropdownOption_FlatLeanHashLifeAlgorithm") = false := by simp [hFlat]
  have h4 : (name == "AlgorithmImplementationDropdownOption_NaiveAlgorithm") = false := by simp [hNaive]
  suffices hFast : ∃ endSt,
      Jvm.runJvmResWithHandlersFast algOptHooks [] (fun _ _ => none) 50
        AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog 0
        AlgorithmImplementationDropdownOptionSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 5), (1, .str name)] .null () algOptInitHeap) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) by
    obtain ⟨endSt, hExec, hMsg⟩ := hFast
    exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExec, hMsg⟩
  obtain ⟨stA, hRunA, hMsgA⟩ := algOpt_valueOf_throw_suffix name 29
  obtain ⟨stB, hRunB, hMsgB⟩ := algOpt_valueOf_throw_suffix name 34
  rw [algOpt_valueOf_step_0_to_7]
  dsimp only [Jvm.lookupswitchTarget, List.find?]
  by_cases hc1 : ((-300445651 : Int32).toUInt32 == algOptJavaStringHashCode name) = true
  · simp only [hc1]
    exact ⟨stA, (algOpt_valueOf_arm_18_to_40 name h1).trans hRunA, hMsgA⟩
  · simp only [Bool.not_eq_true] at hc1
    by_cases hc2 : ((322504039 : Int32).toUInt32 == algOptJavaStringHashCode name) = true
    · simp only [hc1, hc2]
      exact ⟨stA, (algOpt_valueOf_arm_23_to_40 name h2).trans hRunA, hMsgA⟩
    · simp only [Bool.not_eq_true] at hc2
      by_cases hc3 : ((634701678 : Int32).toUInt32 == algOptJavaStringHashCode name) = true
      · simp only [hc1, hc2, hc3]
        exact ⟨stA, (algOpt_valueOf_arm_13_to_40 name h3).trans hRunA, hMsgA⟩
      · simp only [Bool.not_eq_true] at hc3
        by_cases hc4 : ((1780884194 : Int32).toUInt32 == algOptJavaStringHashCode name) = true
        · simp only [hc1, hc2, hc3, hc4]
          exact ⟨stA, (algOpt_valueOf_arm_8_to_40 name h4).trans hRunA, hMsgA⟩
        · simp only [Bool.not_eq_true] at hc4
          simp only [hc1, hc2, hc3, hc4]
          exact ⟨stB, hRunB, hMsgB⟩

end UiSettings.KotlinJvmVerification
