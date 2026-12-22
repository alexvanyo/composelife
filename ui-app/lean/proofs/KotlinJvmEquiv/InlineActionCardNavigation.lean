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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.JvmVerification
open UiApp.KotlinJvmBytecode

/-- Extension values for `InlineActionCardNavigation` (`Speed`, `Edit`, `Settings`) and surrogates. -/
inductive InlineNavExt where
  | uuidCompanion
  | uuid (s : String)
  | lazyModePub
  | backstackEntry (id : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev InVal := Jvm.JvmVal InlineNavExt
abbrev InState := Jvm.JvmState InlineNavExt Unit

def initInState (slots : List (Nat × InVal)) (jh : Jvm.JvmHeap InlineNavExt := {}) : InState :=
  Jvm.initJvmState slots (.i32 0) () jh

private def clsInEdit : String := "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit"
private def clsInEditSur : String := "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate"
private def clsInSettings : String := "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings"
private def clsInSettingsSur : String := "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate"
private def clsInSpeed : String := "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed"
private def clsInSpeedSur : String := "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate"

private def inIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit",
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation"
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings",
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation"
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed",
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation"
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate",
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate"
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate",
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate"
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate",
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate"
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def inResolveStatic (st : InState) (cls field _desc : String) : Option InVal :=
  match cls, field with
  | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
  | "kotlin/LazyThreadSafetyMode", "PUBLICATION" => some (.ext .lazyModePub)
  | _, _ => st.jvmHeap.getStatic? cls field

private def inStepInvokeSpecial (st : InState) (cls method desc : String) :
    Sum (Option InState) (Option InVal) :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate", "<init>", "()V",
      .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "kotlinx/serialization/internal/ObjectSerializer", "<init>",
      "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
      _anns :: objVal :: .str serialName :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance "kotlinx/serialization/internal/ObjectSerializer"
          [("serialName", .str serialName), ("objectInstance", objVal)])
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate",
      "get$cachedSerializer", "()Lkotlinx/serialization/KSerializer;", _self :: rest =>
    match st.jvmHeap.getStatic? clsInEditSur "$cachedSerializer$delegate" with
    | some (.heapRef lazyAddr) =>
      match st.jvmHeap.get? lazyAddr with
      | some (.instance "kotlin/Lazy" flds) =>
        match flds.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate",
      "get$cachedSerializer", "()Lkotlinx/serialization/KSerializer;", _self :: rest =>
    match st.jvmHeap.getStatic? clsInSettingsSur "$cachedSerializer$delegate" with
    | some (.heapRef lazyAddr) =>
      match st.jvmHeap.get? lazyAddr with
      | some (.instance "kotlin/Lazy" flds) =>
        match flds.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate",
      "get$cachedSerializer", "()Lkotlinx/serialization/KSerializer;", _self :: rest =>
    match st.jvmHeap.getStatic? clsInSpeedSur "$cachedSerializer$delegate" with
    | some (.heapRef lazyAddr) =>
      match st.jvmHeap.get? lazyAddr with
      | some (.instance "kotlin/Lazy" flds) =>
        match flds.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

private def inStepInvokeStatic (st : InState) (cls method desc : String) :
    Sum (Option InState) (Option InVal) :=
  match cls, method, desc, st.stack with
  | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
      fnVal :: modeVal :: rest =>
    let (addr, h') := st.jvmHeap.alloc (.instance "kotlin/Lazy" [("mode", modeVal), ("fn", fnVal)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
  | _, _, _, _ => .inr none

private def inStepInvokeVirtual (st : InState) (cls method desc : String) :
    Sum (Option InState) (Option InVal) :=
  match cls, method, desc, st.stack with
  | "kotlin/uuid/Uuid$Companion", "parse", "(Ljava/lang/String;)Lkotlin/uuid/Uuid;",
      .str s :: .ext .uuidCompanion :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid s) :: rest })
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit", "getSurrogate",
      "()Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate;",
      _self :: rest =>
    match st.jvmHeap.getStatic? clsInEdit "surrogate" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings", "getSurrogate",
      "()Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate;",
      _self :: rest =>
    match st.jvmHeap.getStatic? clsInSettings "surrogate" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", "getSurrogate",
      "()Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate;",
      _self :: rest =>
    match st.jvmHeap.getStatic? clsInSpeed "surrogate" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate",
      "createFromSurrogate",
      "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation;",
      _prev :: _self :: rest =>
    match st.jvmHeap.getStatic? clsInEdit "INSTANCE" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate",
      "createFromSurrogate",
      "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation;",
      _prev :: _self :: rest =>
    match st.jvmHeap.getStatic? clsInSettings "INSTANCE" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate",
      "createFromSurrogate",
      "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation;",
      _prev :: _self :: rest =>
    match st.jvmHeap.getStatic? clsInSpeed "INSTANCE" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | _, _, _, _ => .inr none

private def inStepInvokeInterface (st : InState) (cls method desc : String) :
    Sum (Option InState) (Option InVal) :=
  match cls, method, desc, st.stack with
  | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "kotlin/Lazy" flds) =>
      match flds.lookup "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

private def inStepInvokeDynamic (st : InState) (bsmKind bsmArg _desc : String) :
    Sum (Option InState) (Option InVal) :=
  if bsmKind == "LambdaMetafactory" then
    let (addr, h') := st.jvmHeap.alloc (.instance "kotlin/jvm/functions/Function0" [("target", .str bsmArg)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  else .inr none

private def inHooks : Jvm.JvmHooks InlineNavExt Unit where
  isSubtypeOf := inIsSubtypeOf
  resolveStatic := inResolveStatic
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := inStepInvokeSpecial
  stepInvokeStatic := inStepInvokeStatic
  stepInvokeVirtual := inStepInvokeVirtual
  stepInvokeInterface := inStepInvokeInterface
  stepInvokeDynamic := inStepInvokeDynamic

local instance : Jvm.HasDefaultIsZero inHooks := ⟨rfl⟩

/-! ### `InlineActionCardNavigationSurrogate` (1 method) -/

theorem inlineActionCardNavigationSurrogate_clinit_equiv (compVal : InVal) :
    let jh0 := ({} : Jvm.JvmHeap InlineNavExt).setStatic
      "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate$Companion"
      "$$INSTANCE" compVal
    ∃ endSt,
      Jvm.runJvmRes inHooks 10 InlineActionCardNavigationSurrogate_clinit_prog
        (initInState [] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate"
        "Companion" = some compVal := by
  dsimp only; jvm_to_fast
  · dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### `InlineActionCardNavigation$Speed` & `$Surrogate` (18 methods) -/

theorem inlineNav_speed_equiv (surVal : InVal) :
    let jh0 := (({} : Jvm.JvmHeap InlineNavExt).alloc (.instance clsInSpeed [])).2
    let jh1 := (jh0.alloc (.instance clsInSpeed [])).2
    let jh2 := (jh1.alloc (.instance clsInSpeedSur [])).2
    let jhS := ((jh2.setStatic clsInSpeed "surrogate" (.heapRef 2)).setStatic
      clsInSpeed "entryId" (.ext (.uuid "00000000-0000-8000-8000-000000000000"))).setStatic
      clsInSpeedSur "INSTANCE" surVal
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Speed_init_prog (initInState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Speed_getSurrogate_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Speed_getSurrogate_1_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Speed_getEntryId_prog (initInState [(0, .heapRef 0)] jhS) = some (.ext (.uuid "00000000-0000-8000-8000-000000000000"), s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Speed_toString_prog (initInState [(0, .heapRef 0)]) = some (.str "Speed", s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Speed_hashCode_prog (initInState [(0, .heapRef 0)]) = some (.i32 863634397, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Speed_equals_prog (initInState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Speed_equals_prog (initInState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 25 InlineActionCardNavigation_Speed_clinit_prog (initInState [] jhS) = some (.unit, s) ∧
      s.jvmHeap.getStatic? clsInSpeed "entryId" = some (.ext (.uuid "00000000-0000-8000-8000-000000000000"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

set_option maxRecDepth 2000 in
theorem inlineNav_speed_surrogate_equiv (prevId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap InlineNavExt).alloc (.instance clsInSpeedSur [])).2
    let jh1 := (jh0.alloc (.instance clsInSpeedSur [])).2
    let jh2 := (jh1.alloc (.instance clsInSpeed [])).2
    let jh3 := (jh2.alloc (.instance "kotlinx/serialization/internal/ObjectSerializer" [])).2
    let jh4 := (jh3.alloc (.instance "kotlin/Lazy" [("value", .heapRef 3)])).2
    let jhS := ((jh4.setStatic clsInSpeed "INSTANCE" (.heapRef 2)).setStatic
      clsInSpeedSur "INSTANCE" (.heapRef 0)).setStatic
      clsInSpeedSur "$cachedSerializer$delegate" (.heapRef 4)
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Speed_Surrogate_init_prog (initInState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Speed_Surrogate_createFromSurrogate_prog (initInState [(0, .heapRef 0), (1, .ext (.backstackEntry prevId))] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Speed_Surrogate_createFromSurrogate_1_prog (initInState [(0, .heapRef 0), (1, .ext (.backstackEntry prevId))] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Speed_Surrogate_serializer_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Speed_Surrogate_get_cachedSerializer_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Speed_Surrogate__init___anonymous__prog (initInState [] jhS) = some (.heapRef 5, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Speed_Surrogate_toString_prog (initInState [(0, .heapRef 0)]) = some (.str "Surrogate", s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Speed_Surrogate_hashCode_prog (initInState [(0, .heapRef 0)]) = some (.i32 2737290727, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Speed_Surrogate_equals_prog (initInState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Speed_Surrogate_equals_prog (initInState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 25 InlineActionCardNavigation_Speed_Surrogate_clinit_prog (initInState []) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-! ### `InlineActionCardNavigation$Edit` & `$Surrogate` (18 methods) -/

theorem inlineNav_edit_equiv (surVal : InVal) :
    let jh0 := (({} : Jvm.JvmHeap InlineNavExt).alloc (.instance clsInEdit [])).2
    let jh1 := (jh0.alloc (.instance clsInEdit [])).2
    let jh2 := (jh1.alloc (.instance clsInEditSur [])).2
    let jhS := ((jh2.setStatic clsInEdit "surrogate" (.heapRef 2)).setStatic
      clsInEdit "entryId" (.ext (.uuid "00000000-0000-8000-8000-000000000001"))).setStatic
      clsInEditSur "INSTANCE" surVal
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Edit_init_prog (initInState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Edit_getSurrogate_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Edit_getSurrogate_1_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Edit_getEntryId_prog (initInState [(0, .heapRef 0)] jhS) = some (.ext (.uuid "00000000-0000-8000-8000-000000000001"), s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Edit_toString_prog (initInState [(0, .heapRef 0)]) = some (.str "Edit", s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Edit_hashCode_prog (initInState [(0, .heapRef 0)]) = some (.i32 165978036, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Edit_equals_prog (initInState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Edit_equals_prog (initInState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 25 InlineActionCardNavigation_Edit_clinit_prog (initInState [] jhS) = some (.unit, s) ∧
      s.jvmHeap.getStatic? clsInEdit "entryId" = some (.ext (.uuid "00000000-0000-8000-8000-000000000001"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

set_option maxRecDepth 2000 in
theorem inlineNav_edit_surrogate_equiv (prevId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap InlineNavExt).alloc (.instance clsInEditSur [])).2
    let jh1 := (jh0.alloc (.instance clsInEditSur [])).2
    let jh2 := (jh1.alloc (.instance clsInEdit [])).2
    let jh3 := (jh2.alloc (.instance "kotlinx/serialization/internal/ObjectSerializer" [])).2
    let jh4 := (jh3.alloc (.instance "kotlin/Lazy" [("value", .heapRef 3)])).2
    let jhS := ((jh4.setStatic clsInEdit "INSTANCE" (.heapRef 2)).setStatic
      clsInEditSur "INSTANCE" (.heapRef 0)).setStatic
      clsInEditSur "$cachedSerializer$delegate" (.heapRef 4)
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Edit_Surrogate_init_prog (initInState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Edit_Surrogate_createFromSurrogate_prog (initInState [(0, .heapRef 0), (1, .ext (.backstackEntry prevId))] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Edit_Surrogate_createFromSurrogate_1_prog (initInState [(0, .heapRef 0), (1, .ext (.backstackEntry prevId))] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Edit_Surrogate_serializer_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Edit_Surrogate_get_cachedSerializer_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Edit_Surrogate__init___anonymous__prog (initInState [] jhS) = some (.heapRef 5, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Edit_Surrogate_toString_prog (initInState [(0, .heapRef 0)]) = some (.str "Surrogate", s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Edit_Surrogate_hashCode_prog (initInState [(0, .heapRef 0)]) = some (.i32 2170468606, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Edit_Surrogate_equals_prog (initInState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Edit_Surrogate_equals_prog (initInState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 25 InlineActionCardNavigation_Edit_Surrogate_clinit_prog (initInState []) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-! ### `InlineActionCardNavigation$Settings` & `$Surrogate` (18 methods) -/

theorem inlineNav_settings_equiv (surVal : InVal) :
    let jh0 := (({} : Jvm.JvmHeap InlineNavExt).alloc (.instance clsInSettings [])).2
    let jh1 := (jh0.alloc (.instance clsInSettings [])).2
    let jh2 := (jh1.alloc (.instance clsInSettingsSur [])).2
    let jhS := ((jh2.setStatic clsInSettings "surrogate" (.heapRef 2)).setStatic
      clsInSettings "entryId" (.ext (.uuid "00000000-0000-8000-8000-000000000002"))).setStatic
      clsInSettingsSur "INSTANCE" surVal
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Settings_init_prog (initInState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Settings_getSurrogate_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Settings_getSurrogate_1_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Settings_getEntryId_prog (initInState [(0, .heapRef 0)] jhS) = some (.ext (.uuid "00000000-0000-8000-8000-000000000002"), s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Settings_toString_prog (initInState [(0, .heapRef 0)]) = some (.str "Settings", s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Settings_hashCode_prog (initInState [(0, .heapRef 0)]) = some (.i32 949160141, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Settings_equals_prog (initInState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Settings_equals_prog (initInState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 25 InlineActionCardNavigation_Settings_clinit_prog (initInState [] jhS) = some (.unit, s) ∧
      s.jvmHeap.getStatic? clsInSettings "entryId" = some (.ext (.uuid "00000000-0000-8000-8000-000000000002"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

set_option maxRecDepth 2000 in
theorem inlineNav_settings_surrogate_equiv (prevId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap InlineNavExt).alloc (.instance clsInSettingsSur [])).2
    let jh1 := (jh0.alloc (.instance clsInSettingsSur [])).2
    let jh2 := (jh1.alloc (.instance clsInSettings [])).2
    let jh3 := (jh2.alloc (.instance "kotlinx/serialization/internal/ObjectSerializer" [])).2
    let jh4 := (jh3.alloc (.instance "kotlin/Lazy" [("value", .heapRef 3)])).2
    let jhS := ((jh4.setStatic clsInSettings "INSTANCE" (.heapRef 2)).setStatic
      clsInSettingsSur "INSTANCE" (.heapRef 0)).setStatic
      clsInSettingsSur "$cachedSerializer$delegate" (.heapRef 4)
    (∃ s, Jvm.runJvmRes inHooks 10 InlineActionCardNavigation_Settings_Surrogate_init_prog (initInState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Settings_Surrogate_createFromSurrogate_prog (initInState [(0, .heapRef 0), (1, .ext (.backstackEntry prevId))] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Settings_Surrogate_createFromSurrogate_1_prog (initInState [(0, .heapRef 0), (1, .ext (.backstackEntry prevId))] jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Settings_Surrogate_serializer_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 15 InlineActionCardNavigation_Settings_Surrogate_get_cachedSerializer_prog (initInState [(0, .heapRef 0)] jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Settings_Surrogate__init___anonymous__prog (initInState [] jhS) = some (.heapRef 5, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Settings_Surrogate_toString_prog (initInState [(0, .heapRef 0)]) = some (.str "Surrogate", s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 5 InlineActionCardNavigation_Settings_Surrogate_hashCode_prog (initInState [(0, .heapRef 0)]) = some (.i32 104027863, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Settings_Surrogate_equals_prog (initInState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 20 InlineActionCardNavigation_Settings_Surrogate_equals_prog (initInState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes inHooks 25 InlineActionCardNavigation_Settings_Surrogate_clinit_prog (initInState []) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initInState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

end UiApp.KotlinJvmVerification
