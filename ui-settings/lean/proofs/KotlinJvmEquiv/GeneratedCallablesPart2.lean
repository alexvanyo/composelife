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
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### `__GENERATED__CALLABLES__Kt` Verification — Part 2 -/

private inductive Gc2Ext where
  | composer
  | scopeUpdateScope
  | unitObj
  | ctx (name : String)
  | modifier
  | detailPaneState
  | scrollState
  | settingObj
  | fn0
  | fn1
  | recomposeLam
  deriving Repr, Inhabited

private abbrev Gc2Val := Jvm.JvmVal Gc2Ext

private structure Gc2Heap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  invokedWrappers : List (String × UInt32) := []
  updatedScopes : Nat := 0
  deriving Repr, Inhabited

private abbrev Gc2State := Jvm.JvmState Gc2Ext Gc2Heap

private def Gc2BeqRefExt : Gc2Ext → Gc2Ext → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def Gc2InitState (slots : List (Nat × Gc2Val))
    (hp : Gc2Heap := {}) (jh : Jvm.JvmHeap Gc2Ext := {}) : Gc2State :=
  Jvm.initJvmState slots .null hp jh

private def Gc2PopArgs : Nat → List Gc2Val → List Gc2Val → Option (List Gc2Val × List Gc2Val)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => Gc2PopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def Gc2PopUntilScope : List Gc2Val → Option (List Gc2Val × List Gc2Val)
  | .ext .scopeUpdateScope :: rest => some ([], .ext .scopeUpdateScope :: rest)
  | v :: rest =>
    match Gc2PopUntilScope rest with
    | some (caps, tail) => some (v :: caps, tail)
    | none => none
  | [] => none

private def Gc2BuildSlots : Nat → List Gc2Val → List (Nat × Gc2Val)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: Gc2BuildSlots (idx + 1) vs

private def Gc2StepWrapperInvoke (name : String) (arity : Nat)
    (st : Gc2State) : Sum (Option Gc2State) (Option Gc2Val) :=
  match st.stack with
  | .i32 defMask :: _ =>
    match Gc2PopArgs arity [] st.stack with
    | some (.ext (.ctx cName) :: _, rest) =>
      if cName == name then
        let hp' := { st.heap with invokedWrappers := st.heap.invokedWrappers ++ [(name, defMask)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      else .inr none
    | _ => .inr none
  | _ => .inr none

private def Gc2CallStatic (hooks : Jvm.JvmHooks Gc2Ext Gc2Heap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : Gc2State) : Sum (Option Gc2State) (Option Gc2Val) :=
  match Gc2PopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (Gc2InitState (Gc2BuildSlots 0 args) st.heap st.jvmHeap) with
    | some (_, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | none => .inr none
  | none => .inr none

/-- Level 0 hooks for `__GENERATED__CALLABLES__Kt` Part 2. -/
private def Gc2Hooks0 : Jvm.JvmHooks Gc2Ext Gc2Heap where
  beqRefExt := Gc2BeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic := fun _st cls field _desc =>
    match cls with
    | "kotlin/Unit" =>
      match field with
      | "INSTANCE" => some (.ext .unitObj)
      | _ => none
    | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
      match field with
      | "$stable" => some (.i32 0)
      | _ => none
    | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
      match field with
      | "$stable" => some (.i32 0)
      | _ => none
    | _ => none
  stepInvokeStatic := fun st _cls method _desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none => .inr none
  stepInvokeInterface := fun st _cls method _desc =>
    if method == "startRestartGroup" then
      match st.stack with
      | .i32 key :: .ext .composer :: rest =>
        let hp' := { st.heap with startedGroups := st.heap.startedGroups ++ [key] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest, heap := hp' })
      | _ => .inr none
    else if method == "changed" || method == "changedInstance" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.allChanged then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "shouldExecute" then
      match st.stack with
      | .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "skipToGroupEnd" then
      match st.stack with
      | .ext .composer :: rest =>
        let hp' := { st.heap with skippedGroups := st.heap.skippedGroups + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | .ext .recomposeLam :: .ext .scopeUpdateScope :: rest =>
        let hp' := { st.heap with updatedScopes := st.heap.updatedScopes + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    else .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls with
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "EnableWindowShapeClippingUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" =>
      match method, desc with
      | "invoke", "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "FullscreenSettingsDetailPane" 7 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" =>
      match method, desc with
      | "invoke", "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "InlineSettingsPane" 8 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "PatternCollectionsSynchronizationPeriodUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "PatternCollectionsUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
      match method, desc with
      | "invoke", "(Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "SettingUi" 7 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc2StepWrapperInvoke "SynchronizePatternCollectionsOnMeteredNetworkUi" 5 st
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic := fun st bsmKind _bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      match Gc2PopUntilScope st.stack with
      | some (_, rest) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .recomposeLam :: rest })
      | none => .inr none
    else .inr none

/-- Level 1 hooks: dispatch `$lambda$*` recomposition callbacks directly to the real lifted
    `__GENERATED__CALLABLES__Kt` entry-point bytecode programs. -/
private def Gc2Hooks1 : Jvm.JvmHooks Gc2Ext Gc2Heap :=
  { Gc2Hooks0 with
    stepInvokeStatic := fun st cls method desc =>
      if method == "checkNotNullParameter" then
        Gc2Hooks0.stepInvokeStatic st cls method desc
      else
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match cls with
          | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" =>
            match method, desc with
            | "EnableWindowShapeClippingUi", "(Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_prog 4 st
            | "EnableWindowShapeClippingUi", "(Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_1_prog 3 st
            | "FullscreenSettingsDetailPane", "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_prog 6 st
            | "FullscreenSettingsDetailPane", "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_1_prog 5 st
            | "InlineSettingsPane", "(Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_prog 7 st
            | "InlineSettingsPane", "(Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_1_prog 5 st
            | "InlineSettingsPane", "(Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_2_prog 6 st
            | "InlineSettingsPane", "(Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_3_prog 6 st
            | "PatternCollectionsSynchronizationPeriodUi", "(Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_prog 4 st
            | "PatternCollectionsSynchronizationPeriodUi", "(Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_1_prog 3 st
            | "PatternCollectionsUi", "(Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_prog 4 st
            | "PatternCollectionsUi", "(Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_1_prog 3 st
            | "SettingUi", "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_prog 6 st
            | "SettingUi", "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SettingUi_1_prog 4 st
            | "SettingUi", "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_2_prog 5 st
            | "SettingUi", "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_3_prog 5 st
            | "SynchronizePatternCollectionsOnMeteredNetworkUi", "(Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog 4 st
            | "SynchronizePatternCollectionsOnMeteredNetworkUi", "(Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc2CallStatic Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog 3 st
            | _, _ => .inr none
          | _ => .inr none }

/-- Full verification of `__GENERATED__CALLABLES__Kt.EnableWindowShapeClippingUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_enableWindowShapeClippingUi_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_prog
        (Gc2InitState [(0, .ext (.ctx "EnableWindowShapeClippingUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3675359232] ∧
        st.heap.invokedWrappers = [("EnableWindowShapeClippingUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_prog
        (Gc2InitState [(0, .ext (.ctx "EnableWindowShapeClippingUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3675359232] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "EnableWindowShapeClippingUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("EnableWindowShapeClippingUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "EnableWindowShapeClippingUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1722216897] ∧
        st.heap.invokedWrappers = [("EnableWindowShapeClippingUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "EnableWindowShapeClippingUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1722216897] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "EnableWindowShapeClippingUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("EnableWindowShapeClippingUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.FullscreenSettingsDetailPane` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_fullscreenSettingsDetailPane_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_prog
        (Gc2InitState [(0, .ext (.ctx "FullscreenSettingsDetailPane")), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext .modifier), (4, .ext .composer), (5, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1629714942] ∧
        st.heap.invokedWrappers = [("FullscreenSettingsDetailPane", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_prog
        (Gc2InitState [(0, .ext (.ctx "FullscreenSettingsDetailPane")), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext .modifier), (4, .ext .composer), (5, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1629714942] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "FullscreenSettingsDetailPane")), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext .modifier), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("FullscreenSettingsDetailPane", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_1_prog
        (Gc2InitState [(0, .ext (.ctx "FullscreenSettingsDetailPane")), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext .composer), (4, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3955436035] ∧
        st.heap.invokedWrappers = [("FullscreenSettingsDetailPane", 4)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_1_prog
        (Gc2InitState [(0, .ext (.ctx "FullscreenSettingsDetailPane")), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext .composer), (4, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3955436035] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_FullscreenSettingsDetailPane_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "FullscreenSettingsDetailPane")), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("FullscreenSettingsDetailPane", 4)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.InlineSettingsPane` (4 overloads +
    4 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_inlineSettingsPane_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .modifier), (4, .ext .scrollState), (5, .ext .composer), (6, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [852937655] ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .modifier), (4, .ext .scrollState), (5, .ext .composer), (6, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [852937655] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .modifier), (4, .ext .scrollState), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_1_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .composer), (4, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3850673442] ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 12)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_1_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .composer), (4, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3850673442] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 12)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_2_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .modifier), (4, .ext .composer), (5, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1664620991] ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 8)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_2_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .modifier), (4, .ext .composer), (5, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1664620991] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_lambda_2_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .modifier), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 8)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_3_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .scrollState), (4, .ext .composer), (5, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3961672346] ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 4)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_3_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .scrollState), (4, .ext .composer), (5, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3961672346] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_InlineSettingsPane_lambda_3_prog
        (Gc2InitState [(0, .ext (.ctx "InlineSettingsPane")), (1, .ext .fn0), (2, .ext .fn1), (3, .ext .scrollState), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("InlineSettingsPane", 4)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.PatternCollectionsSynchronizationPeriodUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_patternCollectionsSynchronizationPeriodUi_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsSynchronizationPeriodUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1792162600] ∧
        st.heap.invokedWrappers = [("PatternCollectionsSynchronizationPeriodUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsSynchronizationPeriodUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1792162600] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsSynchronizationPeriodUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("PatternCollectionsSynchronizationPeriodUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsSynchronizationPeriodUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [239112601] ∧
        st.heap.invokedWrappers = [("PatternCollectionsSynchronizationPeriodUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsSynchronizationPeriodUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [239112601] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_PatternCollectionsSynchronizationPeriodUi_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsSynchronizationPeriodUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("PatternCollectionsSynchronizationPeriodUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.PatternCollectionsUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_patternCollectionsUi_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [2430222232] ∧
        st.heap.invokedWrappers = [("PatternCollectionsUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [2430222232] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("PatternCollectionsUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [2768031529] ∧
        st.heap.invokedWrappers = [("PatternCollectionsUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [2768031529] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_PatternCollectionsUi_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "PatternCollectionsUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("PatternCollectionsUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.SettingUi` (4 overloads +
    4 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_settingUi_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .modifier), (3, .ext .fn1), (4, .ext .composer), (5, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3224561033] ∧
        st.heap.invokedWrappers = [("SettingUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .modifier), (3, .ext .fn1), (4, .ext .composer), (5, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3224561033] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_SettingUi_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .modifier), (3, .ext .fn1), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("SettingUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SettingUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [2233404165] ∧
        st.heap.invokedWrappers = [("SettingUi", 6)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SettingUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [2233404165] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_SettingUi_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("SettingUi", 6)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_2_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .modifier), (3, .ext .composer), (4, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [2468846396] ∧
        st.heap.invokedWrappers = [("SettingUi", 4)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_2_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .modifier), (3, .ext .composer), (4, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [2468846396] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_SettingUi_lambda_2_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .modifier), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("SettingUi", 4)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_3_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .fn1), (3, .ext .composer), (4, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [4202425874] ∧
        st.heap.invokedWrappers = [("SettingUi", 2)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 220 __GENERATED__CALLABLES__Kt_SettingUi_3_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .fn1), (3, .ext .composer), (4, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [4202425874] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 220 __GENERATED__CALLABLES__Kt_SettingUi_lambda_3_prog
        (Gc2InitState [(0, .ext (.ctx "SettingUi")), (1, .ext .settingObj), (2, .ext .fn1), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("SettingUi", 2)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.SynchronizePatternCollectionsOnMeteredNetworkUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_synchronizePatternCollectionsOnMeteredNetworkUi_equiv :
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
        (Gc2InitState [(0, .ext (.ctx "SynchronizePatternCollectionsOnMeteredNetworkUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1651681452] ∧
        st.heap.invokedWrappers = [("SynchronizePatternCollectionsOnMeteredNetworkUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
        (Gc2InitState [(0, .ext (.ctx "SynchronizePatternCollectionsOnMeteredNetworkUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1651681452] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_0_prog
        (Gc2InitState [(0, .ext (.ctx "SynchronizePatternCollectionsOnMeteredNetworkUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("SynchronizePatternCollectionsOnMeteredNetworkUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "SynchronizePatternCollectionsOnMeteredNetworkUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [240787349] ∧
        st.heap.invokedWrappers = [("SynchronizePatternCollectionsOnMeteredNetworkUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks0 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
        (Gc2InitState [(0, .ext (.ctx "SynchronizePatternCollectionsOnMeteredNetworkUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [240787349] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc2Hooks1 150 __GENERATED__CALLABLES__Kt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_1_prog
        (Gc2InitState [(0, .ext (.ctx "SynchronizePatternCollectionsOnMeteredNetworkUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("SynchronizePatternCollectionsOnMeteredNetworkUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
