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

/-! ### `__GENERATED__CALLABLES__Kt` Verification — Part 1 -/

private inductive Gc1Ext where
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

private abbrev Gc1Val := Jvm.JvmVal Gc1Ext

private structure Gc1Heap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  invokedWrappers : List (String × UInt32) := []
  updatedScopes : Nat := 0
  deriving Repr, Inhabited

private abbrev Gc1State := Jvm.JvmState Gc1Ext Gc1Heap

private def Gc1BeqRefExt : Gc1Ext → Gc1Ext → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def Gc1InitState (slots : List (Nat × Gc1Val))
    (hp : Gc1Heap := {}) (jh : Jvm.JvmHeap Gc1Ext := {}) : Gc1State :=
  Jvm.initJvmState slots .null hp jh

private def Gc1PopArgs : Nat → List Gc1Val → List Gc1Val → Option (List Gc1Val × List Gc1Val)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => Gc1PopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def Gc1PopUntilScope : List Gc1Val → Option (List Gc1Val × List Gc1Val)
  | .ext .scopeUpdateScope :: rest => some ([], .ext .scopeUpdateScope :: rest)
  | v :: rest =>
    match Gc1PopUntilScope rest with
    | some (caps, tail) => some (v :: caps, tail)
    | none => none
  | [] => none

private def Gc1BuildSlots : Nat → List Gc1Val → List (Nat × Gc1Val)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: Gc1BuildSlots (idx + 1) vs

private def Gc1StepWrapperInvoke (name : String) (arity : Nat)
    (st : Gc1State) : Sum (Option Gc1State) (Option Gc1Val) :=
  match st.stack with
  | .i32 defMask :: _ =>
    match Gc1PopArgs arity [] st.stack with
    | some (.ext (.ctx cName) :: _, rest) =>
      if cName == name then
        let hp' := { st.heap with invokedWrappers := st.heap.invokedWrappers ++ [(name, defMask)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      else .inr none
    | _ => .inr none
  | _ => .inr none

private def Gc1CallStatic (hooks : Jvm.JvmHooks Gc1Ext Gc1Heap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : Gc1State) : Sum (Option Gc1State) (Option Gc1Val) :=
  match Gc1PopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (Gc1InitState (Gc1BuildSlots 0 args) st.heap st.jvmHeap) with
    | some (_, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | none => .inr none
  | none => .inr none

/-- Level 0 hooks for `__GENERATED__CALLABLES__Kt` Part 1. -/
private def Gc1Hooks0 : Jvm.JvmHooks Gc1Ext Gc1Heap where
  beqRefExt := Gc1BeqRefExt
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
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "AlgorithmImplementationUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "CellShapeConfigUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "CellStatePreviewUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "CellStatePruningPeriodUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "ClipboardWatchingOnboardingCompletedUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "DarkThemeConfigUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "DisableAGSLUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "DisableOpenGLUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "DoNotKeepProcessUi" 5 st
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" =>
      match method, desc with
      | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => Gc1StepWrapperInvoke "EnableClipboardWatchingUi" 5 st
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic := fun st bsmKind _bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      match Gc1PopUntilScope st.stack with
      | some (_, rest) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .recomposeLam :: rest })
      | none => .inr none
    else .inr none

/-- Level 1 hooks: dispatch `$lambda$*` recomposition callbacks directly to the real lifted
    `__GENERATED__CALLABLES__Kt` entry-point bytecode programs. -/
private def Gc1Hooks1 : Jvm.JvmHooks Gc1Ext Gc1Heap :=
  { Gc1Hooks0 with
    stepInvokeStatic := fun st cls method desc =>
      if method == "checkNotNullParameter" then
        Gc1Hooks0.stepInvokeStatic st cls method desc
      else
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match cls with
          | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" =>
            match method, desc with
            | "AlgorithmImplementationUi", "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_prog 4 st
            | "AlgorithmImplementationUi", "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_1_prog 3 st
            | "CellShapeConfigUi", "(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_prog 4 st
            | "CellShapeConfigUi", "(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_1_prog 3 st
            | "CellStatePreviewUi", "(Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_prog 4 st
            | "CellStatePreviewUi", "(Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_1_prog 3 st
            | "CellStatePruningPeriodUi", "(Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_prog 4 st
            | "CellStatePruningPeriodUi", "(Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_1_prog 3 st
            | "ClipboardWatchingOnboardingCompletedUi", "(Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_prog 4 st
            | "ClipboardWatchingOnboardingCompletedUi", "(Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_1_prog 3 st
            | "DarkThemeConfigUi", "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_prog 4 st
            | "DarkThemeConfigUi", "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_1_prog 3 st
            | "DisableAGSLUi", "(Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_prog 4 st
            | "DisableAGSLUi", "(Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_1_prog 3 st
            | "DisableOpenGLUi", "(Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_prog 4 st
            | "DisableOpenGLUi", "(Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_1_prog 3 st
            | "DoNotKeepProcessUi", "(Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_prog 4 st
            | "DoNotKeepProcessUi", "(Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_1_prog 3 st
            | "EnableClipboardWatchingUi", "(Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_prog 4 st
            | "EnableClipboardWatchingUi", "(Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Landroidx/compose/runtime/Composer;I)V" =>
              Gc1CallStatic Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_1_prog 3 st
            | _, _ => .inr none
          | _ => .inr none }

/-- Full verification of `__GENERATED__CALLABLES__Kt.AlgorithmImplementationUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_algorithmImplementationUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_prog
        (Gc1InitState [(0, .ext (.ctx "AlgorithmImplementationUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [578052062] ∧
        st.heap.invokedWrappers = [("AlgorithmImplementationUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_prog
        (Gc1InitState [(0, .ext (.ctx "AlgorithmImplementationUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [578052062] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "AlgorithmImplementationUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("AlgorithmImplementationUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "AlgorithmImplementationUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3072206883] ∧
        st.heap.invokedWrappers = [("AlgorithmImplementationUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "AlgorithmImplementationUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3072206883] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_AlgorithmImplementationUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "AlgorithmImplementationUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("AlgorithmImplementationUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.CellShapeConfigUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_cellShapeConfigUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_prog
        (Gc1InitState [(0, .ext (.ctx "CellShapeConfigUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [2441788382] ∧
        st.heap.invokedWrappers = [("CellShapeConfigUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_prog
        (Gc1InitState [(0, .ext (.ctx "CellShapeConfigUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [2441788382] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "CellShapeConfigUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("CellShapeConfigUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellShapeConfigUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [2955955235] ∧
        st.heap.invokedWrappers = [("CellShapeConfigUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellShapeConfigUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [2955955235] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_CellShapeConfigUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellShapeConfigUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("CellShapeConfigUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.CellStatePreviewUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_cellStatePreviewUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePreviewUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [983320408] ∧
        st.heap.invokedWrappers = [("CellStatePreviewUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePreviewUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [983320408] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePreviewUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("CellStatePreviewUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePreviewUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3491696489] ∧
        st.heap.invokedWrappers = [("CellStatePreviewUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePreviewUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3491696489] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_CellStatePreviewUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePreviewUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("CellStatePreviewUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.CellStatePruningPeriodUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_cellStatePruningPeriodUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePruningPeriodUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [4198580888] ∧
        st.heap.invokedWrappers = [("CellStatePruningPeriodUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePruningPeriodUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [4198580888] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePruningPeriodUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("CellStatePruningPeriodUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePruningPeriodUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [4061555753] ∧
        st.heap.invokedWrappers = [("CellStatePruningPeriodUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePruningPeriodUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [4061555753] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_CellStatePruningPeriodUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "CellStatePruningPeriodUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("CellStatePruningPeriodUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.ClipboardWatchingOnboardingCompletedUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_clipboardWatchingOnboardingCompletedUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_prog
        (Gc1InitState [(0, .ext (.ctx "ClipboardWatchingOnboardingCompletedUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3942563992] ∧
        st.heap.invokedWrappers = [("ClipboardWatchingOnboardingCompletedUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_prog
        (Gc1InitState [(0, .ext (.ctx "ClipboardWatchingOnboardingCompletedUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3942563992] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "ClipboardWatchingOnboardingCompletedUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("ClipboardWatchingOnboardingCompletedUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "ClipboardWatchingOnboardingCompletedUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3029544489] ∧
        st.heap.invokedWrappers = [("ClipboardWatchingOnboardingCompletedUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "ClipboardWatchingOnboardingCompletedUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3029544489] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "ClipboardWatchingOnboardingCompletedUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("ClipboardWatchingOnboardingCompletedUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.DarkThemeConfigUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_darkThemeConfigUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_prog
        (Gc1InitState [(0, .ext (.ctx "DarkThemeConfigUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1246741686] ∧
        st.heap.invokedWrappers = [("DarkThemeConfigUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_prog
        (Gc1InitState [(0, .ext (.ctx "DarkThemeConfigUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1246741686] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "DarkThemeConfigUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DarkThemeConfigUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DarkThemeConfigUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3412947019] ∧
        st.heap.invokedWrappers = [("DarkThemeConfigUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DarkThemeConfigUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3412947019] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DarkThemeConfigUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "DarkThemeConfigUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DarkThemeConfigUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.DisableAGSLUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_disableAGSLUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_prog
        (Gc1InitState [(0, .ext (.ctx "DisableAGSLUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [236606866] ∧
        st.heap.invokedWrappers = [("DisableAGSLUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_prog
        (Gc1InitState [(0, .ext (.ctx "DisableAGSLUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [236606866] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "DisableAGSLUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DisableAGSLUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DisableAGSLUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [146749423] ∧
        st.heap.invokedWrappers = [("DisableAGSLUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DisableAGSLUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [146749423] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DisableAGSLUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "DisableAGSLUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DisableAGSLUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.DisableOpenGLUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_disableOpenGLUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_prog
        (Gc1InitState [(0, .ext (.ctx "DisableOpenGLUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [813379506] ∧
        st.heap.invokedWrappers = [("DisableOpenGLUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_prog
        (Gc1InitState [(0, .ext (.ctx "DisableOpenGLUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [813379506] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "DisableOpenGLUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DisableOpenGLUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DisableOpenGLUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3602545103] ∧
        st.heap.invokedWrappers = [("DisableOpenGLUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DisableOpenGLUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3602545103] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DisableOpenGLUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "DisableOpenGLUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DisableOpenGLUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.DoNotKeepProcessUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_doNotKeepProcessUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_prog
        (Gc1InitState [(0, .ext (.ctx "DoNotKeepProcessUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1132079608] ∧
        st.heap.invokedWrappers = [("DoNotKeepProcessUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_prog
        (Gc1InitState [(0, .ext (.ctx "DoNotKeepProcessUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1132079608] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "DoNotKeepProcessUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DoNotKeepProcessUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DoNotKeepProcessUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1270462665] ∧
        st.heap.invokedWrappers = [("DoNotKeepProcessUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "DoNotKeepProcessUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1270462665] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "DoNotKeepProcessUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("DoNotKeepProcessUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `__GENERATED__CALLABLES__Kt.EnableClipboardWatchingUi` (2 overloads +
    2 recomposition lambdas) on execute, skip, and recompose paths. -/
theorem genCallables_enableClipboardWatchingUi_equiv :
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_prog
        (Gc1InitState [(0, .ext (.ctx "EnableClipboardWatchingUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [1171077012] ∧
        st.heap.invokedWrappers = [("EnableClipboardWatchingUi", 0)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_prog
        (Gc1InitState [(0, .ext (.ctx "EnableClipboardWatchingUi")), (1, .ext .modifier), (2, .ext .composer), (3, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [1171077012] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_lambda_0_prog
        (Gc1InitState [(0, .ext (.ctx "EnableClipboardWatchingUi")), (1, .ext .modifier), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("EnableClipboardWatchingUi", 0)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "EnableClipboardWatchingUi")), (1, .ext .composer), (2, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3512708013] ∧
        st.heap.invokedWrappers = [("EnableClipboardWatchingUi", 1)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks0 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_1_prog
        (Gc1InitState [(0, .ext (.ctx "EnableClipboardWatchingUi")), (1, .ext .composer), (2, .i32 0)] ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.startedGroups = [3512708013] ∧
        st.heap.invokedWrappers = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes Gc1Hooks1 150 __GENERATED__CALLABLES__Kt_EnableClipboardWatchingUi_lambda_1_prog
        (Gc1InitState [(0, .ext (.ctx "EnableClipboardWatchingUi")), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedWrappers = [("EnableClipboardWatchingUi", 1)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
