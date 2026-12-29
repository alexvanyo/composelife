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
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    Wave 9F — `ComposableSingletons$ActionControlRowKt` Verification (44 progs)
      - `<init>` and `<clinit>` (2 progs)
      - 7 static action triples (Step, ClearSelection, Copy, Cut, Paste,
        CancelPaste, ApplyPaste): each triple has 3 lazy-cached singleton
        getters (`Function2`/`Function3`) + 3 lambda bodies (`Text`,
        `PlainTooltip`, `Icon`) = 42 progs.
    ============================================================================ -/

private def w9fsClsSingleton : String :=
  "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt"

private inductive W9FSIcon where
  | skipNext
  | cancel
  | contentCopy
  | contentCut
  | contentPaste
  | done
  deriving DecidableEq, Repr, Inhabited

private inductive W9FSStr where
  | step
  | clearSelection
  | copy
  | cut
  | paste
  | cancelPaste
  | applyPaste
  deriving DecidableEq, Repr, Inhabited

private inductive W9FSExt where
  | composer
  | tooltipScope
  | unitObj
  | iconsFilled
  | stringsObj
  | singletonInst
  | iconVec (icon : W9FSIcon)
  | paramStr (s : W9FSStr)
  | resStr (s : W9FSStr)
  | rawLam
  | compLam (key : UInt32) (tracked : Bool)
  | cachedLam (id : Nat)
  deriving DecidableEq, Repr, Inhabited

private abbrev W9FSVal := Jvm.JvmVal W9FSExt

private structure W9FSHeap where
  paramChanged : Bool := true
  inserting : Bool := false
  skippedGroups : Nat := 0
  textCalls : List W9FSStr := []
  plainTooltipCalls : List UInt32 := []
  iconCalls : List (W9FSIcon × W9FSStr) := []
  deriving DecidableEq, Repr, Inhabited

private abbrev W9FSState := Jvm.JvmState W9FSExt W9FSHeap

private def w9fsInitState (slots : List (Nat × W9FSVal))
    (hp : W9FSHeap := {}) (jh : Jvm.JvmHeap W9FSExt := {}) : W9FSState :=
  Jvm.initJvmState slots .null hp jh

private def w9fsBeqRefExt : W9FSExt → W9FSExt → Option Bool
  | a, b => some (a == b)

private def w9fsHooks0 : Jvm.JvmHooks W9FSExt W9FSHeap where
  beqExt := fun a b => a == b
  beqRefExt := w9fsBeqRefExt
  extDisjointFromHeap := fun _ => true
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  checkCast cls v :=
    match cls, v with
    | "kotlin/jvm/functions/Function2", .ext (.compLam _ _) => some v
    | "kotlin/jvm/functions/Function3", .ext (.compLam _ _) => some v
    | _, _ => none
  resolveStatic _st cls field _desc :=
    match cls with
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt" =>
      if field == "INSTANCE" then some (.ext .singletonInst) else some .null
    | "androidx/compose/material/icons/Icons$Filled" =>
      if field == "INSTANCE" then some (.ext .iconsFilled) else none
    | "com/alexvanyo/composelife/ui/app/resources/Strings" =>
      if field == "INSTANCE" then some (.ext .stringsObj) else none
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString" =>
      if field == "$stable" then some (.i32 0) else none
    | "kotlin/Unit" =>
      if field == "INSTANCE" then some (.ext .unitObj) else none
    | _ => none
  stepInvokeStatic st cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
        match method, st.stack with
        | "composableLambdaInstance", .ext .rawLam :: .i32 tr :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.compLam key (tr != 0)) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" =>
        match method, st.stack with
        | "getStep", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .step) :: rest })
        | "getClearSelection", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .clearSelection) :: rest })
        | "getCopy", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .copy) :: rest })
        | "getCut", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .cut) :: rest })
        | "getPaste", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .paste) :: rest })
        | "getCancelPaste", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .cancelPaste) :: rest })
        | "getApplyPaste", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .applyPaste) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
        match method, st.stack with
        | "parameterizedStringResource", .i32 _ :: .ext .composer :: .ext (.paramStr s) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.resStr s) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/SkipNextKt" =>
        match method, st.stack with
        | "getSkipNext", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .skipNext) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/CancelKt" =>
        match method, st.stack with
        | "getCancel", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .cancel) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/ContentCopyKt" =>
        match method, st.stack with
        | "getContentCopy", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .contentCopy) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/ContentCutKt" =>
        match method, st.stack with
        | "getContentCut", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .contentCut) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/ContentPasteKt" =>
        match method, st.stack with
        | "getContentPaste", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .contentPaste) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/DoneKt" =>
        match method, st.stack with
        | "getDone", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .done) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material3/TextKt" =>
        match method, st.stack with
        | "Text-Nvy7gAk",
          _ :: _ :: _ :: .ext .composer :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
          _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ext (.resStr s) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with textCalls := st.heap.textCalls ++ [s] } })
        | _, _ => .inr none
      | "androidx/compose/material3/TooltipKt" =>
        match method, st.stack with
        | "PlainTooltip-gv3ox5I",
          _ :: _ :: .ext .composer :: .ext (.compLam k _) :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
          .ext .tooltipScope :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with plainTooltipCalls := st.heap.plainTooltipCalls ++ [k] } })
        | _, _ => .inr none
      | "androidx/compose/material3/IconKt" =>
        match method, st.stack with
        | "Icon-ww6aTOc",
          _ :: _ :: .ext .composer :: _ :: _ :: .ext (.resStr s) :: .ext (.iconVec ic) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with iconCalls := st.heap.iconCalls ++ [(ic, s)] } })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "shouldExecute", .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext .rawLam)
    else .inr none

private def w9fsRunGetter (prog : List Jvm.JvmInstr) (recv : W9FSVal) (st : W9FSState)
    (rest : List W9FSVal) : Option W9FSState ⊕ Option W9FSVal :=
  match Jvm.runJvmResFast w9fsHooks0 20 prog 0 prog (w9fsInitState [(0, recv)] st.heap st.jvmHeap) with
  | some (retVal, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                         heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | none => .inr none

/-- Level-1 hooks: dispatch `<init>` and nested `getLambda$*` calls to the real lifted progs. -/
private def w9fsHooks1 : Jvm.JvmHooks W9FSExt W9FSHeap :=
  { w9fsHooks0 with
    stepInvokeSpecial := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt" =>
        match method, st.stack with
        | "<init>", obj :: rest =>
          match Jvm.runJvmResFast w9fsHooks0 15 ComposableSingletons_ActionControlRowKt_init_prog
              0 ComposableSingletons_ActionControlRowKt_init_prog
              (w9fsInitState [(0, obj)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        | _, _ => .inr none
      | _ => .inr none
    stepInvokeVirtual := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt" =>
        match method, st.stack with
        | "getLambda$1698779470$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda_1698779470_ComposeLife_ui_app_prog recv st rest
        | "getLambda$-1257695571$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda__1257695571_ComposeLife_ui_app_prog recv st rest
        | "getLambda$80796684$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda_80796684_ComposeLife_ui_app_prog recv st rest
        | "getLambda$1419288939$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda_1419288939_ComposeLife_ui_app_prog recv st rest
        | "getLambda$-1537186102$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda__1537186102_ComposeLife_ui_app_prog recv st rest
        | "getLambda$-198693847$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda__198693847_ComposeLife_ui_app_prog recv st rest
        | "getLambda$1139798408$ComposeLife_ui_app", recv :: rest =>
          w9fsRunGetter ComposableSingletons_ActionControlRowKt_getLambda_1139798408_ComposeLife_ui_app_prog recv st rest
        | _, _ => .inr none
      | _ => .inr none }

/-! ### 1. `<init>` and `<clinit>` (2 progs) -/

theorem actionControlRowSingletons_init_clinit_equiv :
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 15 ComposableSingletons_ActionControlRowKt_init_prog
        (w9fsInitState [(0, .heapRef 0)] {} { objects := #[.instance w9fsClsSingleton []] }) =
      some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 25 ComposableSingletons_ActionControlRowKt_clinit_prog
        (w9fsInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

/-! ### 2. Step action singletons (6 progs) -/

theorem actionControlRowSingletons_step_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1698779470_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 1698779470 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$1698779470" =
        some (.ext (.compLam 1698779470 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1698779470_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$1698779470")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_684113504_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 684113504 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$684113504" =
        some (.ext (.compLam 684113504 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_684113504_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$684113504")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__87070822_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 4207896474 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-87070822" =
        some (.ext (.compLam 4207896474 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__87070822_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-87070822")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_step_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda_1698779470__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.step] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda_684113504__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [1698779470] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__87070822__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.skipNext, .step)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

/-! ### 3. ClearSelection action singletons (6 progs) -/

theorem actionControlRowSingletons_clearSelection_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1257695571_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 3037271725 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-1257695571" =
        some (.ext (.compLam 3037271725 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1257695571_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-1257695571")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_2022605759_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 2022605759 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$2022605759" =
        some (.ext (.compLam 2022605759 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_2022605759_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$2022605759")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1251421433_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 1251421433 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$1251421433" =
        some (.ext (.compLam 1251421433 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1251421433_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$1251421433")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_clearSelection_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__1257695571__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.clearSelection] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda_2022605759__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [3037271725] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda_1251421433__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.cancel, .clearSelection)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

/-! ### 4. Copy action singletons (6 progs) -/

theorem actionControlRowSingletons_copy_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_80796684_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 80796684 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$80796684" =
        some (.ext (.compLam 80796684 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_80796684_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$80796684")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__933869282_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 3361098014 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-933869282" =
        some (.ext (.compLam 3361098014 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__933869282_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-933869282")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1705053608_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 2589913688 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-1705053608" =
        some (.ext (.compLam 2589913688 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1705053608_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-1705053608")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_copy_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda_80796684__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.copy] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda__933869282__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [80796684] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__1705053608__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.contentCopy, .copy)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

/-! ### 5. Cut action singletons (6 progs) -/

theorem actionControlRowSingletons_cut_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1419288939_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 1419288939 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$1419288939" =
        some (.ext (.compLam 1419288939 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1419288939_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$1419288939")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_404622973_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 404622973 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$404622973" =
        some (.ext (.compLam 404622973 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_404622973_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$404622973")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__366561353_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 3928405943 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-366561353" =
        some (.ext (.compLam 3928405943 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__366561353_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-366561353")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_cut_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda_1419288939__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.cut] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda_404622973__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [1419288939] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__366561353__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.contentCut, .cut)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

/-! ### 6. Paste action singletons (6 progs) -/

theorem actionControlRowSingletons_paste_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1537186102_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 2757781194 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-1537186102" =
        some (.ext (.compLam 2757781194 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1537186102_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-1537186102")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1743115228_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 1743115228 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$1743115228" =
        some (.ext (.compLam 1743115228 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1743115228_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$1743115228")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_971930902_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 971930902 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$971930902" =
        some (.ext (.compLam 971930902 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_971930902_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$971930902")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_paste_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__1537186102__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.paste] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda_1743115228__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [2757781194] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda_971930902__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.contentPaste, .paste)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

/-! ### 7. CancelPaste action singletons (6 progs) -/

theorem actionControlRowSingletons_cancelPaste_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__198693847_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 4096273449 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-198693847" =
        some (.ext (.compLam 4096273449 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__198693847_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-198693847")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1213359813_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 3081607483 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-1213359813" =
        some (.ext (.compLam 3081607483 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1213359813_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-1213359813")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1984544139_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 2310423157 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-1984544139" =
        some (.ext (.compLam 2310423157 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__1984544139_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-1984544139")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_cancelPaste_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__198693847__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.cancelPaste] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda__1213359813__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [4096273449] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__1984544139__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.cancel, .cancelPaste)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

/-! ### 8. ApplyPaste action singletons (6 progs) -/

theorem actionControlRowSingletons_applyPaste_getters_equiv (cacheId : Nat) :
    let warm (f : String) : Jvm.JvmHeap W9FSExt :=
      ({} : Jvm.JvmHeap W9FSExt).setStatic w9fsClsSingleton f (.ext (.cachedLam cacheId))
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1139798408_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 1139798408 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$1139798408" =
        some (.ext (.compLam 1139798408 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_1139798408_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$1139798408")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_125132442_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 125132442 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$125132442" =
        some (.ext (.compLam 125132442 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda_125132442_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$125132442")) =
      some (.ext (.cachedLam cacheId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__646051884_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)]) = some (.ext (.compLam 3648915412 false), endSt) ∧
      endSt.jvmHeap.getStatic? w9fsClsSingleton "lambda$-646051884" =
        some (.ext (.compLam 3648915412 false))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks0 20
        ComposableSingletons_ActionControlRowKt_getLambda__646051884_ComposeLife_ui_app_prog
        (w9fsInitState [(0, .ext .singletonInst)] {} (warm "lambda$-646051884")) =
      some (.ext (.cachedLam cacheId), endSt)) := by
  jvm_prove

theorem actionControlRowSingletons_applyPaste_lambdas_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FSHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda_1139798408__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [.applyPaste] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 100
        ComposableSingletons_ActionControlRowKt__get_lambda_125132442__lambda_0_prog
        (w9fsInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [1139798408] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fsHooks1 80
        ComposableSingletons_ActionControlRowKt__get_lambda__646051884__lambda_0_prog
        (w9fsInitState [(0, .ext .composer), (1, .i32 ch)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = (if active then [(.done, .applyPaste)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

end UiApp.KotlinJvmVerification
