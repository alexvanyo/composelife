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
import ComposeJvmSemantics
import ComposeLife.UiSettings.Contract
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-- Domain extension for `FullscreenSettingsPaneKt`.
    Each constructor carries an explicit object identity ID modeling reference-identity classes
    (`FullscreenSettingsDetailPane`, `FullscreenSettingsListPaneState`, `FullscreenSettingsDetailPaneState`)
    that inherit `Any.equals`; mutable snapshot-backed visibility flags live on `FullscreenUserHeap`. -/
inductive FullscreenUserExt where
  | detailPaneCtx (id : Nat)
  | listPaneState (id : Nat)
  | detailPaneState (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap storing mutable snapshot-backed `(showList, showDetail)` flags per `listPaneState` ID. -/
structure FullscreenUserHeap where
  listPaneFlags : List (Nat × Bool × Bool) := []
  deriving DecidableEq, Repr, Inhabited

abbrev FullscreenExt := ComposeExt FullscreenUserExt
abbrev FullscreenHeap := ComposeHeap FullscreenUserExt FullscreenUserHeap
abbrev FullscreenVal := Jvm.JvmVal FullscreenExt

def lookupListPaneFlags? (hp : FullscreenUserHeap) (id : Nat) : Option (Bool × Bool) :=
  (hp.listPaneFlags.find? (fun (k, _) => k == id)).map Prod.snd

private def fsLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.FullscreenSettingsPane$lambda$0:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def fsLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.FullscreenSettingsPane$lambda$1:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda execution inside a parent group. -/
def fsLambdaInitHeap (user : FullscreenUserHeap := {}) : FullscreenHeap :=
  { composer := Compose.startRestartGroup {} 0, user := user }

private def fspDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "endRestartGroup" | "isDetailVisible" | "isListVisible" | "isTraceInProgress" | "skipToGroupEnd" | "traceEventEnd" => some 0
  | "changed" | "changedInstance" | "startRestartGroup" | "updateChangedFlags" | "updateScope" => some 1
  | "checkNotNullParameter" | "shouldExecute" | "sourceInformation" => some 2
  | "traceEventStart" => some 4
  | "FullscreenSettingsDetailPane" | "rememberComposableLambda" => some 5
  | "FullscreenSettingsListPane" => some 7
  | "FullscreenSettingsPane" | "ListDetailPaneScaffold" => some 9
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 50
      | "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 130
      | "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 50
      | _ => none
    else none
  | _ => none

/-- Compositional hooks for `FullscreenSettingsPaneKt`: `runSlot` threads `(st.jvmHeap, st.heap)`
    and fails closed (`none`) on child failure; `recordRecompose` captures exact arguments. -/
def fullscreenHooks
    (runSlot : String → List FullscreenVal → Jvm.JvmHeap FullscreenExt → FullscreenHeap →
      Option (List UiNode × Jvm.JvmHeap FullscreenExt × FullscreenHeap)) :
    Jvm.JvmHooks FullscreenExt FullscreenHeap :=
  mkComposeHooks
    (userEqualsModeled := fun _ => true)
    (userRefEq? := fun a b =>
      match a, b with
      | .detailPaneCtx i1, .detailPaneCtx i2 => some (i1 == i2)
      | .listPaneState i1, .listPaneState i2 => some (i1 == i2)
      | .detailPaneState i1, .detailPaneState i2 => some (i1 == i2)
      | _, _ => some false)
    (descArity := fspDescArity)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isListVisible",
          [.ext (.user (.listPaneState id))] =>
        (lookupListPaneFlags? st.heap.user id).map fun (sl, _) =>
          (some (.i32 (if sl then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", "isDetailVisible",
          [.ext (.user (.listPaneState id))] =>
        (lookupListPaneFlags? st.heap.user id).map fun (_, sd) =>
          (some (.i32 (if sd then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt", "ListDetailPaneScaffold",
          [showListVal, showDetailVal, listLam, detailLam, onBackVal, modVal,
            .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 31) != 0 then none
        else
          match extractBool? showListVal, extractBool? showDetailVal,
              extractStr? onBackVal, extractDefaultedMods? dfltMask 32 modVal with
          | some sl, some sd, some ob, some ms =>
            let listRes? : Option (List UiNode × Jvm.JvmHeap FullscreenExt × FullscreenHeap) :=
              if sl then
                match listLam with
                | .ext (.composableLambda _ t capId _) =>
                  match getLambda? st.heap capId with
                  | some (_, caps) => runSlot t caps st.jvmHeap st.heap
                  | none => none
                | _ => none
              else some ([], st.jvmHeap, st.heap)
            match listRes? with
            | none => none
            | some (listNodes, jh1, hp1) =>
              let detailRes? : Option (List UiNode × Jvm.JvmHeap FullscreenExt × FullscreenHeap) :=
                if sd then
                  match detailLam with
                  | .ext (.composableLambda _ t capId _) =>
                    match getLambda? hp1 capId with
                    | some (_, caps) => runSlot t caps jh1 hp1
                    | none => none
                  | _ => none
                else some ([], jh1, hp1)
              match detailRes? with
              | none => none
              | some (detailNodes, jh2, hp2) =>
                let props :=
                  [ ("showList", if sl then "true" else "false"),
                    ("showDetail", if sd then "true" else "false"),
                    ("onBack", ob) ]
                let node := UiNode.custom "ListDetailPaneScaffold" props ms (listNodes ++ detailNodes)
                some (none, jh2, emitNode hp2 node)
          | _, _, _, _ => none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt", "FullscreenSettingsListPane",
          [.ext (.user (.listPaneState _)), setCatVal, onBackVal, modVal,
            .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 7) != 0 then none
        else
          match extractStr? setCatVal, extractStr? onBackVal, extractDefaultedMods? dfltMask 8 modVal with
          | some sc, some ob, some ms =>
            some (none, st.jvmHeap,
              emitNode st.heap (.custom "FullscreenSettingsListPane" [("setCat", sc), ("onBack", ob)] ms []))
          | _, _, _ => none
      | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt", "FullscreenSettingsDetailPane",
          [.ext (.user (.detailPaneCtx _)), .ext (.user (.detailPaneState _)), onBackVal, .ext .composer, .i32 _] =>
        match extractStr? onBackVal with
        | some ob =>
          some (none, st.jvmHeap,
            emitNode st.heap (.custom "FullscreenSettingsDetailPane" [("onBack", ob)] [] []))
        | none => none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt", "FullscreenSettingsPane", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- Base hooks for child slot lambdas and `updateScope` (fails closed on nested slot invocation). -/
def fullscreenBaseHooks : Jvm.JvmHooks FullscreenExt FullscreenHeap :=
  fullscreenHooks (fun _ _ _ _ => none)

/-- Real lifted execution of `listContent` (`lambda$0`) and `detailContent` (`lambda$1`),
    threading `(jh, hp)` and failing closed (`none`) on unknown target or execution failure. -/
def fullscreenExecSlot (target : String) (caps : List FullscreenVal)
    (jh : Jvm.JvmHeap FullscreenExt) (hp : FullscreenHeap) :
    Option (List UiNode × Jvm.JvmHeap FullscreenExt × FullscreenHeap) :=
  let innerHp : FullscreenHeap := { hp with frameStack := [], rootNodes := [] }
  let res? :=
    if target == fsLam0Sig then
      match caps with
      | [ls, setCat, onBack] =>
        Jvm.runJvmResFast fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_0_prog 0
          FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_0_prog
          (initComposeState [(0, ls), (1, setCat), (2, onBack), (3, .ext .composer), (4, .i32 0)] innerHp jh)
      | _ => none
    else if target == fsLam1Sig then
      match caps with
      | [ctx, ds, onBack] =>
        Jvm.runJvmResFast fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_1_prog 0
          FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_1_prog
          (initComposeState [(0, ctx), (1, ds), (2, onBack), (3, .ext .composer), (4, .i32 0)] innerHp jh)
      | _ => none
    else none
  match res? with
  | some (_, endSt) =>
    let hp' : FullscreenHeap :=
      { hp with
        composer := endSt.heap.composer
        lambdas := endSt.heap.lambdas
        nextLambdaId := endSt.heap.nextLambdaId }
    some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
  | none => none

theorem fullscreen_lam0_equiv (showList showDetail : Bool) :
    ∃ endSt,
      Jvm.runJvmRes fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.listPaneState 0))),
           (1, .ext (.lambda "setCat" 0)), (2, .ext (.lambda "onBack" 0)),
           (3, .ext .composer), (4, .i32 0)]
          (fsLambdaInitHeap { listPaneFlags := [(0, showList, showDetail)] })) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] []] := by
  cases showList <;> cases showDetail <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem fullscreen_lam1_equiv :
    ∃ endSt,
      Jvm.runJvmRes fullscreenBaseHooks 80 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.detailPaneCtx 0))), (1, .ext (.user (.detailPaneState 0))),
           (2, .ext (.lambda "onBack" 0)), (3, .ext .composer), (4, .i32 0)] (fsLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] []] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

def fsInitHeap (showList showDetail : Bool) : FullscreenHeap :=
  { user := { listPaneFlags := [(0, showList, showDetail)] } }

private def fsInitState (showList showDetail : Bool) (hp : FullscreenHeap := fsInitHeap showList showDetail)
    (jh : Jvm.JvmHeap FullscreenExt := {}) : Jvm.JvmState FullscreenExt FullscreenHeap :=
  initComposeState
    [(0, .ext (.user (.detailPaneCtx 0))), (1, .ext (.user (.listPaneState 0))),
     (2, .ext (.user (.detailPaneState 0))), (3, .ext (.lambda "onBack" 0)),
     (4, .ext (.lambda "setCat" 0)), (5, .ext (.modifier [])),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    hp jh

/-- UI Theorem 1: End-to-end `FullscreenSettingsPane` composes both lifted pane lambdas (threading JVM and Compose heaps)
    and renders `FullscreenSettingsListPane` iff `showList` and `FullscreenSettingsDetailPane` iff `showDetail`,
    forwarding `setCat` and `onBack`. -/
theorem fullscreenSettingsPane_endToEnd_equiv (showList showDetail : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
        (fsInitState showList showDetail) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "ListDetailPaneScaffold"
          [("showList", if showList then "true" else "false"),
           ("showDetail", if showDetail then "true" else "false"),
           ("onBack", "onBack")] []
          ((if showList then [.custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] []] else []) ++
           (if showDetail then [.custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] []] else []))] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases showList <;> cases showDetail <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private def fsRunTwoPassSkip (showList showDetail : Bool) :
    Option (FullscreenVal × FullscreenVal × Bool × List UiNode) :=
  let hooks := fullscreenHooks fullscreenExecSlot
  match Jvm.runJvmResFast hooks 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog 0
      FullscreenSettingsPaneKt_FullscreenSettingsPane_prog (fsInitState showList showDetail) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast hooks 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog 0
        FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
        (fsInitState showList showDetail (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- UI Theorem 1b: Slot-table recomposition skipping soundness for `FullscreenSettingsPane`. -/
theorem fullscreenSettingsPane_skipping_soundness (showList showDetail : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
        (fsInitState showList showDetail) = some (.unit, st1) ∧
      Jvm.runJvmRes (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
        (fsInitState showList showDetail (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : fsRunTwoPassSkip showList showDetail = some (.unit, .unit, true, []) := by
    cases showList <;> cases showDetail <;> rfl
  unfold fsRunTwoPassSkip at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog 0
      FullscreenSettingsPaneKt_FullscreenSettingsPane_prog (fsInitState showList showDetail) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog 0
          FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
          (fsInitState showList showDetail (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk, hn⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk, hn⟩

/-- UI Theorem 2: `updateScope` lambda (`lambda$2`) re-invokes `FullscreenSettingsPane` forwarding exact
    parameters, `updateChangedFlags(changed ||| 1)`, and `$default`. -/
theorem fullscreenSettingsPane_recompose_equiv (showList showDetail : Bool) (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes fullscreenBaseHooks 30 FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_2_prog
        (initComposeState
          [(0, .ext (.user (.detailPaneCtx 0))), (1, .ext (.user (.listPaneState 0))),
           (2, .ext (.user (.detailPaneState 0))), (3, .ext (.lambda "onBack" 0)),
           (4, .ext (.lambda "setCat" 0)), (5, .ext (.modifier [])),
           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer)]
          (fsInitHeap showList showDetail)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.detailPaneCtx 0)), .ext (.user (.listPaneState 0)),
          .ext (.user (.detailPaneState 0)), .ext (.lambda "onBack" 0), .ext (.lambda "setCat" 0),
          .ext (.modifier []), .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)),
          .i32 defMask]] :=
  ⟨_, rfl, rfl, rfl⟩

def fsContractInvokePane (showList isDetailPane : Bool) :
    Option (FullscreenVal × Jvm.JvmHeap FullscreenExt × FullscreenHeap) :=
  (Jvm.runJvmRes (fullscreenHooks fullscreenExecSlot) 300 FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
    (fsInitState showList isDetailPane)).map fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

/-- Discharges `FullscreenSettingsPaneCalleeContract` against compiled `FullscreenSettingsPane` bytecode. -/
theorem fullscreenSettingsPane_satisfies_contract :
    ComposeLife.UiSettings.Contract.FullscreenSettingsPaneCalleeContract
      (fun (hp : FullscreenHeap) => hp.rootNodes)
      (fun (hp : FullscreenHeap) => hp.updateScopeLambda.isSome)
      fsContractInvokePane := by
  intro showList isDetailPane
  rcases fullscreenSettingsPane_endToEnd_equiv showList isDetailPane with ⟨endSt, hrun, hnodes, hupd⟩
  exact ⟨endSt.jvmHeap, endSt.heap, by simp [fsContractInvokePane, hrun], hnodes, hupd⟩

end UiSettings.KotlinJvmVerification
