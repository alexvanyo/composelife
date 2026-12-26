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
import SceneStrategiesJvmSemantics
import KotlinJvmBytecode
import ComposeLife.UiMobile.Contract
import models.SceneStrategiesModel
import theorems.SceneStrategiesModelTheorems
import proofs.KotlinJvmEquiv.DialogSceneStrategy

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SceneStrategiesModel
open UiMobile.SceneStrategiesJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Target Lambda Signatures for `ListDetailPaneScene` & `ComposableSingletons` -/

def csLdLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailSceneStrategyKt._get_lambda__1588483373_$lambda$0:(Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def ldsLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene.content$lambda$0:(Lcom/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def ldsLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene.content$lambda$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def ldsLam01Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene.content$lambda$0$1:(Lcom/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def ldsLam0100Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene.content$lambda$0$1$0$0:(Landroidx/navigation3/runtime/NavEntry;)Ljava/lang/Object;"

/-- Post-`<clinit>` static fields of `ComposableSingletons$ListDetailSceneStrategyKt`
    (Compose 1.14 initializes `INSTANCE` eagerly and `lambda$-1588483373` lazily). -/
def singletonListDetailClinitStatics : List (String × String × SceneVal) :=
  [ (composableSingletonsListDetailClassName, "INSTANCE",
      .ext (.user .composableSingletonsListDetail)) ]

/-- Pre-lazy-init static fields of `ComposableSingletons$ListDetailSceneStrategyKt`. -/
def singletonListDetailLazyStatics : List (String × String × SceneVal) :=
  [ (composableSingletonsListDetailClassName, "lambda$-1588483373", .null),
    (composableSingletonsListDetailClassName, "INSTANCE",
      .ext (.user .composableSingletonsListDetail)) ]

/-- Post-lazy-init cached static fields of `ComposableSingletons$ListDetailSceneStrategyKt`. -/
def singletonListDetailStatics : List (String × String × SceneVal) :=
  [ (composableSingletonsListDetailClassName, "lambda$-1588483373",
      .ext (.composableLambda 2706483923 csLdLamSig 0 3)),
    (composableSingletonsListDetailClassName, "INSTANCE",
      .ext (.user .composableSingletonsListDetail)) ]

/-- Active-group `SceneHeap` with the `<clinit>`-registered singleton lambda at capture id `0`. -/
def listDetailLambdaInitHeap : SceneHeap :=
  { composer := Compose.startRestartGroup {} 0
    lambdas := [(0, (csLdLamSig, []))]
    nextLambdaId := 1
    user := () }

/-! ### Layered Fail-Closed Hooks Delegating to Real Lifted Bytecode -/

/-- Layer 0: leaf hooks for `ComposableSingletons`, `ListDetailPaneScene`, and `ListDetailSceneStrategy`. -/
def listDetailBaseHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity {}

/-- Layer 1: hooks for `ListDetailPaneScene.copy` and `ListDetailSceneStrategy.calculateScene`,
    executing real lifted `ListDetailPaneScene.<init>`. -/
def listDetailCopyHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { runListDetailPaneSceneInit := fun addr k le de prev ob jh hp =>
        let st0 := initComposeState
          [(0, .heapRef addr), (1, k), (2, le), (3, de), (4, prev), (5, ob)] hp jh
        match Jvm.runJvmResFast listDetailBaseHooks 60 ListDetailPaneScene_init_prog 0
            ListDetailPaneScene_init_prog st0 with
        | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
        | none => none }

/-- Layer 2: hooks for `ListDetailPaneScene.copy$default`, executing real lifted `ListDetailPaneScene.copy`. -/
def listDetailDefaultCopyHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { runListDetailPaneSceneCopy := fun recv k le de prev ob jh hp =>
        let st0 := initComposeState
          [(0, recv), (1, k), (2, le), (3, de), (4, prev), (5, ob)] hp jh
        match Jvm.runJvmResFast listDetailCopyHooks 50 ListDetailPaneScene_copy_prog 0
            ListDetailPaneScene_copy_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap, endSt.heap)
        | none => none }

/-- Layer C1: hooks for `ListDetailPaneScene.content$lambda$0$1`, executing real lifted
    `ComposableSingletons.getLambda$-1588483373`, `content$lambda$0$1$0$0` (contentKey), and
    `ComposableSingletons.lambda$-1588483373$lambda$0` (detail content). -/
def listDetailContentL1Hooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { runGetSingletonLambda := fun jh hp =>
        let st0 := initComposeState [] hp { jh with statics := singletonListDetailStatics }
        match Jvm.runJvmResFast listDetailBaseHooks 10
            ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog 0
            ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog st0 with
        | some (ret, endSt) => some (ret, jh, endSt.heap)
        | none => none
      runContentKeyLambda := fun target caps entryVal jh hp =>
        if target == ldsLam0100Sig && caps.isEmpty then
          let st0 := initComposeState [(0, entryVal)] hp jh
          match Jvm.runJvmResFast listDetailBaseHooks 20 ListDetailPaneScene_content_lambda_0_1_0_0_prog 0
              ListDetailPaneScene_content_lambda_0_1_0_0_prog st0 with
          | some (ret, endSt) => some (ret, endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      invokeComposable := fun target caps extraArgs jh hp =>
        if target == csLdLamSig && caps.isEmpty then
          match extraArgs with
          | [entryVal, comp, .i32 chg] =>
            let st0 := initComposeState [(0, entryVal), (1, comp), (2, .i32 chg)] hp jh
            match Jvm.runJvmResFast listDetailBaseHooks 80
                ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog 0
                ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _ => none
        else none }

/-- Layer C0: hooks for `ListDetailPaneScene.content$lambda$0`, executing real lifted
    `content$lambda$0$0` (list pane) and `content$lambda$0$1` (detail pane with `AnimatedContent`). -/
def listDetailContentL0Hooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { invokeComposable := fun target caps extraArgs jh hp =>
        if target == ldsLam00Sig then
          match caps, extraArgs with
          | [selfVal], [comp, .i32 chg] =>
            let st0 := initComposeState [(0, selfVal), (1, comp), (2, .i32 chg)] hp jh
            match Jvm.runJvmResFast listDetailBaseHooks 60 ListDetailPaneScene_content_lambda_0_0_prog 0
                ListDetailPaneScene_content_lambda_0_0_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _, _ => none
        else if target == ldsLam01Sig then
          match caps, extraArgs with
          | [selfVal], [comp, .i32 chg] =>
            let st0 := initComposeState [(0, selfVal), (1, comp), (2, .i32 chg)] hp jh
            match Jvm.runJvmResFast listDetailContentL1Hooks 140 ListDetailPaneScene_content_lambda_0_1_prog 0
                ListDetailPaneScene_content_lambda_0_1_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _, _ => none
        else none }

/-! ### 1. `ComposableSingletons$ListDetailSceneStrategyKt` (4 `*_prog`s) -/

theorem composableSingletons_listDetail_equiv (detailEntry : NavEntryModel) :
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 10 ComposableSingletons_ListDetailSceneStrategyKt_init_prog
        (initComposeState [(0, .ext (.user .composableSingletonsListDetail))]) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 30 ComposableSingletons_ListDetailSceneStrategyKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.statics = singletonListDetailClinitStatics) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 20
        ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog
        (initComposeState [] default { objects := #[], statics := singletonListDetailLazyStatics }) =
        some (.ext (.composableLambda 2706483923 csLdLamSig 0 3), endSt) ∧
      endSt.jvmHeap.statics = singletonListDetailStatics) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 10
        ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog
        (initComposeState [] default { objects := #[], statics := singletonListDetailStatics }) =
        some (.ext (.composableLambda 2706483923 csLdLamSig 0 3), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 80
        ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog
        (initComposeState [(0, .ext (.user (.navEntry detailEntry))), (1, .ext .composer), (2, .i32 0)]
          sceneLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = detailEntry.contentUi) := by
  exact ⟨
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.jvmHeap.statics) _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.jvmHeap.statics) _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl⟩

/-! ### 2. `ListDetailPaneScene` Constructor, Accessors, Data-Class Methods & Content (24 `*_prog`s) -/

theorem listDetailPaneScene_init_equiv (s : ListDetailPaneSceneModel) :
    let (addr, jh0) := allocUninitListDetailPaneScene {}
    ∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 60 ListDetailPaneScene_init_prog
        (initComposeState
          [(0, .heapRef addr), (1, .str s.key), (2, .ext (.user (.navEntry s.listEntry))),
           (3, .ext (.user (.navEntry s.detailEntry))), (4, .ext (.user (.entryList s.previousEntries))),
           (5, .ext (.user (.onBackFn s.onBackButtonPressed)))]
          default jh0) = some (.unit, endSt) ∧
      readListDetailPaneScene? endSt.jvmHeap addr = some (s, s.entries) := by
  dsimp only
  exact exists_runJvmRes_of_map listDetailBaseHooks 60 ListDetailPaneScene_init_prog _
    (fun (st : Jvm.JvmState SceneExt SceneHeap) => readListDetailPaneScene? st.jvmHeap 0)
    .unit (some (s, s.entries)) rfl rfl

theorem listDetailPaneScene_accessors_equiv (s : ListDetailPaneSceneModel) :
    let contentLam : SceneVal := .ext (.composableLambda 257744549 ldsLam0Sig 0 2)
    let (addr, jh) := allocListDetailPaneScene {} s contentLam
    let st := initComposeState [(0, .heapRef addr)] default jh
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getKey_prog st =
      some (.str s.key, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getListEntry_prog st =
      some (.ext (.user (.navEntry s.listEntry)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getDetailEntry_prog st =
      some (.ext (.user (.navEntry s.detailEntry)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getPreviousEntries_prog st =
      some (.ext (.user (.entryList s.previousEntries)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getOnBackButtonPressed_prog st =
      some (.ext (.user (.onBackFn s.onBackButtonPressed)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getEntries_prog st =
      some (.ext (.user (.entryList s.entries)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getContent_prog st =
      some (contentLam, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_component1_prog st =
      some (.str s.component1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_component2_prog st =
      some (.ext (.user (.navEntry s.component2)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_component3_prog st =
      some (.ext (.user (.navEntry s.component3)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_component4_prog st =
      some (.ext (.user (.entryList s.component4)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_component5_prog st =
      some (.ext (.user (.onBackFn s.component5)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_getMetadata_prog st =
      some (.ext (.user (.metadataMap "empty")), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 10 ListDetailPaneScene_clinit_prog
      (initComposeState []) = some (.unit, endSt)) := by
  dsimp only
  exact ⟨
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl⟩

theorem listDetailPaneScene_toString_hashCode_equiv (s : ListDetailPaneSceneModel) :
    let (addr, jh) := allocListDetailPaneScene {} s
    let st := initComposeState [(0, .heapRef addr)] default jh
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 25 ListDetailPaneScene_toString_prog st =
      some (.str (s.toStringWith id sceneFormatEntry sceneFormatEntries sceneFormatOnBack), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listDetailBaseHooks 40 ListDetailPaneScene_hashCode_prog st =
      some (.i32 (s.hashCodeWith sceneHashString sceneHashEntry sceneHashEntries sceneHashOnBack), endSt)) := by
  dsimp only
  refine ⟨exists_runJvmRes_val _ _ _ _ _ rfl ?_, exists_runJvmRes_val _ _ _ _ _ rfl rfl⟩
  have hStr :
      "ListDetailPaneScene(key=" ++ (s.key ++ (", listEntry=" ++
        (sceneFormatEntry s.listEntry ++ (", detailEntry=" ++
          (sceneFormatEntry s.detailEntry ++ (", previousEntries=" ++
            (sceneFormatEntries s.previousEntries ++ (", onBackButtonPressed=" ++
              (sceneFormatOnBack s.onBackButtonPressed ++ ")"))))))))) =
      s.toStringWith id sceneFormatEntry sceneFormatEntries sceneFormatOnBack := by
    simp only [ListDetailPaneSceneModel.toStringWith, toString, id, String.append_assoc]
    have h1 : ", detailEntry=" = ", " ++ "detailEntry=" := rfl
    have h2 : ", onBackButtonPressed=" = ", " ++ "onBackButtonPressed=" := rfl
    rw [h1, h2, String.append_assoc, String.append_assoc]
  rw [← hStr]
  rfl

theorem listDetailPaneScene_copy_equiv
    (s : ListDetailPaneSceneModel) (newKey : String) (newList newDetail : NavEntryModel)
    (newPrev : List NavEntryModel) (newOnBack : String) :
    let (addr, jh) := allocListDetailPaneScene {} s
    let expected := s.copy newKey newList newDetail newPrev newOnBack
    ∃ newAddr endSt,
      Jvm.runJvmRes listDetailCopyHooks 50 ListDetailPaneScene_copy_prog
        (initComposeState
          [(0, .heapRef addr), (1, .str newKey), (2, .ext (.user (.navEntry newList))),
           (3, .ext (.user (.navEntry newDetail))), (4, .ext (.user (.entryList newPrev))),
           (5, .ext (.user (.onBackFn newOnBack)))]
          default jh) = some (.heapRef newAddr, endSt) ∧
      readListDetailPaneScene? endSt.jvmHeap newAddr = some (expected, expected.entries) := by
  dsimp only
  let exp := s.copy newKey newList newDetail newPrev newOnBack
  exact ⟨1, exists_runJvmRes_of_map listDetailCopyHooks 50 ListDetailPaneScene_copy_prog _
    (fun (st : Jvm.JvmState SceneExt SceneHeap) => readListDetailPaneScene? st.jvmHeap 1)
    (.heapRef 1) (some (exp, exp.entries)) rfl rfl⟩

/-- Flat local-variable table for `ListDetailPaneScene.copy$default` slots `0..6`. -/
private def ldsCopyDefaultLocals
    (k : String) (le de : NavEntryModel) (prev : List NavEntryModel) (ob : String)
    (mask : UInt32) (rest : Nat → SceneVal) : Nat → SceneVal
  | 0 => .heapRef 0
  | 1 => .str k
  | 2 => .ext (.user (.navEntry le))
  | 3 => .ext (.user (.navEntry de))
  | 4 => .ext (.user (.entryList prev))
  | 5 => .ext (.user (.onBackFn ob))
  | 6 => .i32 mask
  | n => rest n

theorem listDetailPaneScene_copyDefault_equiv
    (s : ListDetailPaneSceneModel) (newKey : String) (newList newDetail : NavEntryModel)
    (newPrev : List NavEntryModel) (newOnBack : String) (mask : UInt32) :
    let (addr, jh) := allocListDetailPaneScene {} s
    let expected := s.copyDefault newKey newList newDetail newPrev newOnBack mask
    ∃ newAddr endSt,
      Jvm.runJvmRes listDetailDefaultCopyHooks 80 ListDetailPaneScene_copy_default_prog
        (initComposeState
          [(0, .heapRef addr), (1, .str newKey), (2, .ext (.user (.navEntry newList))),
           (3, .ext (.user (.navEntry newDetail))), (4, .ext (.user (.entryList newPrev))),
           (5, .ext (.user (.onBackFn newOnBack))), (6, .i32 mask), (7, .null)]
          default jh) = some (.heapRef newAddr, endSt) ∧
      readListDetailPaneScene? endSt.jvmHeap newAddr = some (expected, expected.entries) := by
  dsimp only
  let exp := s.copyDefault newKey newList newDetail newPrev newOnBack mask
  let jh := (allocListDetailPaneScene {} s).2
  let st0 : Jvm.JvmState SceneExt SceneHeap := initComposeState
    [(0, .heapRef 0), (1, .str newKey), (2, .ext (.user (.navEntry newList))),
     (3, .ext (.user (.navEntry newDetail))), (4, .ext (.user (.entryList newPrev))),
     (5, .ext (.user (.onBackFn newOnBack))), (6, .i32 mask), (7, .null)]
    (default : SceneHeap) jh
  refine ⟨1, exists_runJvmRes_of_map listDetailDefaultCopyHooks 80 ListDetailPaneScene_copy_default_prog st0
    (fun (st : Jvm.JvmState SceneExt SceneHeap) => readListDetailPaneScene? st.jvmHeap 1)
    (.heapRef 1) (some (exp, exp.entries)) rfl ?_⟩
  -- Step each of the 5 bitmask checks cleanly via `stepSceneUntil` + `runJvmResFast_ifeq_i32`.
  have hInitLocs : st0.locals = ldsCopyDefaultLocals newKey newList newDetail newPrev newOnBack mask st0.locals := by
    funext n; match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => rfl
  let k1 := if (mask &&& 1) != 0 then s.key else newKey
  let l1 := if (mask &&& 2) != 0 then s.listEntry else newList
  let d1 := if (mask &&& 4) != 0 then s.detailEntry else newDetail
  let p1 := if (mask &&& 8) != 0 then s.previousEntries else newPrev
  let o1 := if (mask &&& 16) != 0 then s.onBackButtonPressed else newOnBack
  have h0To7 : ∃ f7, f7 ≥ 73 ∧
      Jvm.runJvmResFast listDetailDefaultCopyHooks 80 ListDetailPaneScene_copy_default_prog
        0 ListDetailPaneScene_copy_default_prog st0 =
      Jvm.runJvmResFast listDetailDefaultCopyHooks f7 ListDetailPaneScene_copy_default_prog
        7 (ListDetailPaneScene_copy_default_prog.drop 7)
        ⟨7, [], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ := by
    have hTo3 : Jvm.runJvmResFast listDetailDefaultCopyHooks 80 ListDetailPaneScene_copy_default_prog
        0 ListDetailPaneScene_copy_default_prog st0 =
        Jvm.runJvmResFast listDetailDefaultCopyHooks 77 ListDetailPaneScene_copy_default_prog
        3 (ListDetailPaneScene_copy_default_prog.drop 3)
        ⟨3, [.i32 (mask &&& 1)], ldsCopyDefaultLocals newKey newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ := by
      have hs : stepSceneUntil listDetailDefaultCopyHooks 3 80 ListDetailPaneScene_copy_default_prog
          0 ListDetailPaneScene_copy_default_prog st0 =
          some (77, ListDetailPaneScene_copy_default_prog.drop 3, ⟨3, [.i32 (mask &&& 1)], st0.locals, jh, default⟩) := rfl
      rw [hInitLocs] at hs
      exact runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 3 _ _ _ _ _ _ _ _ hs
    have hIf3 := runJvmResFast_ifeq_i32 listDetailDefaultCopyHooks 76 3 7
      ListDetailPaneScene_copy_default_prog (ListDetailPaneScene_copy_default_prog.drop 3)
      (ListDetailPaneScene_copy_default_prog.drop 4) (mask &&& 1) []
      (ldsCopyDefaultLocals newKey newList newDetail newPrev newOnBack mask st0.locals) jh default rfl rfl
    cases hm : ((mask &&& 1) == 0) with
    | true =>
      refine ⟨76, by omega, ?_⟩
      rw [hTo3, hIf3]; simp only [hm, ↓reduceIte, k1, bne, Bool.not_true, Bool.false_eq_true]
    | false =>
      refine ⟨73, by omega, ?_⟩
      rw [hTo3, hIf3]; simp only [hm, Bool.false_eq_true, ↓reduceIte, k1, bne, Bool.not_false]
      have hUpd : Jvm.setLocal (ldsCopyDefaultLocals newKey newList newDetail newPrev newOnBack mask st0.locals)
          1 (.str s.key) = ldsCopyDefaultLocals s.key newList newDetail newPrev newOnBack mask st0.locals := by
        funext n; match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => rfl
      have h4To7 : stepSceneUntil listDetailDefaultCopyHooks 7 76 ListDetailPaneScene_copy_default_prog
          4 (ListDetailPaneScene_copy_default_prog.drop 4)
          ⟨4, [], ldsCopyDefaultLocals newKey newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
          some (73, ListDetailPaneScene_copy_default_prog.drop 7,
            ⟨7, [], Jvm.setLocal (ldsCopyDefaultLocals newKey newList newDetail newPrev newOnBack mask st0.locals)
              1 (.str s.key), jh, default⟩) := rfl
      rw [hUpd] at h4To7
      exact runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 7 _ _ _ _ _ _ _ _ h4To7
  have h7To14 : ∀ f7, f7 ≥ 70 → ∃ f14, f14 ≥ f7 - 7 ∧
      Jvm.runJvmResFast listDetailDefaultCopyHooks f7 ListDetailPaneScene_copy_default_prog
        7 (ListDetailPaneScene_copy_default_prog.drop 7)
        ⟨7, [], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
      Jvm.runJvmResFast listDetailDefaultCopyHooks f14 ListDetailPaneScene_copy_default_prog
        14 (ListDetailPaneScene_copy_default_prog.drop 14)
        ⟨14, [], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩ := by
    intro f7 hf7
    obtain ⟨g, rfl⟩ : ∃ g, f7 = g + 10 := ⟨f7 - 10, by omega⟩
    have hTo10 : Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 10) ListDetailPaneScene_copy_default_prog
        7 (ListDetailPaneScene_copy_default_prog.drop 7)
        ⟨7, [], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
        Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 7) ListDetailPaneScene_copy_default_prog
        10 (ListDetailPaneScene_copy_default_prog.drop 10)
        ⟨10, [.i32 (mask &&& 2)], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ :=
      runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 10 _ _ _ _ _ _ _ _
        (stepSceneUntil_add_fuel listDetailDefaultCopyHooks 10 10 g _ _ _ _ _ _ _ (rfl :
          stepSceneUntil listDetailDefaultCopyHooks 10 10 ListDetailPaneScene_copy_default_prog
            7 (ListDetailPaneScene_copy_default_prog.drop 7)
            ⟨7, [], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
            some (7, ListDetailPaneScene_copy_default_prog.drop 10,
              ⟨10, [.i32 (mask &&& 2)], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩)))
    have hIf10 := runJvmResFast_ifeq_i32 listDetailDefaultCopyHooks (g + 6) 10 14
      ListDetailPaneScene_copy_default_prog (ListDetailPaneScene_copy_default_prog.drop 10)
      (ListDetailPaneScene_copy_default_prog.drop 11) (mask &&& 2) []
      (ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals) jh default rfl rfl
    cases hm : ((mask &&& 2) == 0) with
    | true =>
      refine ⟨g + 6, by omega, ?_⟩
      rw [hTo10, show g + 7 = (g + 6) + 1 from by omega, hIf10]
      simp only [hm, ↓reduceIte, l1, bne, Bool.not_true, Bool.false_eq_true]
    | false =>
      refine ⟨g + 3, by omega, ?_⟩
      rw [hTo10, show g + 7 = (g + 6) + 1 from by omega, hIf10]
      simp only [hm, Bool.false_eq_true, ↓reduceIte, l1, bne, Bool.not_false]
      have hUpd : Jvm.setLocal (ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals)
          2 (.ext (.user (.navEntry s.listEntry))) = ldsCopyDefaultLocals k1 s.listEntry newDetail newPrev newOnBack mask st0.locals := by
        funext n; match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => rfl
      have hStep := stepSceneUntil_add_fuel listDetailDefaultCopyHooks 14 6 g _ _ _ _ _ _ _ (rfl :
        stepSceneUntil listDetailDefaultCopyHooks 14 6 ListDetailPaneScene_copy_default_prog
          11 (ListDetailPaneScene_copy_default_prog.drop 11)
          ⟨11, [], ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
          some (3, ListDetailPaneScene_copy_default_prog.drop 14,
            ⟨14, [], Jvm.setLocal (ldsCopyDefaultLocals k1 newList newDetail newPrev newOnBack mask st0.locals)
              2 (.ext (.user (.navEntry s.listEntry))), jh, default⟩))
      rw [hUpd] at hStep
      exact runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 14 _ _ _ _ _ _ _ _ hStep
  have h14To21 : ∀ f14, f14 ≥ 55 → ∃ f21, f21 ≥ f14 - 7 ∧
      Jvm.runJvmResFast listDetailDefaultCopyHooks f14 ListDetailPaneScene_copy_default_prog
        14 (ListDetailPaneScene_copy_default_prog.drop 14)
        ⟨14, [], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
      Jvm.runJvmResFast listDetailDefaultCopyHooks f21 ListDetailPaneScene_copy_default_prog
        21 (ListDetailPaneScene_copy_default_prog.drop 21)
        ⟨21, [], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩ := by
    intro f14 hf14
    obtain ⟨g, rfl⟩ : ∃ g, f14 = g + 10 := ⟨f14 - 10, by omega⟩
    have hTo17 : Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 10) ListDetailPaneScene_copy_default_prog
        14 (ListDetailPaneScene_copy_default_prog.drop 14)
        ⟨14, [], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
        Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 7) ListDetailPaneScene_copy_default_prog
        17 (ListDetailPaneScene_copy_default_prog.drop 17)
        ⟨17, [.i32 (mask &&& 4)], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩ :=
      runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 17 _ _ _ _ _ _ _ _
        (stepSceneUntil_add_fuel listDetailDefaultCopyHooks 17 10 g _ _ _ _ _ _ _ (rfl :
          stepSceneUntil listDetailDefaultCopyHooks 17 10 ListDetailPaneScene_copy_default_prog
            14 (ListDetailPaneScene_copy_default_prog.drop 14)
            ⟨14, [], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
            some (7, ListDetailPaneScene_copy_default_prog.drop 17,
              ⟨17, [.i32 (mask &&& 4)], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩)))
    have hIf17 := runJvmResFast_ifeq_i32 listDetailDefaultCopyHooks (g + 6) 17 21
      ListDetailPaneScene_copy_default_prog (ListDetailPaneScene_copy_default_prog.drop 17)
      (ListDetailPaneScene_copy_default_prog.drop 18) (mask &&& 4) []
      (ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals) jh default rfl rfl
    cases hm : ((mask &&& 4) == 0) with
    | true =>
      refine ⟨g + 6, by omega, ?_⟩
      rw [hTo17, show g + 7 = (g + 6) + 1 from by omega, hIf17]
      simp only [hm, ↓reduceIte, d1, bne, Bool.not_true, Bool.false_eq_true]
    | false =>
      refine ⟨g + 3, by omega, ?_⟩
      rw [hTo17, show g + 7 = (g + 6) + 1 from by omega, hIf17]
      simp only [hm, Bool.false_eq_true, ↓reduceIte, d1, bne, Bool.not_false]
      have hUpd : Jvm.setLocal (ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals)
          3 (.ext (.user (.navEntry s.detailEntry))) = ldsCopyDefaultLocals k1 l1 s.detailEntry newPrev newOnBack mask st0.locals := by
        funext n; match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => rfl
      have hStep := stepSceneUntil_add_fuel listDetailDefaultCopyHooks 21 6 g _ _ _ _ _ _ _ (rfl :
        stepSceneUntil listDetailDefaultCopyHooks 21 6 ListDetailPaneScene_copy_default_prog
          18 (ListDetailPaneScene_copy_default_prog.drop 18)
          ⟨18, [], ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals, jh, default⟩ =
          some (3, ListDetailPaneScene_copy_default_prog.drop 21,
            ⟨21, [], Jvm.setLocal (ldsCopyDefaultLocals k1 l1 newDetail newPrev newOnBack mask st0.locals)
              3 (.ext (.user (.navEntry s.detailEntry))), jh, default⟩))
      rw [hUpd] at hStep
      exact runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 21 _ _ _ _ _ _ _ _ hStep
  have h21To28 : ∀ f21, f21 ≥ 40 → ∃ f28, f28 ≥ f21 - 7 ∧
      Jvm.runJvmResFast listDetailDefaultCopyHooks f21 ListDetailPaneScene_copy_default_prog
        21 (ListDetailPaneScene_copy_default_prog.drop 21)
        ⟨21, [], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩ =
      Jvm.runJvmResFast listDetailDefaultCopyHooks f28 ListDetailPaneScene_copy_default_prog
        28 (ListDetailPaneScene_copy_default_prog.drop 28)
        ⟨28, [], ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals, jh, default⟩ := by
    intro f21 hf21
    obtain ⟨g, rfl⟩ : ∃ g, f21 = g + 10 := ⟨f21 - 10, by omega⟩
    have hTo24 : Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 10) ListDetailPaneScene_copy_default_prog
        21 (ListDetailPaneScene_copy_default_prog.drop 21)
        ⟨21, [], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩ =
        Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 7) ListDetailPaneScene_copy_default_prog
        24 (ListDetailPaneScene_copy_default_prog.drop 24)
        ⟨24, [.i32 (mask &&& 8)], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩ :=
      runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 24 _ _ _ _ _ _ _ _
        (stepSceneUntil_add_fuel listDetailDefaultCopyHooks 24 10 g _ _ _ _ _ _ _ (rfl :
          stepSceneUntil listDetailDefaultCopyHooks 24 10 ListDetailPaneScene_copy_default_prog
            21 (ListDetailPaneScene_copy_default_prog.drop 21)
            ⟨21, [], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩ =
            some (7, ListDetailPaneScene_copy_default_prog.drop 24,
              ⟨24, [.i32 (mask &&& 8)], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩)))
    have hIf24 := runJvmResFast_ifeq_i32 listDetailDefaultCopyHooks (g + 6) 24 28
      ListDetailPaneScene_copy_default_prog (ListDetailPaneScene_copy_default_prog.drop 24)
      (ListDetailPaneScene_copy_default_prog.drop 25) (mask &&& 8) []
      (ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals) jh default rfl rfl
    cases hm : ((mask &&& 8) == 0) with
    | true =>
      refine ⟨g + 6, by omega, ?_⟩
      rw [hTo24, show g + 7 = (g + 6) + 1 from by omega, hIf24]
      simp only [hm, ↓reduceIte, p1, bne, Bool.not_true, Bool.false_eq_true]
    | false =>
      refine ⟨g + 3, by omega, ?_⟩
      rw [hTo24, show g + 7 = (g + 6) + 1 from by omega, hIf24]
      simp only [hm, Bool.false_eq_true, ↓reduceIte, p1, bne, Bool.not_false]
      have hUpd : Jvm.setLocal (ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals)
          4 (.ext (.user (.entryList s.previousEntries))) = ldsCopyDefaultLocals k1 l1 d1 s.previousEntries newOnBack mask st0.locals := by
        funext n; match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => rfl
      have hStep := stepSceneUntil_add_fuel listDetailDefaultCopyHooks 28 6 g _ _ _ _ _ _ _ (rfl :
        stepSceneUntil listDetailDefaultCopyHooks 28 6 ListDetailPaneScene_copy_default_prog
          25 (ListDetailPaneScene_copy_default_prog.drop 25)
          ⟨25, [], ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals, jh, default⟩ =
          some (3, ListDetailPaneScene_copy_default_prog.drop 28,
            ⟨28, [], Jvm.setLocal (ldsCopyDefaultLocals k1 l1 d1 newPrev newOnBack mask st0.locals)
              4 (.ext (.user (.entryList s.previousEntries))), jh, default⟩))
      rw [hUpd] at hStep
      exact runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 28 _ _ _ _ _ _ _ _ hStep
  have h28ToEnd : ∀ f28, f28 ≥ 20 →
      (Jvm.runJvmResFast listDetailDefaultCopyHooks f28 ListDetailPaneScene_copy_default_prog
        28 (ListDetailPaneScene_copy_default_prog.drop 28)
        ⟨28, [], ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals, jh, default⟩).map
        (fun p => (p.1, readListDetailPaneScene? p.2.jvmHeap 1)) =
      some (.heapRef 1, some (exp, exp.entries)) := by
    intro f28 hf28
    obtain ⟨g, rfl⟩ : ∃ g, f28 = g + 20 := ⟨f28 - 20, by omega⟩
    have hTo31 : Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 20) ListDetailPaneScene_copy_default_prog
        28 (ListDetailPaneScene_copy_default_prog.drop 28)
        ⟨28, [], ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals, jh, default⟩ =
        Jvm.runJvmResFast listDetailDefaultCopyHooks (g + 17) ListDetailPaneScene_copy_default_prog
        31 (ListDetailPaneScene_copy_default_prog.drop 31)
        ⟨31, [.i32 (mask &&& 16)], ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals, jh, default⟩ :=
      runJvmResFast_of_stepSceneUntil listDetailDefaultCopyHooks 31 _ _ _ _ _ _ _ _
        (stepSceneUntil_add_fuel listDetailDefaultCopyHooks 31 20 g _ _ _ _ _ _ _ (rfl :
          stepSceneUntil listDetailDefaultCopyHooks 31 20 ListDetailPaneScene_copy_default_prog
            28 (ListDetailPaneScene_copy_default_prog.drop 28)
            ⟨28, [], ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals, jh, default⟩ =
            some (17, ListDetailPaneScene_copy_default_prog.drop 31,
              ⟨31, [.i32 (mask &&& 16)], ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals, jh, default⟩)))
    have hIf31 := runJvmResFast_ifeq_i32 listDetailDefaultCopyHooks (g + 16) 31 35
      ListDetailPaneScene_copy_default_prog (ListDetailPaneScene_copy_default_prog.drop 31)
      (ListDetailPaneScene_copy_default_prog.drop 32) (mask &&& 16) []
      (ldsCopyDefaultLocals k1 l1 d1 p1 newOnBack mask st0.locals) jh default rfl rfl
    rw [hTo31, show g + 17 = (g + 16) + 1 from by omega, hIf31]
    cases hm : ((mask &&& 16) == 0) with
    | true =>
      simp only [hm, ↓reduceIte, exp, ListDetailPaneSceneModel.copyDefault, bne, Bool.not_true, Bool.false_eq_true]
      rfl
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, exp, ListDetailPaneSceneModel.copyDefault, bne, Bool.not_false]
      rfl
  rcases h0To7 with ⟨f7, hf7, hR7⟩
  rcases h7To14 f7 (by omega) with ⟨f14, hf14, hR14⟩
  rcases h14To21 f14 (by omega) with ⟨f21, hf21, hR21⟩
  rcases h21To28 f21 (by omega) with ⟨f28, hf28, hR28⟩
  rw [hR7, hR14, hR21, hR28]
  exact h28ToEnd f28 (by omega)

theorem listDetailPaneScene_equals_equiv (a b : ListDetailPaneSceneModel) :
    let (addrA, jh1) := allocListDetailPaneScene {} a
    let (addrB, jh2) := allocListDetailPaneScene jh1 b
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
        (initComposeState [(0, .heapRef addrA), (1, .heapRef addrA)] default jh2) =
        some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
        (initComposeState [(0, .heapRef addrA), (1, .null)] default jh2) =
        some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
        (initComposeState [(0, .heapRef addrA), (1, .heapRef addrB)] default jh2) =
        some (.i32 (if a.equals b then 1 else 0), endSt)) := by
  dsimp only
  refine ⟨exists_runJvmRes_val _ _ _ _ _ rfl rfl, exists_runJvmRes_val _ _ _ _ _ rfl rfl, ?_⟩
  rcases a with ⟨ak, al, ad, ap, ao⟩
  rcases b with ⟨bk, bl, bd, bp, bo⟩
  apply exists_runJvmRes_val _ _ _ _ _ rfl
  let jh2 := (allocListDetailPaneScene (allocListDetailPaneScene {} ⟨ak, al, ad, ap, ao⟩).2 ⟨bk, bl, bd, bp, bo⟩).2
  let st0 : Jvm.JvmState SceneExt SceneHeap :=
    initComposeState [(0, .heapRef 0), (1, .heapRef 1)] (default : SceneHeap) jh2
  let locs2 := Jvm.setLocal st0.locals 2 (.heapRef 1)
  have hBeqUser : ∀ (u1 u2 : SceneUserExt),
      listDetailBaseHooks.beqExt (.user u1) (.user u2) =
        ((match u1 with
          | .navEntry _ | .entryList _ | .scene _ | .onBackFn _ | .composableSingletonsListDetail => true
          | _ => false) &&
         (match u2 with
          | .navEntry _ | .entryList _ | .scene _ | .onBackFn _ | .composableSingletonsListDetail => true
          | _ => false) &&
         decide (u1 = u2)) := by
    intro u1 u2
    change ((match u1 with
      | .navEntry _ | .entryList _ | .scene _ | .onBackFn _ | .composableSingletonsListDetail => true
      | _ => false) &&
      (match u2 with
      | .navEntry _ | .entryList _ | .scene _ | .onBackFn _ | .composableSingletonsListDetail => true
      | _ => false) &&
      decide (ComposeExt.user u1 = ComposeExt.user u2)) = _
    simp
  have hEntryModeled : ∀ x : NavEntryModel,
      Jvm.JvmVal.equalsModeled jh2 (fun e => listDetailBaseHooks.beqExt e e)
        (.ext (.user (.navEntry x))) = true := by
    intro x
    change listDetailBaseHooks.beqExt (.user (.navEntry x)) (.user (.navEntry x)) = true
    rw [hBeqUser]; simp
  have hListModeled : ∀ x : List NavEntryModel,
      Jvm.JvmVal.equalsModeled jh2 (fun e => listDetailBaseHooks.beqExt e e)
        (.ext (.user (.entryList x))) = true := by
    intro x
    change listDetailBaseHooks.beqExt (.user (.entryList x)) (.user (.entryList x)) = true
    rw [hBeqUser]; simp
  have hOnBackModeled : ∀ x : String,
      Jvm.JvmVal.equalsModeled jh2 (fun e => listDetailBaseHooks.beqExt e e)
        (.ext (.user (.onBackFn x))) = true := by
    intro x
    change listDetailBaseHooks.beqExt (.user (.onBackFn x)) (.user (.onBackFn x)) = true
    rw [hBeqUser]; simp
  have hTo17 : Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
      0 ListDetailPaneScene_equals_prog st0 =
      Jvm.runJvmResFast listDetailBaseHooks 57 ListDetailPaneScene_equals_prog
      17 (ListDetailPaneScene_equals_prog.drop 17) ⟨17, [.str bk, .str ak], locs2, jh2, default⟩ :=
    runJvmResFast_of_stepSceneUntil listDetailBaseHooks 17 _ _ _ _ _ _ _ _ rfl
  by_cases hk : ak = bk
  · subst hk
    have hEq17 := runJvmResFast_areEqual_true listDetailBaseHooks 56 17
      ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 17)
      (ListDetailPaneScene_equals_prog.drop 18) (.str ak) [] locs2 jh2 default rfl rfl
      (by change (ak == ak) = true; exact beq_self_eq_true ak)
    have h18To25 : Jvm.runJvmResFast listDetailBaseHooks 56 ListDetailPaneScene_equals_prog
        18 (ListDetailPaneScene_equals_prog.drop 18) ⟨18, [.bool true], locs2, jh2, default⟩ =
        Jvm.runJvmResFast listDetailBaseHooks 51 ListDetailPaneScene_equals_prog
        25 (ListDetailPaneScene_equals_prog.drop 25)
          ⟨25, [.ext (.user (.navEntry bl)), .ext (.user (.navEntry al))], locs2, jh2, default⟩ :=
      runJvmResFast_of_stepSceneUntil listDetailBaseHooks 25 _ _ _ _ _ _ _ _ rfl
    have hTo25 := (hTo17.trans hEq17).trans h18To25
    by_cases hl : al = bl
    · subst hl
      have hEq25 := runJvmResFast_areEqual_true listDetailBaseHooks 50 25
        ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 25)
        (ListDetailPaneScene_equals_prog.drop 26) (.ext (.user (.navEntry al))) [] locs2 jh2 default
        rfl (hEntryModeled al)
        (by change listDetailBaseHooks.beqExt (.user (.navEntry al)) (.user (.navEntry al)) = true
            rw [hBeqUser]; simp)
      have h26To33 : Jvm.runJvmResFast listDetailBaseHooks 50 ListDetailPaneScene_equals_prog
          26 (ListDetailPaneScene_equals_prog.drop 26) ⟨26, [.bool true], locs2, jh2, default⟩ =
          Jvm.runJvmResFast listDetailBaseHooks 45 ListDetailPaneScene_equals_prog
          33 (ListDetailPaneScene_equals_prog.drop 33)
            ⟨33, [.ext (.user (.navEntry bd)), .ext (.user (.navEntry ad))], locs2, jh2, default⟩ :=
        runJvmResFast_of_stepSceneUntil listDetailBaseHooks 33 _ _ _ _ _ _ _ _ rfl
      have hTo33 := (hTo25.trans hEq25).trans h26To33
      by_cases hd : ad = bd
      · subst hd
        have hEq33 := runJvmResFast_areEqual_true listDetailBaseHooks 44 33
          ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 33)
          (ListDetailPaneScene_equals_prog.drop 34) (.ext (.user (.navEntry ad))) [] locs2 jh2 default
          rfl (hEntryModeled ad)
          (by change listDetailBaseHooks.beqExt (.user (.navEntry ad)) (.user (.navEntry ad)) = true
              rw [hBeqUser]; simp)
        have h34To41 : Jvm.runJvmResFast listDetailBaseHooks 44 ListDetailPaneScene_equals_prog
            34 (ListDetailPaneScene_equals_prog.drop 34) ⟨34, [.bool true], locs2, jh2, default⟩ =
            Jvm.runJvmResFast listDetailBaseHooks 39 ListDetailPaneScene_equals_prog
            41 (ListDetailPaneScene_equals_prog.drop 41)
              ⟨41, [.ext (.user (.entryList bp)), .ext (.user (.entryList ap))], locs2, jh2, default⟩ :=
          runJvmResFast_of_stepSceneUntil listDetailBaseHooks 41 _ _ _ _ _ _ _ _ rfl
        have hTo41 := (hTo33.trans hEq33).trans h34To41
        by_cases hp : ap = bp
        · subst hp
          have hEq41 := runJvmResFast_areEqual_true listDetailBaseHooks 38 41
            ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 41)
            (ListDetailPaneScene_equals_prog.drop 42) (.ext (.user (.entryList ap))) [] locs2 jh2 default
            rfl (hListModeled ap)
            (by change listDetailBaseHooks.beqExt (.user (.entryList ap)) (.user (.entryList ap)) = true
                rw [hBeqUser]; simp)
          have h42To49 : Jvm.runJvmResFast listDetailBaseHooks 38 ListDetailPaneScene_equals_prog
              42 (ListDetailPaneScene_equals_prog.drop 42) ⟨42, [.bool true], locs2, jh2, default⟩ =
              Jvm.runJvmResFast listDetailBaseHooks 33 ListDetailPaneScene_equals_prog
              49 (ListDetailPaneScene_equals_prog.drop 49)
                ⟨49, [.ext (.user (.onBackFn bo)), .ext (.user (.onBackFn ao))], locs2, jh2, default⟩ :=
            runJvmResFast_of_stepSceneUntil listDetailBaseHooks 49 _ _ _ _ _ _ _ _ rfl
          have hTo49 := (hTo41.trans hEq41).trans h42To49
          by_cases ho : ao = bo
          · subst ho
            have hEq : (ListDetailPaneSceneModel.mk ak al ad ap ao).equals ⟨ak, al, ad, ap, ao⟩ = true := by
              simp [ListDetailPaneSceneModel.equals]
            rw [hEq]
            change (Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
              0 ListDetailPaneScene_equals_prog st0).map Prod.fst = some (.i32 1)
            have hEq49 := runJvmResFast_areEqual_true listDetailBaseHooks 32 49
              ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 49)
              (ListDetailPaneScene_equals_prog.drop 50) (.ext (.user (.onBackFn ao))) [] locs2 jh2 default
              rfl (hOnBackModeled ao)
              (by change listDetailBaseHooks.beqExt (.user (.onBackFn ao)) (.user (.onBackFn ao)) = true
                  rw [hBeqUser]; simp)
            rw [hTo49, hEq49]; rfl
          · have hne : (ao == bo) = false := beq_false_of_ne ho
            have hEq : (ListDetailPaneSceneModel.mk ak al ad ap ao).equals ⟨ak, al, ad, ap, bo⟩ = false := by
              simp [ListDetailPaneSceneModel.equals, hne]
            rw [hEq]
            change (Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
              0 ListDetailPaneScene_equals_prog st0).map Prod.fst = some (.i32 0)
            have hEq49 := runJvmResFast_areEqual_false listDetailBaseHooks 32 49
              ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 49)
              (ListDetailPaneScene_equals_prog.drop 50)
              (.ext (.user (.onBackFn ao))) (.ext (.user (.onBackFn bo))) [] locs2 jh2 default
              rfl ⟨hOnBackModeled ao, hOnBackModeled bo⟩
              (by change listDetailBaseHooks.beqExt (.user (.onBackFn ao)) (.user (.onBackFn bo)) = false
                  rw [hBeqUser]; simp [ho])
            rw [hTo49, hEq49]; rfl
        · have hne : (ap == bp) = false := beq_false_of_ne hp
          have hEq : (ListDetailPaneSceneModel.mk ak al ad ap ao).equals ⟨ak, al, ad, bp, bo⟩ = false := by
            simp [ListDetailPaneSceneModel.equals, hne]
          rw [hEq]
          change (Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
            0 ListDetailPaneScene_equals_prog st0).map Prod.fst = some (.i32 0)
          have hEq41 := runJvmResFast_areEqual_false listDetailBaseHooks 38 41
            ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 41)
            (ListDetailPaneScene_equals_prog.drop 42)
            (.ext (.user (.entryList ap))) (.ext (.user (.entryList bp))) [] locs2 jh2 default
            rfl ⟨hListModeled ap, hListModeled bp⟩
            (by change listDetailBaseHooks.beqExt (.user (.entryList ap)) (.user (.entryList bp)) = false
                rw [hBeqUser]; simp [hp])
          rw [hTo41, hEq41]; rfl
      · have hne : (ad == bd) = false := beq_false_of_ne hd
        have hEq : (ListDetailPaneSceneModel.mk ak al ad ap ao).equals ⟨ak, al, bd, bp, bo⟩ = false := by
          simp [ListDetailPaneSceneModel.equals, hne]
        rw [hEq]
        change (Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
          0 ListDetailPaneScene_equals_prog st0).map Prod.fst = some (.i32 0)
        have hEq33 := runJvmResFast_areEqual_false listDetailBaseHooks 44 33
          ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 33)
          (ListDetailPaneScene_equals_prog.drop 34)
          (.ext (.user (.navEntry ad))) (.ext (.user (.navEntry bd))) [] locs2 jh2 default
          rfl ⟨hEntryModeled ad, hEntryModeled bd⟩
          (by change listDetailBaseHooks.beqExt (.user (.navEntry ad)) (.user (.navEntry bd)) = false
              rw [hBeqUser]; simp [hd])
        rw [hTo33, hEq33]; rfl
    · have hne : (al == bl) = false := beq_false_of_ne hl
      have hEq : (ListDetailPaneSceneModel.mk ak al ad ap ao).equals ⟨ak, bl, bd, bp, bo⟩ = false := by
        simp [ListDetailPaneSceneModel.equals, hne]
      rw [hEq]
      change (Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
        0 ListDetailPaneScene_equals_prog st0).map Prod.fst = some (.i32 0)
      have hEq25 := runJvmResFast_areEqual_false listDetailBaseHooks 50 25
        ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 25)
        (ListDetailPaneScene_equals_prog.drop 26)
        (.ext (.user (.navEntry al))) (.ext (.user (.navEntry bl))) [] locs2 jh2 default
        rfl ⟨hEntryModeled al, hEntryModeled bl⟩
        (by change listDetailBaseHooks.beqExt (.user (.navEntry al)) (.user (.navEntry bl)) = false
            rw [hBeqUser]; simp [hl])
      rw [hTo25, hEq25]; rfl
  · have hne : (ak == bk) = false := beq_false_of_ne hk
    have hEq : (ListDetailPaneSceneModel.mk ak al ad ap ao).equals ⟨bk, bl, bd, bp, bo⟩ = false := by
      simp [ListDetailPaneSceneModel.equals, hne]
    rw [hEq]
    change (Jvm.runJvmResFast listDetailBaseHooks 70 ListDetailPaneScene_equals_prog
      0 ListDetailPaneScene_equals_prog st0).map Prod.fst = some (.i32 0)
    have hEq17 := runJvmResFast_areEqual_false listDetailBaseHooks 56 17
      ListDetailPaneScene_equals_prog (ListDetailPaneScene_equals_prog.drop 17)
      (ListDetailPaneScene_equals_prog.drop 18) (.str ak) (.str bk) [] locs2 jh2 default
      rfl ⟨rfl, rfl⟩ (by change (ak == bk) = false; exact hne)
    rw [hTo17, hEq17]; rfl

theorem listDetailPaneScene_content_lambdas_equiv
    (key onBack : String) (listCk detailCk listTag detailTag : String)
    (listDlg detailDlg : Option Bool) (listDetVis detailListVis : Option Bool)
    (showList showDetail : Bool) (prev : List NavEntryModel) :
    let listEntry : NavEntryModel := ⟨listCk, listDlg, some showList, listDetVis, listTag⟩
    let detailEntry : NavEntryModel := ⟨detailCk, detailDlg, detailListVis, some showDetail, detailTag⟩
    let s : ListDetailPaneSceneModel := ⟨key, listEntry, detailEntry, prev, onBack⟩
    let (addr, jh) := allocListDetailPaneScene {} s
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 20 ListDetailPaneScene_content_lambda_0_1_0_0_prog
        (initComposeState [(0, .ext (.user (.navEntry detailEntry)))]) =
        some (.str detailEntry.contentKey, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 60 ListDetailPaneScene_content_lambda_0_0_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)] sceneLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = listEntry.contentUi) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailContentL1Hooks 140 ListDetailPaneScene_content_lambda_0_1_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)] listDetailLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .custom "AnimatedContent"
            [ ("targetState", s!"Single({detailEntry.contentKey})"),
              ("contentKey", detailEntry.contentKey),
              ("animateInternalContentSizeChanges", "false"),
              ("label", "ListDetailPaneScene AnimatedContent") ]
            [] detailEntry.contentUi ]) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailContentL0Hooks 120 ListDetailPaneScene_content_lambda_0_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)] listDetailLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        listDetailPaneSceneContentUi showList showDetail onBack
          detailEntry.contentKey listEntry.contentUi detailEntry.contentUi) := by
  dsimp only
  refine ⟨
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl,
    ?_⟩
  cases showList <;> cases showDetail <;>
    exact exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl

/-! ### 3. `ListDetailSceneStrategy` Methods (4 `*_prog`s) -/

theorem listDetailSceneStrategy_init_then_clinit_equiv (otherResult : Option SceneModel) :
    let (addr, jh) := allocListDetailSceneStrategy {}
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 10 ListDetailSceneStrategy_init_prog
        (initComposeState [(0, .heapRef addr)] default jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 10 ListDetailSceneStrategy_then_prog
        (initComposeState [(0, .heapRef addr), (1, .ext (.user (.wrappedStrategy otherResult)))]
          default jh) =
        some (.ext (.user (.chainedStrategy listDetailSceneStrategyClassName "other")), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes listDetailBaseHooks 10 ListDetailSceneStrategy_clinit_prog
        (initComposeState []) = some (.unit, endSt)) := by
  dsimp only
  exact ⟨
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl⟩

/-- Decomposition of any list into `[]`, `[d]`, or `pref ++ [l, d]`. -/
private theorem list_cases_last_two {α : Type} (xs : List α) :
    xs = [] ∨ (∃ d, xs = [d]) ∨ (∃ pref l d, xs = pref ++ [l, d]) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    rcases ih with rfl | ⟨d, rfl⟩ | ⟨pref, l, d, rfl⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr ⟨[], a, d, rfl⟩)
    · exact Or.inr (Or.inr ⟨a :: pref, l, d, rfl⟩)

private theorem getLast?_append_single {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => simpa using ih

private theorem getLast?_append_two {α : Type} (xs : List α) (x y : α) :
    (xs ++ [x, y]).getLast? = some y := by
  have h : xs ++ [x, y] = (xs ++ [x]) ++ [y] := by simp [List.append_assoc]
  rw [h]
  exact getLast?_append_single (xs ++ [x]) y

private theorem step_lastOrNull_some
    (f pc : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (es : List NavEntryModel) (e : NavEntryModel)
    (stk : List SceneVal) (locs : Nat → SceneVal) (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (hInstrs : instrs = .invokestatic "kotlin/collections/CollectionsKt" "lastOrNull"
      "(Ljava/util/List;)Ljava/lang/Object;" :: rest)
    (hLast : es.getLast? = some e) :
    Jvm.runJvmResFast listDetailCopyHooks (f + 1) prog pc instrs
      ⟨pc, .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast listDetailCopyHooks f prog (pc + 1) rest
      ⟨pc + 1, .ext (.user (.navEntry e)) :: stk, locs, jh, hp⟩ := by
  subst hInstrs
  have hs : Jvm.stepInstr listDetailCopyHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "lastOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .ext (.user (.navEntry e)) :: stk, locs, jh, hp⟩) := by
    change Sum.inl (some (⟨pc + 1,
      (match es.getLast? with | some e => .ext (.user (.navEntry e)) | none => .null) :: stk,
      locs, jh, hp⟩ : Jvm.JvmState SceneExt SceneHeap)) = _
    rw [hLast]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := listDetailCopyHooks) rfl (fun h => by cases h.1) hs rfl

private theorem step_listSize
    (f pc : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (es : List NavEntryModel) (hLt : es.length < 2 ^ 31)
    (stk : List SceneVal) (locs : Nat → SceneVal) (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (hInstrs : instrs = .invokeinterface "java/util/List" "size" "()I" :: rest) :
    Jvm.runJvmResFast listDetailCopyHooks (f + 1) prog pc instrs
      ⟨pc, .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast listDetailCopyHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 (UInt32.ofNat es.length) :: stk, locs, jh, hp⟩ := by
  subst hInstrs
  have hs : Jvm.stepInstr listDetailCopyHooks
      (.invokeinterface "java/util/List" "size" "()I")
      ⟨pc, .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 (UInt32.ofNat es.length) :: stk, locs, jh, hp⟩) := by
    have hStep : Jvm.stepInstr listDetailCopyHooks
        (.invokeinterface "java/util/List" "size" "()I")
        ⟨pc, .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
        (if es.length < 2 ^ 31 then
          Sum.inl (some (⟨pc + 1, .i32 (UInt32.ofNat es.length) :: stk, locs, jh, hp⟩ :
            Jvm.JvmState SceneExt SceneHeap))
        else Sum.inr (none : Option SceneVal)) := rfl
    rw [hStep]
    simp [hLt]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := listDetailCopyHooks) rfl (fun h => by cases h.1) hs rfl

private theorem step_getOrNull_some
    (f pc : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (es : List NavEntryModel) (idx : UInt32) (e : NavEntryModel)
    (hNotNeg : idx.toBitVec.slt 0#32 = false) (hGet : es[idx.toNat]? = some e)
    (stk : List SceneVal) (locs : Nat → SceneVal) (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (hInstrs : instrs = .invokestatic "kotlin/collections/CollectionsKt" "getOrNull"
      "(Ljava/util/List;I)Ljava/lang/Object;" :: rest) :
    Jvm.runJvmResFast listDetailCopyHooks (f + 1) prog pc instrs
      ⟨pc, .i32 idx :: .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast listDetailCopyHooks f prog (pc + 1) rest
      ⟨pc + 1, .ext (.user (.navEntry e)) :: stk, locs, jh, hp⟩ := by
  subst hInstrs
  have hs : Jvm.stepInstr listDetailCopyHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "getOrNull" "(Ljava/util/List;I)Ljava/lang/Object;")
      ⟨pc, .i32 idx :: .ext (.user (.entryList es)) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .ext (.user (.navEntry e)) :: stk, locs, jh, hp⟩) := by
    change Sum.inl (some (⟨pc + 1,
      (if idx.toBitVec.slt 0#32 then .null
       else match es[idx.toNat]? with | some e => .ext (.user (.navEntry e)) | none => .null) :: stk,
      locs, jh, hp⟩ : Jvm.JvmState SceneExt SceneHeap)) = _
    simp [hNotNeg, hGet]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := listDetailCopyHooks) rfl (fun h => by cases h.1) hs rfl

/-- End-to-end equivalence for `ListDetailSceneStrategy.calculateScene` over arbitrary entry lists
    within JVM `Int` size (`entries.length < 2 ^ 31`). -/
theorem listDetailSceneStrategy_calculateScene_equiv
    (entries : List NavEntryModel) (onBack : String) (hBound : entries.length < 2 ^ 31) :
    let (stratAddr, jh0) := allocListDetailSceneStrategy {}
    let st0 := initComposeState
      [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
       (2, .ext (.user (.entryList entries)))]
      default jh0
    match calculateListDetailScene entries onBack with
    | none =>
      ∃ endSt,
        Jvm.runJvmRes listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog st0 =
          some (.null, endSt)
    | some expected =>
      ∃ sceneAddr endSt,
        Jvm.runJvmRes listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog st0 =
          some (.heapRef sceneAddr, endSt) ∧
        readListDetailPaneScene? endSt.jvmHeap sceneAddr = some (expected, expected.entries) := by
  dsimp only
  rcases list_cases_last_two entries with rfl | ⟨d, rfl⟩ | ⟨pref, l, d, rfl⟩
  · -- Empty list
    exact exists_runJvmRes_val _ _ _ _ _ rfl rfl
  · -- Singleton list `[d]`
    rcases d with ⟨dck, ddlg, dlv, ddv, dct⟩
    cases ddv with
    | none => exact exists_runJvmRes_val _ _ _ _ _ rfl rfl
    | some dv =>
      cases dv with
      | false => exact exists_runJvmRes_val _ _ _ _ _ rfl rfl
      | true => exact exists_runJvmRes_val _ _ _ _ _ rfl rfl
  · -- At least 2 entries: `pref ++ [l, d]`
    have hLen : (pref ++ [l, d]).length = pref.length + 2 := by simp
    have hPrefLt : pref.length + 2 < 2 ^ 31 := by omega
    have hLast : (pref ++ [l, d]).getLast? = some d := getLast?_append_two pref l d
    have hIdx : (pref ++ [l, d])[pref.length]? = some l := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hDrop : dropLastEntries (pref ++ [l, d]) 2 = pref := by
      unfold dropLastEntries
      rw [hLen, Nat.add_sub_cancel, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hSubU32 : UInt32.ofNat (pref.length + 2) - 2 = UInt32.ofNat pref.length := by
      apply UInt32.eq_of_toBitVec_eq
      change BitVec.ofNat 32 (pref.length + 2) - 2#32 = BitVec.ofNat 32 pref.length
      have h1 : BitVec.ofNat 32 (pref.length + 2) = BitVec.ofNat 32 pref.length + 2#32 := by
        rw [BitVec.ofNat_add]
      rw [h1]
      bv_omega
    have hNotNeg : (UInt32.ofNat pref.length).toBitVec.slt 0#32 = false := by
      change (BitVec.ofNat 32 pref.length).slt 0#32 = false
      rw [BitVec.slt, decide_eq_false_iff_not]
      have hMod : pref.length % 2 ^ 32 = pref.length := Nat.mod_eq_of_lt (by omega)
      have hToInt : (BitVec.ofNat 32 pref.length).toInt = (pref.length : Int) := by
        simp [BitVec.toInt, hMod]
        omega
      rw [hToInt]
      change ¬((pref.length : Int) < 0)
      omega
    have hToNat : (UInt32.ofNat pref.length).toNat = pref.length := by
      simp [Nat.mod_eq_of_lt (show pref.length < 2 ^ 32 by omega)]
    let es := pref ++ [l, d]
    let jh0 := (allocListDetailSceneStrategy {}).2
    let st0 : Jvm.JvmState SceneExt SceneHeap := initComposeState
      [(0, .heapRef 0), (1, .ext (.user (.strategyScope onBack))),
       (2, .ext (.user (.entryList es)))]
      (default : SceneHeap) jh0
    have hTo7 : Jvm.runJvmResFast listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog
        0 ListDetailSceneStrategy_calculateScene_prog st0 =
        Jvm.runJvmResFast listDetailCopyHooks 143 ListDetailSceneStrategy_calculateScene_prog
        7 (ListDetailSceneStrategy_calculateScene_prog.drop 7)
        ⟨7, [.ext (.user (.entryList es))], st0.locals, jh0, default⟩ :=
      runJvmResFast_of_stepSceneUntil listDetailCopyHooks 7 _ _ _ _ _ _ _ _ rfl
    have hStep7 := step_lastOrNull_some 142 7 ListDetailSceneStrategy_calculateScene_prog
      (ListDetailSceneStrategy_calculateScene_prog.drop 7)
      (ListDetailSceneStrategy_calculateScene_prog.drop 8) es d [] st0.locals jh0 default rfl hLast
    have hTo8 := hTo7.trans hStep7
    rcases d with ⟨dck, ddlg, dlv, ddv, dct⟩
    cases ddv with
    | none =>
      let d0 : NavEntryModel := ⟨dck, ddlg, dlv, none, dct⟩
      have hCalc : calculateListDetailScene (pref ++ [l, d0]) onBack = none := by
        unfold calculateListDetailScene; rw [hLast]; rfl
      rw [hCalc]
      apply exists_runJvmRes_val _ _ _ _ _ rfl
      change (Jvm.runJvmResFast listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog
        0 ListDetailSceneStrategy_calculateScene_prog st0).map Prod.fst = some .null
      rw [hTo8]
      rfl
    | some dv =>
      cases dv with
      | false =>
        let d0 : NavEntryModel := ⟨dck, ddlg, dlv, some false, dct⟩
        have hCalc : calculateListDetailScene (pref ++ [l, d0]) onBack = none := by
          unfold calculateListDetailScene; rw [hLast]; rfl
        rw [hCalc]
        apply exists_runJvmRes_val _ _ _ _ _ rfl
        change (Jvm.runJvmResFast listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog
          0 ListDetailSceneStrategy_calculateScene_prog st0).map Prod.fst = some .null
        rw [hTo8]
        rfl
      | true =>
        let d0 : NavEntryModel := ⟨dck, ddlg, dlv, some true, dct⟩
        let locs48 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal st0.locals 5 (.ext (.user (.navEntry d0))))
          6 (.ext (.user (.navEntry d0))))
          7 (.i32 0))
          8 (.ext (.user (.entryValue d0))))
          9 (.ext (.user (.entryValue d0))))
          3 (.ext (.user (.navEntry d0)))
        have h8To48 : Jvm.runJvmResFast listDetailCopyHooks 142 ListDetailSceneStrategy_calculateScene_prog
            8 (ListDetailSceneStrategy_calculateScene_prog.drop 8)
            ⟨8, [.ext (.user (.navEntry d0))], st0.locals, jh0, default⟩ =
            Jvm.runJvmResFast listDetailCopyHooks 108 ListDetailSceneStrategy_calculateScene_prog
            48 (ListDetailSceneStrategy_calculateScene_prog.drop 48)
            ⟨48, [.ext (.user (.entryList es)), .ext (.user (.entryList es))], locs48, jh0, default⟩ :=
          runJvmResFast_of_stepSceneUntil listDetailCopyHooks 48 _ _ _ _ _ _ _ _ rfl
        have hStep48 := step_listSize 107 48 ListDetailSceneStrategy_calculateScene_prog
          (ListDetailSceneStrategy_calculateScene_prog.drop 48)
          (ListDetailSceneStrategy_calculateScene_prog.drop 49) es (by omega)
          [.ext (.user (.entryList es))] locs48 jh0 default rfl
        have h49To51 : Jvm.runJvmResFast listDetailCopyHooks 107 ListDetailSceneStrategy_calculateScene_prog
            49 (ListDetailSceneStrategy_calculateScene_prog.drop 49)
            ⟨49, [.i32 (UInt32.ofNat es.length), .ext (.user (.entryList es))], locs48, jh0, default⟩ =
            Jvm.runJvmResFast listDetailCopyHooks 105 ListDetailSceneStrategy_calculateScene_prog
            51 (ListDetailSceneStrategy_calculateScene_prog.drop 51)
            ⟨51, [.i32 (UInt32.ofNat es.length - 2), .ext (.user (.entryList es))], locs48, jh0, default⟩ :=
          runJvmResFast_of_stepSceneUntil listDetailCopyHooks 51 _ _ _ _ _ _ _ _ rfl
        have hStep51 : Jvm.runJvmResFast listDetailCopyHooks 105 ListDetailSceneStrategy_calculateScene_prog
            51 (ListDetailSceneStrategy_calculateScene_prog.drop 51)
            ⟨51, [.i32 (UInt32.ofNat es.length - 2), .ext (.user (.entryList es))], locs48, jh0, default⟩ =
            Jvm.runJvmResFast listDetailCopyHooks 104 ListDetailSceneStrategy_calculateScene_prog
            52 (ListDetailSceneStrategy_calculateScene_prog.drop 52)
            ⟨52, [.ext (.user (.navEntry l))], locs48, jh0, default⟩ := by
          have hSub' : UInt32.ofNat es.length - 2 = UInt32.ofNat pref.length := by
            simp only [es, hLen]; exact hSubU32
          rw [hSub']
          exact step_getOrNull_some 104 51 ListDetailSceneStrategy_calculateScene_prog
            (ListDetailSceneStrategy_calculateScene_prog.drop 51)
            (ListDetailSceneStrategy_calculateScene_prog.drop 52) es (UInt32.ofNat pref.length) l
            hNotNeg (by rw [hToNat]; exact hIdx) [] locs48 jh0 default rfl
        have hTo52 := (((hTo8.trans h8To48).trans hStep48).trans h49To51).trans hStep51
        rcases l with ⟨lck, ldlg, llv, ldv, lct⟩
        cases llv with
        | none =>
          let l0 : NavEntryModel := ⟨lck, ldlg, none, ldv, lct⟩
          have hCalc : calculateListDetailScene (pref ++ [l0, d0]) onBack = none :=
            listDetailSceneStrategy_none_when_list_hidden pref l0 d0 onBack rfl
          rw [hCalc]
          apply exists_runJvmRes_val _ _ _ _ _ rfl
          change (Jvm.runJvmResFast listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog
            0 ListDetailSceneStrategy_calculateScene_prog st0).map Prod.fst = some .null
          rw [hTo52]
          rfl
        | some lv =>
          cases lv with
          | false =>
            let l0 : NavEntryModel := ⟨lck, ldlg, some false, ldv, lct⟩
            have hCalc : calculateListDetailScene (pref ++ [l0, d0]) onBack = none :=
              listDetailSceneStrategy_none_when_list_hidden pref l0 d0 onBack rfl
            rw [hCalc]
            apply exists_runJvmRes_val _ _ _ _ _ rfl
            change (Jvm.runJvmResFast listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog
              0 ListDetailSceneStrategy_calculateScene_prog st0).map Prod.fst = some .null
            rw [hTo52]
            rfl
          | true =>
            let l0 : NavEntryModel := ⟨lck, ldlg, some true, ldv, lct⟩
            let exp : ListDetailPaneSceneModel :=
              { key := lck, listEntry := l0, detailEntry := d0,
                previousEntries := pref, onBackButtonPressed := onBack }
            have hCalc : calculateListDetailScene (pref ++ [l0, d0]) onBack = some exp :=
              listDetailSceneStrategy_pairs_last_two_and_drops_two pref l0 d0 onBack rfl rfl
            rw [hCalc]
            refine ⟨1, exists_runJvmRes_of_map listDetailCopyHooks 150
              ListDetailSceneStrategy_calculateScene_prog st0
              (fun (st : Jvm.JvmState SceneExt SceneHeap) => readListDetailPaneScene? st.jvmHeap 1)
              (.heapRef 1) (some (exp, exp.entries)) rfl ?_⟩
            rw [hTo52]
            have h52To98 : ∃ f98 locs98,
                f98 ≥ 60 ∧
                locs98 1 = .ext (.user (.strategyScope onBack)) ∧
                Jvm.runJvmResFast listDetailCopyHooks 104 ListDetailSceneStrategy_calculateScene_prog
                  52 (ListDetailSceneStrategy_calculateScene_prog.drop 52)
                  ⟨52, [.ext (.user (.navEntry l0))], locs48, jh0, default⟩ =
                Jvm.runJvmResFast listDetailCopyHooks f98 ListDetailSceneStrategy_calculateScene_prog
                  98 (ListDetailSceneStrategy_calculateScene_prog.drop 98)
                  ⟨98, [.i32 2, .ext (.user (.entryList es)), .ext (.user (.navEntry d0)),
                        .ext (.user (.navEntry l0)), .str lck,
                        .allocRef listDetailPaneSceneClassName, .allocRef listDetailPaneSceneClassName],
                    locs98, jh0, default⟩ := by
              refine ⟨64, _, by omega, rfl,
                runJvmResFast_of_stepSceneUntil listDetailCopyHooks 98 _ _ _ _ _ _ _ _ rfl⟩
            rcases h52To98 with ⟨f98, locs98, hf98, hL1, hRun52To98⟩
            rw [hRun52To98]
            obtain ⟨g, rfl⟩ : ∃ g, f98 = g + 20 := ⟨f98 - 20, by omega⟩
            have hStep98 : Jvm.runJvmResFast listDetailCopyHooks (g + 20)
                ListDetailSceneStrategy_calculateScene_prog
                98 (ListDetailSceneStrategy_calculateScene_prog.drop 98)
                ⟨98, [.i32 2, .ext (.user (.entryList es)), .ext (.user (.navEntry d0)),
                      .ext (.user (.navEntry l0)), .str lck,
                      .allocRef listDetailPaneSceneClassName, .allocRef listDetailPaneSceneClassName],
                  locs98, jh0, default⟩ =
                Jvm.runJvmResFast listDetailCopyHooks (g + 19)
                ListDetailSceneStrategy_calculateScene_prog
                99 (ListDetailSceneStrategy_calculateScene_prog.drop 99)
                ⟨99, [.ext (.user (.entryList pref)), .ext (.user (.navEntry d0)),
                      .ext (.user (.navEntry l0)), .str lck,
                      .allocRef listDetailPaneSceneClassName, .allocRef listDetailPaneSceneClassName],
                  locs98, jh0, default⟩ := by
              have hDrop98 : ListDetailSceneStrategy_calculateScene_prog.drop 98 =
                  .invokestatic "kotlin/collections/CollectionsKt" "dropLast" "(Ljava/util/List;I)Ljava/util/List;" ::
                  ListDetailSceneStrategy_calculateScene_prog.drop 99 := rfl
              rw [hDrop98]
              have hs : Jvm.stepInstr listDetailCopyHooks
                  (.invokestatic "kotlin/collections/CollectionsKt" "dropLast" "(Ljava/util/List;I)Ljava/util/List;")
                  ⟨98, [.i32 2, .ext (.user (.entryList es)), .ext (.user (.navEntry d0)),
                        .ext (.user (.navEntry l0)), .str lck,
                        .allocRef listDetailPaneSceneClassName, .allocRef listDetailPaneSceneClassName],
                    locs98, jh0, default⟩ =
                  Sum.inl (some ⟨99, [.ext (.user (.entryList pref)), .ext (.user (.navEntry d0)),
                        .ext (.user (.navEntry l0)), .str lck,
                        .allocRef listDetailPaneSceneClassName, .allocRef listDetailPaneSceneClassName],
                    locs98, jh0, default⟩) := by
                change Sum.inl (some (⟨99, [.ext (.user (.entryList (dropLastEntries es 2))),
                  .ext (.user (.navEntry d0)), .ext (.user (.navEntry l0)), .str lck,
                  .allocRef listDetailPaneSceneClassName, .allocRef listDetailPaneSceneClassName],
                  locs98, jh0, default⟩ : Jvm.JvmState SceneExt SceneHeap)) = _
                rw [show dropLastEntries es 2 = pref from hDrop]
              exact Jvm.runJvmResFast_step_of_stepInstr (hooks := listDetailCopyHooks)
                rfl (fun h => by cases h.1) hs rfl
            rw [hStep98]
            have hLocs98 : locs98 = fun k => match k with
              | 1 => .ext (.user (.strategyScope onBack)) | n => locs98 n := by
              funext k; match k with | 0 => rfl | 1 => exact hL1 | _ + 2 => rfl
            rw [hLocs98]
            rfl

/-- Discharges `ListDetailSceneStrategyCalleeContract` against compiled `ListDetailSceneStrategy.calculateScene` bytecode. -/
theorem listDetailSceneStrategy_satisfies_contract :
    ComposeLife.UiMobile.Contract.ListDetailSceneStrategyCalleeContract
      readListDetailPaneScene?
      (fun entries onBack =>
        let (stratAddr, jh0) := allocListDetailSceneStrategy {}
        let st0 := initComposeState
          [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
           (2, .ext (.user (.entryList entries)))]
          default jh0
        (Jvm.runJvmRes listDetailCopyHooks 150 ListDetailSceneStrategy_calculateScene_prog st0).map
          fun (ret, endSt) => (ret, endSt.jvmHeap)) := by
  intro entries onBack hBound
  have h := listDetailSceneStrategy_calculateScene_equiv entries onBack hBound
  dsimp only [listDetailSceneStrategyCalculate] at *
  cases hc : calculateListDetailScene entries onBack with
  | none =>
    rw [hc] at h
    rcases h with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, by simp [hrun]⟩
  | some expected =>
    rw [hc] at h
    rcases h with ⟨sceneAddr, endSt, hrun, hread⟩
    exact ⟨sceneAddr, endSt.jvmHeap, by simp [hrun], hread⟩

end UiMobile.KotlinJvmVerification
