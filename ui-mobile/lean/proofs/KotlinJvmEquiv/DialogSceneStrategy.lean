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

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SceneStrategiesModel
open UiMobile.SceneStrategiesJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Reusable `runJvmRes` Existential & Branch-Stepping Helpers -/

theorem exists_runJvmRes_val {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st0 : Jvm.JvmState Ext Heap) (ret : Jvm.JvmVal Ext) (hpc : st0.pc = 0)
    (h : (Jvm.runJvmResFast hooks fuel prog 0 prog st0).map Prod.fst = some ret) :
    ∃ endSt, Jvm.runJvmRes hooks fuel prog st0 = some (ret, endSt) := by
  cases hr : Jvm.runJvmResFast hooks fuel prog 0 prog st0 with
  | none => simp [hr] at h
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc hr⟩

theorem exists_runJvmRes_of_map {Ext Heap α : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st0 : Jvm.JvmState Ext Heap) (f : Jvm.JvmState Ext Heap → α)
    (ret : Jvm.JvmVal Ext) (out : α) (hpc : st0.pc = 0)
    (h : (Jvm.runJvmResFast hooks fuel prog 0 prog st0).map (fun p => (p.1, f p.2)) = some (ret, out)) :
    ∃ endSt, Jvm.runJvmRes hooks fuel prog st0 = some (ret, endSt) ∧ f endSt = out := by
  cases hr : Jvm.runJvmResFast hooks fuel prog 0 prog st0 with
  | none => simp [hr] at h
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hout⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc hr, hout⟩

theorem runJvmResFast_ifeq_i32 {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (f pc target : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (v : UInt32) (stk : List (Jvm.JvmVal Ext)) (locs : Nat → Jvm.JvmVal Ext)
    (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hInstrs : instrs = .ifeq target :: rest)
    (hz : hooks.isZero? (.i32 v) = some (v == 0)) :
    Jvm.runJvmResFast hooks (f + 1) prog pc instrs ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      if (v == 0) = true then
        Jvm.runJvmResFast hooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  subst hInstrs
  simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, hz, ↓reduceIte]

theorem runJvmResFast_areEqual_false
    (hooks : Jvm.JvmHooks SceneExt SceneHeap) (f pc : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (a b : SceneVal) (stk : List SceneVal) (locs : Nat → SceneVal)
    (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (hInstrs : instrs =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
    (hm : a.equalsModeled jh (fun e => hooks.beqExt e e) = true ∧
          b.equalsModeled jh (fun e => hooks.beqExt e e) = true)
    (hne : Jvm.JvmVal.beqVal hooks.beqExt a b = false) :
    Jvm.runJvmResFast hooks (f + 1) prog pc instrs ⟨pc, b :: a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .bool false :: stk, locs, jh, hp⟩ := by
  subst hInstrs
  have hs : Jvm.stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, b :: a :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .bool false :: stk, locs, jh, hp⟩) := by
    rw [Jvm.stepInstr_areEqual hooks hm.1 hm.2, hne]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) hs rfl

theorem runJvmResFast_areEqual_true
    (hooks : Jvm.JvmHooks SceneExt SceneHeap) (f pc : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (a : SceneVal) (stk : List SceneVal) (locs : Nat → SceneVal)
    (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (hInstrs : instrs =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
    (hm : a.equalsModeled jh (fun e => hooks.beqExt e e) = true)
    (heq : Jvm.JvmVal.beqVal hooks.beqExt a a = true) :
    Jvm.runJvmResFast hooks (f + 1) prog pc instrs ⟨pc, a :: a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .bool true :: stk, locs, jh, hp⟩ := by
  subst hInstrs
  have hs : Jvm.stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, a :: a :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .bool true :: stk, locs, jh, hp⟩) := by
    rw [Jvm.stepInstr_areEqual hooks hm hm, heq]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) hs rfl

/-! ### Target Lambda Signatures for `DialogScene` -/

def dsLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/DialogScene.content$lambda$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DialogScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def dsLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/DialogScene.content$lambda$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DialogScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def dsLam000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/DialogScene.content$lambda$0$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DialogScene;Landroidx/compose/animation/SharedTransitionScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def dsLam0000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/DialogScene.content$lambda$0$0$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DialogScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-! ### Layered Fail-Closed Hooks Delegating to Real Lifted Bytecode -/

/-- Layer 0: leaf hooks for `DialogScene` and `DialogSceneStrategy` methods. -/
def dialogSceneBaseHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity {}

/-- Layer 1: hooks for `DialogScene.<init>`, executing real lifted `DialogScene.getPreviousEntries`. -/
def dialogSceneInitHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { runDialogSceneGetPreviousEntries := fun recv jh hp =>
        let st0 := initComposeState [(0, recv)] hp jh
        match Jvm.runJvmResFast dialogSceneBaseHooks 10 DialogScene_getPreviousEntries_prog 0
            DialogScene_getPreviousEntries_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap, endSt.heap)
        | none => none }

/-- Layer 2: hooks for `DialogScene.copy` and `DialogSceneStrategy.calculateScene`, executing real
    lifted `DialogScene.<init>`. -/
def dialogSceneCopyHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { runDialogSceneInit := fun addr k ws ob jh hp =>
        let st0 := initComposeState [(0, .heapRef addr), (1, k), (2, ws), (3, ob)] hp jh
        match Jvm.runJvmResFast dialogSceneInitHooks 50 DialogScene_init_prog 0
            DialogScene_init_prog st0 with
        | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
        | none => none }

/-- Layer 3: hooks for `DialogScene.copy$default`, executing real lifted `DialogScene.copy`. -/
def dialogSceneDefaultCopyHooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { runDialogSceneCopy := fun recv k ws ob jh hp =>
        let st0 := initComposeState [(0, recv), (1, k), (2, ws), (3, ob)] hp jh
        match Jvm.runJvmResFast dialogSceneCopyHooks 40 DialogScene_copy_prog 0
            DialogScene_copy_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap, endSt.heap)
        | none => none }

/-- Layer C3: executes real lifted `DialogScene.content$lambda$0$0$0$0` inside `CompositionLocalProvider`. -/
def dialogSceneContentL3Hooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { invokeComposable := fun target caps extraArgs jh hp =>
        if target == dsLam0000Sig then
          match caps, extraArgs with
          | [selfVal], [comp, .i32 chg] =>
            let st0 := initComposeState [(0, selfVal), (1, comp), (2, .i32 chg)] hp jh
            match Jvm.runJvmResFast dialogSceneBaseHooks 60 DialogScene_content_lambda_0_0_0_0_prog 0
                DialogScene_content_lambda_0_0_0_0_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _, _ => none
        else none }

/-- Layer C2: executes real lifted `DialogScene.content$lambda$0$0$0` inside `SharedTransitionLayout`. -/
def dialogSceneContentL2Hooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { invokeComposable := fun target caps extraArgs jh hp =>
        if target == dsLam000Sig then
          match caps, extraArgs with
          | [selfVal], [scope, comp, .i32 chg] =>
            let st0 := initComposeState [(0, selfVal), (1, scope), (2, comp), (3, .i32 chg)] hp jh
            match Jvm.runJvmResFast dialogSceneContentL3Hooks 80 DialogScene_content_lambda_0_0_0_prog 0
                DialogScene_content_lambda_0_0_0_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _, _ => none
        else none }

/-- Layer C1: executes real lifted `DialogScene.content$lambda$0$0` inside `PlatformEdgeToEdgeDialog`. -/
def dialogSceneContentL1Hooks : Jvm.JvmHooks SceneExt SceneHeap :=
  mkSceneHooks sceneDescArity
    { invokeComposable := fun target caps extraArgs jh hp =>
        if target == dsLam00Sig then
          match caps, extraArgs with
          | [selfVal], [comp, .i32 chg] =>
            let st0 := initComposeState [(0, selfVal), (1, comp), (2, .i32 chg)] hp jh
            match Jvm.runJvmResFast dialogSceneContentL2Hooks 80 DialogScene_content_lambda_0_0_prog 0
                DialogScene_content_lambda_0_0_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _, _ => none
        else none }

/-! ### 1. `DialogScene` Constructor, Accessors, Data-Class Methods & Overrides (19 `*_prog`s) -/

theorem dialogScene_init_equiv (s : DialogSceneModel) :
    let (addr, jh0) := allocUninitDialogScene {}
    ∃ endSt,
      Jvm.runJvmRes dialogSceneInitHooks 50 DialogScene_init_prog
        (initComposeState
          [(0, .heapRef addr), (1, .str s.key), (2, .ext (.user (.scene s.wrappedScene))),
           (3, .ext (.user (.onBackFn s.onBackButtonPressed)))]
          default jh0) = some (.unit, endSt) ∧
      readDialogScene? endSt.jvmHeap addr =
        some (s, s.entries, s.previousEntries, s.overlaidEntries) := by
  dsimp only
  exact exists_runJvmRes_of_map dialogSceneInitHooks 50 DialogScene_init_prog _
    (fun st => readDialogScene? st.jvmHeap (allocUninitDialogScene {}).1)
    .unit (some (s, s.entries, s.previousEntries, s.overlaidEntries)) rfl rfl

theorem dialogScene_accessors_equiv (s : DialogSceneModel) (contTag : String) :
    let contentLam : SceneVal := .ext (.composableLambda 1916399629 dsLam0Sig 0 2)
    let (addr, jh) := allocDialogScene {} s contentLam
    let st := initComposeState [(0, .heapRef addr)] default jh
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getKey_prog st =
      some (.str s.key, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getWrappedScene_prog st =
      some (.ext (.user (.scene s.wrappedScene)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getOnBackButtonPressed_prog st =
      some (.ext (.user (.onBackFn s.onBackButtonPressed)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getEntries_prog st =
      some (.ext (.user (.entryList s.entries)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getPreviousEntries_prog st =
      some (.ext (.user (.entryList s.previousEntries)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getOverlaidEntries_prog st =
      some (.ext (.user (.entryList s.overlaidEntries)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getContent_prog st =
      some (contentLam, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_component1_prog st =
      some (.str s.component1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_component2_prog st =
      some (.ext (.user (.scene s.component2)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_component3_prog st =
      some (.ext (.user (.onBackFn s.component3)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_onRemove_prog
      (initComposeState [(0, .heapRef addr), (1, .ext (.user (.continuation contTag)))] default jh) =
      some (.ext .unitObj, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_getMetadata_prog st =
      some (.ext (.user (.metadataMap "empty")), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 10 DialogScene_clinit_prog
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
    exists_runJvmRes_val _ _ _ _ _ rfl rfl⟩

theorem dialogScene_toString_hashCode_equiv (s : DialogSceneModel) :
    let (addr, jh) := allocDialogScene {} s
    let st := initComposeState [(0, .heapRef addr)] default jh
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 20 DialogScene_toString_prog st =
      some (.str (s.toStringWith id sceneFormatScene sceneFormatOnBack), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dialogSceneBaseHooks 30 DialogScene_hashCode_prog st =
      some (.i32 (s.hashCodeWith sceneHashString sceneHashScene sceneHashOnBack), endSt)) := by
  dsimp only
  refine ⟨exists_runJvmRes_val _ _ _ _ _ rfl ?_, exists_runJvmRes_val _ _ _ _ _ rfl rfl⟩
  have hStr :
      "DialogScene(key=" ++ (s.key ++ (", wrappedScene=" ++
        (sceneFormatScene s.wrappedScene ++ (", onBackButtonPressed=" ++
          (sceneFormatOnBack s.onBackButtonPressed ++ ")"))))) =
      s.toStringWith id sceneFormatScene sceneFormatOnBack := by
    simp only [DialogSceneModel.toStringWith, toString, id, String.append_assoc]
    have hCat : ", onBackButtonPressed=" = ", " ++ "onBackButtonPressed=" := rfl
    rw [hCat, String.append_assoc]
  rw [← hStr]
  rfl

theorem dialogScene_copy_equiv
    (s : DialogSceneModel) (newKey : String) (newWrapped : SceneModel) (newOnBack : String) :
    let (addr, jh) := allocDialogScene {} s
    let expected := s.copy newKey newWrapped newOnBack
    ∃ newAddr endSt,
      Jvm.runJvmRes dialogSceneCopyHooks 40 DialogScene_copy_prog
        (initComposeState
          [(0, .heapRef addr), (1, .str newKey), (2, .ext (.user (.scene newWrapped))),
           (3, .ext (.user (.onBackFn newOnBack)))]
          default jh) = some (.heapRef newAddr, endSt) ∧
      readDialogScene? endSt.jvmHeap newAddr =
        some (expected, expected.entries, expected.previousEntries, expected.overlaidEntries) := by
  dsimp only
  let exp := s.copy newKey newWrapped newOnBack
  exact ⟨1, exists_runJvmRes_of_map dialogSceneCopyHooks 40 DialogScene_copy_prog _
    (fun st => readDialogScene? st.jvmHeap 1)
    (.heapRef 1) (some (exp, exp.entries, exp.previousEntries, exp.overlaidEntries)) rfl rfl⟩

theorem dialogScene_copyDefault_equiv
    (s : DialogSceneModel) (newKey : String) (newWrapped : SceneModel) (newOnBack : String)
    (mask : UInt32) :
    let (addr, jh) := allocDialogScene {} s
    let expected := s.copyDefault newKey newWrapped newOnBack mask
    ∃ newAddr endSt,
      Jvm.runJvmRes dialogSceneDefaultCopyHooks 50 DialogScene_copy_default_prog
        (initComposeState
          [(0, .heapRef addr), (1, .str newKey), (2, .ext (.user (.scene newWrapped))),
           (3, .ext (.user (.onBackFn newOnBack))), (4, .i32 mask), (5, .null)]
          default jh) = some (.heapRef newAddr, endSt) ∧
      readDialogScene? endSt.jvmHeap newAddr =
        some (expected, expected.entries, expected.previousEntries, expected.overlaidEntries) := by
  dsimp only
  let exp := s.copyDefault newKey newWrapped newOnBack mask
  let jh := (allocDialogScene {} s).2
  let st0 : Jvm.JvmState SceneExt SceneHeap := initComposeState
    [(0, .heapRef 0), (1, .str newKey), (2, .ext (.user (.scene newWrapped))),
     (3, .ext (.user (.onBackFn newOnBack))), (4, .i32 mask), (5, .null)]
    (default : SceneHeap) jh
  refine ⟨1, exists_runJvmRes_of_map dialogSceneDefaultCopyHooks 50 DialogScene_copy_default_prog st0
    (fun st => readDialogScene? st.jvmHeap 1)
    (.heapRef 1) (some (exp, exp.entries, exp.previousEntries, exp.overlaidEntries)) rfl ?_⟩
  have hTo3 : Jvm.runJvmResFast dialogSceneDefaultCopyHooks 50 DialogScene_copy_default_prog
      0 DialogScene_copy_default_prog st0 =
      Jvm.runJvmResFast dialogSceneDefaultCopyHooks 47 DialogScene_copy_default_prog
      3 (DialogScene_copy_default_prog.drop 3) ⟨3, [.i32 (mask &&& 1)], st0.locals, jh, default⟩ :=
    runJvmResFast_of_stepSceneUntil dialogSceneDefaultCopyHooks 3 _ _ _ _ _ _ _ _ rfl
  rw [hTo3]
  have hB1 : ∀ (k1 : String) (f7 : Nat) (locs7 : Nat → SceneVal),
      f7 ≥ 35 →
      locs7 0 = .heapRef 0 →
      locs7 1 = .str k1 →
      locs7 2 = .ext (.user (.scene newWrapped)) →
      locs7 3 = .ext (.user (.onBackFn newOnBack)) →
      locs7 4 = .i32 mask →
      let wFinal := if (mask &&& 2) != 0 then s.wrappedScene else newWrapped
      let oFinal := if (mask &&& 4) != 0 then s.onBackButtonPressed else newOnBack
      let exp1 : DialogSceneModel := ⟨k1, wFinal, oFinal⟩
      (Jvm.runJvmResFast dialogSceneDefaultCopyHooks f7 DialogScene_copy_default_prog
        7 (DialogScene_copy_default_prog.drop 7) ⟨7, [], locs7, jh, default⟩).map
        (fun p => (p.1, readDialogScene? p.2.jvmHeap 1)) =
      some (.heapRef 1, some (exp1, exp1.entries, exp1.previousEntries, exp1.overlaidEntries)) := by
    intro k1 f7 locs7 hf7 hL0 hL1 hL2 hL3 hL4
    obtain ⟨f', rfl⟩ : ∃ f', f7 = f' + 20 := ⟨f7 - 20, by omega⟩
    have hLocs7 : locs7 = fun k => match k with
      | 0 => .heapRef 0 | 1 => .str k1 | 2 => .ext (.user (.scene newWrapped))
      | 3 => .ext (.user (.onBackFn newOnBack)) | 4 => .i32 mask | n => locs7 n := by
      funext k
      match k with
      | 0 => exact hL0
      | 1 => exact hL1
      | 2 => exact hL2
      | 3 => exact hL3
      | 4 => exact hL4
      | _ + 5 => rfl
    rw [hLocs7]
    let locs7' : Nat → SceneVal := fun k => match k with
      | 0 => .heapRef 0 | 1 => .str k1 | 2 => .ext (.user (.scene newWrapped))
      | 3 => .ext (.user (.onBackFn newOnBack)) | 4 => .i32 mask | n => locs7 n
    have hTo10 : Jvm.runJvmResFast dialogSceneDefaultCopyHooks (f' + 20) DialogScene_copy_default_prog
        7 (DialogScene_copy_default_prog.drop 7) ⟨7, [], locs7', jh, default⟩ =
        Jvm.runJvmResFast dialogSceneDefaultCopyHooks (f' + 17) DialogScene_copy_default_prog
        10 (DialogScene_copy_default_prog.drop 10) ⟨10, [.i32 (mask &&& 2)], locs7', jh, default⟩ :=
      runJvmResFast_of_stepSceneUntil dialogSceneDefaultCopyHooks 10 _ _ _ _ _ _ _ _ rfl
    have hIf10 := runJvmResFast_ifeq_i32 dialogSceneDefaultCopyHooks (f' + 16) 10 14
      DialogScene_copy_default_prog (DialogScene_copy_default_prog.drop 10)
      (DialogScene_copy_default_prog.drop 11) (mask &&& 2) [] locs7' jh default rfl rfl
    rw [hTo10, hIf10]
    have hFinish : ∀ (w2 : SceneModel) (f14 : Nat) (locs14 : Nat → SceneVal),
        f14 ≥ 15 →
        locs14 0 = .heapRef 0 →
        locs14 1 = .str k1 →
        locs14 2 = .ext (.user (.scene w2)) →
        locs14 3 = .ext (.user (.onBackFn newOnBack)) →
        locs14 4 = .i32 mask →
        let oFinal := if (mask &&& 4) != 0 then s.onBackButtonPressed else newOnBack
        let exp2 : DialogSceneModel := ⟨k1, w2, oFinal⟩
        (Jvm.runJvmResFast dialogSceneDefaultCopyHooks f14 DialogScene_copy_default_prog
          14 (DialogScene_copy_default_prog.drop 14) ⟨14, [], locs14, jh, default⟩).map
          (fun p => (p.1, readDialogScene? p.2.jvmHeap 1)) =
        some (.heapRef 1, some (exp2, exp2.entries, exp2.previousEntries, exp2.overlaidEntries)) := by
      intro w2 f14 locs14 hf14 h0 h1 h2 h3 h4
      obtain ⟨g, rfl⟩ : ∃ g, f14 = g + 15 := ⟨f14 - 15, by omega⟩
      have hLocs14 : locs14 = fun k => match k with
        | 0 => .heapRef 0 | 1 => .str k1 | 2 => .ext (.user (.scene w2))
        | 3 => .ext (.user (.onBackFn newOnBack)) | 4 => .i32 mask | n => locs14 n := by
        funext k
        match k with
        | 0 => exact h0
        | 1 => exact h1
        | 2 => exact h2
        | 3 => exact h3
        | 4 => exact h4
        | _ + 5 => rfl
      rw [hLocs14]
      let locs14' : Nat → SceneVal := fun k => match k with
        | 0 => .heapRef 0 | 1 => .str k1 | 2 => .ext (.user (.scene w2))
        | 3 => .ext (.user (.onBackFn newOnBack)) | 4 => .i32 mask | n => locs14 n
      have hTo17 : Jvm.runJvmResFast dialogSceneDefaultCopyHooks (g + 15) DialogScene_copy_default_prog
          14 (DialogScene_copy_default_prog.drop 14) ⟨14, [], locs14', jh, default⟩ =
          Jvm.runJvmResFast dialogSceneDefaultCopyHooks (g + 12) DialogScene_copy_default_prog
          17 (DialogScene_copy_default_prog.drop 17) ⟨17, [.i32 (mask &&& 4)], locs14', jh, default⟩ :=
        runJvmResFast_of_stepSceneUntil dialogSceneDefaultCopyHooks 17 _ _ _ _ _ _ _ _ rfl
      have hIf17 := runJvmResFast_ifeq_i32 dialogSceneDefaultCopyHooks (g + 11) 17 21
        DialogScene_copy_default_prog (DialogScene_copy_default_prog.drop 17)
        (DialogScene_copy_default_prog.drop 18) (mask &&& 4) [] locs14' jh default rfl rfl
      rw [hTo17, hIf17]
      cases hm4 : ((mask &&& 4) == 0) with
      | true =>
        simp only [↓reduceIte, bne, hm4, Bool.not_true, Bool.false_eq_true]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bne, hm4, Bool.not_false]
        rfl
    cases hm2 : ((mask &&& 2) == 0) with
    | true =>
      simp only [↓reduceIte, bne, hm2, Bool.not_true, Bool.false_eq_true]
      exact hFinish newWrapped (f' + 16) locs7' (by omega) rfl rfl rfl rfl rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bne, hm2, Bool.not_false]
      have hTo14 : Jvm.runJvmResFast dialogSceneDefaultCopyHooks (f' + 16) DialogScene_copy_default_prog
          11 (DialogScene_copy_default_prog.drop 11) ⟨11, [], locs7', jh, default⟩ =
          Jvm.runJvmResFast dialogSceneDefaultCopyHooks (f' + 13) DialogScene_copy_default_prog
          14 (DialogScene_copy_default_prog.drop 14)
            ⟨14, [], Jvm.setLocal locs7' 2 (.ext (.user (.scene s.wrappedScene))), jh, default⟩ :=
        runJvmResFast_of_stepSceneUntil dialogSceneDefaultCopyHooks 14 _ _ _ _ _ _ _ _ rfl
      rw [hTo14]
      exact hFinish s.wrappedScene (f' + 13) _ (by omega) rfl rfl rfl rfl rfl
  have hIf3 := runJvmResFast_ifeq_i32 dialogSceneDefaultCopyHooks 46 3 7
    DialogScene_copy_default_prog (DialogScene_copy_default_prog.drop 3)
    (DialogScene_copy_default_prog.drop 4) (mask &&& 1) [] st0.locals jh default rfl rfl
  rw [hIf3]
  cases hm1 : ((mask &&& 1) == 0) with
  | true =>
    simp only [↓reduceIte, exp, DialogSceneModel.copyDefault, bne, hm1, Bool.not_true, Bool.false_eq_true]
    exact hB1 newKey 46 st0.locals (by omega) rfl rfl rfl rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, exp, DialogSceneModel.copyDefault, bne, hm1, Bool.not_false]
    have hTo7 : Jvm.runJvmResFast dialogSceneDefaultCopyHooks 46 DialogScene_copy_default_prog
        4 (DialogScene_copy_default_prog.drop 4) ⟨4, [], st0.locals, jh, default⟩ =
        Jvm.runJvmResFast dialogSceneDefaultCopyHooks 43 DialogScene_copy_default_prog
        7 (DialogScene_copy_default_prog.drop 7)
          ⟨7, [], Jvm.setLocal st0.locals 1 (.str s.key), jh, default⟩ :=
      runJvmResFast_of_stepSceneUntil dialogSceneDefaultCopyHooks 7 _ _ _ _ _ _ _ _ rfl
    rw [hTo7]
    exact hB1 s.key 43 _ (by omega) rfl rfl rfl rfl rfl

theorem dialogScene_equals_equiv (a b : DialogSceneModel) :
    let (addrA, jh1) := allocDialogScene {} a
    let (addrB, jh2) := allocDialogScene jh1 b
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 50 DialogScene_equals_prog
        (initComposeState [(0, .heapRef addrA), (1, .heapRef addrA)] default jh2) =
        some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 50 DialogScene_equals_prog
        (initComposeState [(0, .heapRef addrA), (1, .null)] default jh2) =
        some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 50 DialogScene_equals_prog
        (initComposeState [(0, .heapRef addrA), (1, .heapRef addrB)] default jh2) =
        some (.i32 (if a.equals b then 1 else 0), endSt)) := by
  dsimp only
  refine ⟨exists_runJvmRes_val _ _ _ _ _ rfl rfl, exists_runJvmRes_val _ _ _ _ _ rfl rfl, ?_⟩
  rcases a with ⟨ak, aw, ao⟩
  rcases b with ⟨bk, bw, bo⟩
  apply exists_runJvmRes_val _ _ _ _ _ rfl
  let jh2 := (allocDialogScene (allocDialogScene {} ⟨ak, aw, ao⟩).2 ⟨bk, bw, bo⟩).2
  let st0 : Jvm.JvmState SceneExt SceneHeap :=
    initComposeState [(0, .heapRef 0), (1, .heapRef 1)] (default : SceneHeap) jh2
  let locs2 := Jvm.setLocal st0.locals 2 (.heapRef 1)
  have hTo17 : Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
      0 DialogScene_equals_prog st0 =
      Jvm.runJvmResFast dialogSceneBaseHooks 37 DialogScene_equals_prog
      17 (DialogScene_equals_prog.drop 17) ⟨17, [.str bk, .str ak], locs2, jh2, default⟩ :=
    runJvmResFast_of_stepSceneUntil dialogSceneBaseHooks 17 _ _ _ _ _ _ _ _ rfl
  by_cases hk : ak = bk
  · subst hk
    have hEq17 := runJvmResFast_areEqual_true dialogSceneBaseHooks 36 17
      DialogScene_equals_prog (DialogScene_equals_prog.drop 17) (DialogScene_equals_prog.drop 18)
      (.str ak) [] locs2 jh2 default rfl rfl (by change (ak == ak) = true; exact beq_self_eq_true ak)
    have h18To25 : Jvm.runJvmResFast dialogSceneBaseHooks 36 DialogScene_equals_prog
        18 (DialogScene_equals_prog.drop 18) ⟨18, [.bool true], locs2, jh2, default⟩ =
        Jvm.runJvmResFast dialogSceneBaseHooks 31 DialogScene_equals_prog
        25 (DialogScene_equals_prog.drop 25)
          ⟨25, [.ext (.user (.scene bw)), .ext (.user (.scene aw))], locs2, jh2, default⟩ :=
      runJvmResFast_of_stepSceneUntil dialogSceneBaseHooks 25 _ _ _ _ _ _ _ _ rfl
    have hTo25 : Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
        0 DialogScene_equals_prog st0 =
        Jvm.runJvmResFast dialogSceneBaseHooks 31 DialogScene_equals_prog
        25 (DialogScene_equals_prog.drop 25)
          ⟨25, [.ext (.user (.scene bw)), .ext (.user (.scene aw))], locs2, jh2, default⟩ :=
      (hTo17.trans hEq17).trans h18To25
    have hBeqUser : ∀ (u1 u2 : SceneUserExt),
        dialogSceneBaseHooks.beqExt (.user u1) (.user u2) =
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
    have hSceneModeled : ∀ x : SceneModel,
        Jvm.JvmVal.equalsModeled jh2 (fun e => dialogSceneBaseHooks.beqExt e e)
          (.ext (.user (.scene x))) = true := by
      intro x
      change dialogSceneBaseHooks.beqExt (.user (.scene x)) (.user (.scene x)) = true
      rw [hBeqUser]; simp
    have hOnBackModeled : ∀ x : String,
        Jvm.JvmVal.equalsModeled jh2 (fun e => dialogSceneBaseHooks.beqExt e e)
          (.ext (.user (.onBackFn x))) = true := by
      intro x
      change dialogSceneBaseHooks.beqExt (.user (.onBackFn x)) (.user (.onBackFn x)) = true
      rw [hBeqUser]; simp
    by_cases hw : aw = bw
    · subst hw
      have hEq25 := runJvmResFast_areEqual_true dialogSceneBaseHooks 30 25
        DialogScene_equals_prog (DialogScene_equals_prog.drop 25) (DialogScene_equals_prog.drop 26)
        (.ext (.user (.scene aw))) [] locs2 jh2 default rfl (hSceneModeled aw)
        (by change dialogSceneBaseHooks.beqExt (.user (.scene aw)) (.user (.scene aw)) = true
            rw [hBeqUser]; simp)
      have h26To33 : Jvm.runJvmResFast dialogSceneBaseHooks 30 DialogScene_equals_prog
          26 (DialogScene_equals_prog.drop 26) ⟨26, [.bool true], locs2, jh2, default⟩ =
          Jvm.runJvmResFast dialogSceneBaseHooks 25 DialogScene_equals_prog
          33 (DialogScene_equals_prog.drop 33)
            ⟨33, [.ext (.user (.onBackFn bo)), .ext (.user (.onBackFn ao))], locs2, jh2, default⟩ :=
        runJvmResFast_of_stepSceneUntil dialogSceneBaseHooks 33 _ _ _ _ _ _ _ _ rfl
      have hTo33 : Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
          0 DialogScene_equals_prog st0 =
          Jvm.runJvmResFast dialogSceneBaseHooks 25 DialogScene_equals_prog
          33 (DialogScene_equals_prog.drop 33)
            ⟨33, [.ext (.user (.onBackFn bo)), .ext (.user (.onBackFn ao))], locs2, jh2, default⟩ :=
        (hTo25.trans hEq25).trans h26To33
      by_cases ho : ao = bo
      · subst ho
        have hEq : (DialogSceneModel.mk ak aw ao).equals ⟨ak, aw, ao⟩ = true := by
          simp [DialogSceneModel.equals]
        rw [hEq]
        change (Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
          0 DialogScene_equals_prog st0).map Prod.fst = some (.i32 1)
        have hEq33 := runJvmResFast_areEqual_true dialogSceneBaseHooks 24 33
          DialogScene_equals_prog (DialogScene_equals_prog.drop 33) (DialogScene_equals_prog.drop 34)
          (.ext (.user (.onBackFn ao))) [] locs2 jh2 default rfl (hOnBackModeled ao)
          (by change dialogSceneBaseHooks.beqExt (.user (.onBackFn ao)) (.user (.onBackFn ao)) = true
              rw [hBeqUser]; simp)
        rw [hTo33, hEq33]
        rfl
      · have hne : (ao == bo) = false := beq_false_of_ne ho
        have hEq : (DialogSceneModel.mk ak aw ao).equals ⟨ak, aw, bo⟩ = false := by
          simp [DialogSceneModel.equals, hne]
        rw [hEq]
        change (Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
          0 DialogScene_equals_prog st0).map Prod.fst = some (.i32 0)
        have hEq33 := runJvmResFast_areEqual_false dialogSceneBaseHooks 24 33
          DialogScene_equals_prog (DialogScene_equals_prog.drop 33) (DialogScene_equals_prog.drop 34)
          (.ext (.user (.onBackFn ao))) (.ext (.user (.onBackFn bo))) [] locs2 jh2 default rfl
          ⟨hOnBackModeled ao, hOnBackModeled bo⟩
          (by change dialogSceneBaseHooks.beqExt (.user (.onBackFn ao)) (.user (.onBackFn bo)) = false
              rw [hBeqUser]; simp [ho])
        rw [hTo33, hEq33]
        rfl
    · have hne : (aw == bw) = false := beq_false_of_ne hw
      have hEq : (DialogSceneModel.mk ak aw ao).equals ⟨ak, bw, bo⟩ = false := by
        simp [DialogSceneModel.equals, hne]
      rw [hEq]
      change (Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
        0 DialogScene_equals_prog st0).map Prod.fst = some (.i32 0)
      have hEq25 := runJvmResFast_areEqual_false dialogSceneBaseHooks 30 25
        DialogScene_equals_prog (DialogScene_equals_prog.drop 25) (DialogScene_equals_prog.drop 26)
        (.ext (.user (.scene aw))) (.ext (.user (.scene bw))) [] locs2 jh2 default rfl
        ⟨hSceneModeled aw, hSceneModeled bw⟩
        (by change dialogSceneBaseHooks.beqExt (.user (.scene aw)) (.user (.scene bw)) = false
            rw [hBeqUser]; simp [hw])
      rw [hTo25, hEq25]
      rfl
  · have hne : (ak == bk) = false := beq_false_of_ne hk
    have hEq : (DialogSceneModel.mk ak aw ao).equals ⟨bk, bw, bo⟩ = false := by
      simp [DialogSceneModel.equals, hne]
    rw [hEq]
    change (Jvm.runJvmResFast dialogSceneBaseHooks 50 DialogScene_equals_prog
      0 DialogScene_equals_prog st0).map Prod.fst = some (.i32 0)
    have hEq17 := runJvmResFast_areEqual_false dialogSceneBaseHooks 36 17
      DialogScene_equals_prog (DialogScene_equals_prog.drop 17) (DialogScene_equals_prog.drop 18)
      (.str ak) (.str bk) [] locs2 jh2 default rfl ⟨rfl, rfl⟩
      (by change (ak == bk) = false; exact hne)
    rw [hTo17, hEq17]
    rfl

/-! ### 2. `DialogScene` `@Composable content` Lambda Chain (4 `*_prog`s) -/

theorem dialogScene_content_lambdas_equiv (s : DialogSceneModel) :
    let (addr, jh) := allocDialogScene {} s
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 60 DialogScene_content_lambda_0_0_0_0_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)] sceneLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = s.wrappedScene.contentUi) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneContentL3Hooks 80 DialogScene_content_lambda_0_0_0_prog
        (initComposeState
          [(0, .heapRef addr), (1, .ext (.user .sharedTransitionScope)), (2, .ext .composer), (3, .i32 0)]
          sceneLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .custom "CompositionLocalProvider" [("LocalSharedTransitionScope", "null")] []
            s.wrappedScene.contentUi ]) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneContentL2Hooks 80 DialogScene_content_lambda_0_0_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)] sceneLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .custom "SharedTransitionLayout" [] []
            [ .custom "CompositionLocalProvider" [("LocalSharedTransitionScope", "null")] []
                s.wrappedScene.contentUi ] ]) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneContentL1Hooks 80 DialogScene_content_lambda_0_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)] sceneLambdaInitHeap jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = dialogSceneContentUi s.onBackButtonPressed s.wrappedScene.contentUi) := by
  dsimp only
  exact ⟨
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl,
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.heap.rootNodes) _ _ rfl rfl⟩

/-! ### 3. `DialogSceneStrategy` Methods & Universal Loop Induction (4 `*_prog`s) -/

theorem dialogSceneStrategy_init_then_clinit_equiv (wrappedResult otherResult : Option SceneModel) :
    let (addr0, jh0) := ({} : Jvm.JvmHeap SceneExt).alloc (.instance dialogSceneStrategyClassName
      [("wrappedSceneStrategy", .null)])
    let (addr1, jh1) := allocDialogSceneStrategy {} wrappedResult
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 20 DialogSceneStrategy_init_prog
        (initComposeState [(0, .heapRef addr0), (1, .ext (.user (.wrappedStrategy wrappedResult)))]
          default jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? addr0 = some (.instance dialogSceneStrategyClassName
        [("wrappedSceneStrategy", .ext (.user (.wrappedStrategy wrappedResult)))])) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 10 DialogSceneStrategy_then_prog
        (initComposeState [(0, .heapRef addr1), (1, .ext (.user (.wrappedStrategy otherResult)))]
          default jh1) =
        some (.ext (.user (.chainedStrategy dialogSceneStrategyClassName "other")), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dialogSceneBaseHooks 10 DialogSceneStrategy_clinit_prog
        (initComposeState []) = some (.unit, endSt)) := by
  dsimp only
  exact ⟨
    exists_runJvmRes_of_map _ _ _ _ (fun (st : Jvm.JvmState SceneExt SceneHeap) => st.jvmHeap.get? 0) _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl,
    exists_runJvmRes_val _ _ _ _ _ rfl rfl⟩

/-- Canonical 2-object JVM heap during `DialogSceneStrategy.calculateScene` iteration:
    slot 0 is the `DialogSceneStrategy` receiver and slot 1 is the `NavEntryListIterator`. -/
private def dialogIterHeap (ws : SceneModel) (rem : List NavEntryModel) : Jvm.JvmHeap SceneExt :=
  { objects := #[
      .instance dialogSceneStrategyClassName [("wrappedSceneStrategy", .ext (.user (.wrappedStrategy (some ws))))],
      .instance navEntryIteratorClassName [("remaining", .ext (.user (.entryList rem)))]
    ]
    statics := [] }

/-- Flat O(1) local-variable table during the `DialogSceneStrategy.calculateScene` iterator loop. -/
private def dialogLoopLocals (onBack : String) (ws : SceneModel)
    (l7 l8 l9 l10 : SceneVal) (rest : Nat → SceneVal) : Nat → SceneVal
  | 1 => .ext (.user (.strategyScope onBack))
  | 3 => .ext (.user (.scene ws))
  | 6 => .heapRef 1
  | 7 => l7
  | 8 => l8
  | 9 => l9
  | 10 => l10
  | k => rest k

private theorem dialogLoopLocals_update
    (onBack : String) (ws : SceneModel) (e : NavEntryModel)
    (l7 l8 l9 l10 : SceneVal) (rest : Nat → SceneVal) :
    Jvm.setLocal
      (Jvm.setLocal
        (Jvm.setLocal
          (Jvm.setLocal (dialogLoopLocals onBack ws l7 l8 l9 l10 rest) 7 (.ext (.user (.navEntry e))))
          8 (.ext (.user (.navEntry e))))
        9 (.i32 0))
      10 (.ext (.user (.entryValue e))) =
    dialogLoopLocals onBack ws
      (.ext (.user (.navEntry e))) (.ext (.user (.navEntry e)))
      (.i32 0) (.ext (.user (.entryValue e))) rest := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | k + 11 => rfl

private theorem dialogLoop_step_nil
    (ws : SceneModel) (onBack : String)
    (l7 l8 l9 l10 : SceneVal) (restLocs : Nat → SceneVal) :
    stepSceneUntil dialogSceneCopyHooks 77 5
      DialogSceneStrategy_calculateScene_prog 40 (DialogSceneStrategy_calculateScene_prog.drop 40)
      ⟨40, [], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws [], default⟩ =
      some (1, DialogSceneStrategy_calculateScene_prog.drop 77,
        ⟨77, [.i32 1], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws [], default⟩) :=
  rfl

private theorem dialogLoop_step_none
    (ws : SceneModel) (onBack : String) (ck ct : String) (lv dv : Option Bool) (rest : List NavEntryModel)
    (l7 l8 l9 l10 : SceneVal) (restLocs : Nat → SceneVal) :
    let e0 : NavEntryModel := ⟨ck, none, lv, dv, ct⟩
    stepSceneUntil dialogSceneCopyHooks 77 40
      DialogSceneStrategy_calculateScene_prog 40 (DialogSceneStrategy_calculateScene_prog.drop 40)
      ⟨40, [], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws (e0 :: rest), default⟩ =
      some (14, DialogSceneStrategy_calculateScene_prog.drop 77,
        ⟨77, [.i32 0],
          dialogLoopLocals onBack ws
            (.ext (.user (.navEntry e0))) (.ext (.user (.navEntry e0)))
            (.i32 0) (.ext (.user (.entryValue e0))) restLocs,
          dialogIterHeap ws rest, default⟩) := by
  dsimp only
  rw [← dialogLoopLocals_update]
  rfl

private theorem dialogLoop_step_false
    (ws : SceneModel) (onBack : String) (ck ct : String) (lv dv : Option Bool) (rest : List NavEntryModel)
    (l7 l8 l9 l10 : SceneVal) (restLocs : Nat → SceneVal) :
    let e0 : NavEntryModel := ⟨ck, some false, lv, dv, ct⟩
    stepSceneUntil dialogSceneCopyHooks 77 40
      DialogSceneStrategy_calculateScene_prog 40 (DialogSceneStrategy_calculateScene_prog.drop 40)
      ⟨40, [], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws (e0 :: rest), default⟩ =
      some (9, DialogSceneStrategy_calculateScene_prog.drop 77,
        ⟨77, [.i32 0],
          dialogLoopLocals onBack ws
            (.ext (.user (.navEntry e0))) (.ext (.user (.navEntry e0)))
            (.i32 0) (.ext (.user (.entryValue e0))) restLocs,
          dialogIterHeap ws rest, default⟩) := by
  dsimp only
  rw [← dialogLoopLocals_update]
  rfl

private theorem dialogLoop_step_true
    (ws : SceneModel) (onBack : String) (ck ct : String) (lv dv : Option Bool) (rest : List NavEntryModel)
    (l7 l8 l9 l10 : SceneVal) (restLocs : Nat → SceneVal) :
    let e0 : NavEntryModel := ⟨ck, some true, lv, dv, ct⟩
    stepSceneUntil dialogSceneCopyHooks 40 39
      DialogSceneStrategy_calculateScene_prog 41 (DialogSceneStrategy_calculateScene_prog.drop 41)
      ⟨41, [.heapRef 1], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws (e0 :: rest), default⟩ =
      some (11, DialogSceneStrategy_calculateScene_prog.drop 40,
        ⟨40, [],
          dialogLoopLocals onBack ws
            (.ext (.user (.navEntry e0))) (.ext (.user (.navEntry e0)))
            (.i32 0) (.ext (.user (.entryValue e0))) restLocs,
          dialogIterHeap ws rest, default⟩) := by
  dsimp only
  rw [← dialogLoopLocals_update]
  rfl

/-- Universal loop-induction lemma for `DialogSceneStrategy.calculateScene` PC 40..77:
    iterating over any remaining `rem : List NavEntryModel` terminates at PC 77 with
    `.i32 (if rem.all NavEntryModel.isDialogableTrue then 1 else 0)` on top of the stack. -/
private theorem dialogSceneStrategy_loop_equiv
    (ws : SceneModel) (onBack : String)
    (rem : List NavEntryModel) (fuel : Nat) (hFuel : rem.length * 40 + 20 ≤ fuel)
    (l7 l8 l9 l10 : SceneVal) (restLocs : Nat → SceneVal) :
    ∃ (remFuel : Nat) (l7' l8' l9' l10' : SceneVal) (remEnd : List NavEntryModel),
      remFuel ≥ fuel - (rem.length * 40 + 10) ∧
      Jvm.runJvmResFast dialogSceneCopyHooks fuel DialogSceneStrategy_calculateScene_prog
        40 (DialogSceneStrategy_calculateScene_prog.drop 40)
        ⟨40, [], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws rem, default⟩ =
      Jvm.runJvmResFast dialogSceneCopyHooks remFuel DialogSceneStrategy_calculateScene_prog
        77 (DialogSceneStrategy_calculateScene_prog.drop 77)
        ⟨77, [.i32 (if rem.all NavEntryModel.isDialogableTrue then 1 else 0)],
          dialogLoopLocals onBack ws l7' l8' l9' l10' restLocs, dialogIterHeap ws remEnd, default⟩ := by
  induction rem generalizing fuel l7 l8 l9 l10 with
  | nil =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 5 := ⟨fuel - 5, by omega⟩
    have hStep := stepSceneUntil_add_fuel dialogSceneCopyHooks 77 5 f' _ _ _ _ _ _ _
      (dialogLoop_step_nil ws onBack l7 l8 l9 l10 restLocs)
    exact ⟨f' + 1, l7, l8, l9, l10, [], by omega,
      runJvmResFast_of_stepSceneUntil dialogSceneCopyHooks 77 _ _ _ _ _ _ _ _ hStep⟩
  | cons e rest ih =>
    have hLen : (e :: rest).length = rest.length + 1 := rfl
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 40 := ⟨fuel - 40, by omega⟩
    rcases e with ⟨ck, dlg, lv, dv, ct⟩
    cases dlg with
    | none =>
      have hStep := stepSceneUntil_add_fuel dialogSceneCopyHooks 77 40 f' _ _ _ _ _ _ _
        (dialogLoop_step_none ws onBack ck ct lv dv rest l7 l8 l9 l10 restLocs)
      exact ⟨f' + 14, _, _, _, _, rest, by omega,
        runJvmResFast_of_stepSceneUntil dialogSceneCopyHooks 77 _ _ _ _ _ _ _ _ hStep⟩
    | some isDlg =>
      cases isDlg with
      | false =>
        have hStep := stepSceneUntil_add_fuel dialogSceneCopyHooks 77 40 f' _ _ _ _ _ _ _
          (dialogLoop_step_false ws onBack ck ct lv dv rest l7 l8 l9 l10 restLocs)
        exact ⟨f' + 9, _, _, _, _, rest, by omega,
          runJvmResFast_of_stepSceneUntil dialogSceneCopyHooks 77 _ _ _ _ _ _ _ _ hStep⟩
      | true =>
        let e0 : NavEntryModel := ⟨ck, some true, lv, dv, ct⟩
        have hFirst : Jvm.runJvmResFast dialogSceneCopyHooks (f' + 40)
            DialogSceneStrategy_calculateScene_prog 40 (DialogSceneStrategy_calculateScene_prog.drop 40)
            ⟨40, [], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws (e0 :: rest), default⟩ =
            Jvm.runJvmResFast dialogSceneCopyHooks (f' + 39)
            DialogSceneStrategy_calculateScene_prog 41 (DialogSceneStrategy_calculateScene_prog.drop 41)
            ⟨41, [.heapRef 1], dialogLoopLocals onBack ws l7 l8 l9 l10 restLocs, dialogIterHeap ws (e0 :: rest), default⟩ := by
          have hDrop40 : DialogSceneStrategy_calculateScene_prog.drop 40 =
              .aload 6 :: DialogSceneStrategy_calculateScene_prog.drop 41 := rfl
          rw [hDrop40]
          exact Jvm.runJvmResFast_step_of_stepInstr (hooks := dialogSceneCopyHooks)
            rfl (fun h => by cases h.1) rfl rfl
        have hStep := stepSceneUntil_add_fuel dialogSceneCopyHooks 40 39 f' _ _ _ _ _ _ _
          (dialogLoop_step_true ws onBack ck ct lv dv rest l7 l8 l9 l10 restLocs)
        have hToLoop := runJvmResFast_of_stepSceneUntil dialogSceneCopyHooks 40 _ _ _ _ _ _ _ _ hStep
        rcases ih (f' + 11) (by omega)
            (.ext (.user (.navEntry e0))) (.ext (.user (.navEntry e0)))
            (.i32 0) (.ext (.user (.entryValue e0))) with
          ⟨remFuel, l7', l8', l9', l10', remEnd, hRem, hRest⟩
        refine ⟨remFuel, l7', l8', l9', l10', remEnd, by omega, ?_⟩
        exact (hFirst.trans hToLoop).trans hRest

private theorem dialogStrategy_prefix_step
    (wKey wTag onBack : String) (wPrev entries : List NavEntryModel)
    (e0 : NavEntryModel) (rest0 : List NavEntryModel) :
    let ws1 : SceneModel := ⟨wKey, e0 :: rest0, wPrev, wTag⟩
    let st0 : Jvm.JvmState SceneExt SceneHeap := initComposeState
      [(0, .heapRef 0), (1, .ext (.user (.strategyScope onBack))),
       (2, .ext (.user (.entryList entries)))]
      (default : SceneHeap) (allocDialogSceneStrategy {} (some ws1)).2
    let restLocs0 : Nat → SceneVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal st0.locals 5 (.ext (.user (.wrappedStrategy (some ws1)))))
        6 (.i32 0))
        3 (.ext (.user (.scene ws1))))
        4 (.ext (.user (.entryList (e0 :: rest0)))))
        5 (.i32 0))
        6 (.heapRef 1)
    stepSceneUntil dialogSceneCopyHooks 40 40
      DialogSceneStrategy_calculateScene_prog 0 DialogSceneStrategy_calculateScene_prog st0 =
      some (5, DialogSceneStrategy_calculateScene_prog.drop 40,
        ⟨40, [], dialogLoopLocals onBack ws1 (.i32 0) (.i32 0) (.i32 0) (.i32 0) restLocs0,
          dialogIterHeap ws1 (e0 :: rest0), default⟩) := by
  dsimp only
  have hLocsEq :
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (initComposeState
          [(0, .heapRef 0), (1, .ext (.user (.strategyScope onBack))),
           (2, .ext (.user (.entryList entries)))]
          (default : SceneHeap) (allocDialogSceneStrategy {} (some ⟨wKey, e0 :: rest0, wPrev, wTag⟩)).2).locals
          5 (.ext (.user (.wrappedStrategy (some ⟨wKey, e0 :: rest0, wPrev, wTag⟩)))))
        6 (.i32 0))
        3 (.ext (.user (.scene ⟨wKey, e0 :: rest0, wPrev, wTag⟩))))
        4 (.ext (.user (.entryList (e0 :: rest0)))))
        5 (.i32 0))
        6 (.heapRef 1)) =
      dialogLoopLocals onBack ⟨wKey, e0 :: rest0, wPrev, wTag⟩
        (.i32 0) (.i32 0) (.i32 0) (.i32 0)
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (initComposeState
            [(0, .heapRef 0), (1, .ext (.user (.strategyScope onBack))),
             (2, .ext (.user (.entryList entries)))]
            (default : SceneHeap) (allocDialogSceneStrategy {} (some ⟨wKey, e0 :: rest0, wPrev, wTag⟩)).2).locals
            5 (.ext (.user (.wrappedStrategy (some ⟨wKey, e0 :: rest0, wPrev, wTag⟩)))))
          6 (.i32 0))
          3 (.ext (.user (.scene ⟨wKey, e0 :: rest0, wPrev, wTag⟩))))
          4 (.ext (.user (.entryList (e0 :: rest0)))))
          5 (.i32 0))
          6 (.heapRef 1)) := by
    funext k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | k + 11 => rfl
  rw [← hLocsEq]
  rfl

/-- End-to-end equivalence for `DialogSceneStrategy.calculateScene` over arbitrary entry lists
    (all 3 outcomes: wrapped returns `null`, all entries dialogable → wrapped in `DialogScene`,
    or some entry not dialogable → passthrough `wrappedScene`). -/
theorem dialogSceneStrategy_calculateScene_equiv
    (wrappedResult : Option SceneModel) (entries : List NavEntryModel) (onBack : String) :
    let (stratAddr, jh0) := allocDialogSceneStrategy {} wrappedResult
    let fuel := (wrappedResult.map (fun s => s.entries.length)).getD 0 * 40 + 80
    let st0 := initComposeState
      [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
       (2, .ext (.user (.entryList entries)))]
      default jh0
    match calculateDialogScene wrappedResult onBack with
    | .none =>
      ∃ endSt,
        Jvm.runJvmRes dialogSceneCopyHooks fuel DialogSceneStrategy_calculateScene_prog st0 =
          some (.null, endSt)
    | .wrapped ws =>
      ∃ endSt,
        Jvm.runJvmRes dialogSceneCopyHooks fuel DialogSceneStrategy_calculateScene_prog st0 =
          some (.ext (.user (.scene ws)), endSt)
    | .dialog ds =>
      ∃ dlgAddr endSt,
        Jvm.runJvmRes dialogSceneCopyHooks fuel DialogSceneStrategy_calculateScene_prog st0 =
          some (.heapRef dlgAddr, endSt) ∧
        readDialogScene? endSt.jvmHeap dlgAddr =
          some (ds, ds.entries, ds.previousEntries, ds.overlaidEntries) := by
  dsimp only
  cases wrappedResult with
  | none =>
    simp only [calculateDialogScene, Option.map_none, Option.getD_none]
    exact exists_runJvmRes_val _ _ _ _ _ rfl rfl
  | some ws =>
    rcases ws with ⟨wKey, wEntries, wPrev, wTag⟩
    cases wEntries with
    | nil =>
      let ws0 : SceneModel := ⟨wKey, [], wPrev, wTag⟩
      let ds0 : DialogSceneModel := { key := wKey, wrappedScene := ws0, onBackButtonPressed := onBack }
      change ∃ dlgAddr endSt,
        Jvm.runJvmRes dialogSceneCopyHooks (0 * 40 + 80) DialogSceneStrategy_calculateScene_prog
          (initComposeState
            [(0, .heapRef 0), (1, .ext (.user (.strategyScope onBack))),
             (2, .ext (.user (.entryList entries)))]
            default (allocDialogSceneStrategy {} (some ws0)).2) =
          some (.heapRef dlgAddr, endSt) ∧
        readDialogScene? endSt.jvmHeap dlgAddr =
          some (ds0, ds0.entries, ds0.previousEntries, ds0.overlaidEntries)
      exact ⟨1, exists_runJvmRes_of_map dialogSceneCopyHooks (0 * 40 + 80)
        DialogSceneStrategy_calculateScene_prog _
        (fun st => readDialogScene? st.jvmHeap 1)
        (.heapRef 1) (some (ds0, ds0.entries, ds0.previousEntries, ds0.overlaidEntries)) rfl rfl⟩
    | cons e0 rest0 =>
      let ws1 : SceneModel := ⟨wKey, e0 :: rest0, wPrev, wTag⟩
      let fuel0 := (e0 :: rest0).length * 40 + 80
      have hFuel0 : fuel0 = (rest0.length * 40 + 80) + 40 := by
        simp [fuel0]; omega
      let st0 : Jvm.JvmState SceneExt SceneHeap := initComposeState
        [(0, .heapRef 0), (1, .ext (.user (.strategyScope onBack))),
         (2, .ext (.user (.entryList entries)))]
        (default : SceneHeap) (allocDialogSceneStrategy {} (some ws1)).2
      let restLocs0 : Nat → SceneVal :=
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal st0.locals 5 (.ext (.user (.wrappedStrategy (some ws1)))))
          6 (.i32 0))
          3 (.ext (.user (.scene ws1))))
          4 (.ext (.user (.entryList (e0 :: rest0)))))
          5 (.i32 0))
          6 (.heapRef 1)
      have hPrefStep := stepSceneUntil_add_fuel dialogSceneCopyHooks 40 40 (rest0.length * 40 + 80)
        _ _ _ _ _ _ _ (dialogStrategy_prefix_step wKey wTag onBack wPrev entries e0 rest0)
      have hRunPrefix : Jvm.runJvmResFast dialogSceneCopyHooks fuel0
          DialogSceneStrategy_calculateScene_prog 0 DialogSceneStrategy_calculateScene_prog st0 =
          Jvm.runJvmResFast dialogSceneCopyHooks (rest0.length * 40 + 85)
          DialogSceneStrategy_calculateScene_prog 40 (DialogSceneStrategy_calculateScene_prog.drop 40)
          ⟨40, [], dialogLoopLocals onBack ws1 (.i32 0) (.i32 0) (.i32 0) (.i32 0) restLocs0,
            dialogIterHeap ws1 (e0 :: rest0), default⟩ := by
        rw [hFuel0]
        exact runJvmResFast_of_stepSceneUntil dialogSceneCopyHooks 40 _ _ _ _ _ _ _ _ hPrefStep
      rcases dialogSceneStrategy_loop_equiv ws1 onBack (e0 :: rest0) (rest0.length * 40 + 85)
          (by simp; omega) (.i32 0) (.i32 0) (.i32 0) (.i32 0) restLocs0 with
        ⟨remFuel, l7', l8', l9', l10', remEnd, hRemFuel, hRunLoop⟩
      have hRemGe : remFuel ≥ 20 := by simp at hRemFuel; omega
      obtain ⟨rf, rfl⟩ : ∃ rf, remFuel = rf + 20 := ⟨remFuel - 20, by omega⟩
      dsimp only [calculateDialogScene]
      cases hAll : (e0 :: rest0).all NavEntryModel.isDialogableTrue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hTailMap : (Jvm.runJvmResFast dialogSceneCopyHooks (rf + 20)
            DialogSceneStrategy_calculateScene_prog 77 (DialogSceneStrategy_calculateScene_prog.drop 77)
            ⟨77, [.i32 0], dialogLoopLocals onBack ws1 l7' l8' l9' l10' restLocs0,
              dialogIterHeap ws1 remEnd, default⟩).map Prod.fst =
            some (.ext (.user (.scene ws1))) := rfl
        have hTotMap : (Jvm.runJvmResFast dialogSceneCopyHooks fuel0
            DialogSceneStrategy_calculateScene_prog 0 DialogSceneStrategy_calculateScene_prog st0).map Prod.fst =
            some (.ext (.user (.scene ws1))) := by
          rw [hRunPrefix, hRunLoop, hAll]
          exact hTailMap
        exact exists_runJvmRes_val dialogSceneCopyHooks fuel0
          DialogSceneStrategy_calculateScene_prog st0 (.ext (.user (.scene ws1))) rfl hTotMap
      | true =>
        simp only [↓reduceIte]
        let ds1 : DialogSceneModel :=
          { key := wKey, wrappedScene := ws1, onBackButtonPressed := onBack }
        have hTailMap : (Jvm.runJvmResFast dialogSceneCopyHooks (rf + 20)
            DialogSceneStrategy_calculateScene_prog 77 (DialogSceneStrategy_calculateScene_prog.drop 77)
            ⟨77, [.i32 1], dialogLoopLocals onBack ws1 l7' l8' l9' l10' restLocs0,
              dialogIterHeap ws1 remEnd, default⟩).map (fun p => (p.1, readDialogScene? p.2.jvmHeap 2)) =
            some (.heapRef 2, some (ds1, ds1.entries, ds1.previousEntries, ds1.overlaidEntries)) := rfl
        have hTotMap : (Jvm.runJvmResFast dialogSceneCopyHooks fuel0
            DialogSceneStrategy_calculateScene_prog 0 DialogSceneStrategy_calculateScene_prog st0).map
            (fun p => (p.1, readDialogScene? p.2.jvmHeap 2)) =
            some (.heapRef 2, some (ds1, ds1.entries, ds1.previousEntries, ds1.overlaidEntries)) := by
          rw [hRunPrefix, hRunLoop, hAll]
          exact hTailMap
        exact ⟨2, exists_runJvmRes_of_map dialogSceneCopyHooks fuel0
          DialogSceneStrategy_calculateScene_prog st0
          (fun st => readDialogScene? st.jvmHeap 2)
          (.heapRef 2) (some (ds1, ds1.entries, ds1.previousEntries, ds1.overlaidEntries)) rfl hTotMap⟩

/-- Discharges `DialogSceneStrategyCalleeContract` against compiled `DialogSceneStrategy.calculateScene` bytecode. -/
theorem dialogSceneStrategy_satisfies_contract :
    ComposeLife.UiMobile.Contract.DialogSceneStrategyCalleeContract
      (fun (v : SceneVal) => match v with | .ext (.user (.scene s)) => some s | _ => none)
      readDialogScene?
      (fun wrappedResult entries onBack =>
        let (stratAddr, jh0) := allocDialogSceneStrategy {} wrappedResult
        let fuel := (wrappedResult.map (fun s => s.entries.length)).getD 0 * 40 + 80
        let st0 := initComposeState
          [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
           (2, .ext (.user (.entryList entries)))]
          default jh0
        (Jvm.runJvmRes dialogSceneCopyHooks fuel DialogSceneStrategy_calculateScene_prog st0).map
          fun (ret, endSt) => (ret, endSt.jvmHeap)) := by
  intro wrappedResult entries onBack
  have h := dialogSceneStrategy_calculateScene_equiv wrappedResult entries onBack
  dsimp only [dialogSceneStrategyCalculate] at *
  cases hc : calculateDialogScene wrappedResult onBack with
  | none =>
    rw [hc] at h
    rcases h with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, by simp [hrun]⟩
  | wrapped ws =>
    rw [hc] at h
    rcases h with ⟨endSt, hrun⟩
    exact ⟨.ext (.user (.scene ws)), endSt.jvmHeap, by simp [hrun], rfl⟩
  | dialog ds =>
    rw [hc] at h
    rcases h with ⟨dlgAddr, endSt, hrun, hread⟩
    exact ⟨dlgAddr, endSt.jvmHeap, by simp [hrun], hread⟩

end UiMobile.KotlinJvmVerification
