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
import SceneJvmSemantics
import KotlinJvmBytecode
import models.SceneStrategyModel
import theorems.SceneStrategyModelTheorems

namespace Navigation.KotlinJvmVerification

open Navigation.SceneJvmSemantics
open Navigation.KotlinJvmBytecode
open Navigation.SceneModel

set_option maxRecDepth 4000

def sceneResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy.then:(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;)Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;" =>
    some SceneStrategy_then_prog
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope.<init>:(Lkotlin/jvm/functions/Function0;)V" =>
    some SceneStrategyScope_init_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.<init>:(Ljava/lang/Object;Landroidx/navigation3/runtime/NavEntry;Ljava/util/List;)V" =>
    some SinglePaneScene_init_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.getKey:()Ljava/lang/Object;" =>
    some SinglePaneScene_getKey_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.getPreviousEntries:()Ljava/util/List;" =>
    some SinglePaneScene_getPreviousEntries_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.getEntries:()Ljava/util/List;" =>
    some SinglePaneScene_getEntries_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.copy:(Ljava/lang/Object;Landroidx/navigation3/runtime/NavEntry;Ljava/util/List;)Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;" =>
    some SinglePaneScene_copy_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy.<init>:()V" =>
    some SinglePaneSceneStrategy_init_prog
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy.calculateScene:(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;" =>
    some SinglePaneSceneStrategy_calculateScene_prog
  | _ => none

def sceneHooks : Jvm.JvmHooks SceneExt SceneHeap := mkSceneHooks sceneResolveProg 50
def sceneHooks2 : Jvm.JvmHooks SceneExt SceneHeap := mkSceneHooks2 sceneResolveProg 50

/-! ### `SceneStrategy` & `SceneStrategyScope` -/

theorem sceneStrategy_then_equiv (s1 s2 : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 15 SceneStrategy_then_prog
      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2))] hp {}) =
    some (.ext (.chainedStrategy s1 s2)) := rfl

theorem sceneStrategy_access_then_jd_equiv (s1 s2 : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 10 SceneStrategy_access_then_jd_prog
      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2))] hp {}) =
    some (.ext (.chainedStrategy s1 s2)) := rfl

theorem sceneStrategy_then_lambda_first_equiv (s1 s2 scopeId sc1 : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (h1 : hp.evalStrategy s1 xs = some sc1) :
    Jvm.runJvm sceneBaseHooks 35 SceneStrategy_then_lambda_0_prog
      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
        (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
    some (.ext (.scene sc1)) := by
  have hstep :
      Jvm.runJvm sceneBaseHooks 35 SceneStrategy_then_lambda_0_prog
        (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
          (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
      Jvm.runJvm sceneBaseHooks 20 SceneStrategy_then_lambda_0_prog
        { initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
            (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {} with
          pc := 15,
          stack := [match hp.evalStrategy s1 xs with | some sc => .ext (.scene sc) | none => .null],
          locals := setLocal (setLocal (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
            (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}).locals 4 (.ext (.strategy s1))) 5 (.i32 0) } := rfl
  rw [hstep, h1]
  rfl

theorem sceneStrategy_then_lambda_second_equiv (s1 s2 scopeId : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (h1 : hp.evalStrategy s1 xs = none) :
    Jvm.runJvm sceneBaseHooks 35 SceneStrategy_then_lambda_0_prog
      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
        (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
    some (match hp.evalStrategy s2 xs with | some sc => .ext (.scene sc) | none => .null) := by
  have hstep :
      Jvm.runJvm sceneBaseHooks 35 SceneStrategy_then_lambda_0_prog
        (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
          (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
      Jvm.runJvm sceneBaseHooks 20 SceneStrategy_then_lambda_0_prog
        { initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
            (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {} with
          pc := 15,
          stack := [match hp.evalStrategy s1 xs with | some sc => .ext (.scene sc) | none => .null],
          locals := setLocal (setLocal (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
            (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}).locals 4 (.ext (.strategy s1))) 5 (.i32 0) } := rfl
  rw [hstep, h1]
  rfl

theorem sceneStrategyScope_init_equiv (fnId : Nat) (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope" []] }
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 20 SceneStrategyScope_init_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.onBackFn fnId))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "onBack" = some (.ext (.onBackFn fnId)) :=
  ⟨_, rfl, rfl⟩

theorem sceneStrategyScope_getOnBack_equiv (fnId : Nat) (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope"
          [("onBack", .ext (.onBackFn fnId))]] }
    Jvm.runJvm sceneBaseHooks 10 SceneStrategyScope_getOnBack_prog
      (initSceneJvmState [(0, .heapRef 0)] hp jh) =
    some (.ext (.onBackFn fnId)) := rfl

theorem sceneStrategyScope_init1_equiv (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope" []] }
    ∃ endSt,
      Jvm.runJvmRes sceneHooks 15 SceneStrategyScope_init_1_prog
        (initSceneJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "onBack" = some (.ext (.onBackFn 0)) :=
  ⟨_, rfl, rfl⟩

theorem sceneStrategyScope_lambda0_equiv (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 10 SceneStrategyScope__init__lambda_0_prog
      (initSceneJvmState [] hp {}) = some (.ext .unitObj) := rfl

theorem sceneStrategyScope_clinit_equiv (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 5 SceneStrategyScope_clinit_prog
      (initSceneJvmState [] hp {}) = some .unit := rfl

/-! ### `SinglePaneScene`, `SinglePaneSceneStrategy`, `SinglePaneSceneKt` -/

private def mkSinglePaneHeap (k eid ck : Nat) (prev : List (Nat × Nat)) : Jvm.JvmHeap SceneExt :=
  { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene"
      [("key", .ext (.keyVal k)), ("entry", .ext (.navEntry eid ck)),
       ("previousEntries", .ext (.entryList prev)), ("entries", .ext (.entryList [(eid, ck)])),
       ("content", .ext (.composableLambda "content"))]] }

theorem singlePaneScene_init_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" []] }
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 40 SinglePaneScene_init_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.keyVal k)), (2, .ext (.navEntry eid ck)),
          (3, .ext (.entryList prev))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "key" = some (.ext (.keyVal k)) ∧
      getField? endSt.jvmHeap 0 "entries" = some (.ext (.entryList [(eid, ck)])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem singlePaneScene_getters_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    let jh := mkSinglePaneHeap k eid ck prev
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_getKey_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.keyVal k)) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_getEntry_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.navEntry eid ck)) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_getPreviousEntries_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.entryList prev)) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_getEntries_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.entryList [(eid, ck)])) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_getContent_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.composableLambda "content")) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_component1_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.keyVal k)) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_component2_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.navEntry eid ck)) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_component3_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.entryList prev)) ∧
    Jvm.runJvm sceneBaseHooks 10 SinglePaneScene_getMetadata_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext .metadataMap) ∧
    Jvm.runJvm sceneBaseHooks 5 SinglePaneScene_clinit_prog (initSceneJvmState [] hp {}) = some .unit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem singlePaneScene_equals_refl_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 15 SinglePaneScene_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (mkSinglePaneHeap k eid ck prev)) =
    some (.i32 1) := rfl

theorem singlePaneScene_equals_null_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 20 SinglePaneScene_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .null)] hp (mkSinglePaneHeap k eid ck prev)) =
    some (.i32 0) := rfl

theorem singlePaneScene_hashCode_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 35 SinglePaneScene_hashCode_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSinglePaneHeap k eid ck prev)) =
    some (.i32 (scene4HashCode (hp.hashOf (.keyVal k)) (hp.hashOf (.navEntry eid ck))
      (hp.hashOf (.entryList prev)) (hp.hashOf (.entryList [(eid, ck)])))) := rfl

theorem singlePaneScene_toString_halts (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 20 SinglePaneScene_toString_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSinglePaneHeap k eid ck prev)) = none := rfl

theorem singlePaneScene_copy_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneHooks 30 SinglePaneScene_copy_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.keyVal k)), (2, .ext (.navEntry eid ck)),
          (3, .ext (.entryList prev))] hp (mkSinglePaneHeap 0 0 0 [])) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "key" = some (.ext (.keyVal k)) ∧
      getField? endSt.jvmHeap 1 "entries" = some (.ext (.entryList [(eid, ck)])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem singlePaneScene_copy_default_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneHooks2 40 SinglePaneScene_copy_default_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .i32 7)]
          hp (mkSinglePaneHeap k eid ck prev)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "key" = some (.ext (.keyVal k)) :=
  ⟨_, rfl, rfl⟩

theorem singlePaneScene_content_lambda_equiv (k eid ck compId : Nat) (prev : List (Nat × Nat))
    (hp : SceneHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 45 SinglePaneScene_content_lambda_0_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true } (mkSinglePaneHeap k eid ck prev)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentRendered = some eid :=
  ⟨_, rfl, rfl⟩

theorem singlePaneSceneStrategy_init_and_clinit_equiv (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 10 SinglePaneSceneStrategy_init_prog (initSceneJvmState [(0, .heapRef 0)] hp {}) =
      some .unit ∧
    Jvm.runJvm sceneBaseHooks 5 SinglePaneSceneStrategy_clinit_prog (initSceneJvmState [] hp {}) =
      some .unit :=
  ⟨rfl, rfl⟩

theorem singlePaneSceneStrategy_then_equiv (s1 s2 : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 10 SinglePaneSceneStrategy_then_prog
      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2))] hp {}) =
    some (.ext (.chainedStrategy s1 s2)) := rfl

private theorem runJvmRes_step_invokestatic {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hfetch : prog[st.pc]? = some (.invokestatic cls method desc))
    (hstep : Jvm.stepInstr hooks (.invokestatic cls method desc) st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hfetch]
  dsimp only
  rw [hstep]

theorem singlePaneSceneStrategy_calculateScene_equiv (scopeId eid ck : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) :
    let entries := xs ++ [(eid, ck)]
    ∃ endSt,
      Jvm.runJvmRes sceneHooks 35 SinglePaneSceneStrategy_calculateScene_prog
        (initSceneJvmState [(0, .ext (.strategy 0)), (1, .ext (.scope scopeId)), (2, .ext (.entryList entries))] hp {}) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 0 "key" = some (.ext (.keyVal ck)) ∧
      getField? endSt.jvmHeap 0 "entries" = some (.ext (.entryList [(eid, ck)])) ∧
      getField? endSt.jvmHeap 0 "previousEntries" = some (.ext (.entryList xs)) := by
  have hlast : (xs ++ [(eid, ck)]).getLast? = some (eid, ck) := by simp
  have hdrop : (xs ++ [(eid, ck)]).dropLast = xs := by simp
  dsimp only
  let st0 := initSceneJvmState [(0, .ext (.strategy 0)), (1, .ext (.scope scopeId)),
    (2, .ext (.entryList (xs ++ [(eid, ck)])))] hp {}
  let jh1 : Jvm.JvmHeap SceneExt :=
    { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" []] }
  let st9 : ScState :=
    { st0 with pc := 9, stack := [.ext (.entryList (xs ++ [(eid, ck)])), .heapRef 0, .heapRef 0], jvmHeap := jh1 }
  let st10 : ScState :=
    { st0 with pc := 10, stack := [.ext (.navEntry eid ck), .heapRef 0, .heapRef 0], jvmHeap := jh1 }
  let st13 : ScState :=
    { st0 with
      pc := 13,
      stack := [.ext (.entryList (xs ++ [(eid, ck)])), .ext (.keyVal ck), .heapRef 0, .heapRef 0],
      jvmHeap := jh1 }
  let st14 : ScState :=
    { st0 with
      pc := 14,
      stack := [.ext (.navEntry eid ck), .ext (.keyVal ck), .heapRef 0, .heapRef 0],
      jvmHeap := jh1 }
  have h1 : Jvm.runJvmRes sceneHooks 35 SinglePaneSceneStrategy_calculateScene_prog st0 =
      Jvm.runJvmRes sceneHooks 26 SinglePaneSceneStrategy_calculateScene_prog st9 := rfl
  have h1' : Jvm.runJvmRes sceneHooks 26 SinglePaneSceneStrategy_calculateScene_prog st9 =
      Jvm.runJvmRes sceneHooks 25 SinglePaneSceneStrategy_calculateScene_prog st10 := by
    refine runJvmRes_step_invokestatic sceneHooks 25 SinglePaneSceneStrategy_calculateScene_prog st9 st10
      "kotlin/collections/CollectionsKt" "last" "(Ljava/util/List;)Ljava/lang/Object;" rfl ?_
    change (match (xs ++ [(eid, ck)]).getLast? with
      | some (e, c) =>
        Sum.inl (some { st9 with pc := 10, stack := .ext (.navEntry e c) :: [.heapRef 0, .heapRef 0] })
      | none => Sum.inr none) = Sum.inl (some st10)
    rw [hlast]
  have h2 : Jvm.runJvmRes sceneHooks 25 SinglePaneSceneStrategy_calculateScene_prog st10 =
      Jvm.runJvmRes sceneHooks 22 SinglePaneSceneStrategy_calculateScene_prog st13 := rfl
  have h2' : Jvm.runJvmRes sceneHooks 22 SinglePaneSceneStrategy_calculateScene_prog st13 =
      Jvm.runJvmRes sceneHooks 21 SinglePaneSceneStrategy_calculateScene_prog st14 := by
    refine runJvmRes_step_invokestatic sceneHooks 21 SinglePaneSceneStrategy_calculateScene_prog st13 st14
      "kotlin/collections/CollectionsKt" "last" "(Ljava/util/List;)Ljava/lang/Object;" rfl ?_
    change (match (xs ++ [(eid, ck)]).getLast? with
      | some (e, c) =>
        Sum.inl (some { st13 with
          pc := 14,
          stack := .ext (.navEntry e c) :: [.ext (.keyVal ck), .heapRef 0, .heapRef 0] })
      | none => Sum.inr none) = Sum.inl (some st14)
    rw [hlast]
  have h3 : Jvm.runJvmRes sceneHooks 21 SinglePaneSceneStrategy_calculateScene_prog st14 =
      Jvm.runJvmRes sceneHooks 17 SinglePaneSceneStrategy_calculateScene_prog
        { st0 with
          pc := 18,
          stack := [.ext (.entryList (xs ++ [(eid, ck)]).dropLast), .ext (.navEntry eid ck),
            .ext (.keyVal ck), .heapRef 0, .heapRef 0],
          jvmHeap := jh1 } := rfl
  change ∃ endSt, Jvm.runJvmRes sceneHooks 35 SinglePaneSceneStrategy_calculateScene_prog st0 =
      some (.heapRef 0, endSt) ∧
    getField? endSt.jvmHeap 0 "key" = some (.ext (.keyVal ck)) ∧
    getField? endSt.jvmHeap 0 "entries" = some (.ext (.entryList [(eid, ck)])) ∧
    getField? endSt.jvmHeap 0 "previousEntries" = some (.ext (.entryList xs))
  rw [h1, h1', h2, h2', h3, hdrop]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem calculateSceneWithSinglePaneFallback_primary_equiv (sId scopeId scId : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (h1 : hp.evalStrategy sId xs = some scId) :
    Jvm.runJvm sceneHooks2 25 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
      (initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList xs))] hp {}) =
    some (.ext (.scene scId)) := by
  have hstep :
      Jvm.runJvm sceneHooks2 25 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        (initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList xs))] hp {}) =
      Jvm.runJvm sceneHooks2 12 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        { initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList xs))] hp {} with
          pc := 13,
          stack := [match hp.evalStrategy sId xs with | some sc => .ext (.scene sc) | none => .null] } := rfl
  rw [hstep, h1]
  rfl

/-! ### `SceneState` -/

private def mkSceneStateHeap (entries : List (Nat × Nat)) (overlays prevs : List Nat) (cur : Nat) :
    Jvm.JvmHeap SceneExt :=
  { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SceneState"
      [("entries", .ext (.entryList entries)), ("overlayScenes", .ext (.sceneList overlays)),
       ("currentScene", .ext (.scene cur)), ("previousScenes", .ext (.sceneList prevs))]] }

theorem sceneState_init_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat) (cur : Nat)
    (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SceneState" []] }
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 35 SceneState_init_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.entryList entries)), (2, .ext (.sceneList overlays)),
          (3, .ext (.scene cur)), (4, .ext (.sceneList prevs))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "entries" = some (.ext (.entryList entries)) ∧
      getField? endSt.jvmHeap 0 "currentScene" = some (.ext (.scene cur)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem sceneState_getters_and_clinit_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    let jh := mkSceneStateHeap entries overlays prevs cur
    Jvm.runJvm sceneBaseHooks 10 SceneState_getEntries_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.entryList entries)) ∧
    Jvm.runJvm sceneBaseHooks 10 SceneState_getOverlayScenes_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.sceneList overlays)) ∧
    Jvm.runJvm sceneBaseHooks 10 SceneState_getCurrentScene_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.scene cur)) ∧
    Jvm.runJvm sceneBaseHooks 10 SceneState_getPreviousScenes_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.sceneList prevs)) ∧
    Jvm.runJvm sceneBaseHooks 5 SceneState_clinit_prog (initSceneJvmState [] hp {}) = some .unit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sceneState_equals_refl_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 15 SceneState_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (mkSceneStateHeap entries overlays prevs cur)) =
    some (.i32 1) := rfl

theorem sceneState_hashCode_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 35 SceneState_hashCode_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSceneStateHeap entries overlays prevs cur)) =
    some (.i32 (scene4HashCode (hp.hashOf (.entryList entries)) (hp.hashOf (.sceneList overlays))
      (hp.hashOf (.scene cur)) (hp.hashOf (.sceneList prevs)))) := rfl

theorem sceneState_toString_halts (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 20 SceneState_toString_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSceneStateHeap entries overlays prevs cur)) = none := rfl

end Navigation.KotlinJvmVerification
