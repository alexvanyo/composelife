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

private abbrev contentLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.content$lambda$0:(Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private theorem runJvm_step_areEqual_extEq (hooks : Jvm.JvmHooks SceneExt SceneHeap)
    (hbeq : hooks.beqExt = sceneBeqExt)
    (hstat : hooks.stepInvokeStatic = sceneBaseHooks.stepInvokeStatic)
    (fuel pc nextPc : Nat) (prog : List JvmInstr) (locs : Nat → ScVal) (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (e1 e2 : SceneExt) (eq : Bool) (rest : List ScVal)
    (hnext : pc + 1 = nextPc)
    (hinstr : prog[pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hu1 : sceneBeqExt e1 e1 = false)
    (heq : hp.extEq e1 e2 = some eq) :
    Jvm.runJvm hooks (fuel + 1) prog ⟨pc, .ext e2 :: .ext e1 :: rest, locs, jh, hp⟩ =
    Jvm.runJvm hooks fuel prog ⟨nextPc, .bool eq :: rest, locs, jh, hp⟩ := by
  subst hnext
  rw [Jvm.runJvm, hinstr]
  dsimp only [Jvm.stepInstr, Jvm.stepInvokeStaticGeneric]
  simp only [Jvm.JvmVal.equalsModeled, hbeq, hu1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hstat]
  have hs : sceneBaseHooks.stepInvokeStatic ⟨pc, .ext e2 :: .ext e1 :: rest, locs, jh, hp⟩
      "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" =
      match hp.extEq e1 e2 with
      | some eq => .inl (some ⟨pc + 1, .bool eq :: rest, locs, jh, hp⟩)
      | none => .inr none := rfl
  rw [hs, heq]

private theorem runJvm_step_ifeq_true (hooks : Jvm.JvmHooks SceneExt SceneHeap)
    (hite : hooks.iteZero? = fun v jump fall =>
      match v.asI32? with | some x => Jvm.defaultIteVal (x == 0) jump fall | none => none)
    (fuel target pc nextPc : Nat) (prog : List JvmInstr) (locs : Nat → ScVal) (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (rest : List ScVal)
    (hnext : pc + 1 = nextPc)
    (hinstr : prog[pc]? = some (.ifeq target)) :
    Jvm.runJvm hooks (fuel + 1) prog ⟨pc, .bool true :: rest, locs, jh, hp⟩ =
    Jvm.runJvm hooks fuel prog ⟨nextPc, rest, locs, jh, hp⟩ := by
  subst hnext
  rw [Jvm.runJvm, hinstr, hite]
  simp [Jvm.JvmVal.asI32?, Jvm.defaultIteVal_eq_if]

private theorem runJvm_step_ifeq_false (hooks : Jvm.JvmHooks SceneExt SceneHeap)
    (hite : hooks.iteZero? = fun v jump fall =>
      match v.asI32? with | some x => Jvm.defaultIteVal (x == 0) jump fall | none => none)
    (fuel target pc : Nat) (prog : List JvmInstr) (locs : Nat → ScVal) (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap)
    (rest : List ScVal)
    (hinstr : prog[pc]? = some (.ifeq target)) :
    Jvm.runJvm hooks (fuel + 1) prog ⟨pc, .bool false :: rest, locs, jh, hp⟩ =
    Jvm.runJvm hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvm, hinstr, hite]
  simp [Jvm.JvmVal.asI32?, Jvm.defaultIteVal_eq_if]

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
    (hp : SceneHeap) (h1 : hp.evalStrategy s1 scopeId xs = some sc1) :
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
          stack := [match hp.evalStrategy s1 scopeId xs with | some sc => .ext (.scene sc) | none => .null],
          locals := setLocal (setLocal (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
            (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}).locals 4 (.ext (.strategy s1))) 5 (.i32 0) } := rfl
  rw [hstep, h1]
  rfl

theorem sceneStrategy_then_lambda_second_equiv (s1 s2 scopeId : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (h1 : hp.evalStrategy s1 scopeId xs = none) :
    Jvm.runJvm sceneBaseHooks 35 SceneStrategy_then_lambda_0_prog
      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
        (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
    some (match hp.evalStrategy s2 scopeId xs with | some sc => .ext (.scene sc) | none => .null) := by
  have hstep :
      Jvm.runJvm sceneBaseHooks 35 SceneStrategy_then_lambda_0_prog
        (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
          (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
      Jvm.runJvm sceneBaseHooks 20 SceneStrategy_then_lambda_0_prog
        { initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
            (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {} with
          pc := 15,
          stack := [match hp.evalStrategy s1 scopeId xs with | some sc => .ext (.scene sc) | none => .null],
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

private def mkSinglePaneObj (k eid ck : Nat) (prev entries : List (Nat × Nat)) (recvAddr : Nat := 0) :
    Jvm.HeapObj SceneExt :=
  .instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene"
    [("key", .ext (.keyVal k)), ("entry", .ext (.navEntry eid ck)),
     ("previousEntries", .ext (.entryList prev)), ("entries", .ext (.entryList entries)),
     ("content", .ext (.composableLambda contentLambdaTag recvAddr))]

private def mkSinglePaneHeap (k eid ck : Nat) (prev : List (Nat × Nat)) : Jvm.JvmHeap SceneExt :=
  { objects := #[mkSinglePaneObj k eid ck prev [(eid, ck)]] }

theorem singlePaneScene_init_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" []] }
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 40 SinglePaneScene_init_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.keyVal k)), (2, .ext (.navEntry eid ck)),
          (3, .ext (.entryList prev))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "key" = some (.ext (.keyVal k)) ∧
      getField? endSt.jvmHeap 0 "entry" = some (.ext (.navEntry eid ck)) ∧
      getField? endSt.jvmHeap 0 "previousEntries" = some (.ext (.entryList prev)) ∧
      getField? endSt.jvmHeap 0 "entries" = some (.ext (.entryList [(eid, ck)])) ∧
      getField? endSt.jvmHeap 0 "content" = some (.ext (.composableLambda contentLambdaTag 0)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
      some (.ext (.composableLambda contentLambdaTag 0)) ∧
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

theorem singlePaneScene_equals_wrong_class_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[mkSinglePaneObj k eid ck prev [(eid, ck)], .instance "java/lang/Object" []] }
    Jvm.runJvm sceneHooks 20 SinglePaneScene_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 0) := rfl

/-- Full field-wise equality proof for `SinglePaneScene.equals` across distinct references (`heapRef 0` vs `heapRef 1`),
parametric over abstract JVM `Object.equals` outcomes (`hp.extEq`) on `key`, `entry`, `previousEntries`, and `entries`. -/
theorem singlePaneScene_equals_distinct_equiv
    (k1 eid1 ck1 k2 eid2 ck2 : Nat) (prev1 entries1 prev2 entries2 : List (Nat × Nat))
    (eqK eqE eqPrev eqEnts : Bool) (hp : SceneHeap)
    (hEqK : hp.extEq (.keyVal k1) (.keyVal k2) = some eqK)
    (hEqE : hp.extEq (.navEntry eid1 ck1) (.navEntry eid2 ck2) = some eqE)
    (hEqPrev : hp.extEq (.entryList prev1) (.entryList prev2) = some eqPrev)
    (hEqEnts : hp.extEq (.entryList entries1) (.entryList entries2) = some eqEnts) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[mkSinglePaneObj k1 eid1 ck1 prev1 entries1, mkSinglePaneObj k2 eid2 ck2 prev2 entries2] }
    Jvm.runJvm sceneHooks 60 SinglePaneScene_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 (if eqK && eqE && eqPrev && eqEnts then 1 else 0)) := by
  let jh : Jvm.JvmHeap SceneExt :=
    { objects := #[mkSinglePaneObj k1 eid1 ck1 prev1 entries1, mkSinglePaneObj k2 eid2 ck2 prev2 entries2] }
  let st0 := initSceneJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  change Jvm.runJvm sceneHooks 60 SinglePaneScene_equals_prog st0 = _
  have h1 : Jvm.runJvm sceneHooks 60 SinglePaneScene_equals_prog st0 =
      Jvm.runJvm sceneHooks 42 SinglePaneScene_equals_prog
        ⟨22, [.ext (.keyVal k2), .ext (.keyVal k1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
  rw [h1, runJvm_step_areEqual_extEq sceneHooks rfl rfl 41 22 23 _ _ _ _ _ _ eqK [] rfl rfl rfl hEqK]
  cases eqK with
  | false =>
    rw [runJvm_step_ifeq_false sceneHooks rfl 40 47 23 _ _ _ _ [] rfl]
    rfl
  | true =>
    rw [runJvm_step_ifeq_true sceneHooks rfl 40 47 23 24 _ _ _ _ [] rfl rfl]
    have h2 : Jvm.runJvm sceneHooks 40 SinglePaneScene_equals_prog
        ⟨24, [], st0.locals, st0.jvmHeap, hp⟩ =
        Jvm.runJvm sceneHooks 35 SinglePaneScene_equals_prog
          ⟨29, [.ext (.navEntry eid2 ck2), .ext (.navEntry eid1 ck1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
    rw [h2, runJvm_step_areEqual_extEq sceneHooks rfl rfl 34 29 30 _ _ _ _ _ _ eqE [] rfl rfl rfl hEqE]
    cases eqE with
    | false =>
      rw [runJvm_step_ifeq_false sceneHooks rfl 33 47 30 _ _ _ _ [] rfl]
      rfl
    | true =>
      rw [runJvm_step_ifeq_true sceneHooks rfl 33 47 30 31 _ _ _ _ [] rfl rfl]
      have h3 : Jvm.runJvm sceneHooks 33 SinglePaneScene_equals_prog
          ⟨31, [], st0.locals, st0.jvmHeap, hp⟩ =
          Jvm.runJvm sceneHooks 28 SinglePaneScene_equals_prog
            ⟨36, [.ext (.entryList prev2), .ext (.entryList prev1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
      rw [h3, runJvm_step_areEqual_extEq sceneHooks rfl rfl 27 36 37 _ _ _ _ _ _ eqPrev [] rfl rfl rfl hEqPrev]
      cases eqPrev with
      | false =>
        rw [runJvm_step_ifeq_false sceneHooks rfl 26 47 37 _ _ _ _ [] rfl]
        rfl
      | true =>
        rw [runJvm_step_ifeq_true sceneHooks rfl 26 47 37 38 _ _ _ _ [] rfl rfl]
        have h4 : Jvm.runJvm sceneHooks 26 SinglePaneScene_equals_prog
            ⟨38, [], st0.locals, st0.jvmHeap, hp⟩ =
            Jvm.runJvm sceneHooks 21 SinglePaneScene_equals_prog
              ⟨43, [.ext (.entryList entries2), .ext (.entryList entries1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
        rw [h4, runJvm_step_areEqual_extEq sceneHooks rfl rfl 20 43 44 _ _ _ _ _ _ eqEnts [] rfl rfl rfl hEqEnts]
        cases eqEnts with
        | false =>
          rw [runJvm_step_ifeq_false sceneHooks rfl 19 47 44 _ _ _ _ [] rfl]
          rfl
        | true =>
          rw [runJvm_step_ifeq_true sceneHooks rfl 19 47 44 45 _ _ _ _ [] rfl rfl]
          rfl

theorem singlePaneScene_hashCode_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 35 SinglePaneScene_hashCode_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSinglePaneHeap k eid ck prev)) =
    some (.i32 (scene4HashCode (hp.hashOf (.keyVal k)) (hp.hashOf (.navEntry eid ck))
      (hp.hashOf (.entryList prev)) (hp.hashOf (.entryList [(eid, ck)])))) := rfl

private theorem foldr_singleton_append (cs : List Char) (tail : String) :
    cs.foldr (fun c acc => String.singleton c ++ acc) tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => exact String.empty_append.symm
  | cons c rest ih =>
    rw [List.foldr_cons, ih]
    apply String.toList_injective
    simp [String.toList_append, String.toList_ofList, String.toList_singleton]

theorem singlePaneScene_toString_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 25 SinglePaneScene_toString_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSinglePaneHeap k eid ck prev)) =
    some (.str (
      "SinglePaneScene(key=" ++ hp.toStringOf (.keyVal k) ++
      ", entry=" ++ hp.toStringOf (.navEntry eid ck) ++
      ", previousEntries=" ++ hp.toStringOf (.entryList prev) ++
      ", entries=" ++ hp.toStringOf (.entryList [(eid, ck)]) ++ ")")) := by
  have h : Jvm.runJvm sceneHooks 25 SinglePaneScene_toString_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSinglePaneHeap k eid ck prev)) =
      some (.str (
        "SinglePaneScene(key=".toList.foldr (fun c acc => String.singleton c ++ acc)
          (hp.toStringOf (.keyVal k) ++
            ", entry=".toList.foldr (fun c acc => String.singleton c ++ acc)
              (hp.toStringOf (.navEntry eid ck) ++
                ", previousEntries=".toList.foldr (fun c acc => String.singleton c ++ acc)
                  (hp.toStringOf (.entryList prev) ++
                    ", entries=".toList.foldr (fun c acc => String.singleton c ++ acc)
                      (hp.toStringOf (.entryList [(eid, ck)]) ++
                        ")".toList.foldr (fun c acc => String.singleton c ++ acc) "")))))) := rfl
  rw [h]
  simp only [foldr_singleton_append, String.ofList_toList, String.append_empty, String.append_assoc]

theorem singlePaneScene_copy_equiv (k eid ck : Nat) (prev : List (Nat × Nat)) (hp : SceneHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneHooks 30 SinglePaneScene_copy_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.keyVal k)), (2, .ext (.navEntry eid ck)),
          (3, .ext (.entryList prev))] hp (mkSinglePaneHeap 0 0 0 [])) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "key" = some (.ext (.keyVal k)) ∧
      getField? endSt.jvmHeap 1 "entry" = some (.ext (.navEntry eid ck)) ∧
      getField? endSt.jvmHeap 1 "previousEntries" = some (.ext (.entryList prev)) ∧
      getField? endSt.jvmHeap 1 "entries" = some (.ext (.entryList [(eid, ck)])) ∧
      getField? endSt.jvmHeap 1 "content" = some (.ext (.composableLambda contentLambdaTag 1)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verifies `SinglePaneScene.copy$default` across ALL 8 bitmask combinations (`bKey`, `bEntry`, `bPrev` ∈ `Bool`),
asserting all 5 resulting fields (`key`, `entry`, `previousEntries`, `entries`, `content`). -/
theorem singlePaneScene_copy_default_equiv
    (k0 eid0 ck0 k1 eid1 ck1 : Nat) (prev0 prev1 : List (Nat × Nat))
    (bKey bEntry bPrev : Bool) (hp : SceneHeap) :
    let mask : UInt32 := (if bKey then 1 else 0) ||| (if bEntry then 2 else 0) ||| (if bPrev then 4 else 0)
    let expK := if bKey then k0 else k1
    let expEid := if bEntry then eid0 else eid1
    let expCk := if bEntry then ck0 else ck1
    let expPrev := if bPrev then prev0 else prev1
    ∃ endSt,
      Jvm.runJvmRes sceneHooks2 40 SinglePaneScene_copy_default_prog
        (initSceneJvmState
          [(0, .heapRef 0), (1, .ext (.keyVal k1)), (2, .ext (.navEntry eid1 ck1)),
           (3, .ext (.entryList prev1)), (4, .i32 mask)]
          hp (mkSinglePaneHeap k0 eid0 ck0 prev0)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "key" = some (.ext (.keyVal expK)) ∧
      getField? endSt.jvmHeap 1 "entry" = some (.ext (.navEntry expEid expCk)) ∧
      getField? endSt.jvmHeap 1 "previousEntries" = some (.ext (.entryList expPrev)) ∧
      getField? endSt.jvmHeap 1 "entries" = some (.ext (.entryList [(expEid, expCk)])) ∧
      getField? endSt.jvmHeap 1 "content" = some (.ext (.composableLambda contentLambdaTag 1)) := by
  cases bKey <;> cases bEntry <;> cases bPrev <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem singlePaneScene_content_lambda_equiv (k eid ck compId : Nat) (prev : List (Nat × Nat))
    (hp : SceneHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 45 SinglePaneScene_content_lambda_0_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, skippedToGroupEnd := false } (mkSinglePaneHeap k eid ck prev)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.skippedToGroupEnd = false :=
  ⟨_, rfl, rfl, rfl⟩

theorem singlePaneScene_content_lambda_skip_equiv (k eid ck compId : Nat) (prev : List (Nat × Nat))
    (hp : SceneHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneBaseHooks 45 SinglePaneScene_content_lambda_0_prog
        (initSceneJvmState [(0, .heapRef 0), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := false, contentRendered := none, skippedToGroupEnd := false }
          (mkSinglePaneHeap k eid ck prev)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

theorem singlePaneSceneStrategy_init_and_clinit_equiv (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy" []] }
    Jvm.runJvm sceneBaseHooks 10 SinglePaneSceneStrategy_init_prog (initSceneJvmState [(0, .heapRef 0)] hp jh) =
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

private theorem singlePaneSceneStrategy_calculateScene_run (scopeId eid ck : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (recv : ScVal) (jh0 : Jvm.JvmHeap SceneExt) (fuel : Nat) (hf : 35 ≤ fuel) :
    let entries := xs ++ [(eid, ck)]
    let outAddr := jh0.objects.size
    ∃ endSt,
      Jvm.runJvmRes sceneHooks fuel SinglePaneSceneStrategy_calculateScene_prog
        (initSceneJvmState [(0, recv), (1, .ext (.scope scopeId)), (2, .ext (.entryList entries))] hp jh0) =
        some (.heapRef outAddr, endSt) ∧
      getField? endSt.jvmHeap outAddr "key" = some (.ext (.keyVal ck)) ∧
      getField? endSt.jvmHeap outAddr "entry" = some (.ext (.navEntry eid ck)) ∧
      getField? endSt.jvmHeap outAddr "entries" = some (.ext (.entryList [(eid, ck)])) ∧
      getField? endSt.jvmHeap outAddr "previousEntries" = some (.ext (.entryList xs)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hlast : (xs ++ [(eid, ck)]).getLast? = some (eid, ck) := by simp
  have hdrop : (xs ++ [(eid, ck)]).dropLast = xs := by simp
  dsimp only
  let outAddr := jh0.objects.size
  let st0 := initSceneJvmState [(0, recv), (1, .ext (.scope scopeId)),
    (2, .ext (.entryList (xs ++ [(eid, ck)])))] hp jh0
  let jh1 : Jvm.JvmHeap SceneExt :=
    { jh0 with objects := jh0.objects.push (.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" []) }
  let st9 : ScState :=
    { st0 with pc := 9, stack := [.ext (.entryList (xs ++ [(eid, ck)])), .heapRef outAddr, .heapRef outAddr], jvmHeap := jh1 }
  let st10 : ScState :=
    { st0 with pc := 10, stack := [.ext (.navEntry eid ck), .heapRef outAddr, .heapRef outAddr], jvmHeap := jh1 }
  let st13 : ScState :=
    { st0 with
      pc := 13
      stack := [.ext (.entryList (xs ++ [(eid, ck)])), .ext (.keyVal ck), .heapRef outAddr, .heapRef outAddr]
      jvmHeap := jh1 }
  let st14 : ScState :=
    { st0 with
      pc := 14
      stack := [.ext (.navEntry eid ck), .ext (.keyVal ck), .heapRef outAddr, .heapRef outAddr]
      jvmHeap := jh1 }
  have h1 : Jvm.runJvmRes sceneHooks (k + 35) SinglePaneSceneStrategy_calculateScene_prog st0 =
      Jvm.runJvmRes sceneHooks (k + 26) SinglePaneSceneStrategy_calculateScene_prog st9 := rfl
  have h1' : Jvm.runJvmRes sceneHooks (k + 26) SinglePaneSceneStrategy_calculateScene_prog st9 =
      Jvm.runJvmRes sceneHooks (k + 25) SinglePaneSceneStrategy_calculateScene_prog st10 := by
    refine runJvmRes_step_invokestatic sceneHooks (k + 25) SinglePaneSceneStrategy_calculateScene_prog st9 st10
      "kotlin/collections/CollectionsKt" "last" "(Ljava/util/List;)Ljava/lang/Object;" rfl ?_
    change (match (xs ++ [(eid, ck)]).getLast? with
      | some (e, c) =>
        Sum.inl (some { st9 with pc := 10, stack := .ext (.navEntry e c) :: [.heapRef outAddr, .heapRef outAddr] })
      | none => Sum.inr none) = Sum.inl (some st10)
    rw [hlast]
  have h2 : Jvm.runJvmRes sceneHooks (k + 25) SinglePaneSceneStrategy_calculateScene_prog st10 =
      Jvm.runJvmRes sceneHooks (k + 22) SinglePaneSceneStrategy_calculateScene_prog st13 := rfl
  have h2' : Jvm.runJvmRes sceneHooks (k + 22) SinglePaneSceneStrategy_calculateScene_prog st13 =
      Jvm.runJvmRes sceneHooks (k + 21) SinglePaneSceneStrategy_calculateScene_prog st14 := by
    refine runJvmRes_step_invokestatic sceneHooks (k + 21) SinglePaneSceneStrategy_calculateScene_prog st13 st14
      "kotlin/collections/CollectionsKt" "last" "(Ljava/util/List;)Ljava/lang/Object;" rfl ?_
    change (match (xs ++ [(eid, ck)]).getLast? with
      | some (e, c) =>
        Sum.inl (some { st13 with
          pc := 14
          stack := .ext (.navEntry e c) :: [.ext (.keyVal ck), .heapRef outAddr, .heapRef outAddr] })
      | none => Sum.inr none) = Sum.inl (some st14)
    rw [hlast]
  have h3 : Jvm.runJvmRes sceneHooks (k + 21) SinglePaneSceneStrategy_calculateScene_prog st14 =
      Jvm.runJvmRes sceneHooks (k + 17) SinglePaneSceneStrategy_calculateScene_prog
        { st0 with
          pc := 18
          stack := [.ext (.entryList (xs ++ [(eid, ck)]).dropLast), .ext (.navEntry eid ck),
            .ext (.keyVal ck), .heapRef outAddr, .heapRef outAddr]
          jvmHeap := jh1 } := rfl
  change ∃ endSt, Jvm.runJvmRes sceneHooks (k + 35) SinglePaneSceneStrategy_calculateScene_prog st0 =
      some (.heapRef outAddr, endSt) ∧
    getField? endSt.jvmHeap outAddr "key" = some (.ext (.keyVal ck)) ∧
    getField? endSt.jvmHeap outAddr "entry" = some (.ext (.navEntry eid ck)) ∧
    getField? endSt.jvmHeap outAddr "entries" = some (.ext (.entryList [(eid, ck)])) ∧
    getField? endSt.jvmHeap outAddr "previousEntries" = some (.ext (.entryList xs))
  rw [h1, h1', h2, h2', h3, hdrop]
  -- Now finish `SinglePaneScene.<init>` and `areturn` cleanly by stepping on `jh1`.
  have hAllocLen : outAddr < jh1.objects.size := by simp [jh1, outAddr]
  have hGetNew : jh1.get? outAddr = some (.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" []) := by
    simp [Jvm.JvmHeap.get?, jh1, outAddr]
  let outObj : Jvm.HeapObj SceneExt :=
    .instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene"
      [("content", .ext (.composableLambda contentLambdaTag outAddr)),
       ("entries", .ext (.entryList [(eid, ck)])),
       ("previousEntries", .ext (.entryList xs)),
       ("entry", .ext (.navEntry eid ck)),
       ("key", .ext (.keyVal ck))]
  have hInit :
      Jvm.runJvmRes sceneBaseHooks 50 SinglePaneScene_init_prog
        (initSceneJvmState
          [(0, .heapRef outAddr), (1, .ext (.keyVal ck)), (2, .ext (.navEntry eid ck)), (3, .ext (.entryList xs))]
          hp jh1) =
      some (.unit,
        { pc := 33
          stack := []
          locals := (initSceneJvmState
            [(0, .heapRef outAddr), (1, .ext (.keyVal ck)), (2, .ext (.navEntry eid ck)), (3, .ext (.entryList xs))]
            hp jh1).locals
          jvmHeap := { jh1 with objects := jh1.objects.set outAddr outObj hAllocLen }
          heap := hp }) := by
    let locsI := (initSceneJvmState
      [(0, .heapRef outAddr), (1, .ext (.keyVal ck)), (2, .ext (.navEntry eid ck)), (3, .ext (.entryList xs))]
      hp jh1).locals
    let mkH (fields : List (String × ScVal)) : Jvm.JvmHeap SceneExt :=
      ⟨Array.mk (jh0.objects.toList ++
        [.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" fields]), jh0.statics⟩
    have hGet : ∀ (fields : List (String × ScVal)),
        (mkH fields).get? outAddr =
        some (.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" fields) := by
      intro fields
      simp [mkH, Jvm.JvmHeap.get?, outAddr]
    have hUpd : ∀ (field : String) (v : ScVal) (fields : List (String × ScVal)),
        Jvm.updateInstanceFieldInList sceneIsSubtypeOf
          "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" field v
          (jh0.objects.toList ++ [.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" fields])
          jh0.objects.size =
        .updated (jh0.objects.toList ++
          [.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene"
            ((field, v) :: fields.filter (fun (f, _) => f != field))]) := by
      intro field v fields
      rw [← Array.length_toList]
      generalize jh0.objects.toList = l
      induction l with
      | nil => simp [Jvm.updateInstanceFieldInList]
      | cons hd tl ih => simp [Jvm.updateInstanceFieldInList, ih]
    have hPf : ∀ (f pc : Nat) (field desc : String) (v : ScVal) (fields : List (String × ScVal))
        (stk : List ScVal),
        SinglePaneScene_init_prog[pc]? =
          some (.putfield "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" field desc) →
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.runJvmRes sceneBaseHooks (f + 1) SinglePaneScene_init_prog
          ⟨pc, v :: .heapRef outAddr :: stk, locsI, mkH fields, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks f SinglePaneScene_init_prog
          ⟨pc + 1, stk, locsI,
            mkH ((field, v) :: fields.filter (fun (fn, _) => fn != field)), hp⟩ := by
      intro f pc field desc v fields stk hget hnar
      rw [Jvm.runJvmRes_nonbranch sceneBaseHooks f SinglePaneScene_init_prog _ _ hget rfl]
      unfold Jvm.stepInstr
      dsimp only [mkH]
      rw [hnar]
      have his : sceneBaseHooks.isSubtypeOf = sceneIsSubtypeOf := rfl
      rw [his, hUpd]
    have hSetEq :
        mkH [("content", .ext (.composableLambda contentLambdaTag outAddr)),
             ("entries", .ext (.entryList [(eid, ck)])),
             ("previousEntries", .ext (.entryList xs)),
             ("entry", .ext (.navEntry eid ck)),
             ("key", .ext (.keyVal ck))] =
        { jh1 with objects := jh1.objects.set outAddr outObj hAllocLen } := by
      cases jh0
      simp only [mkH, jh1, outObj]
      congr 1
      apply Array.ext'
      simp [outAddr, Array.toList_set, Array.toList_push, List.set_append_right]
    have hPushEq : jh1 = mkH [] := by
      cases jh0
      simp only [mkH, jh1]
      congr 1
      apply Array.ext'
      simp [Array.toList_push]
    have hStep0_13 : ∀ n,
        Jvm.runJvmRes sceneBaseHooks (n + 13) SinglePaneScene_init_prog
          (initSceneJvmState
            [(0, .heapRef outAddr), (1, .ext (.keyVal ck)), (2, .ext (.navEntry eid ck)), (3, .ext (.entryList xs))]
            hp jh1) =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog
          ⟨13, [.ext (.keyVal ck), .heapRef outAddr], locsI, mkH [], hp⟩ := by
      intro n
      rw [hPushEq]
      have h0_10 : Jvm.runJvmRes sceneBaseHooks (n + 13) SinglePaneScene_init_prog
          (initSceneJvmState
            [(0, .heapRef outAddr), (1, .ext (.keyVal ck)), (2, .ext (.navEntry eid ck)), (3, .ext (.entryList xs))]
            hp (mkH [])) =
          Jvm.runJvmRes sceneBaseHooks (n + 3) SinglePaneScene_init_prog
            ⟨10, [.heapRef outAddr], locsI, mkH [], hp⟩ := rfl
      rw [h0_10, Jvm.runJvmRes_nonbranch sceneBaseHooks (n + 2) SinglePaneScene_init_prog _ _ rfl rfl]
      have hs10 : Jvm.stepInstr sceneBaseHooks (.invokespecial "java/lang/Object" "<init>" "()V")
          ⟨10, [.heapRef outAddr], locsI, mkH [], hp⟩ =
          match (mkH []).get? outAddr with
          | some (.instance _ _) => .inl (some ⟨11, [], locsI, mkH [], hp⟩)
          | _ => .inr none := rfl
      rw [hs10, hGet []]
      rfl
    have h14_16 : ∀ n jhX,
        Jvm.runJvmRes sceneBaseHooks (n + 2) SinglePaneScene_init_prog ⟨14, [], locsI, jhX, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog ⟨16, [.ext (.navEntry eid ck), .heapRef outAddr], locsI, jhX, hp⟩ :=
      fun _ _ => rfl
    have h17_19 : ∀ n jhX,
        Jvm.runJvmRes sceneBaseHooks (n + 2) SinglePaneScene_init_prog ⟨17, [], locsI, jhX, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog ⟨19, [.ext (.entryList xs), .heapRef outAddr], locsI, jhX, hp⟩ :=
      fun _ _ => rfl
    have h20_22 : ∀ n jhX,
        Jvm.runJvmRes sceneBaseHooks (n + 2) SinglePaneScene_init_prog ⟨20, [], locsI, jhX, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog ⟨22, [.heapRef outAddr, .heapRef outAddr], locsI, jhX, hp⟩ :=
      fun _ _ => rfl
    have h22_23 : ∀ n (fields : List (String × ScVal)),
        fields.find? (fun (f, _) => f == "entry") = some ("entry", .ext (.navEntry eid ck)) →
        Jvm.runJvmRes sceneBaseHooks (n + 1) SinglePaneScene_init_prog ⟨22, [.heapRef outAddr, .heapRef outAddr], locsI, mkH fields, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog ⟨23, [.ext (.navEntry eid ck), .heapRef outAddr], locsI, mkH fields, hp⟩ := by
      intro n fields hfind
      rw [Jvm.runJvmRes_nonbranch sceneBaseHooks n SinglePaneScene_init_prog _ _ rfl rfl]
      unfold Jvm.stepInstr
      dsimp only
      rw [hGet fields]
      dsimp only
      rw [hfind]
      rfl
    have h23_24 : ∀ n jhX,
        Jvm.runJvmRes sceneBaseHooks (n + 1) SinglePaneScene_init_prog ⟨23, [.ext (.navEntry eid ck), .heapRef outAddr], locsI, jhX, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog ⟨24, [.ext (.entryList [(eid, ck)]), .heapRef outAddr], locsI, jhX, hp⟩ :=
      fun _ _ => rfl
    have h25_29 : ∀ n jhX,
        Jvm.runJvmRes sceneBaseHooks (n + 4) SinglePaneScene_init_prog ⟨25, [], locsI, jhX, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog ⟨29, [.heapRef outAddr, .i32 1, .i32 402453426, .heapRef outAddr], locsI, jhX, hp⟩ :=
      fun _ _ => rfl
    have h29_30 : ∀ n (fields : List (String × ScVal)),
        Jvm.runJvmRes sceneBaseHooks (n + 1) SinglePaneScene_init_prog
          ⟨29, [.heapRef outAddr, .i32 1, .i32 402453426, .heapRef outAddr], locsI, mkH fields, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog
          ⟨30, [.ext (.composableLambda contentLambdaTag outAddr), .i32 1, .i32 402453426, .heapRef outAddr], locsI, mkH fields, hp⟩ := by
      intro n fields
      rw [Jvm.runJvmRes_nonbranch sceneBaseHooks n SinglePaneScene_init_prog _ _ rfl rfl]
      have hs : Jvm.stepInstr sceneBaseHooks
          (.invokedynamic "LambdaMetafactory" contentLambdaTag
            "(Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;)Lkotlin/jvm/functions/Function2;")
          ⟨29, [.heapRef outAddr, .i32 1, .i32 402453426, .heapRef outAddr], locsI, mkH fields, hp⟩ =
          match (mkH fields).get? outAddr with
          | some (.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" _) =>
            .inl (some ⟨30, [.ext (.composableLambda contentLambdaTag outAddr), .i32 1, .i32 402453426, .heapRef outAddr], locsI, mkH fields, hp⟩)
          | _ => .inr none := rfl
      rw [hs, hGet fields]
      rfl
    have h30_32 : ∀ n jhX,
        Jvm.runJvmRes sceneBaseHooks (n + 2) SinglePaneScene_init_prog
          ⟨30, [.ext (.composableLambda contentLambdaTag outAddr), .i32 1, .i32 402453426, .heapRef outAddr], locsI, jhX, hp⟩ =
        Jvm.runJvmRes sceneBaseHooks n SinglePaneScene_init_prog
          ⟨32, [.ext (.composableLambda contentLambdaTag outAddr), .heapRef outAddr], locsI, jhX, hp⟩ :=
      fun _ _ => rfl
    rw [hStep0_13 37,
        hPf 36 13 "key" "Ljava/lang/Object;" (.ext (.keyVal ck)) [] [] rfl rfl,
        h14_16 34,
        hPf 33 16 "entry" "Landroidx/navigation3/runtime/NavEntry;" (.ext (.navEntry eid ck)) _ [] rfl rfl,
        h17_19 31,
        hPf 30 19 "previousEntries" "Ljava/util/List;" (.ext (.entryList xs)) _ [] rfl rfl,
        h20_22 28,
        h22_23 27 _ rfl,
        h23_24 26,
        hPf 25 24 "entries" "Ljava/util/List;" (.ext (.entryList [(eid, ck)])) _ [] rfl rfl,
        h25_29 21,
        h29_30 20,
        h30_32 18,
        hPf 17 32 "content" "Lkotlin/jvm/functions/Function2;" (.ext (.composableLambda contentLambdaTag outAddr)) _ [] rfl rfl]
    change Jvm.runJvmRes sceneBaseHooks 17 SinglePaneScene_init_prog
      ⟨33, [], locsI,
        mkH [("content", .ext (.composableLambda contentLambdaTag outAddr)),
             ("entries", .ext (.entryList [(eid, ck)])),
             ("previousEntries", .ext (.entryList xs)),
             ("entry", .ext (.navEntry eid ck)),
             ("key", .ext (.keyVal ck))], hp⟩ = _
    rw [hSetEq]
    rfl
  let jhOut : Jvm.JvmHeap SceneExt := { jh1 with objects := jh1.objects.set outAddr outObj hAllocLen }
  refine ⟨⟨20, [.heapRef outAddr], st0.locals, jhOut, hp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Jvm.runJvmRes_nonbranch sceneHooks (k + 16) SinglePaneSceneStrategy_calculateScene_prog _ _ rfl rfl]
    have hstep18 :
        Jvm.stepInstr sceneHooks
          (.invokespecial "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" "<init>"
            "(Ljava/lang/Object;Landroidx/navigation3/runtime/NavEntry;Ljava/util/List;)V")
          { pc := 18
            stack := [.ext (.entryList xs), .ext (.navEntry eid ck), .ext (.keyVal ck), .heapRef outAddr, .heapRef outAddr]
            locals := st0.locals
            jvmHeap := jh1
            heap := st0.heap } =
        match Jvm.runJvmRes sceneBaseHooks 50 SinglePaneScene_init_prog
            (initSceneJvmState
              [(0, .heapRef outAddr), (1, .ext (.keyVal ck)), (2, .ext (.navEntry eid ck)), (3, .ext (.entryList xs))]
              hp jh1) with
        | some (_, eSt) =>
          .inl (some { pc := 19, stack := [.heapRef outAddr], locals := st0.locals, jvmHeap := eSt.jvmHeap, heap := eSt.heap })
        | none => .inr none := rfl
    rw [hstep18, hInit]
    dsimp only
    rw [Jvm.runJvmRes_nonbranch sceneHooks (k + 15) SinglePaneSceneStrategy_calculateScene_prog _ _ rfl rfl]
    have hGetOut : jhOut.get? outAddr = some outObj := by
      simp [jhOut, Jvm.JvmHeap.get?, hAllocLen]
    have hCheck : Jvm.stepInstr sceneHooks (.checkcast "androidx/navigation3/scene/Scene")
        ⟨19, [.heapRef outAddr], st0.locals, jhOut, hp⟩ =
        .inl (some ⟨20, [.heapRef outAddr], st0.locals, jhOut, hp⟩) := by
      unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
      dsimp only
      rw [hGetOut]
      rfl
    rw [hCheck]
    rfl
  · simp [jhOut, getField?, Jvm.JvmHeap.get?, hAllocLen, outObj]; rfl
  · simp [jhOut, getField?, Jvm.JvmHeap.get?, hAllocLen, outObj]; rfl
  · simp [jhOut, getField?, Jvm.JvmHeap.get?, hAllocLen, outObj]; rfl
  · simp [jhOut, getField?, Jvm.JvmHeap.get?, hAllocLen, outObj]; rfl

theorem singlePaneSceneStrategy_calculateScene_equiv (scopeId eid ck : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) :
    let entries := xs ++ [(eid, ck)]
    ∃ endSt,
      Jvm.runJvmRes sceneHooks 35 SinglePaneSceneStrategy_calculateScene_prog
        (initSceneJvmState [(0, .ext (.strategy 0)), (1, .ext (.scope scopeId)), (2, .ext (.entryList entries))] hp {}) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 0 "key" = some (.ext (.keyVal ck)) ∧
      getField? endSt.jvmHeap 0 "entry" = some (.ext (.navEntry eid ck)) ∧
      getField? endSt.jvmHeap 0 "entries" = some (.ext (.entryList [(eid, ck)])) ∧
      getField? endSt.jvmHeap 0 "previousEntries" = some (.ext (.entryList xs)) :=
  singlePaneSceneStrategy_calculateScene_run scopeId eid ck xs hp (.ext (.strategy 0)) {} 35 (by omega)

theorem singlePaneSceneStrategy_calculateScene_empty_traps (scopeId : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneHooks 35 SinglePaneSceneStrategy_calculateScene_prog
      (initSceneJvmState [(0, .ext (.strategy 0)), (1, .ext (.scope scopeId)), (2, .ext (.entryList []))] hp {}) =
    none := rfl

theorem calculateSceneWithSinglePaneFallback_primary_equiv (sId scopeId scId : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (h1 : hp.evalStrategy sId scopeId xs = some scId) :
    Jvm.runJvm sceneHooks2 25 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
      (initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList xs))] hp {}) =
    some (.ext (.scene scId)) := by
  have hstep :
      Jvm.runJvm sceneHooks2 25 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        (initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList xs))] hp {}) =
      Jvm.runJvm sceneHooks2 12 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        { initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList xs))] hp {} with
          pc := 13,
          stack := [match hp.evalStrategy sId scopeId xs with | some sc => .ext (.scene sc) | none => .null] } := rfl
  rw [hstep, h1]
  rfl

theorem calculateSceneWithSinglePaneFallback_fallback_equiv (sId scopeId eid ck : Nat) (xs : List (Nat × Nat))
    (hp : SceneHeap) (hNone : hp.evalStrategy sId scopeId (xs ++ [(eid, ck)]) = none) :
    let entries := xs ++ [(eid, ck)]
    ∃ endSt,
      Jvm.runJvmRes sceneHooks2 35 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        (initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList entries))] hp {}) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "key" = some (.ext (.keyVal ck)) ∧
      getField? endSt.jvmHeap 1 "entry" = some (.ext (.navEntry eid ck)) ∧
      getField? endSt.jvmHeap 1 "entries" = some (.ext (.entryList [(eid, ck)])) ∧
      getField? endSt.jvmHeap 1 "previousEntries" = some (.ext (.entryList xs)) := by
  dsimp only
  let entries := xs ++ [(eid, ck)]
  let st0 := initSceneJvmState [(0, .ext (.strategy sId)), (1, .ext (.scope scopeId)), (2, .ext (.entryList entries))] hp {}
  let jh1 : Jvm.JvmHeap SceneExt :=
    { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy" []] }
  have hstep1 :
      Jvm.runJvmRes sceneHooks2 35 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog st0 =
      Jvm.runJvmRes sceneHooks2 22 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        { st0 with
          pc := 13
          stack := [match hp.evalStrategy sId scopeId entries with | some sc => .ext (.scene sc) | none => .null] } := rfl
  have hstep2 :
      Jvm.runJvmRes sceneHooks2 22 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        { st0 with pc := 13, stack := [.null] } =
      Jvm.runJvmRes sceneHooks2 10 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        { st0 with
          pc := 25
          locals := setLocal (setLocal st0.locals 3 (.heapRef 0)) 4 (.i32 0)
          stack := [.ext (.entryList entries), .ext (.scope scopeId), .heapRef 0]
          jvmHeap := jh1 } := rfl
  obtain ⟨endInner, hInner, hKey, hEntry, hEntries, hPrev⟩ :=
    singlePaneSceneStrategy_calculateScene_run scopeId eid ck xs hp (.heapRef 0) jh1 50 (by omega)
  have hCalc :
      Jvm.runJvmRes sceneHooks2 10 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog
        { st0 with
          pc := 25
          locals := setLocal (setLocal st0.locals 3 (.heapRef 0)) 4 (.i32 0)
          stack := [.ext (.entryList entries), .ext (.scope scopeId), .heapRef 0]
          jvmHeap := jh1 } =
      some (.heapRef 1,
        { st0 with
          pc := 27
          locals := setLocal (setLocal st0.locals 3 (.heapRef 0)) 4 (.i32 0)
          stack := [.heapRef 1]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap }) := by
    rw [Jvm.runJvmRes_nonbranch sceneHooks2 9 SinglePaneSceneKt_calculateSceneWithSinglePaneFallback_prog _ _ rfl rfl]
    have hstep25 :
        Jvm.stepInstr sceneHooks2
          (.invokevirtual "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy" "calculateScene"
            "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;")
          { st0 with
            pc := 25
            locals := setLocal (setLocal st0.locals 3 (.heapRef 0)) 4 (.i32 0)
            stack := [.ext (.entryList entries), .ext (.scope scopeId), .heapRef 0]
            jvmHeap := jh1 } =
        match Jvm.runJvmRes sceneHooks 50 SinglePaneSceneStrategy_calculateScene_prog
            (initSceneJvmState [(0, .heapRef 0), (1, .ext (.scope scopeId)), (2, .ext (.entryList entries))] hp jh1) with
        | some (rv, eSt) =>
          .inl (some { st0 with
            pc := 26
            locals := setLocal (setLocal st0.locals 3 (.heapRef 0)) 4 (.i32 0)
            stack := [rv]
            jvmHeap := eSt.jvmHeap
            heap := eSt.heap })
        | none => .inr none := rfl
    rw [hstep25, hInner]
    rfl
  rw [hstep1, hNone, hstep2, hCalc]
  exact ⟨_, rfl, hKey, hEntry, hEntries, hPrev⟩

/-! ### `SceneState` -/

private def mkSceneStateObj (entries : List (Nat × Nat)) (overlays prevs : List Nat) (cur : Nat) :
    Jvm.HeapObj SceneExt :=
  .instance "com/alexvanyo/composelife/navigation3/scene/SceneState"
    [("entries", .ext (.entryList entries)), ("overlayScenes", .ext (.sceneList overlays)),
     ("currentScene", .ext (.scene cur)), ("previousScenes", .ext (.sceneList prevs))]

private def mkSceneStateHeap (entries : List (Nat × Nat)) (overlays prevs : List Nat) (cur : Nat) :
    Jvm.JvmHeap SceneExt :=
  { objects := #[mkSceneStateObj entries overlays prevs cur] }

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
      getField? endSt.jvmHeap 0 "overlayScenes" = some (.ext (.sceneList overlays)) ∧
      getField? endSt.jvmHeap 0 "currentScene" = some (.ext (.scene cur)) ∧
      getField? endSt.jvmHeap 0 "previousScenes" = some (.ext (.sceneList prevs)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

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

theorem sceneState_equals_null_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 20 SceneState_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .null)] hp (mkSceneStateHeap entries overlays prevs cur)) =
    some (.i32 0) := rfl

theorem sceneState_equals_wrong_class_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[mkSceneStateObj entries overlays prevs cur, .instance "java/lang/Object" []] }
    Jvm.runJvm sceneBaseHooks 20 SceneState_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 0) := rfl

/-- Full field-wise equality proof for `SceneState.equals` across distinct references (`heapRef 0` vs `heapRef 1`),
parametric over abstract JVM `Object.equals` outcomes (`hp.extEq`) on `entries`, `overlayScenes`, `currentScene`,
and `previousScenes`. -/
theorem sceneState_equals_distinct_equiv
    (e1 e2 : List (Nat × Nat)) (o1 o2 p1 p2 : List Nat) (c1 c2 : Nat)
    (eqE eqO eqC eqP : Bool) (hp : SceneHeap)
    (hEqE : hp.extEq (.entryList e1) (.entryList e2) = some eqE)
    (hEqO : hp.extEq (.sceneList o1) (.sceneList o2) = some eqO)
    (hEqC : hp.extEq (.scene c1) (.scene c2) = some eqC)
    (hEqP : hp.extEq (.sceneList p1) (.sceneList p2) = some eqP) :
    let jh : Jvm.JvmHeap SceneExt :=
      { objects := #[mkSceneStateObj e1 o1 p1 c1, mkSceneStateObj e2 o2 p2 c2] }
    Jvm.runJvm sceneBaseHooks 60 SceneState_equals_prog
      (initSceneJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 (if eqE && eqO && eqC && eqP then 1 else 0)) := by
  let jh : Jvm.JvmHeap SceneExt :=
    { objects := #[mkSceneStateObj e1 o1 p1 c1, mkSceneStateObj e2 o2 p2 c2] }
  let st0 := initSceneJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  change Jvm.runJvm sceneBaseHooks 60 SceneState_equals_prog st0 = _
  have h1 : Jvm.runJvm sceneBaseHooks 60 SceneState_equals_prog st0 =
      Jvm.runJvm sceneBaseHooks 42 SceneState_equals_prog
        ⟨22, [.ext (.entryList e2), .ext (.entryList e1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
  rw [h1, runJvm_step_areEqual_extEq sceneBaseHooks rfl rfl 41 22 23 _ _ _ _ _ _ eqE [] rfl rfl rfl hEqE]
  cases eqE with
  | false =>
    rw [runJvm_step_ifeq_false sceneBaseHooks rfl 40 47 23 _ _ _ _ [] rfl]
    rfl
  | true =>
    rw [runJvm_step_ifeq_true sceneBaseHooks rfl 40 47 23 24 _ _ _ _ [] rfl rfl]
    have h2 : Jvm.runJvm sceneBaseHooks 40 SceneState_equals_prog
        ⟨24, [], st0.locals, st0.jvmHeap, hp⟩ =
        Jvm.runJvm sceneBaseHooks 35 SceneState_equals_prog
          ⟨29, [.ext (.sceneList o2), .ext (.sceneList o1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
    rw [h2, runJvm_step_areEqual_extEq sceneBaseHooks rfl rfl 34 29 30 _ _ _ _ _ _ eqO [] rfl rfl rfl hEqO]
    cases eqO with
    | false =>
      rw [runJvm_step_ifeq_false sceneBaseHooks rfl 33 47 30 _ _ _ _ [] rfl]
      rfl
    | true =>
      rw [runJvm_step_ifeq_true sceneBaseHooks rfl 33 47 30 31 _ _ _ _ [] rfl rfl]
      have h3 : Jvm.runJvm sceneBaseHooks 33 SceneState_equals_prog
          ⟨31, [], st0.locals, st0.jvmHeap, hp⟩ =
          Jvm.runJvm sceneBaseHooks 28 SceneState_equals_prog
            ⟨36, [.ext (.scene c2), .ext (.scene c1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
      rw [h3, runJvm_step_areEqual_extEq sceneBaseHooks rfl rfl 27 36 37 _ _ _ _ _ _ eqC [] rfl rfl rfl hEqC]
      cases eqC with
      | false =>
        rw [runJvm_step_ifeq_false sceneBaseHooks rfl 26 47 37 _ _ _ _ [] rfl]
        rfl
      | true =>
        rw [runJvm_step_ifeq_true sceneBaseHooks rfl 26 47 37 38 _ _ _ _ [] rfl rfl]
        have h4 : Jvm.runJvm sceneBaseHooks 26 SceneState_equals_prog
            ⟨38, [], st0.locals, st0.jvmHeap, hp⟩ =
            Jvm.runJvm sceneBaseHooks 21 SceneState_equals_prog
              ⟨43, [.ext (.sceneList p2), .ext (.sceneList p1)], st0.locals, st0.jvmHeap, hp⟩ := rfl
        rw [h4, runJvm_step_areEqual_extEq sceneBaseHooks rfl rfl 20 43 44 _ _ _ _ _ _ eqP [] rfl rfl rfl hEqP]
        cases eqP with
        | false =>
          rw [runJvm_step_ifeq_false sceneBaseHooks rfl 19 47 44 _ _ _ _ [] rfl]
          rfl
        | true =>
          rw [runJvm_step_ifeq_true sceneBaseHooks rfl 19 47 44 45 _ _ _ _ [] rfl rfl]
          rfl

theorem sceneState_hashCode_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 35 SceneState_hashCode_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSceneStateHeap entries overlays prevs cur)) =
    some (.i32 (scene4HashCode (hp.hashOf (.entryList entries)) (hp.hashOf (.sceneList overlays))
      (hp.hashOf (.scene cur)) (hp.hashOf (.sceneList prevs)))) := rfl

theorem sceneState_toString_equiv (entries : List (Nat × Nat)) (overlays prevs : List Nat)
    (cur : Nat) (hp : SceneHeap) :
    Jvm.runJvm sceneBaseHooks 25 SceneState_toString_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSceneStateHeap entries overlays prevs cur)) =
    some (.str (
      "SceneState(entries=" ++ hp.toStringOf (.entryList entries) ++
      ", overlayScenes=" ++ hp.toStringOf (.sceneList overlays) ++
      ", currentScene=" ++ hp.toStringOf (.scene cur) ++
      ", previousScenes=" ++ hp.toStringOf (.sceneList prevs) ++ ")")) := by
  have h : Jvm.runJvm sceneBaseHooks 25 SceneState_toString_prog
      (initSceneJvmState [(0, .heapRef 0)] hp (mkSceneStateHeap entries overlays prevs cur)) =
      some (.str (
        "SceneState(entries=".toList.foldr (fun c acc => String.singleton c ++ acc)
          (hp.toStringOf (.entryList entries) ++
            ", overlayScenes=".toList.foldr (fun c acc => String.singleton c ++ acc)
              (hp.toStringOf (.sceneList overlays) ++
                ", currentScene=".toList.foldr (fun c acc => String.singleton c ++ acc)
                  (hp.toStringOf (.scene cur) ++
                    ", previousScenes=".toList.foldr (fun c acc => String.singleton c ++ acc)
                      (hp.toStringOf (.sceneList prevs) ++
                        ")".toList.foldr (fun c acc => String.singleton c ++ acc) "")))))) := rfl
  rw [h]
  simp only [foldr_singleton_append, String.ofList_toList, String.append_empty, String.append_assoc]

end Navigation.KotlinJvmVerification
