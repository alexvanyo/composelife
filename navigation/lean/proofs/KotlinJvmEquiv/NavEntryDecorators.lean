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
import DecoratorsJvmSemantics
import KotlinJvmBytecode
import models.NavEntryDecoratorsModel
import theorems.NavEntryDecoratorsModelTheorems

namespace Navigation.KotlinJvmVerification

open Navigation.DecoratorsJvmSemantics
open Navigation.KotlinJvmBytecode
open Navigation.DecoratorsModel

set_option maxRecDepth 4000

private abbrev sharedSingletonCls : String :=
  "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt"

private abbrev sharedDecoratorCls : String :=
  "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator"

private abbrev retainedDecoratorCls : String :=
  "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator"

private abbrev backStackDecorateTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt.rememberBackStackAwareLifecycleNavEntryDecorator$lambda$1:(Landroidx/compose/runtime/State;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev sharedSingletonLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt._get_lambda__252068992_$lambda$0:(Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev retainedOnPopTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$0:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Ljava/lang/Object;)Lkotlin/Unit;"

private abbrev retainedDecorateTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$1:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def decoratorsResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt.rememberBackStackAwareLifecycleNavEntryDecorator$lambda$0:(Landroidx/compose/runtime/State;)Ljava/util/List;" =>
    some BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_0_prog
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt.<init>:()V" =>
    some ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_init_prog
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt.getLambda$-252068992$ComposeLife_navigation:()Lkotlin/jvm/functions/Function3;" =>
    some ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_getLambda__252068992_ComposeLife_navigation_prog
  | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator.<init>:()V" =>
    some SharedEntryInSceneNavEntryDecorator_init_prog
  | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator.<init>:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;)V" =>
    some RetainedValuesStoreNavEntryDecorator_init_prog
  | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecoratorKt.rememberRetainedValuesStoreNavEntryDecorator:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Landroidx/compose/runtime/Composer;II)Lcom/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator;" =>
    some RetainedValuesStoreNavEntryDecoratorKt_rememberRetainedValuesStoreNavEntryDecorator_prog
  | _ => none

def decoratorsHooks : Jvm.JvmHooks DecExt DecHeap :=
  mkDecHooks decoratorsResolveProg 2 100

private theorem runJvmRes_step_areEqual_keyVal (hooks : Jvm.JvmHooks DecExt DecHeap)
    (hbeq : hooks.beqExt = decBeqExt)
    (fuel pc : Nat) (prog : List JvmInstr) (locs : Nat → DecVal) (jh : Jvm.JvmHeap DecExt) (hp : DecHeap)
    (k1 k2 : Nat) (rest : List DecVal)
    (hinstr : prog[pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .ext (.keyVal k2) :: .ext (.keyVal k1) :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, .bool (k1 == k2) :: rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog _ _ hinstr rfl]
  dsimp only [Jvm.stepInstr, Jvm.stepInvokeStaticGeneric]
  have hk1 : (k1 == k1) = true := beq_self_eq_true k1
  have hk2 : (k2 == k2) = true := beq_self_eq_true k2
  simp only [Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, hbeq, decBeqExt, hk1, hk2, Bool.and_self, ↓reduceIte]

/-- Static heap initialized by `ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt.<clinit>`. -/
def sharedInitializedHeap : Jvm.JvmHeap DecExt :=
  { objects := #[.instance sharedSingletonCls []]
    statics := [
      (sharedSingletonCls, "INSTANCE", .heapRef 0),
      (sharedSingletonCls, "lambda$-252068992", .ext (.lambda3 sharedSingletonLambdaTag none))
    ] }

/-! ### `BackStackAwareLifecycleNavEntryDecoratorKt` (4 progs) -/

theorem backStackAwareLifecycle_remember_equiv (entries : List (Nat × Nat)) (compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 60
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_prog
        (initDecJvmState [(0, .ext (.entryList entries)), (1, .ext (.composer compId)), (2, .i32 0)] hp {}) =
        some (.heapRef 0, endSt) ∧
      getDecField? endSt.jvmHeap 0 "onPop" = some .null ∧
      getDecField? endSt.jvmHeap 0 "decorate" = some (.ext (.lambda3 backStackDecorateTag none)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem backStackAwareLifecycle_lambda0_equiv (entries : List (Nat × Nat)) (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 20
      BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_0_prog
      (initDecJvmState [(0, .ext (.stateObj entries))] hp {}) =
    some (.ext (.entryList entries)) := rfl

theorem backStackAwareLifecycle_lambda1_1_exec_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_1_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.skippedToGroupEnd = false :=
  ⟨_, rfl, rfl, rfl⟩

theorem backStackAwareLifecycle_lambda1_1_skip_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_1_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := false, contentRendered := none, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

private def bsLoopLocs (xs : List (Nat × Nat)) (eid ck compId : Nat) (v9 v10 v11 : DecVal) : Nat → DecVal :=
  fun i =>
    match i with
    | 0 => .ext (.stateObj xs)
    | 1 => .ext (.navEntry eid (.key ck) [])
    | 2 => .ext (.composer compId)
    | 3 => .i32 0
    | 4 => .i32 2
    | 6 => .ext (.entryList xs)
    | 7 => .i32 0
    | 8 => .ext (.iterRef 0)
    | 9 => v9
    | 10 => v10
    | 11 => v11
    | _ => .i32 0

private theorem bsLoopLocs_set (xs : List (Nat × Nat)) (eid ck compId : Nat)
    (v9 v10 v11 w9 w10 w11 : DecVal) :
    setLocal (setLocal (setLocal (bsLoopLocs xs eid ck compId v9 v10 v11) 9 w9) 10 w10) 11 w11 =
    bsLoopLocs xs eid ck compId w9 w10 w11 := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | n + 11 => simp [setLocal, bsLoopLocs]

private theorem bsLoop_exec (xs rem : List (Nat × Nat)) (eid ck compId : Nat)
    (v9 v10 v11 : DecVal) (hp : DecHeap) (fuel : Nat) (hf : 18 * rem.length + 45 ≤ fuel) :
    let expected := backStackMaxLifecycle (rem.map Prod.snd) ck
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks fuel
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
        { pc := 61
          stack := []
          locals := bsLoopLocs xs eid ck compId v9 v10 v11
          jvmHeap := {}
          heap := { hp with iters := #[rem.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastMaxLifecycle = some expected ∧
      endSt.heap.lastProvidedLifecycle = some expected ∧
      endSt.heap.contentRendered = some eid := by
  induction rem generalizing v9 v10 v11 fuel with
  | nil =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
    obtain ⟨e', k'⟩ := hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
    let navHd : DecVal := .ext (.navEntry e' (.key k') [])
    let stStart : DecState :=
      { pc := 61
        stack := []
        locals := bsLoopLocs xs eid ck compId v9 v10 v11
        jvmHeap := {}
        heap := { hp with iters := #[navHd :: tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } }
    have hstep1 :
        Jvm.runJvmRes decoratorsHooks (k + (18 * (tl.length + 1) + 45))
          BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
          stStart =
        Jvm.runJvmRes decoratorsHooks (k + (18 * tl.length + 48))
          BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
          { pc := 76
            stack := [.ext (.keyVal ck), .ext (.keyVal k')]
            locals := setLocal (setLocal (setLocal (bsLoopLocs xs eid ck compId v9 v10 v11) 9 navHd) 10 navHd) 11 (.i32 0)
            jvmHeap := {}
            heap := { hp with iters := #[tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } := by
      have hf' : k + (18 * (tl.length + 1) + 45) = (k + (18 * tl.length + 48)) + 15 := by omega
      rw [hf']
      rfl
    have hstep2 :
        Jvm.runJvmRes decoratorsHooks (k + (18 * tl.length + 48))
          BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
          { pc := 76
            stack := [.ext (.keyVal ck), .ext (.keyVal k')]
            locals := bsLoopLocs xs eid ck compId navHd navHd (.i32 0)
            jvmHeap := {}
            heap := { hp with iters := #[tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } =
        Jvm.runJvmRes decoratorsHooks (k + (18 * tl.length + 47))
          BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
          { pc := 77
            stack := [.bool (k' == ck)]
            locals := bsLoopLocs xs eid ck compId navHd navHd (.i32 0)
            jvmHeap := {}
            heap := { hp with iters := #[tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } := by
      have hf1 : k + (18 * tl.length + 48) = (k + (18 * tl.length + 47)) + 1 := by omega
      rw [hf1]
      exact runJvmRes_step_areEqual_keyVal decoratorsHooks rfl (k + (18 * tl.length + 47)) 76
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
        (bsLoopLocs xs eid ck compId navHd navHd (.i32 0)) {}
        { hp with iters := #[tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } k' ck [] rfl
    rw [bsLoopLocs_set] at hstep1
    have hstep := hstep1.trans hstep2
    by_cases hmatch : k' = ck
    · subst hmatch
      have hbeq : (k' == k') = true := beq_self_eq_true k'
      have hmodel : backStackMaxLifecycle (((e', k') :: tl).map Prod.snd) k' = .resumed := by
        simp [backStackMaxLifecycle]
      rw [hmodel]
      simp only [List.length_cons, List.map_cons]
      change ∃ endSt, Jvm.runJvmRes decoratorsHooks (k + (18 * (tl.length + 1) + 45))
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
        stStart = _ ∧ _
      rw [hstep, hbeq]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · have hbeq : (k' == ck) = false := beq_false_of_ne hmatch
      have hdec : decide (k' = ck) = false := decide_eq_false hmatch
      have hmodel : backStackMaxLifecycle (((e', k') :: tl).map Prod.snd) ck =
          backStackMaxLifecycle (tl.map Prod.snd) ck := by
        simp only [backStackMaxLifecycle, List.map_cons, List.any_cons, hdec, Bool.false_or]
      rw [hmodel]
      have hjump :
          Jvm.runJvmRes decoratorsHooks (k + (18 * tl.length + 47))
            BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
            { pc := 77
              stack := [.bool false]
              locals := bsLoopLocs xs eid ck compId navHd navHd (.i32 0)
              jvmHeap := {}
              heap := { hp with iters := #[tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } =
          Jvm.runJvmRes decoratorsHooks (k + (18 * tl.length + 46))
            BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
            { pc := 61
              stack := []
              locals := bsLoopLocs xs eid ck compId navHd navHd (.i32 0)
              jvmHeap := {}
              heap := { hp with iters := #[tl.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } := rfl
      have hfuel' : 18 * tl.length + 45 ≤ k + (18 * tl.length + 46) := by omega
      obtain ⟨endSt, hrun, hmax, hprov, hren⟩ := ih navHd navHd (.i32 0) (k + (18 * tl.length + 46)) hfuel'
      refine ⟨endSt, ?_, hmax, hprov, hren⟩
      simp only [List.length_cons, List.map_cons]
      change Jvm.runJvmRes decoratorsHooks (k + (18 * (tl.length + 1) + 45))
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
        stStart = _
      rw [hstep, hbeq, hjump]
      exact hrun

/-- Full symbolic JVM equivalence proof for `BackStackAwareLifecycleNavEntryDecorator`:
for EVERY back-stack list `xs : List (Nat × Nat)` and target entry `(eid, ck)`, the lifted
`lambda$1` computes `maxLifecycle = backStackMaxLifecycle (xs.map Prod.snd) ck`
(`RESUMED` iff `ck` is present in `xs`, `CREATED` otherwise) and renders `entry.Content()`. -/
theorem backStackAwareLifecycle_lambda1_equiv
    (xs : List (Nat × Nat)) (eid ck compId : Nat) (hp : DecHeap) :
    let expected := backStackMaxLifecycle (xs.map Prod.snd) ck
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks (18 * xs.length + 110)
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
        (initDecJvmState
          [(0, .ext (.stateObj xs)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := true, changedFlag := false, iters := #[] } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastMaxLifecycle = some expected ∧
      endSt.heap.lastProvidedLifecycle = some expected ∧
      endSt.heap.contentRendered = some eid := by
  cases xs with
  | nil =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | cons hd tl =>
    let xs := hd :: tl
    let st0 := initDecJvmState
      [(0, .ext (.stateObj xs)), (1, .ext (.navEntry eid (.key ck) [])),
       (2, .ext (.composer compId)), (3, .i32 0)]
      { hp with shouldExecute := true, changedFlag := false, iters := #[] } {}
    have hlocEq :
        setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 4 (.i32 0)) 4 (.i32 2))
          6 (.ext (.entryList xs))) 7 (.i32 0)) 8 (.ext (.iterRef 0)) =
        bsLoopLocs xs eid ck compId (.i32 0) (.i32 0) (.i32 0) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
        | n + 11 => simp [setLocal, bsLoopLocs, st0, initDecJvmState, Jvm.initJvmState]
    have hpre :
        Jvm.runJvmRes decoratorsHooks (18 * xs.length + 110)
          BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
          st0 =
        Jvm.runJvmRes decoratorsHooks (18 * xs.length + 59)
          BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
          { pc := 61
            stack := []
            locals := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 4 (.i32 0)) 4 (.i32 2))
              6 (.ext (.entryList xs))) 7 (.i32 0)) 8 (.ext (.iterRef 0))
            jvmHeap := {}
            heap := { hp with
              shouldExecute := true
              changedFlag := false
              iters := #[xs.map fun (e, k) => .ext (.navEntry e (.key k) [])] } } := rfl
    rw [hlocEq] at hpre
    have hf : 18 * xs.length + 45 ≤ 18 * xs.length + 59 := by omega
    obtain ⟨endSt, hrun, hmax, hprov, hren⟩ :=
      bsLoop_exec xs xs eid ck compId (.i32 0) (.i32 0) (.i32 0)
        { hp with shouldExecute := true, changedFlag := false } (18 * xs.length + 59) hf
    exact ⟨endSt, by rw [hpre]; exact hrun, hmax, hprov, hren⟩

theorem backStackAwareLifecycle_lambda1_skip_equiv
    (xs : List (Nat × Nat)) (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 50
        BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog
        (initDecJvmState
          [(0, .ext (.stateObj xs)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := false, changedFlag := false, contentRendered := none, skippedToGroupEnd := false }
          {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### `ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt` & `SharedEntryInSceneNavEntryDecorator*` (7 progs) -/

theorem composableSingletons_sharedEntry_init_equiv (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance sharedSingletonCls []] }
    Jvm.runJvm decBaseHooks 10 ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_init_prog
      (initDecJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := rfl

theorem composableSingletons_sharedEntry_getLambda_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 10
      ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_getLambda__252068992_ComposeLife_navigation_prog
      (initDecJvmState [(0, .heapRef 0)] hp sharedInitializedHeap) =
    some (.ext (.lambda3 sharedSingletonLambdaTag none)) := rfl

theorem composableSingletons_sharedEntry_getLambda_cold_equiv (hp : DecHeap) :
    let jh0 : Jvm.JvmHeap DecExt :=
      { objects := #[.instance sharedSingletonCls []]
        statics := [(sharedSingletonCls, "INSTANCE", .heapRef 0), (sharedSingletonCls, "lambda$-252068992", .null)] }
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 20
        ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_getLambda__252068992_ComposeLife_navigation_prog
        (initDecJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.lambda3 sharedSingletonLambdaTag none), endSt) ∧
      endSt.jvmHeap.getStatic? sharedSingletonCls "lambda$-252068992" =
        some (.ext (.lambda3 sharedSingletonLambdaTag none)) :=
  ⟨_, rfl, rfl⟩

theorem composableSingletons_sharedEntry_clinit_equiv (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 20 ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_clinit_prog
        (initDecJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? sharedSingletonCls "INSTANCE" = some (.heapRef 0) :=
  ⟨_, rfl, rfl⟩

/-- Verifies `SharedEntryInSceneNavEntryDecorator.decorate` (`_get_lambda__252068992_$lambda$0`) wraps
`entry.Content()` in a `Box` with `Modifier.trySharedElement(key = entry.contentKey)`, matching
`sharedEntryDecorate` on both node creation (`inserting = true`) and reuse (`inserting = false`). -/
theorem composableSingletons_sharedEntry_lambda0_create_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 260
        ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt__get_lambda__252068992__lambda_0_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, changedFlag := false, insertingNode := true,
                    nodeCreated := false, nodeReused := false, nodeEnded := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastSharedElementKey = some ck ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.nodeCreated = true ∧
      endSt.heap.nodeEnded = true :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem composableSingletons_sharedEntry_lambda0_reuse_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 260
        ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt__get_lambda__252068992__lambda_0_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, changedFlag := false, insertingNode := false,
                    nodeCreated := false, nodeReused := false, nodeEnded := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastSharedElementKey = some ck ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.nodeReused = true ∧
      endSt.heap.nodeEnded = true :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem composableSingletons_sharedEntry_lambda0_skip_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50
        ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt__get_lambda__252068992__lambda_0_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := false, changedFlag := false, contentRendered := none, skippedToGroupEnd := false }
          {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

theorem sharedEntryInSceneNavEntryDecorator_init_equiv (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt :=
      { objects := #[.instance sharedSingletonCls [], .instance sharedDecoratorCls []]
        statics := sharedInitializedHeap.statics }
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 20 SharedEntryInSceneNavEntryDecorator_init_prog
        (initDecJvmState [(0, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      getDecField? endSt.jvmHeap 1 "onPop" = some .null ∧
      getDecField? endSt.jvmHeap 1 "decorate" = some (.ext (.lambda3 sharedSingletonLambdaTag none)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem sharedEntryInSceneNavEntryDecorator_clinit_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 5 SharedEntryInSceneNavEntryDecorator_clinit_prog
      (initDecJvmState [] hp {}) = some .unit := rfl

theorem sharedEntryInSceneNavEntryDecoratorKt_remember_miss_equiv (compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 75
        SharedEntryInSceneNavEntryDecoratorKt_rememberSharedEntryInSceneNavEntryDecorator_prog
        (initDecJvmState [(0, .ext (.composer compId)), (1, .i32 0)]
          { hp with rememberedVal := .ext .composerEmpty } sharedInitializedHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.heap.updatedRememberedVal = some (.heapRef 1) ∧
      getDecField? endSt.jvmHeap 1 "decorate" = some (.ext (.lambda3 sharedSingletonLambdaTag none)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem sharedEntryInSceneNavEntryDecoratorKt_remember_hit_equiv (compId : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt :=
      { objects := #[.instance sharedDecoratorCls []] }
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 75
        SharedEntryInSceneNavEntryDecoratorKt_rememberSharedEntryInSceneNavEntryDecorator_prog
        (initDecJvmState [(0, .ext (.composer compId)), (1, .i32 0)]
          { hp with rememberedVal := .heapRef 0, updatedRememberedVal := none } jh) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.updatedRememberedVal = none :=
  ⟨_, rfl, rfl⟩

/-! ### `RetainedValuesStoreNavEntryDecorator` & `RetainedValuesStoreNavEntryDecoratorKt` (6 progs) -/

theorem retainedValuesStoreNavEntryDecorator_init_equiv (rid : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance retainedDecoratorCls []] }
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 25 RetainedValuesStoreNavEntryDecorator_init_prog
        (initDecJvmState [(0, .heapRef 0), (1, .ext (.registryRef rid))] hp jh) =
        some (.unit, endSt) ∧
      getDecField? endSt.jvmHeap 0 "onPop" = some (.ext (.lambda1 retainedOnPopTag rid)) ∧
      getDecField? endSt.jvmHeap 0 "decorate" = some (.ext (.lambda3 retainedDecorateTag (some rid))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- Verifies `RetainedValuesStoreNavEntryDecorator.onPop` clears `contentKey` in the registry
identically to `retainedValuesOnPop`. -/
theorem retainedValuesStoreNavEntryDecorator_onPop_equiv (reg : List (Nat × Nat)) (ck : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 15 RetainedValuesStoreNavEntryDecorator__init__lambda_0_prog
        (initDecJvmState [(0, .ext (.registryRef 0)), (1, .ext (.keyVal ck))]
          { hp with registries := #[reg] } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.registries[0]? = some (retainedValuesOnPop reg ck) :=
  ⟨_, rfl, rfl⟩

theorem retainedValuesStoreNavEntryDecorator_lambda1_0_exec_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50 RetainedValuesStoreNavEntryDecorator__init__lambda_1_0_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.skippedToGroupEnd = false :=
  ⟨_, rfl, rfl, rfl⟩

theorem retainedValuesStoreNavEntryDecorator_lambda1_0_skip_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50 RetainedValuesStoreNavEntryDecorator__init__lambda_1_0_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := false, contentRendered := none, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

theorem retainedValuesStoreNavEntryDecorator_decorate_equiv (rid eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 80 RetainedValuesStoreNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.registryRef rid)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := true, changedFlag := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastRetainedProviderKey = some ck ∧
      endSt.heap.contentRendered = some eid :=
  ⟨_, rfl, rfl, rfl⟩

theorem retainedValuesStoreNavEntryDecorator_decorate_skip_equiv (rid eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50 RetainedValuesStoreNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.registryRef rid)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := false, changedFlag := false, contentRendered := none, skippedToGroupEnd := false }
          {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

theorem retainedValuesStoreNavEntryDecorator_clinit_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 5 RetainedValuesStoreNavEntryDecorator_clinit_prog
      (initDecJvmState [] hp {}) = some .unit := rfl

theorem retainedValuesStoreNavEntryDecoratorKt_remember_default_miss_equiv (compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 100
        RetainedValuesStoreNavEntryDecoratorKt_rememberRetainedValuesStoreNavEntryDecorator_prog
        (initDecJvmState [(0, .null), (1, .ext (.composer compId)), (2, .i32 0), (3, .i32 1)]
          { hp with registries := #[], rememberedVal := .ext .composerEmpty, changedFlag := false } {}) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.updatedRememberedVal = some (.heapRef 0) ∧
      getDecField? endSt.jvmHeap 0 "onPop" = some (.ext (.lambda1 retainedOnPopTag 0)) ∧
      getDecField? endSt.jvmHeap 0 "decorate" = some (.ext (.lambda3 retainedDecorateTag (some 0))) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem retainedValuesStoreNavEntryDecoratorKt_remember_explicit_hit_equiv (rid compId : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance retainedDecoratorCls []] }
    ∃ endSt,
      Jvm.runJvmRes decoratorsHooks 100
        RetainedValuesStoreNavEntryDecoratorKt_rememberRetainedValuesStoreNavEntryDecorator_prog
        (initDecJvmState [(0, .ext (.registryRef rid)), (1, .ext (.composer compId)), (2, .i32 0), (3, .i32 0)]
          { hp with rememberedVal := .heapRef 0, updatedRememberedVal := none, changedFlag := false } jh) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.updatedRememberedVal = none :=
  ⟨_, rfl, rfl⟩


end Navigation.KotlinJvmVerification
