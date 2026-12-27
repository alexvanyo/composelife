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

import Jvm.Audit
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import ComposeLife.Random.Contract
import KotlinJvmBytecode

/-!
# Root JVM Bytecode Equivalence Audit for `:random`

Verifies all 4 `:random` desktop JVM `.class` files (11 methods, 41 JVM instructions):
- `RandomBindings` (`<clinit>`)
- `RandomBindings$Companion` (`<init>`, `<clinit>`, `providesRandom$ComposeLife_random`)
- `RandomBindings$Companion$ProvidesRandomMetroFactory` (`<init>`, `<clinit>`, `create`, `providesRandom`, `invoke`, bridge `invoke`)
- `metro.hints.ComAlexvanyoComposelifeRandomDiRandomBindingsDev_zacsweers_metro_AppScopeKt`
and discharges `ComposeLife.Random.Contract.RandomCalleeContract`.
-/

namespace Random.KotlinJvmVerification
open Random.JvmVerification
open Random.KotlinJvmBytecode
open ComposeLife.Random.Contract

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero randomBaseHooks := ⟨rfl⟩

/-- Layer-1 intra-module `invokespecial` dispatcher delegating `<init>` calls to lifted bytecode. -/
def randomLayer1StepInvokeSpecial (st : RandomState) (cls method desc : String) :
    Sum (Option RandomState) (Option RandomVal) :=
  match cls with
  | "com/alexvanyo/composelife/random/di/RandomBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes randomBaseHooks 10 RandomBindings_Companion_init_prog
          (initRandomJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes randomBaseHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_init_prog
          (initRandomJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => randomStepInvokeSpecial st cls method desc

/-- Layer-1 intra-module `invokevirtual` dispatcher delegating `providesRandom$ComposeLife_random`
to its real lifted bytecode. -/
def randomLayer1StepInvokeVirtual (st : RandomState) (cls method desc : String) :
    Sum (Option RandomState) (Option RandomVal) :=
  match cls with
  | "com/alexvanyo/composelife/random/di/RandomBindings$Companion" =>
    match method, desc, st.stack with
    | "providesRandom$ComposeLife_random", "()Lkotlin/random/Random;", self :: rest =>
      match Jvm.runJvmRes randomBaseHooks 10 RandomBindings_Companion_providesRandom_ComposeLife_random_prog
          (initRandomJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

def randomLayer1Hooks : Jvm.JvmHooks RandomExt RandomHeap :=
  { randomBaseHooks with
    stepInvokeSpecial := randomLayer1StepInvokeSpecial
    stepInvokeVirtual := randomLayer1StepInvokeVirtual }

/-- Layer-2 intra-module `invokestatic` dispatcher delegating `ProvidesRandomMetroFactory.providesRandom`
to its real lifted bytecode (which in turn runs `RandomBindings$Companion.providesRandom$ComposeLife_random`). -/
def randomLayer2StepInvokeStatic (st : RandomState) (cls method desc : String) :
    Sum (Option RandomState) (Option RandomVal) :=
  match cls with
  | "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory" =>
    match method, desc, st.stack with
    | "providesRandom", "()Lkotlin/random/Random;", rest =>
      match Jvm.runJvmRes randomLayer1Hooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_providesRandom_prog
          (initRandomJvmState [] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

def randomLayer2Hooks : Jvm.JvmHooks RandomExt RandomHeap :=
  { randomLayer1Hooks with
    stepInvokeStatic := randomLayer2StepInvokeStatic }

/-- Full intra-module dispatch hooks delegating bridge `ProvidesRandomMetroFactory.invoke()Ljava/lang/Object;`
to the real lifted `invoke()Lkotlin/random/Random;` bytecode. -/
def randomDispatchStepInvokeVirtual (st : RandomState) (cls method desc : String) :
    Sum (Option RandomState) (Option RandomVal) :=
  match cls with
  | "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lkotlin/random/Random;", self :: rest =>
      match Jvm.runJvmRes randomLayer2Hooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_prog
          (initRandomJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => randomLayer1StepInvokeVirtual st cls method desc

def randomDispatchHooks : Jvm.JvmHooks RandomExt RandomHeap :=
  { randomLayer2Hooks with
    stepInvokeVirtual := randomDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero randomLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero randomLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero randomDispatchHooks := ⟨rfl⟩

/-- Canonical initialized JVM heap containing `RandomBindings$Companion.$$INSTANCE` (addr 0),
`RandomBindings.Companion` (addr 0), and `ProvidesRandomMetroFactory.INSTANCE` (addr 1). -/
def mkInitializedRandomHeap : Jvm.JvmHeap RandomExt :=
  let jh0 : Jvm.JvmHeap RandomExt := {}
  let (cAddr, jh1) := jh0.allocFast (.instance clsRandomBindingsCompanion [])
  let jh2 := jh1.setStatic clsRandomBindingsCompanion "$$INSTANCE" (.heapRef cAddr)
  let jh3 := jh2.setStatic clsRandomBindings "Companion" (.heapRef cAddr)
  let (fAddr, jh4) := jh3.allocFast (.instance clsProvidesRandomMetroFactory [])
  jh4.setStatic clsProvidesRandomMetroFactory "INSTANCE" (.heapRef fAddr)

/-! ### 1. `RandomBindings$Companion` (3 methods) -/

theorem randomBindings_companion_init_equiv (hp : RandomHeap) :
    let jh0 := (({} : Jvm.JvmHeap RandomExt).allocFast (.instance clsRandomBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes randomBaseHooks 10 RandomBindings_Companion_init_prog
        (initRandomJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem randomBindings_companion_clinit_equiv (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 15 RandomBindings_Companion_clinit_prog
        (initRandomJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsRandomBindingsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `RandomBindings.Companion.providesRandom()` always returns `Random.Default`. -/
theorem randomBindings_companion_providesRandom_returns_default (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomBaseHooks 10 RandomBindings_Companion_providesRandom_ComposeLife_random_prog
        (initRandomJvmState [(0, .heapRef 0)] hp mkInitializedRandomHeap) =
        some (.ext .randomDefault, endSt) := by
  dsimp only [mkInitializedRandomHeap]
  jvm_prove

/-! ### 2. `RandomBindings` (1 method) -/

theorem randomBindings_clinit_equiv (hp : RandomHeap) :
    let jh0 := (({} : Jvm.JvmHeap RandomExt).allocFast (.instance clsRandomBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsRandomBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_clinit_prog
        (initRandomJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsRandomBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 3. `RandomBindings$Companion$ProvidesRandomMetroFactory` (6 methods) -/

theorem providesRandomMetroFactory_init_equiv (hp : RandomHeap) :
    let jh0 := (({} : Jvm.JvmHeap RandomExt).allocFast (.instance clsProvidesRandomMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes randomBaseHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_init_prog
        (initRandomJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem providesRandomMetroFactory_clinit_equiv (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 15 RandomBindings_Companion_ProvidesRandomMetroFactory_clinit_prog
        (initRandomJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesRandomMetroFactory "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `ProvidesRandomMetroFactory.create()` returns the singleton factory instance. -/
theorem providesRandomMetroFactory_create_returns_singleton (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_create_prog
        (initRandomJvmState [] hp mkInitializedRandomHeap) = some (.heapRef 1, endSt) := by
  dsimp only [mkInitializedRandomHeap]
  jvm_prove

/-- `ProvidesRandomMetroFactory.providesRandom()` delegates to `RandomBindings.Companion`
and returns `Random.Default`. -/
theorem providesRandomMetroFactory_providesRandom_returns_default (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_providesRandom_prog
        (initRandomJvmState [] hp mkInitializedRandomHeap) = some (.ext .randomDefault, endSt) := by
  dsimp only [mkInitializedRandomHeap]
  jvm_prove

/-- `ProvidesRandomMetroFactory.invoke()Lkotlin/random/Random;` returns `Random.Default`. -/
theorem providesRandomMetroFactory_invoke_returns_default (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_prog
        (initRandomJvmState [(0, .heapRef 1)] hp mkInitializedRandomHeap) =
        some (.ext .randomDefault, endSt) := by
  dsimp only [mkInitializedRandomHeap]
  jvm_prove

/-- Bridge `ProvidesRandomMetroFactory.invoke()Ljava/lang/Object;` delegates to
`invoke()Lkotlin/random/Random;` and returns `Random.Default`. -/
theorem providesRandomMetroFactory_invokeBridge_returns_default (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_1_prog
        (initRandomJvmState [(0, .heapRef 1)] hp mkInitializedRandomHeap) =
        some (.ext .randomDefault, endSt) := by
  dsimp only [mkInitializedRandomHeap]
  jvm_prove

/-! ### 4. Metro Hint Class (1 method) -/

theorem metroHint_randomBindings_appScope_throws_neverCalled (tag : Nat) (hp : RandomHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers randomBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeRandomDiRandomBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initRandomJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 5. End-to-End Static Init → Factory Create → Invoke Soundness & Contract Discharge -/

/-- End-to-end soundness: running `RandomBindings$Companion.<clinit>`, `RandomBindings.<clinit>`,
`ProvidesRandomMetroFactory.<clinit>`, `create()`, and `invoke()` in sequence returns `Random.Default`. -/
theorem random_end_to_end_init_create_invoke_returns_default (hp : RandomHeap) :
    ∃ s1 s2 s3 s4 s5,
      Jvm.runJvmRes randomDispatchHooks 15 RandomBindings_Companion_clinit_prog
        (initRandomJvmState [] hp {}) = some (.unit, s1) ∧
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_clinit_prog
        (initRandomJvmState [] s1.heap s1.jvmHeap) = some (.unit, s2) ∧
      Jvm.runJvmRes randomDispatchHooks 15 RandomBindings_Companion_ProvidesRandomMetroFactory_clinit_prog
        (initRandomJvmState [] s2.heap s2.jvmHeap) = some (.unit, s3) ∧
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_create_prog
        (initRandomJvmState [] s3.heap s3.jvmHeap) = some (.heapRef 1, s4) ∧
      Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_prog
        (initRandomJvmState [(0, .heapRef 1)] s4.heap s4.jvmHeap) =
        some (.ext .randomDefault, s5) := by
  have h1 : ∃ s1, Jvm.runJvmRes randomDispatchHooks 15 RandomBindings_Companion_clinit_prog
      (initRandomJvmState [] hp {}) = some (.unit, s1) ∧
      s1.jvmHeap = (let (a, h') := (({} : Jvm.JvmHeap RandomExt).allocFast
          (.instance clsRandomBindingsCompanion []))
        h'.setStatic clsRandomBindingsCompanion "$$INSTANCE" (.heapRef a)) ∧
      s1.heap = hp := by
    jvm_to_fast
    · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h1 with ⟨s1, hs1, hjh1, hhp1⟩
  have h2 : ∃ s2, Jvm.runJvmRes randomDispatchHooks 10 RandomBindings_clinit_prog
      (initRandomJvmState [] s1.heap s1.jvmHeap) = some (.unit, s2) ∧
      s2.jvmHeap = ((let (a, h') := (({} : Jvm.JvmHeap RandomExt).allocFast
          (.instance clsRandomBindingsCompanion []))
        (h'.setStatic clsRandomBindingsCompanion "$$INSTANCE" (.heapRef a)).setStatic
          clsRandomBindings "Companion" (.heapRef a))) ∧
      s2.heap = hp := by
    rw [hjh1, hhp1]
    jvm_to_fast
    · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h2 with ⟨s2, hs2, hjh2, hhp2⟩
  have h3 : ∃ s3, Jvm.runJvmRes randomDispatchHooks 15
      RandomBindings_Companion_ProvidesRandomMetroFactory_clinit_prog
      (initRandomJvmState [] s2.heap s2.jvmHeap) = some (.unit, s3) ∧
      s3.jvmHeap = mkInitializedRandomHeap ∧
      s3.heap = hp := by
    rw [hjh2, hhp2]
    dsimp only [mkInitializedRandomHeap]
    jvm_to_fast
    · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h3 with ⟨s3, hs3, hjh3, hhp3⟩
  have h4 : ∃ s4, Jvm.runJvmRes randomDispatchHooks 10
      RandomBindings_Companion_ProvidesRandomMetroFactory_create_prog
      (initRandomJvmState [] s3.heap s3.jvmHeap) = some (.heapRef 1, s4) ∧
      s4.jvmHeap = mkInitializedRandomHeap ∧
      s4.heap = hp := by
    rw [hjh3, hhp3]
    dsimp only [mkInitializedRandomHeap]
    jvm_to_fast
    · dsimp only [initRandomJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h4 with ⟨s4, hs4, hjh4, hhp4⟩
  have h5 : ∃ s5, Jvm.runJvmRes randomDispatchHooks 10
      RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_prog
      (initRandomJvmState [(0, .heapRef 1)] s4.heap s4.jvmHeap) =
      some (.ext .randomDefault, s5) := by
    rw [hjh4, hhp4]
    exact providesRandomMetroFactory_invoke_returns_default hp
  rcases h5 with ⟨s5, hs5⟩
  exact ⟨s1, s2, s3, s4, s5, hs1, hs2, hs3, hs4, hs5⟩

/-- Discharge of `RandomCalleeContract` against the compiled `:random` JVM bytecode. -/
theorem randomCalleeContract_discharged :
    RandomCalleeContract
      (Ext := RandomExt) (Heap := RandomHeap)
      (.ext .randomDefault)
      (.heapRef 1)
      (fun hp => (Jvm.runJvmRes randomBaseHooks 10
        RandomBindings_Companion_providesRandom_ComposeLife_random_prog
        (initRandomJvmState [(0, .heapRef 0)] hp mkInitializedRandomHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes randomDispatchHooks 10
        RandomBindings_Companion_ProvidesRandomMetroFactory_create_prog
        (initRandomJvmState [] hp mkInitializedRandomHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes randomDispatchHooks 10
        RandomBindings_Companion_ProvidesRandomMetroFactory_providesRandom_prog
        (initRandomJvmState [] hp mkInitializedRandomHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes randomDispatchHooks 10
        RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_prog
        (initRandomJvmState [(0, .heapRef 1)] hp mkInitializedRandomHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes randomDispatchHooks 10
        RandomBindings_Companion_ProvidesRandomMetroFactory_invoke_1_prog
        (initRandomJvmState [(0, .heapRef 1)] hp mkInitializedRandomHeap)).map
        fun (v, st) => (v, st.heap)) where
  providesRandomReturnsDefault hp := by
    rcases randomBindings_companion_providesRandom_returns_default hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryCreateReturnsSingleton hp := by
    rcases providesRandomMetroFactory_create_returns_singleton hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryProvidesRandomReturnsDefault hp := by
    rcases providesRandomMetroFactory_providesRandom_returns_default hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryInvokeReturnsDefault hp := by
    rcases providesRandomMetroFactory_invoke_returns_default hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryBridgeInvokeReturnsDefault hp := by
    rcases providesRandomMetroFactory_invokeBridge_returns_default hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩

end Random.KotlinJvmVerification

#audit_jvm_equiv_axioms Random.KotlinJvmVerification Random.KotlinJvmBytecode
