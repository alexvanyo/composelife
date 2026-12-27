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
import ComposeLife.Clock.Contract
import KotlinJvmBytecode

/-!
# Root JVM Bytecode Equivalence Audit for `:clock`

Verifies all 4 `:clock` desktop JVM `.class` files (11 methods, 41 JVM instructions):
- `ClockBindings` (`<clinit>`)
- `ClockBindings$Companion` (`<init>`, `<clinit>`, `providesClock$ComposeLife_clock`)
- `ClockBindings$Companion$ProvidesClockMetroFactory` (`<init>`, `<clinit>`, `create`, `providesClock`, `invoke`, bridge `invoke`)
- `metro.hints.ComAlexvanyoComposelifeClockDiClockBindingsDev_zacsweers_metro_AppScopeKt`
and discharges `ComposeLife.Clock.Contract.ClockCalleeContract`.
-/

namespace Clock.KotlinJvmVerification
open Clock.JvmVerification
open Clock.KotlinJvmBytecode
open ComposeLife.Clock.Contract

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero clockBaseHooks := ⟨rfl⟩

/-- Layer-1 intra-module `invokespecial` dispatcher delegating `<init>` calls to lifted bytecode. -/
def clockLayer1StepInvokeSpecial (st : ClockState) (cls method desc : String) :
    Sum (Option ClockState) (Option ClockVal) :=
  match cls with
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes clockBaseHooks 10 ClockBindings_Companion_init_prog
          (initClockJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes clockBaseHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_init_prog
          (initClockJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => clockStepInvokeSpecial st cls method desc

/-- Layer-1 intra-module `invokevirtual` dispatcher delegating `providesClock$ComposeLife_clock`
to its real lifted bytecode. -/
def clockLayer1StepInvokeVirtual (st : ClockState) (cls method desc : String) :
    Sum (Option ClockState) (Option ClockVal) :=
  match cls with
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion" =>
    match method, desc, st.stack with
    | "providesClock$ComposeLife_clock", "()Lkotlin/time/Clock;", self :: rest =>
      match Jvm.runJvmRes clockBaseHooks 10 ClockBindings_Companion_providesClock_ComposeLife_clock_prog
          (initClockJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

def clockLayer1Hooks : Jvm.JvmHooks ClockExt ClockHeap :=
  { clockBaseHooks with
    stepInvokeSpecial := clockLayer1StepInvokeSpecial
    stepInvokeVirtual := clockLayer1StepInvokeVirtual }

/-- Layer-2 intra-module `invokestatic` dispatcher delegating `ProvidesClockMetroFactory.providesClock`
to its real lifted bytecode (which in turn runs `ClockBindings$Companion.providesClock$ComposeLife_clock`). -/
def clockLayer2StepInvokeStatic (st : ClockState) (cls method desc : String) :
    Sum (Option ClockState) (Option ClockVal) :=
  match cls with
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory" =>
    match method, desc, st.stack with
    | "providesClock", "()Lkotlin/time/Clock;", rest =>
      match Jvm.runJvmRes clockLayer1Hooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_providesClock_prog
          (initClockJvmState [] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

def clockLayer2Hooks : Jvm.JvmHooks ClockExt ClockHeap :=
  { clockLayer1Hooks with
    stepInvokeStatic := clockLayer2StepInvokeStatic }

/-- Full intra-module dispatch hooks delegating bridge `ProvidesClockMetroFactory.invoke()Ljava/lang/Object;`
to the real lifted `invoke()Lkotlin/time/Clock;` bytecode. -/
def clockDispatchStepInvokeVirtual (st : ClockState) (cls method desc : String) :
    Sum (Option ClockState) (Option ClockVal) :=
  match cls with
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lkotlin/time/Clock;", self :: rest =>
      match Jvm.runJvmRes clockLayer2Hooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_invoke_prog
          (initClockJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => clockLayer1StepInvokeVirtual st cls method desc

def clockDispatchHooks : Jvm.JvmHooks ClockExt ClockHeap :=
  { clockLayer2Hooks with
    stepInvokeVirtual := clockDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero clockLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clockLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clockDispatchHooks := ⟨rfl⟩

/-- Canonical initialized JVM heap containing `ClockBindings$Companion.$$INSTANCE` (addr 0),
`ClockBindings.Companion` (addr 0), and `ProvidesClockMetroFactory.INSTANCE` (addr 1). -/
def mkInitializedClockHeap : Jvm.JvmHeap ClockExt :=
  let jh0 : Jvm.JvmHeap ClockExt := {}
  let (cAddr, jh1) := jh0.allocFast (.instance clsClockBindingsCompanion [])
  let jh2 := jh1.setStatic clsClockBindingsCompanion "$$INSTANCE" (.heapRef cAddr)
  let jh3 := jh2.setStatic clsClockBindings "Companion" (.heapRef cAddr)
  let (fAddr, jh4) := jh3.allocFast (.instance clsProvidesClockMetroFactory [])
  jh4.setStatic clsProvidesClockMetroFactory "INSTANCE" (.heapRef fAddr)

/-! ### 1. `ClockBindings$Companion` (3 methods) -/

theorem clockBindings_companion_init_equiv (hp : ClockHeap) :
    let jh0 := (({} : Jvm.JvmHeap ClockExt).allocFast (.instance clsClockBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes clockBaseHooks 10 ClockBindings_Companion_init_prog
        (initClockJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem clockBindings_companion_clinit_equiv (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 15 ClockBindings_Companion_clinit_prog
        (initClockJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsClockBindingsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `ClockBindings.Companion.providesClock()` always returns `Clock.System`. -/
theorem clockBindings_companion_providesClock_returns_system (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockBaseHooks 10 ClockBindings_Companion_providesClock_ComposeLife_clock_prog
        (initClockJvmState [(0, .heapRef 0)] hp mkInitializedClockHeap) =
        some (.ext .clockSystem, endSt) := by
  dsimp only [mkInitializedClockHeap]
  jvm_prove

/-! ### 2. `ClockBindings` (1 method) -/

theorem clockBindings_clinit_equiv (hp : ClockHeap) :
    let jh0 := (({} : Jvm.JvmHeap ClockExt).allocFast (.instance clsClockBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsClockBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_clinit_prog
        (initClockJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsClockBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 3. `ClockBindings$Companion$ProvidesClockMetroFactory` (6 methods) -/

theorem providesClockMetroFactory_init_equiv (hp : ClockHeap) :
    let jh0 := (({} : Jvm.JvmHeap ClockExt).allocFast (.instance clsProvidesClockMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes clockBaseHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_init_prog
        (initClockJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem providesClockMetroFactory_clinit_equiv (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 15 ClockBindings_Companion_ProvidesClockMetroFactory_clinit_prog
        (initClockJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesClockMetroFactory "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `ProvidesClockMetroFactory.create()` returns the singleton factory instance. -/
theorem providesClockMetroFactory_create_returns_singleton (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_create_prog
        (initClockJvmState [] hp mkInitializedClockHeap) = some (.heapRef 1, endSt) := by
  dsimp only [mkInitializedClockHeap]
  jvm_prove

/-- `ProvidesClockMetroFactory.providesClock()` delegates to `ClockBindings.Companion`
and returns `Clock.System`. -/
theorem providesClockMetroFactory_providesClock_returns_system (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_providesClock_prog
        (initClockJvmState [] hp mkInitializedClockHeap) = some (.ext .clockSystem, endSt) := by
  dsimp only [mkInitializedClockHeap]
  jvm_prove

/-- `ProvidesClockMetroFactory.invoke()Lkotlin/time/Clock;` returns `Clock.System`. -/
theorem providesClockMetroFactory_invoke_returns_system (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_invoke_prog
        (initClockJvmState [(0, .heapRef 1)] hp mkInitializedClockHeap) =
        some (.ext .clockSystem, endSt) := by
  dsimp only [mkInitializedClockHeap]
  jvm_prove

/-- Bridge `ProvidesClockMetroFactory.invoke()Ljava/lang/Object;` delegates to
`invoke()Lkotlin/time/Clock;` and returns `Clock.System`. -/
theorem providesClockMetroFactory_invokeBridge_returns_system (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_invoke_1_prog
        (initClockJvmState [(0, .heapRef 1)] hp mkInitializedClockHeap) =
        some (.ext .clockSystem, endSt) := by
  dsimp only [mkInitializedClockHeap]
  jvm_prove

/-! ### 4. Metro Hint Class (1 method) -/

theorem metroHint_clockBindings_appScope_throws_neverCalled (tag : Nat) (hp : ClockHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers clockBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeClockDiClockBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initClockJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 5. End-to-End Static Init → Factory Create → Invoke Soundness & Contract Discharge -/

/-- End-to-end soundness: running `ClockBindings$Companion.<clinit>`, `ClockBindings.<clinit>`,
`ProvidesClockMetroFactory.<clinit>`, `create()`, and `invoke()` in sequence returns `Clock.System`. -/
theorem clock_end_to_end_init_create_invoke_returns_system (hp : ClockHeap) :
    ∃ s1 s2 s3 s4 s5,
      Jvm.runJvmRes clockDispatchHooks 15 ClockBindings_Companion_clinit_prog
        (initClockJvmState [] hp {}) = some (.unit, s1) ∧
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_clinit_prog
        (initClockJvmState [] s1.heap s1.jvmHeap) = some (.unit, s2) ∧
      Jvm.runJvmRes clockDispatchHooks 15 ClockBindings_Companion_ProvidesClockMetroFactory_clinit_prog
        (initClockJvmState [] s2.heap s2.jvmHeap) = some (.unit, s3) ∧
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_create_prog
        (initClockJvmState [] s3.heap s3.jvmHeap) = some (.heapRef 1, s4) ∧
      Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_Companion_ProvidesClockMetroFactory_invoke_prog
        (initClockJvmState [(0, .heapRef 1)] s4.heap s4.jvmHeap) =
        some (.ext .clockSystem, s5) := by
  have h1 : ∃ s1, Jvm.runJvmRes clockDispatchHooks 15 ClockBindings_Companion_clinit_prog
      (initClockJvmState [] hp {}) = some (.unit, s1) ∧
      s1.jvmHeap = (let (a, h') := (({} : Jvm.JvmHeap ClockExt).allocFast
          (.instance clsClockBindingsCompanion []))
        h'.setStatic clsClockBindingsCompanion "$$INSTANCE" (.heapRef a)) ∧
      s1.heap = hp := by
    jvm_to_fast
    · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h1 with ⟨s1, hs1, hjh1, hhp1⟩
  have h2 : ∃ s2, Jvm.runJvmRes clockDispatchHooks 10 ClockBindings_clinit_prog
      (initClockJvmState [] s1.heap s1.jvmHeap) = some (.unit, s2) ∧
      s2.jvmHeap = ((let (a, h') := (({} : Jvm.JvmHeap ClockExt).allocFast
          (.instance clsClockBindingsCompanion []))
        (h'.setStatic clsClockBindingsCompanion "$$INSTANCE" (.heapRef a)).setStatic
          clsClockBindings "Companion" (.heapRef a))) ∧
      s2.heap = hp := by
    rw [hjh1, hhp1]
    jvm_to_fast
    · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h2 with ⟨s2, hs2, hjh2, hhp2⟩
  have h3 : ∃ s3, Jvm.runJvmRes clockDispatchHooks 15
      ClockBindings_Companion_ProvidesClockMetroFactory_clinit_prog
      (initClockJvmState [] s2.heap s2.jvmHeap) = some (.unit, s3) ∧
      s3.jvmHeap = mkInitializedClockHeap ∧
      s3.heap = hp := by
    rw [hjh2, hhp2]
    dsimp only [mkInitializedClockHeap]
    jvm_to_fast
    · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h3 with ⟨s3, hs3, hjh3, hhp3⟩
  have h4 : ∃ s4, Jvm.runJvmRes clockDispatchHooks 10
      ClockBindings_Companion_ProvidesClockMetroFactory_create_prog
      (initClockJvmState [] s3.heap s3.jvmHeap) = some (.heapRef 1, s4) ∧
      s4.jvmHeap = mkInitializedClockHeap ∧
      s4.heap = hp := by
    rw [hjh3, hhp3]
    dsimp only [mkInitializedClockHeap]
    jvm_to_fast
    · dsimp only [initClockJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h4 with ⟨s4, hs4, hjh4, hhp4⟩
  have h5 : ∃ s5, Jvm.runJvmRes clockDispatchHooks 10
      ClockBindings_Companion_ProvidesClockMetroFactory_invoke_prog
      (initClockJvmState [(0, .heapRef 1)] s4.heap s4.jvmHeap) =
      some (.ext .clockSystem, s5) := by
    rw [hjh4, hhp4]
    exact providesClockMetroFactory_invoke_returns_system hp
  rcases h5 with ⟨s5, hs5⟩
  exact ⟨s1, s2, s3, s4, s5, hs1, hs2, hs3, hs4, hs5⟩

/-- Discharge of `ClockCalleeContract` against the compiled `:clock` JVM bytecode. -/
theorem clockCalleeContract_discharged :
    ClockCalleeContract
      (Ext := ClockExt) (Heap := ClockHeap)
      (.ext .clockSystem)
      (.heapRef 1)
      (fun hp => (Jvm.runJvmRes clockBaseHooks 10
        ClockBindings_Companion_providesClock_ComposeLife_clock_prog
        (initClockJvmState [(0, .heapRef 0)] hp mkInitializedClockHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes clockDispatchHooks 10
        ClockBindings_Companion_ProvidesClockMetroFactory_create_prog
        (initClockJvmState [] hp mkInitializedClockHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes clockDispatchHooks 10
        ClockBindings_Companion_ProvidesClockMetroFactory_providesClock_prog
        (initClockJvmState [] hp mkInitializedClockHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes clockDispatchHooks 10
        ClockBindings_Companion_ProvidesClockMetroFactory_invoke_prog
        (initClockJvmState [(0, .heapRef 1)] hp mkInitializedClockHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes clockDispatchHooks 10
        ClockBindings_Companion_ProvidesClockMetroFactory_invoke_1_prog
        (initClockJvmState [(0, .heapRef 1)] hp mkInitializedClockHeap)).map
        fun (v, st) => (v, st.heap)) where
  providesClockReturnsSystem hp := by
    rcases clockBindings_companion_providesClock_returns_system hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryCreateReturnsSingleton hp := by
    rcases providesClockMetroFactory_create_returns_singleton hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryProvidesClockReturnsSystem hp := by
    rcases providesClockMetroFactory_providesClock_returns_system hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryInvokeReturnsSystem hp := by
    rcases providesClockMetroFactory_invoke_returns_system hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  factoryBridgeInvokeReturnsSystem hp := by
    rcases providesClockMetroFactory_invokeBridge_returns_system hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩

end Clock.KotlinJvmVerification

#audit_jvm_equiv_axioms Clock.KotlinJvmVerification Clock.KotlinJvmBytecode
