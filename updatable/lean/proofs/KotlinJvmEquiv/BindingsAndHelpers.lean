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

namespace Updatable.KotlinJvmVerification
open Updatable.JvmVerification
open Updatable.KotlinJvmBytecode

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero updatableBaseHooks := ⟨rfl⟩

/-! ### DI Bindings & Metro Hints (4 methods) -/

theorem appUpdatableBindings_annotations_equiv (hp : UpdatableHeap) (jh : Jvm.JvmHeap UpdatableExt) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 5
        AppUpdatableBindings_DefaultImpls_getAppUpdatables_annotations_prog
        (initUpdatableJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_prove

theorem uiUpdatableBindings_annotations_equiv (hp : UpdatableHeap) (jh : Jvm.JvmHeap UpdatableExt) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 5
        UiUpdatableBindings_DefaultImpls_getUiUpdatables_annotations_prog
        (initUpdatableJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_prove

theorem metroHint_appScope_throws_neverCalled (tag : Nat) (hp : UpdatableHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUpdatableDiAppUpdatableBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initUpdatableJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_uiScope_throws_neverCalled (tag : Nat) (hp : UpdatableHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUpdatableDiUiUpdatableBindingsCom_alexvanyo_composelife_scopes_UiScopeKt_com_alexvanyo_composelife_scopes_UiScope_prog
        (initUpdatableJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### `PowerableUpdatable` Constructor, `<clinit>`, Synthetic Accessors & Lambdas (8 methods) -/

theorem powerableUpdatable_clinit_equiv (hp : UpdatableHeap) (jh : Jvm.JvmHeap UpdatableExt) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 5 PowerableUpdatable_clinit_prog
        (initUpdatableJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_prove

/-- `PowerableUpdatable.<init>(block)` initializes `block`, two fresh unlocked `Mutex`es
(`mutex` and `activePushesMutex`), an empty `ArrayList` for `activePushes`, and a conflated
`Channel` (`capacity = -1`, i.e., `4294967295 : UInt32`) for `newActivePushesTick`. -/
theorem powerableUpdatable_init_equiv (blockId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 50 PowerableUpdatable_init_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.blockFn blockId))] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "block" = some (.ext (.blockFn blockId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mutex" = some (.ext (.mutex 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "activePushesMutex" = some (.ext (.mutex 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "activePushes" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "newActivePushesTick" = some (.ext (.channel 0)) ∧
      endSt.heap.getPushList 0 = [] ∧
      endSt.heap.channelCapacities = [(0, 4294967295)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem powerableUpdatable_access_getActivePushesMutex_equiv (mid : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsPowerableUpdatable [("activePushesMutex", .ext (.mutex mid))])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 10 PowerableUpdatable_access_getActivePushesMutex_p_prog
        (initUpdatableJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.mutex mid), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem powerableUpdatable_access_getActivePushes_equiv (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsArrayList [("listId", .i32 0)])).2
    let jh1 := (jh0.allocFast (.instance clsPowerableUpdatable [("activePushes", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 10 PowerableUpdatable_access_getActivePushes_p_prog
        (initUpdatableJvmState [(0, .heapRef 1)] hp jh1) = some (.heapRef 0, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem powerableUpdatable_access_getBlock_equiv (blockId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsPowerableUpdatable [("block", .ext (.blockFn blockId))])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 10 PowerableUpdatable_access_getBlock_p_prog
        (initUpdatableJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.blockFn blockId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem powerableUpdatable_access_getNewActivePushesTick_equiv (cid : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsPowerableUpdatable [("newActivePushesTick", .ext (.channel cid))])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 10 PowerableUpdatable_access_getNewActivePushesTick_p_prog
        (initUpdatableJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.channel cid), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem powerableUpdatable_press_lambda_equiv (pid : Nat) (hp : UpdatableHeap) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 15 PowerableUpdatable_press_lambda_0_0_prog
        (initUpdatableJvmState [(0, .ext (.deferred pid))] hp {}) =
        some (.i32 (if hp.completedPushes.contains pid then 1 else 0), endSt) := by
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem powerableUpdatable_update_2_1_lambda_equiv (pid : Nat) (hp : UpdatableHeap) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 10 PowerableUpdatable_update_2_1_invokeSuspend_lambda_0_0_prog
        (initUpdatableJvmState [(0, .ext (.deferred pid))] hp {}) =
        some (.i32 (if hp.completedPushes.contains pid then 1 else 0), endSt) := by
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

end Updatable.KotlinJvmVerification
