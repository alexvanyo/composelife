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

import proofs.KotlinJvmEquiv.BackstackControllerSteps

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### MutableBackstackNavigationControllerKt proofs (23 programs) -/

private theorem remCtrl0_prefix (m : Nat) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid "a"))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hooks := mkBackstackStateHooks (subFuel := 220)
    let p0 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)
    let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
      13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
      7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
    Jvm.runJvmRes hooks (m + 58) p0 st0 =
      Jvm.runJvmRes hooks m p0
        { st0 with
          pc := 67, locals := locs67,
          stack := [.ext (.kser "ValueAsSurrogateSerializer"),
            .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []), .heapRef 2],
          jvmHeap := hInit, heap := hp72 } := by
  dsimp only
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid "a"))],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)]] }
  let hooks := mkBackstackStateHooks (subFuel := 220)
  let p0 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
  let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
  let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
  let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
    11 (.ext .composerEmpty)) 12 (.i32 0)
  have h0_41 : ∀ r, Jvm.runJvmRes hooks (r + 33) p0 st0 =
      Jvm.runJvmRes hooks r p0
        { st0 with pc := 41, locals := locs41, stack := [.heapRef 2], jvmHeap := hInit, heap := {} } :=
    fun _ => rfl
  let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
    13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
    7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
  have h41_67 : ∀ r, Jvm.runJvmRes hooks (r + 25) p0
      { st0 with pc := 41, locals := locs41, stack := [.heapRef 2], jvmHeap := hInit, heap := {} } =
      Jvm.runJvmRes hooks r p0
        { st0 with
          pc := 67, locals := locs67,
          stack := [.ext (.kser "ValueAsSurrogateSerializer"),
            .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []), .heapRef 2],
          jvmHeap := hInit, heap := hp72 } := fun _ => rfl
  exact (h0_41 (m + 25)).trans (h41_67 m)

private theorem remCtrl0_ser_run :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid "a"))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    ∃ endSer,
      Jvm.runJvmRes (mkBackstackStateHooks 3 220) 220 BackstackStateKt_BackstackMapSerializer_1_prog
        (initBsSt [(0, .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])),
          (1, .ext (.kser "ValueAsSurrogateSerializer"))] hInit hp72) =
        some (.heapRef 3, endSer) ∧
      endSer.jvmHeap = remCtrlBaseHeap true ∧ endSer.heap = hp72 := by
  refine exists_of_runJvmResFast_eq ⟨rfl, rfl, rfl⟩

/-- Verifies both overloads of `rememberMutableBackstackNavigationController` construct a
controller instance whose `entryMap` and `$currentEntryId$delegate` fields are wired to the
remembered map and `MutableState` objects. -/
theorem controller_remember_main_equiv :
    let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a"))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef eAddr]
    (∃ ctrlAddr mapAddr stAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 100
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "entryMap" = some (.heapRef mapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentEntryId$delegate" = some (.heapRef stAddr) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[] ∧
      bsHeapGetField? endSt.jvmHeap stAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid "a"))) ∧
    (∃ ctrlAddr mapAddr stAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 200
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "entryMap" = some (.heapRef mapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentEntryId$delegate" = some (.heapRef stAddr) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[] ∧
      bsHeapGetField? endSt.jvmHeap stAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid "a"))) := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  constructor
  · let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid "a"))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hooks := mkBackstackStateHooks (subFuel := 220)
    let p0 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    let h72 : Jvm.JvmHeap BsExt := remCtrlBaseHeap true
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)
    let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
      13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
      7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
    obtain ⟨endSer, hSer, hSerJh, hSerHp⟩ := remCtrl0_ser_run
    let st67 : BsState :=
      { st0 with
        pc := 67, locals := locs67,
        stack := [.ext (.kser "ValueAsSurrogateSerializer"),
          .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []), .heapRef 2],
        jvmHeap := hInit, heap := hp72 }
    have hStep67 : Jvm.stepInstr hooks
        (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer"
          "(Lkotlin/jvm/functions/Function1;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;")
        st67 =
        .inl (some { st0 with
          pc := 68, locals := locs67, stack := [.heapRef 3, .heapRef 2],
          jvmHeap := endSer.jvmHeap, heap := endSer.heap }) := by
      have h := stepInstr_mkBackstackStateHooks_resolved 3 220 st67
        "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer"
        "(Lkotlin/jvm/functions/Function1;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;"
        BackstackStateKt_BackstackMapSerializer_1_prog 2 false rfl rfl (Nat.le_succ 2) _ (.heapRef 3) endSer hSer
      rw [show (3 + 1 : Nat) = 4 from rfl] at h
      exact h
    have h68_72 : ∀ m,
        Jvm.runJvmRes hooks (m + 4) p0
          { st0 with pc := 68, locals := locs67, stack := [.heapRef 3, .heapRef 2], jvmHeap := h72, heap := hp72 } =
        Jvm.runJvmRes hooks m p0
          { st0 with
            pc := 72, locals := locs67, stack := [.i32 0, .ext (.composer 0), .heapRef 3, .heapRef 2],
            jvmHeap := h72, heap := hp72 } := fun _ => rfl
    obtain ⟨end1, hRun1, hHeap1⟩ :=
      rememberController_1_step 2 true hp72 rfl 220 (by omega)
    rw [show (remCtrlBaseHeap true).objects.size + 5 = 9 from rfl, show (2 + 1 : Nat) = 3 from rfl] at hRun1
    let st72 : BsState :=
      { st0 with
        pc := 72, locals := locs67, stack := [.i32 0, .ext (.composer 0), .heapRef 3, .heapRef 2],
        jvmHeap := h72, heap := hp72 }
    have hStep72 : Jvm.stepInstr hooks
        (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
          "rememberMutableBackstackNavigationController"
          "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;")
        st72 =
        .inl (some { st0 with
          pc := 73, locals := locs67, stack := [.heapRef 9],
          jvmHeap := end1.jvmHeap, heap := end1.heap }) := by
      have h := stepInstr_mkBackstackStateHooks_resolved 3 220 st72
        "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "rememberMutableBackstackNavigationController"
        "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;"
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        4 false rfl rfl (Nat.le_refl 4) _ (.heapRef 9) end1 hRun1
      rw [show (3 + 1 : Nat) = 4 from rfl] at h
      exact h
    have h73end :
        Jvm.runJvmRes hooks 36 p0
          { st0 with pc := 73, locals := locs67, stack := [.heapRef 9], jvmHeap := end1.jvmHeap, heap := end1.heap } =
        some (.heapRef 9, { st0 with
          pc := 77, locals := setLocal locs67 6 (.heapRef 9), stack := [.heapRef 9],
          jvmHeap := end1.jvmHeap, heap := end1.heap }) := rfl
    let end0 : BsState := { st0 with
      pc := 77, locals := setLocal locs67 6 (.heapRef 9), stack := [.heapRef 9],
      jvmHeap := end1.jvmHeap, heap := end1.heap }
    have hFull : Jvm.runJvmRes hooks 100 p0 st0 = some (.heapRef 9, end0) := by
      have h100 : (100 : Nat) = 42 + 58 := rfl
      have h42 : (42 : Nat) = 41 + 1 := rfl
      have h41 : (41 : Nat) = 37 + 4 := rfl
      have h37 : (37 : Nat) = 36 + 1 := rfl
      rw [h100, remCtrl0_prefix 42, h42, Jvm.runJvmRes_nonbranch hooks 41 p0 _ _ rfl rfl, hStep67, hSerJh, hSerHp]
      dsimp only
      rw [h41, h68_72 37, h37, Jvm.runJvmRes_nonbranch hooks 36 p0 _ _ rfl rfl, hStep72]
      dsimp only
      exact h73end
    refine ⟨9, 6, 8, end0, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 100 p0)
        (rfl : _ = st0)).trans hFull
    all_goals (dsimp only [end0]; rw [hHeap1]; rfl)
  · obtain ⟨endSt, hRun, hHeap⟩ :=
      rememberController_1_step 3 false {} rfl 200 (by omega)
    rw [show (remCtrlBaseHeap false).objects.size + 5 = 8 from rfl, show (3 + 1 : Nat) = 4 from rfl] at hRun
    refine ⟨8, 5, 7, endSt, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 200
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog)
        (rfl : _ = initBsSt [(0, .heapRef 2), (1, remCtrlSerVal false), (2, .ext (.composer 0)), (3, .i32 0)]
          (remCtrlBaseHeap false) {})).trans hRun
    all_goals (rw [hHeap]; rfl)

/-- Verifies `require(initialBackstackEntries.isNotEmpty())` traps (`IllegalArgumentException`)
when `rememberMutableBackstackNavigationController` receives an empty entry list. -/
theorem controller_remember_empty_traps :
    let (emptyListAddr, h0) := allocColl {} "java/util/List" #[]
    Jvm.runJvm (mkBackstackStateHooks (depth := 1) (subFuel := 80)) 40
      MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
      (initBsSt [(0, .heapRef emptyListAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h0) =
    none := by
  rfl

end Navigation.KotlinJvmVerification
