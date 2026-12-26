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

private theorem remCtrl0_prefix (idA : String) (m : Nat) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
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
    { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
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

private theorem remCtrl0_ser_run (idA : String) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    ∃ endSer,
      Jvm.runJvmRes (mkBackstackStateHooks 3 220) 220 BackstackStateKt_BackstackMapSerializer_1_prog
        (initBsSt [(0, .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])),
          (1, .ext (.kser "ValueAsSurrogateSerializer"))] hInit hp72) =
        some (.heapRef 3, endSer) ∧
      endSer.jvmHeap = remCtrlBaseHeap idA true ∧ endSer.heap = hp72 := by
  refine exists_of_runJvmResFast_eq ⟨rfl, rfl, rfl⟩

private theorem remCtrl0_68_72 (idA : String) (m : Nat) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hooks := mkBackstackStateHooks (subFuel := 220)
    let p0 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    let h72 : Jvm.JvmHeap BsExt := remCtrlBaseHeap idA true
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)
    let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
      13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
      7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
    Jvm.runJvmRes hooks (m + 4) p0
      { st0 with pc := 68, locals := locs67, stack := [.heapRef 3, .heapRef 2], jvmHeap := h72, heap := hp72 } =
    Jvm.runJvmRes hooks m p0
      { st0 with
        pc := 72, locals := locs67, stack := [.i32 0, .ext (.composer 0), .heapRef 3, .heapRef 2],
        jvmHeap := h72, heap := hp72 } := rfl

private theorem remCtrl0_73_end (idA : String) (jh : Jvm.JvmHeap BsExt) (hp : BsHeap) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hooks := mkBackstackStateHooks (subFuel := 220)
    let p0 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)
    let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
      13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
      7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
    Jvm.runJvmRes hooks 36 p0
      { st0 with pc := 73, locals := locs67, stack := [.heapRef 12], jvmHeap := jh, heap := hp } =
    some (.heapRef 12, { st0 with
      pc := 77, locals := setLocal locs67 6 (.heapRef 12), stack := [.heapRef 12],
      jvmHeap := jh, heap := hp }) := rfl

private theorem stepInstr_bs_invokestatic (hooks : Jvm.JvmHooks BsExt BsHeap) (st : BsState) (method desc : String) :
    Jvm.stepInstr hooks (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" method desc) st =
    hooks.stepInvokeStatic st "com/alexvanyo/composelife/navigation/BackstackStateKt" method desc := rfl

private theorem stepInstr_ctrl_invokestatic (hooks : Jvm.JvmHooks BsExt BsHeap) (st : BsState) (method desc : String) :
    Jvm.stepInstr hooks (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt" method desc) st =
    hooks.stepInvokeStatic st "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt" method desc := rfl

private theorem remCtrl0_combine (hooks : Jvm.JvmHooks BsExt BsHeap)
    (p0 : List Jvm.JvmInstr) (st0 st67 st68 st72 st73 end0 : BsState)
    (i67 i72 : Jvm.JvmInstr)
    (hp67 : p0[st67.pc]? = some i67) (hnb67 : Jvm.isBranchInstr i67 = false)
    (hp72 : p0[st72.pc]? = some i72) (hnb72 : Jvm.isBranchInstr i72 = false)
    (hPre : Jvm.runJvmRes hooks (42 + 58) p0 st0 = Jvm.runJvmRes hooks 42 p0 st67)
    (hStep67 : Jvm.stepInstr hooks i67 st67 = .inl (some st68))
    (hMid : Jvm.runJvmRes hooks (37 + 4) p0 st68 = Jvm.runJvmRes hooks 37 p0 st72)
    (hStep72 : Jvm.stepInstr hooks i72 st72 = .inl (some st73))
    (hEnd : Jvm.runJvmRes hooks 36 p0 st73 = some (.heapRef 12, end0)) :
    Jvm.runJvmRes hooks 100 p0 st0 = some (.heapRef 12, end0) := by
  have h100 : (100 : Nat) = 42 + 58 := rfl
  have h42 : (42 : Nat) = 41 + 1 := rfl
  have h41 : (41 : Nat) = 37 + 4 := rfl
  have h37 : (37 : Nat) = 36 + 1 := rfl
  rw [h100, hPre, h42, Jvm.runJvmRes_nonbranch hooks 41 p0 st67 i67 hp67 hnb67, hStep67]
  dsimp only
  rw [h41, hMid, h37, Jvm.runJvmRes_nonbranch hooks 36 p0 st72 i72 hp72 hnb72, hStep72]
  dsimp only
  exact hEnd

private theorem remCtrl0_step67 (idA : String) (endSer : BsState)
    (hSer : Jvm.runJvmRes (mkBackstackStateHooks 3 220) 220 BackstackStateKt_BackstackMapSerializer_1_prog
      (initBsSt [(0, .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])),
        (1, .ext (.kser "ValueAsSurrogateSerializer"))]
        { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
            .objArray "java/lang/Object" #[.heapRef 0],
            .instance "java/util/List" [("arr", .heapRef 1)]] }
        { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }) =
      some (.heapRef 3, endSer)) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hooks := mkBackstackStateHooks (subFuel := 220)
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)
    let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
      13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
      7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
    let st67 : BsState :=
      { st0 with
        pc := 67, locals := locs67,
        stack := [.ext (.kser "ValueAsSurrogateSerializer"),
          .ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []), .heapRef 2],
        jvmHeap := hInit, heap := hp72 }
    Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer"
        "(Lkotlin/jvm/functions/Function1;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;")
      st67 =
      .inl (some { st0 with
        pc := 68, locals := locs67, stack := [.heapRef 3, .heapRef 2],
        jvmHeap := endSer.jvmHeap, heap := endSer.heap }) := by
  intro hInit hooks st0 hp72 locs41 locs67 st67
  have h := stepInstr_mkBackstackStateHooks_resolved 3 220 st67
    "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer"
    "(Lkotlin/jvm/functions/Function1;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;"
    BackstackStateKt_BackstackMapSerializer_1_prog 2 false rfl rfl (Nat.le_succ 2) _ (.heapRef 3) endSer hSer rfl
    (stepInstr_bs_invokestatic _ _ _ _)
  rw [show (3 + 1 : Nat) = 4 from rfl] at h
  exact h

private theorem remCtrl0_step72 (idA : String) (end1 : BsState)
    (hRun1 : Jvm.runJvmRes (mkBackstackStateHooks 3 220) 220
      MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
      (initBsSt [(0, .heapRef 2), (1, .heapRef 3), (2, .ext (.composer 0)), (3, .i32 0)]
        (remCtrlBaseHeap idA true)
        { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }) =
      some (.heapRef 12, end1)) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let hooks := mkBackstackStateHooks (subFuel := 220)
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    let h72 : Jvm.JvmHeap BsExt := remCtrlBaseHeap idA true
    let hp72 : BsHeap := { writtenRemembered := [.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])] }
    let locs41 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.i32 0)) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)
    let locs67 := setLocal (setLocal (setLocal (setLocal locs41 14 (.heapRef 2)) 13 (.i32 0))
      13 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" [])))
      7 (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1" []))
    let st72 : BsState :=
      { st0 with
        pc := 72, locals := locs67, stack := [.i32 0, .ext (.composer 0), .heapRef 3, .heapRef 2],
        jvmHeap := h72, heap := hp72 }
    Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "rememberMutableBackstackNavigationController"
        "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;")
      st72 =
      .inl (some { st0 with
        pc := 73, locals := locs67, stack := [.heapRef 12],
        jvmHeap := end1.jvmHeap, heap := end1.heap }) := by
  intro hInit hooks st0 h72 hp72 locs41 locs67 st72
  have h := stepInstr_mkBackstackStateHooks_resolved 3 220 st72
    "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
    "rememberMutableBackstackNavigationController"
    "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;"
    MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    4 false rfl rfl (Nat.le_refl 4) _ (.heapRef 12) end1 hRun1 rfl
    (stepInstr_ctrl_invokestatic _ _ _ _)
  rw [show (3 + 1 : Nat) = 4 from rfl] at h
  exact h

private theorem controller_remember_main_0 (idA : String) :
    let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef eAddr]
    ∃ ctrlAddr mapAddr stAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 100
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$backstackMap" = some (.heapRef mapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef stAddr) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef eAddr)] ∧
      bsHeapGetField? endSt.jvmHeap stAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid idA)) := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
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
  obtain ⟨endSer, hSer, hSerJh, hSerHp⟩ := remCtrl0_ser_run idA
  have hStep67 := remCtrl0_step67 idA endSer hSer
  rw [hSerJh, hSerHp] at hStep67
  obtain ⟨end1, hRun1, hHeap1⟩ :=
    rememberController_1_step 1 idA true hp72 rfl 220 (by omega)
  rw [show (remCtrlBaseHeap idA true).objects.size + 8 = 12 from rfl, show (1 + 2 : Nat) = 3 from rfl] at hRun1
  have hStep72 := remCtrl0_step72 idA end1 hRun1
  let end0 : BsState := { st0 with
    pc := 77, locals := setLocal locs67 6 (.heapRef 12), stack := [.heapRef 12],
    jvmHeap := end1.jvmHeap, heap := end1.heap }
  have hFull : Jvm.runJvmRes hooks 100 p0 st0 = some (.heapRef 12, end0) :=
    remCtrl0_combine hooks p0 st0 _ _ _ _ end0 _ _ rfl rfl rfl rfl
      (remCtrl0_prefix idA 42) hStep67 (remCtrl0_68_72 idA 37) hStep72 (remCtrl0_73_end idA end1.jvmHeap end1.heap)
  refine ⟨12, 6, 11, end0, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (Jvm.runJvmRes hooks 100 p0) (rfl : _ = st0)).trans hFull
  all_goals (dsimp only [end0]; rw [hHeap1]; rfl)

private theorem controller_remember_main_1 (idA : String) :
    let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef eAddr]
    ∃ ctrlAddr mapAddr stAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 200
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$backstackMap" = some (.heapRef mapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef stAddr) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef eAddr)] ∧
      bsHeapGetField? endSt.jvmHeap stAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid idA)) := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  obtain ⟨endSt, hRun, hHeap⟩ :=
    rememberController_1_step 2 idA false {} rfl 200 (by omega)
  rw [show (remCtrlBaseHeap idA false).objects.size + 8 = 11 from rfl, show (2 + 2 : Nat) = 4 from rfl] at hRun
  refine ⟨11, 5, 10, endSt, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 200
      MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog)
      (rfl : _ = initBsSt [(0, .heapRef 2), (1, remCtrlSerVal false), (2, .ext (.composer 0)), (3, .i32 0)]
        (remCtrlBaseHeap idA false) {})).trans hRun
  all_goals (rw [hHeap]; rfl)

/-- Verifies both overloads of `rememberMutableBackstackNavigationController` symbolically over
arbitrary entry UUID `idA`: executes the lifted `rememberSerializable` and `rememberSaveable`
init lambdas and constructs a controller instance whose `$backstackMap` contains `[(idA, eAddr)]`
and whose `$currentBackstackEntryId$delegate` holds `idA`. -/
theorem controller_remember_main_equiv (idA : String) :
    let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef eAddr]
    (∃ ctrlAddr mapAddr stAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 100
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$backstackMap" = some (.heapRef mapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef stAddr) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef eAddr)] ∧
      bsHeapGetField? endSt.jvmHeap stAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid idA))) ∧
    (∃ ctrlAddr mapAddr stAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 220)) 200
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$backstackMap" = some (.heapRef mapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef stAddr) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef eAddr)] ∧
      bsHeapGetField? endSt.jvmHeap stAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid idA))) :=
  ⟨controller_remember_main_0 idA, controller_remember_main_1 idA⟩

/-- Verifies `require(initialBackstackEntries.isNotEmpty())` traps (`IllegalArgumentException`)
when `rememberMutableBackstackNavigationController` receives an empty entry list. -/
theorem controller_remember_empty_traps :
    let (emptyListAddr, h0) := allocColl {} "java/util/List" #[]
    Jvm.runJvm (mkBackstackStateHooks (depth := 1) (subFuel := 80)) 40
      MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
      (initBsSt [(0, .heapRef emptyListAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h0) =
    none := by
  rfl

/-- Verifies `rememberMutableBackstackNavigationController` on recomposition / saved-state restoration:
when `rememberSerializable` restores `savedMap` and `rememberSaveable` restores `savedState`
(with `changedInstanceResult = true` forcing composer cache update), the returned controller wraps
the restored `savedMap` and `savedState` holding `idSaved` rather than re-initializing from `idA`. -/
theorem controller_remember_restored_recompose_equiv (idA idSaved : String) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    let (savedMapAddr, h2) := allocMap h1 "androidx/compose/runtime/snapshots/SnapshotStateMap"
      #[(.ext (.uuid idSaved), .heapRef e0)]
    let (savedStateAddr, h3) := h2.alloc (.instance "androidx/compose/runtime/MutableState"
      [("value", .ext (.uuid idSaved))])
    let hooks := mkBackstackStateHooks (depth := 3) (subFuel := 150)
      (changedInstanceResult := true)
      (restoredMap? := some (.heapRef savedMapAddr))
      (restoredState? := some (.heapRef savedStateAddr))
    ∃ ctrlAddr endSt,
      Jvm.runJvmRes hooks 150
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h3) =
        some (.heapRef ctrlAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$backstackMap" = some (.heapRef savedMapAddr) ∧
      bsHeapGetField? endSt.jvmHeap ctrlAddr ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef savedStateAddr) ∧
      bsHeapGetField? endSt.jvmHeap savedStateAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid idSaved)) := by
  dsimp only
  let h3 : Jvm.JvmHeap BsExt := { objects := #[
    .instance entryCls [("id", .ext (.uuid idA))],
    .objArray "java/lang/Object" #[.heapRef 0],
    .instance "java/util/List" [("arr", .heapRef 1)],
    .objArray "java/lang/Object" #[.pair (.ext (.uuid idSaved)) (.heapRef 0)],
    .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
    .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idSaved))]
  ] }
  let hooks := mkBackstackStateHooks (depth := 3) (subFuel := 150)
    (changedInstanceResult := true)
    (restoredMap? := some (.heapRef 4))
    (restoredState? := some (.heapRef 5))
  let hooksInner := mkBackstackStateHooks (depth := 2) (subFuel := 150)
    (changedInstanceResult := true)
    (restoredMap? := some (.heapRef 4))
    (restoredState? := some (.heapRef 5))
  let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h3
  let st41 : BsState := { st0 with pc := 41, stack := [.i32 0, .ext (.composer 0), .ext (.kser "mapSer"), .heapRef 2] }
  have h0_41 : ∀ m, Jvm.runJvmRes hooks (m + 28) p1 st0 = Jvm.runJvmRes hooks m p1 st41 := fun _ => rfl
  let h42 : Jvm.JvmHeap BsExt := { objects := h3.objects.push (.objArray "java/lang/Object" #[]) }
  let remMapTag :=
    "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;"
  let hp42 : BsHeap := { writtenRemembered := [.ext (.fn0 remMapTag [.heapRef 2])] }
  have hMap : ∃ endMap,
      Jvm.runJvmRes hooksInner 150 BackstackStateKt_rememberBackstackMap_1_prog st0 =
        some (.heapRef 4, endMap) ∧
      endMap.jvmHeap = h42 ∧ endMap.heap = hp42 :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endMap, hMapRun, hMapJh, hMapHp⟩ := hMap
  have hStep41 : Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
        "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;")
      st41 =
      .inl (some { st0 with pc := 42, stack := [.heapRef 4], jvmHeap := h42, heap := hp42 }) := by
    have hdef : Jvm.stepInstr hooks
        (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
          "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;")
        st41 =
        match Jvm.runJvmRes hooksInner 150 BackstackStateKt_rememberBackstackMap_1_prog st0 with
        | some (retVal, endSt) =>
          .inl (some { st0 with pc := 42, stack := [retVal], jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none := rfl
    rw [hdef, hMapRun]
    dsimp only
    rw [hMapJh, hMapHp]
  let st42 : BsState := { st0 with pc := 42, stack := [.heapRef 4], jvmHeap := h42, heap := hp42 }
  have h42_end : ∃ endSt,
      Jvm.runJvmResFast hooks 121 p1 42 (p1.drop 42) st42 = some (.heapRef 8, endSt) ∧
      bsHeapGetField? endSt.jvmHeap 8 ctrlImplCls "$backstackMap" = some (.heapRef 4) ∧
      bsHeapGetField? endSt.jvmHeap 8 ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef 5) ∧
      bsHeapGetField? endSt.jvmHeap 5 "androidx/compose/runtime/State" "value" = some (.ext (.uuid idSaved)) :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hFast, hF1, hF2, hF3⟩ := h42_end
  have h42_run : Jvm.runJvmRes hooks 121 p1 st42 = some (.heapRef 8, endSt) :=
    Jvm.runJvmRes_of_runJvmResFast hooks 121 p1 42 (p1.drop 42) st42 (.heapRef 8, endSt) rfl rfl hFast
  refine ⟨8, endSt, ?_, hF1, hF2, hF3⟩
  have h150 : (150 : Nat) = 122 + 28 := rfl
  have h122 : (122 : Nat) = 121 + 1 := rfl
  change Jvm.runJvmRes hooks 150 p1 st0 = some (.heapRef 8, endSt)
  rw [h150, h0_41 122, h122, Jvm.runJvmRes_nonbranch hooks 121 p1 _ _ rfl rfl, hStep41]
  exact h42_run

/-- Verifies the genuine Compose recomposition cache-hit path for
`rememberMutableBackstackNavigationController`: with pre-populated `rememberedSlots`
(including a cached controller `.heapRef`) and `changedInstanceResult = false`,
`if_acmpne Composer.Empty` against `.heapRef cachedCtrlAddr` succeeds via `extDisjointFromHeap`,
returns the exact cached controller reference without allocating a new controller, and performs
zero `updateRememberedValue` writes (`writtenRemembered = []`). -/
theorem controller_remember_cache_hit_equiv (idA idSaved : String) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    let (savedMapAddr, h2) := allocMap h1 "androidx/compose/runtime/snapshots/SnapshotStateMap"
      #[(.ext (.uuid idSaved), .heapRef e0)]
    let (savedStateAddr, h3) := h2.alloc (.instance "androidx/compose/runtime/MutableState"
      [("value", .ext (.uuid idSaved))])
    let (cachedCtrlAddr, h4) := h3.alloc (.instance ctrlImplCls
      [("$backstackMap", .heapRef savedMapAddr), ("$currentBackstackEntryId$delegate", .heapRef savedStateAddr)])
    let remMapTag :=
      "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;"
    let remStateTag :=
      "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.rememberMutableBackstackNavigationController$lambda$1$0:(Ljava/util/List;)Landroidx/compose/runtime/MutableState;"
    let hp0 : BsHeap :=
      { rememberedSlots :=
          [.ext (.fn0 remMapTag [.heapRef lAddr]),
           .ext (.fn0 remStateTag [.heapRef lAddr]),
           .heapRef cachedCtrlAddr] }
    let hooks := mkBackstackStateHooks (depth := 3) (subFuel := 150)
      (changedInstanceResult := false)
      (restoredMap? := some (.heapRef savedMapAddr))
      (restoredState? := some (.heapRef savedStateAddr))
    ∃ endSt,
      Jvm.runJvmRes hooks 150
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h4 hp0) =
        some (.heapRef cachedCtrlAddr, endSt) ∧
      endSt.heap.writtenRemembered = [] ∧
      endSt.heap.rememberedSlots = [] ∧
      bsHeapGetField? endSt.jvmHeap cachedCtrlAddr ctrlImplCls "$backstackMap" = some (.heapRef savedMapAddr) ∧
      bsHeapGetField? endSt.jvmHeap cachedCtrlAddr ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef savedStateAddr) := by
  dsimp only
  let h4 : Jvm.JvmHeap BsExt := { objects := #[
    .instance entryCls [("id", .ext (.uuid idA))],
    .objArray "java/lang/Object" #[.heapRef 0],
    .instance "java/util/List" [("arr", .heapRef 1)],
    .objArray "java/lang/Object" #[.pair (.ext (.uuid idSaved)) (.heapRef 0)],
    .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
    .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idSaved))],
    .instance ctrlImplCls [("$backstackMap", .heapRef 4), ("$currentBackstackEntryId$delegate", .heapRef 5)]
  ] }
  let remMapTag :=
    "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;"
  let remStateTag :=
    "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.rememberMutableBackstackNavigationController$lambda$1$0:(Ljava/util/List;)Landroidx/compose/runtime/MutableState;"
  let hp0 : BsHeap :=
    { rememberedSlots :=
        [.ext (.fn0 remMapTag [.heapRef 2]),
         .ext (.fn0 remStateTag [.heapRef 2]),
         .heapRef 6] }
  let hooks := mkBackstackStateHooks (depth := 3) (subFuel := 150)
    (changedInstanceResult := false)
    (restoredMap? := some (.heapRef 4))
    (restoredState? := some (.heapRef 5))
  let hooksInner := mkBackstackStateHooks (depth := 2) (subFuel := 150)
    (changedInstanceResult := false)
    (restoredMap? := some (.heapRef 4))
    (restoredState? := some (.heapRef 5))
  let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h4 hp0
  let st41 : BsState := { st0 with pc := 41, stack := [.i32 0, .ext (.composer 0), .ext (.kser "mapSer"), .heapRef 2] }
  have h0_41 : ∀ m, Jvm.runJvmRes hooks (m + 28) p1 st0 = Jvm.runJvmRes hooks m p1 st41 := fun _ => rfl
  let h42 : Jvm.JvmHeap BsExt := { objects := h4.objects.push (.objArray "java/lang/Object" #[]) }
  let hp42 : BsHeap := { rememberedSlots := [.ext (.fn0 remStateTag [.heapRef 2]), .heapRef 6] }
  have hMap : ∃ endMap,
      Jvm.runJvmRes hooksInner 150 BackstackStateKt_rememberBackstackMap_1_prog st0 =
        some (.heapRef 4, endMap) ∧
      endMap.jvmHeap = h42 ∧ endMap.heap = hp42 :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endMap, hMapRun, hMapJh, hMapHp⟩ := hMap
  have hStep41 : Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
        "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;")
      st41 =
      .inl (some { st0 with pc := 42, stack := [.heapRef 4], jvmHeap := h42, heap := hp42 }) := by
    have hdef : Jvm.stepInstr hooks
        (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
          "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;")
        st41 =
        match Jvm.runJvmRes hooksInner 150 BackstackStateKt_rememberBackstackMap_1_prog st0 with
        | some (retVal, endSt) =>
          .inl (some { st0 with pc := 42, stack := [retVal], jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none := rfl
    rw [hdef, hMapRun]
    dsimp only
    rw [hMapJh, hMapHp]
  let st42 : BsState := { st0 with pc := 42, stack := [.heapRef 4], jvmHeap := h42, heap := hp42 }
  have h42_end : ∃ endSt,
      Jvm.runJvmResFast hooks 121 p1 42 (p1.drop 42) st42 = some (.heapRef 6, endSt) ∧
      endSt.heap.writtenRemembered = [] ∧
      endSt.heap.rememberedSlots = [] ∧
      bsHeapGetField? endSt.jvmHeap 6 ctrlImplCls "$backstackMap" = some (.heapRef 4) ∧
      bsHeapGetField? endSt.jvmHeap 6 ctrlImplCls "$currentBackstackEntryId$delegate" = some (.heapRef 5) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hFast, hW, hRem, hF1, hF2⟩ := h42_end
  have h42_run : Jvm.runJvmRes hooks 121 p1 st42 = some (.heapRef 6, endSt) :=
    Jvm.runJvmRes_of_runJvmResFast hooks 121 p1 42 (p1.drop 42) st42 (.heapRef 6, endSt) rfl rfl hFast
  refine ⟨endSt, ?_, hW, hRem, hF1, hF2⟩
  have h150 : (150 : Nat) = 122 + 28 := rfl
  have h122 : (122 : Nat) = 121 + 1 := rfl
  change Jvm.runJvmRes hooks 150 p1 st0 = some (.heapRef 6, endSt)
  rw [h150, h0_41 122, h122, Jvm.runJvmRes_nonbranch hooks 121 p1 _ _ rfl rfl, hStep41]
  exact h42_run

end Navigation.KotlinJvmVerification
