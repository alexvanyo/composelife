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

import proofs.KotlinJvmEquiv.BackstackHooks

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### MutableBackstackNavigationControllerKt proofs (23 programs) -/

/-- Verifies `canNavigateBack` symbolically over arbitrary distinct UUIDs `idA`, `idB`:
`false` (`0`) for a root entry (`previous = null`) and `true` (`1`) for a child entry. -/
theorem controller_getCanNavigateBack_equiv (idA idB : String) (hne : (idA == idB) = false) :
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
     Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
       (initBsSt [(0, .heapRef cAddr)] h2) = some (.i32 0)) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
     let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
     let (cAddr, h3) := h2.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
     Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
       (initBsSt [(0, .heapRef cAddr)] h3) = some (.i32 1)) := by
  dsimp only [allocMap, Jvm.JvmHeap.alloc]
  constructor
  · let h2 : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/Map" [("entries", .heapRef 1)],
          .instance ctrlCls [("entryMap", .heapRef 2), ("currentEntryId", .ext (.uuid idA))]] }
    let st0 := initBsSt [(0, .heapRef 3)] h2
    have h0to5 : Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog st0 =
        Jvm.runJvm bsHooks 25 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
          { st0 with pc := 5, stack := [.heapRef 3] } := rfl
    have hstep5 : Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        { st0 with pc := 5, stack := [.heapRef 3] } =
        .inl (some { st0 with pc := 6, stack := [.heapRef 0] }) := by
      have h5' : Jvm.stepInstr bsHooks
          (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
            "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
          { st0 with pc := 5, stack := [.heapRef 3] } =
          match (match mapLookup? h2 #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) with
            | some (some e) => some e | _ => none) with
          | some e => .inl (some { st0 with pc := 6, stack := [e] })
          | none =>
            match (match mapLookup? h2 #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) with
              | some (some e) => some e | _ => none) with
            | some e => .inl (some { st0 with pc := 6, stack := [e] })
            | none => .inr none := rfl
      rw [h5', mapLookup_single_uuid]
    change Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog st0 = some (.i32 0)
    rw [h0to5, Jvm.runJvm_nonbranch bsHooks 24 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog _ _ rfl rfl, hstep5]
    rfl
  · let h3 : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)],
          .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0), .pair (.ext (.uuid idB)) (.heapRef 1)],
          .instance "java/util/Map" [("entries", .heapRef 2)],
          .instance ctrlCls [("entryMap", .heapRef 3), ("currentEntryId", .ext (.uuid idB))]] }
    let st0 := initBsSt [(0, .heapRef 4)] h3
    have h0to5 : Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog st0 =
        Jvm.runJvm bsHooks 25 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
          { st0 with pc := 5, stack := [.heapRef 4] } := rfl
    have hstep5 : Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        { st0 with pc := 5, stack := [.heapRef 4] } =
        .inl (some { st0 with pc := 6, stack := [.heapRef 1] }) := by
      have h5' : Jvm.stepInstr bsHooks
          (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
            "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
          { st0 with pc := 5, stack := [.heapRef 4] } =
          match (match mapLookup? h3 #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idB)) with
            | some (some e) => some e | _ => none) with
          | some e => .inl (some { st0 with pc := 6, stack := [e] })
          | none =>
            match (match mapLookup? h3 #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idB)) with
              | some (some e) => some e | _ => none) with
            | some e => .inl (some { st0 with pc := 6, stack := [e] })
            | none => .inr none := rfl
      rw [h5', mapLookup_pair_snd_uuid h3 idA idB _ _ hne]
    change Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog st0 = some (.i32 1)
    rw [h0to5, Jvm.runJvm_nonbranch bsHooks 24 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog _ _ rfl rfl, hstep5]
    rfl

/-- Verifies `withExpectedActor` symbolically over arbitrary distinct UUIDs `idA`, `idB` for
`null`, matching actor (`some idA`), and mismatched actor (`some idB`), asserting BOTH
the boolean return value against `withExpectedActorModel`, `endSt.heap.blockInvoked`,
AND the exact receiver/entry arguments recorded in `endSt.heap.blockInvokedArgs`! -/
theorem controller_withExpectedActor_equiv (idA idB : String) (hne : (idB == idA) = false) :
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog
         (initBsSt [(0, .heapRef cAddr), (1, .null), (2, .ext (.fn2 "block"))] h2) =
         some (.i32 (if withExpectedActorModel idA none then 1 else 0), endSt) ∧
       endSt.heap.blockInvoked = true ∧
       endSt.heap.blockInvokedArgs = some (.heapRef cAddr, .heapRef e0)) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog
         (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid idA)), (2, .ext (.fn2 "block"))] h2) =
         some (.i32 (if withExpectedActorModel idA (some idA) then 1 else 0), endSt) ∧
       endSt.heap.blockInvoked = true ∧
       endSt.heap.blockInvokedArgs = some (.heapRef cAddr, .heapRef e0)) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog
         (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid idB)), (2, .ext (.fn2 "block"))] h2) =
         some (.i32 (if withExpectedActorModel idA (some idB) then 1 else 0), endSt) ∧
       endSt.heap.blockInvoked = false ∧
       endSt.heap.blockInvokedArgs = none) := by
  dsimp only [allocMap, Jvm.JvmHeap.alloc]
  let h2 : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/Map" [("entries", .heapRef 1)],
        .instance ctrlCls [("entryMap", .heapRef 2), ("currentEntryId", .ext (.uuid idA))]] }
  have hStepGetCur : ∀ (locs : Nat → BsVal) (hp : BsHeap),
      Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        ⟨16, [.heapRef 3, .heapRef 3, .ext (.fn2 "block")], locs, h2, hp⟩ =
        .inl (some ⟨17, [.heapRef 0, .heapRef 3, .ext (.fn2 "block")], locs, h2, hp⟩) := by
    intro locs hp
    have hraw : Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        ⟨16, [.heapRef 3, .heapRef 3, .ext (.fn2 "block")], locs, h2, hp⟩ =
        match (match mapLookup? h2 #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) with
          | some (some e) => some e | _ => none) with
        | some e => .inl (some ⟨17, [e, .heapRef 3, .ext (.fn2 "block")], locs, h2, hp⟩)
        | none =>
          match (match mapLookup? h2 #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) with
            | some (some e) => some e | _ => none) with
          | some e => .inl (some ⟨17, [e, .heapRef 3, .ext (.fn2 "block")], locs, h2, hp⟩)
          | none => .inr none := rfl
    rw [hraw, mapLookup_single_uuid]
  refine ⟨?_, ?_, ?_⟩
  · let st0 := initBsSt [(0, .heapRef 3), (1, .null), (2, .ext (.fn2 "block"))] h2
    have h0to16 : Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog st0 =
        Jvm.runJvmRes bsHooks 29 MutableBackstackNavigationControllerKt_withExpectedActor_prog
          ⟨16, [.heapRef 3, .heapRef 3, .ext (.fn2 "block")], st0.locals, h2, {}⟩ := rfl
    change ∃ endSt,
      Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog st0 =
        some (.i32 1, endSt) ∧ endSt.heap.blockInvoked = true ∧
        endSt.heap.blockInvokedArgs = some (.heapRef 3, .heapRef 0)
    rw [h0to16,
        Jvm.runJvmRes_nonbranch bsHooks 28 MutableBackstackNavigationControllerKt_withExpectedActor_prog _ _ rfl rfl,
        hStepGetCur]
    exact ⟨_, rfl, rfl, rfl⟩
  · let st0 := initBsSt [(0, .heapRef 3), (1, .ext (.uuid idA)), (2, .ext (.fn2 "block"))] h2
    have h0to11 : Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog st0 =
        Jvm.runJvmRes bsHooks 29 MutableBackstackNavigationControllerKt_withExpectedActor_prog
          ⟨11, [.ext (.uuid idA), .ext (.uuid idA)], st0.locals, h2, {}⟩ := rfl
    have hEqSelf : (BsExt.uuid idA == BsExt.uuid idA) = true := beq_self_eq_true _
    have hModelEq : withExpectedActorModel idA (some idA) = true := by
      simp [withExpectedActorModel]
    rw [hModelEq]
    change ∃ endSt,
      Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog st0 =
        some (.i32 1, endSt) ∧ endSt.heap.blockInvoked = true ∧
        endSt.heap.blockInvokedArgs = some (.heapRef 3, .heapRef 0)
    rw [h0to11, runJvmRes_step_areEqual_bs bsHooks rfl 28 _ _ _ _ [] rfl rfl rfl rfl, hEqSelf]
    have h12to16 : Jvm.runJvmRes bsHooks 28 MutableBackstackNavigationControllerKt_withExpectedActor_prog
        ⟨12, [.bool true], st0.locals, h2, {}⟩ =
        Jvm.runJvmRes bsHooks 24 MutableBackstackNavigationControllerKt_withExpectedActor_prog
          ⟨16, [.heapRef 3, .heapRef 3, .ext (.fn2 "block")], st0.locals, h2, {}⟩ := rfl
    rw [h12to16,
        Jvm.runJvmRes_nonbranch bsHooks 23 MutableBackstackNavigationControllerKt_withExpectedActor_prog _ _ rfl rfl,
        hStepGetCur]
    exact ⟨_, rfl, rfl, rfl⟩
  · let st0 := initBsSt [(0, .heapRef 3), (1, .ext (.uuid idB)), (2, .ext (.fn2 "block"))] h2
    have h0to11 : Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog st0 =
        Jvm.runJvmRes bsHooks 29 MutableBackstackNavigationControllerKt_withExpectedActor_prog
          ⟨11, [.ext (.uuid idA), .ext (.uuid idB)], st0.locals, h2, {}⟩ := rfl
    have hNeExt : (BsExt.uuid idB == BsExt.uuid idA) = false := hne
    have hModelNe : withExpectedActorModel idA (some idB) = false := hne
    rw [hModelNe]
    change ∃ endSt,
      Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog st0 =
        some (.i32 0, endSt) ∧ endSt.heap.blockInvoked = false ∧
        endSt.heap.blockInvokedArgs = none
    rw [h0to11, runJvmRes_step_areEqual_bs bsHooks rfl 28 _ _ _ _ [] rfl rfl rfl rfl, hNeExt]
    exact ⟨_, rfl, rfl, rfl⟩

private abbrev popUpToIdLamTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.popUpTo$lambda$0:(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Z"

private abbrev popUpToValLamTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.popUpTo$lambda$1:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Z"

private abbrev navigateValLamTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.navigate$lambda$0:(Ljava/lang/Object;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/Object;"

/-- Verifies `popUpTo` overloads and `$default` wrappers across masks `0` and `2`,
asserting the resulting `currentEntryId` AND the exact `NavCallRecord` passed to `BackstackNavigationKt`
(distinct `inclusive` booleans for mask `2` (`false`) vs `0` (`true`), and preserved `LambdaMetafactory`
captures on `popUpTo_1_prog`). -/
theorem controller_popUpTo_equiv (curId targetId nextId rand : String) :
    let (mAddr, h0) := allocMap {} "java/util/Map" #[]
    let (cAddr, h1) := h0.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid curId))])
    let hNav := mkBackstackStateHooks (depth := 2) (randomUuid := rand) (backstackNavResult := nextId)
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId "pred" [] false)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId "pred" [] false)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId "pred" [] true)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid targetId)), (2, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId popUpToIdLamTag [.uuid targetId] false)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid targetId)), (2, .i32 1), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId popUpToIdLamTag [.uuid targetId] false)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid targetId)), (2, .i32 1), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId popUpToIdLamTag [.uuid targetId] true)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Verifies `popUpToValue` and its `$default` wrapper across masks `0` and `2`,
asserting distinct `inclusive` booleans and preserved predicate capture forwarding. -/
theorem controller_popUpToValue_equiv (curId nextId rand : String) :
    let (mAddr, h0) := allocMap {} "java/util/Map" #[]
    let (cAddr, h1) := h0.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid curId))])
    let hNav := mkBackstackStateHooks (depth := 2) (randomUuid := rand) (backstackNavResult := nextId)
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpToValue_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId popUpToValLamTag [.fn1 "pred"] false)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpToValue_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId popUpToValLamTag [.fn1 "pred"] false)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpToValue_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popUpTo mAddr curId popUpToValLamTag [.fn1 "pred"] true)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Verifies `navigate`, `navigate$default`, `navigate_1`, `navigate_default_1`, and `popBackstack`
controller mutators, asserting `currentEntryId`, `NavCallRecord`, and capture forwarding. -/
theorem controller_navigate_and_popBackstack_equiv (curId nextId newId rand val : String) :
    let (mAddr, h0) := allocMap {} "java/util/Map" #[]
    let (cAddr, h1) := h0.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid curId))])
    let hNav := mkBackstackStateHooks (depth := 2) (randomUuid := rand) (backstackNavResult := nextId)
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "factory")), (2, .ext (.uuid newId))] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId)) ∧
      endSt.heap.lastNavCall = some (.navigate mAddr curId "factory" [] newId)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "factory")), (2, .null), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid rand)) ∧
      endSt.heap.lastNavCall = some (.navigate mAddr curId "factory" [] rand)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "factory")), (2, .ext (.uuid newId)), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId)) ∧
      endSt.heap.lastNavCall = some (.navigate mAddr curId "factory" [] newId)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .str val), (2, .ext (.uuid newId))] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId)) ∧
      endSt.heap.lastNavCall = some (.navigate mAddr curId navigateValLamTag [.str val] newId)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .str val), (2, .null), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid rand)) ∧
      endSt.heap.lastNavCall = some (.navigate mAddr curId navigateValLamTag [.str val] rand)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .str val), (2, .ext (.uuid newId)), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId)) ∧
      endSt.heap.lastNavCall = some (.navigate mAddr curId navigateValLamTag [.str val] newId)) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popBackstack_prog
        (initBsSt [(0, .heapRef cAddr)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId)) ∧
      endSt.heap.lastNavCall = some (.popBackstack mAddr curId)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Verifies both `true` and `false` branches of `popUpTo$lambda$0` (quantified over arbitrary `id1 id2 : String`),
as well as `popUpTo$lambda$1` (quantified over arbitrary entry value `v` and predicate `predFn : BsVal → Bool`,
proving `predicate` is invoked on `it.value`), and `navigate$lambda$0`. -/
theorem controller_lambdas_equiv (id1 id2 : String) (v : BsVal) (predFn : BsVal → Bool) :
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid id2))])
     Jvm.runJvm bsHooks 20 MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog
       (initBsSt [(0, .ext (.uuid id1)), (1, .heapRef eAddr)] h0) = some (.bool (id2 == id1))) ∧
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("value", v)])
     Jvm.runJvm (mkBackstackStateHooks (predFn := predFn)) 20
       MutableBackstackNavigationControllerKt_popUpTo_lambda_1_prog
       (initBsSt [(0, .ext (.fn1 "pred")), (1, .heapRef eAddr)] h0) = some (.i32 (if predFn v then 1 else 0))) ∧
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid id1))])
     Jvm.runJvm bsHooks 20 MutableBackstackNavigationControllerKt_navigate_lambda_0_prog
       (initBsSt [(0, v), (1, .heapRef eAddr)] h0) = some v) := by
  refine ⟨?_, ?_, rfl⟩
  · let h0 : Jvm.JvmHeap BsExt := { objects := #[.instance entryCls [("id", .ext (.uuid id2))]] }
    let st0 := initBsSt [(0, .ext (.uuid id1)), (1, .heapRef 0)] h0
    have hStep : ∀ k, Jvm.runJvm bsHooks (k + 6) MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog st0 =
        Jvm.runJvm bsHooks k MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog
          { st0 with pc := 6, stack := [.ext (.uuid id1), .ext (.uuid id2)] } := fun _ => rfl
    change Jvm.runJvm bsHooks 20 MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog st0 = _
    rw [hStep 14, runJvm_step_areEqual_bs bsHooks rfl 13 _ _ _ _ [] rfl rfl rfl rfl]
    change some (Jvm.JvmVal.bool (BsExt.uuid id2 == BsExt.uuid id1)) = _
    rfl
  · let h0 : Jvm.JvmHeap BsExt := { objects := #[.instance entryCls [("value", v)]] }
    let hooks := mkBackstackStateHooks (predFn := predFn)
    let st0 := initBsSt [(0, .ext (.fn1 "pred")), (1, .heapRef 0)] h0
    have hStep : Jvm.runJvm hooks 20 MutableBackstackNavigationControllerKt_popUpTo_lambda_1_prog st0 =
        Jvm.runJvm hooks 12 MutableBackstackNavigationControllerKt_popUpTo_lambda_1_prog
          { st0 with pc := 8, stack := [.boxedBool (predFn v)] } := rfl
    change Jvm.runJvm hooks 20 MutableBackstackNavigationControllerKt_popUpTo_lambda_1_prog st0 = _
    rw [hStep]
    cases h : predFn v <;> rfl

theorem controller_remember_helpers_equiv (id1 id2 : String) :
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     Jvm.runJvm bsHooks 25 MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_2_prog
       (initBsSt [(0, .heapRef sAddr)] h0) = some (.ext (.uuid id1))) ∧
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 25 MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_3_prog
         (initBsSt [(0, .heapRef sAddr), (1, .ext (.uuid id2))] h0) = some (.unit, endSt) ∧
       bsHeapGetField? endSt.jvmHeap sAddr "androidx/compose/runtime/MutableState" "value" = some (.ext (.uuid id2))) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid id1))])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid id2))])
     let (lAddr, h2) := allocColl h1 "java/util/List" #[.heapRef e0, .heapRef e1]
     ∃ sAddr endSt,
       Jvm.runJvmRes bsHooks 25 MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_1_0_prog
         (initBsSt [(0, .heapRef lAddr)] h2) = some (.heapRef sAddr, endSt) ∧
       bsHeapGetField? endSt.jvmHeap sAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid id2))) ∧
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     Jvm.runJvm bsHooks 15 MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_2_prog
       (initBsSt [(0, .heapRef sAddr)] h0) = some (.ext (.uuid id1))) ∧
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 15 MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_3_prog
         (initBsSt [(0, .heapRef sAddr), (1, .ext (.uuid id2))] h0) = some (.unit, endSt) ∧
       bsHeapGetField? endSt.jvmHeap sAddr "androidx/compose/runtime/MutableState" "value" = some (.ext (.uuid id2))) :=
  ⟨rfl, ⟨_, rfl, rfl⟩, ⟨4, _, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩


end Navigation.KotlinJvmVerification
