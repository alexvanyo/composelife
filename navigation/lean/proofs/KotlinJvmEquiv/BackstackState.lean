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

import ComposeLife.Navigation.Contract
import proofs.KotlinJvmEquiv.BackstackHooks
import proofs.KotlinJvmEquiv.BackstackController
import proofs.KotlinJvmEquiv.BackstackControllerRemember

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### BackstackStateKt proofs (10 programs) -/

/-- Verifies `getPreviousEntryId` and `getPreviousEntry` symbolically over arbitrary distinct UUIDs `idA`, `idB`. -/
theorem backstackState_previous_equiv (idA idB : String) (hne : (idA == idB) = false) :
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
     let (sAddr, h2) := h1.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
     Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog
       (initBsSt [(0, .heapRef sAddr)] h2) = some .null) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
     let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
     let (sAddr, h3) := h2.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
     Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog
       (initBsSt [(0, .heapRef sAddr)] h3) = some (.ext (.uuid idA))) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
     let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
     let (sAddr, h3) := h2.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
     Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntry_prog
       (initBsSt [(0, .heapRef sAddr)] h3) = some (.heapRef e0)) := by
  dsimp only [allocMap, Jvm.JvmHeap.alloc]
  let h3 : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)],
        .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0), .pair (.ext (.uuid idB)) (.heapRef 1)],
        .instance "java/util/Map" [("entries", .heapRef 2)],
        .instance bsStateCls [("entryMap", .heapRef 3), ("currentEntryId", .ext (.uuid idB))]] }
  have hStepCur2 : ∀ (locs : Nat → BsVal),
      Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        ⟨5, [.heapRef 4], locs, h3, {}⟩ =
        .inl (some ⟨6, [.heapRef 1], locs, h3, {}⟩) := by
    intro locs
    have hraw : Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        ⟨5, [.heapRef 4], locs, h3, {}⟩ =
        match (match mapLookup? h3 #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idB)) with
          | some (some e) => some e | _ => none) with
        | some e => .inl (some ⟨6, [e], locs, h3, {}⟩)
        | none => .inr none := rfl
    rw [hraw, mapLookup_pair_snd_uuid h3 idA idB _ _ hne]
  have hGetPrevId2 :
      Jvm.runJvmRes bsHooks 30 BackstackStateKt_getPreviousEntryId_prog (initBsSt [(0, .heapRef 4)] h3) =
        some (.ext (.uuid idA), { initBsSt [(0, .heapRef 4)] h3 with pc := 14, stack := [.ext (.uuid idA)] }) := by
    let st0 := initBsSt [(0, .heapRef 4)] h3
    have h0to5 : ∀ m, Jvm.runJvmRes bsHooks (m + 5) BackstackStateKt_getPreviousEntryId_prog st0 =
        Jvm.runJvmRes bsHooks m BackstackStateKt_getPreviousEntryId_prog
          ⟨5, [.heapRef 4], st0.locals, h3, {}⟩ := fun _ => rfl
    rw [show (30 : Nat) = 25 + 5 from rfl, h0to5 25,
        show (25 : Nat) = 24 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 24 BackstackStateKt_getPreviousEntryId_prog _ _ rfl rfl, hStepCur2]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · let h2 : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/Map" [("entries", .heapRef 1)],
          .instance bsStateCls [("entryMap", .heapRef 2), ("currentEntryId", .ext (.uuid idA))]] }
    let st0 := initBsSt [(0, .heapRef 3)] h2
    have hrun : Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog st0 = some .null := by
      have h0to5 : ∀ m, Jvm.runJvm bsHooks (m + 5) BackstackStateKt_getPreviousEntryId_prog st0 =
          Jvm.runJvm bsHooks m BackstackStateKt_getPreviousEntryId_prog
            { st0 with pc := 5, stack := [.heapRef 3] } := fun _ => rfl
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
            | none => .inr none := rfl
        rw [h5', mapLookup_single_uuid]
      rw [show (30 : Nat) = 25 + 5 from rfl, h0to5 25,
          show (25 : Nat) = 24 + 1 from rfl,
          Jvm.runJvm_nonbranch bsHooks 24 BackstackStateKt_getPreviousEntryId_prog _ _ rfl rfl, hstep5]
      rfl
    exact (congrArg (Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog) (rfl : _ = st0)).trans hrun
  · have hrun : Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog (initBsSt [(0, .heapRef 4)] h3) =
        some (.ext (.uuid idA)) := by
      rw [Jvm.runJvm_eq_runJvmRes bsHooks bs_hiteZ bs_hiteNZ, hGetPrevId2]
      rfl
    exact (congrArg (Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog)
      (rfl : _ = initBsSt [(0, .heapRef 4)] h3)).trans hrun
  · let st0 := initBsSt [(0, .heapRef 4)] h3
    have hrun : Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntry_prog st0 = some (.heapRef 0) := by
      have h0to6 : ∀ m, Jvm.runJvm bsHooks (m + 6) BackstackStateKt_getPreviousEntry_prog st0 =
          Jvm.runJvm bsHooks m BackstackStateKt_getPreviousEntry_prog
            { st0 with pc := 6, stack := [.heapRef 4, .heapRef 3] } := fun _ => rfl
      have hInner :
          Jvm.runJvmRes (mkBackstackStateHooks 3 120) 120 BackstackStateKt_getPreviousEntryId_prog
            (initBsSt [(0, .heapRef 4)] h3) =
          some (.ext (.uuid idA), { st0 with pc := 14, stack := [.ext (.uuid idA)] }) := by
        have h0to5' : ∀ m, Jvm.runJvmRes (mkBackstackStateHooks 3 120) (m + 5) BackstackStateKt_getPreviousEntryId_prog st0 =
            Jvm.runJvmRes (mkBackstackStateHooks 3 120) m BackstackStateKt_getPreviousEntryId_prog
              ⟨5, [.heapRef 4], st0.locals, h3, {}⟩ := fun _ => rfl
        have hstep5' : Jvm.stepInstr (mkBackstackStateHooks 3 120)
            (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
              "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
            ⟨5, [.heapRef 4], st0.locals, h3, {}⟩ =
            .inl (some ⟨6, [.heapRef 1], st0.locals, h3, {}⟩) := by
          have hraw : Jvm.stepInstr (mkBackstackStateHooks 3 120)
              (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
                "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
              ⟨5, [.heapRef 4], st0.locals, h3, {}⟩ =
              match (match mapLookup? h3 #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idB)) with
                | some (some e) => some e | _ => none) with
              | some e => .inl (some ⟨6, [e], st0.locals, h3, {}⟩)
              | none => .inr none := rfl
          rw [hraw, mapLookup_pair_snd_uuid h3 idA idB _ _ hne]
        rw [show (120 : Nat) = 115 + 5 from rfl, h0to5' 115,
            show (115 : Nat) = 114 + 1 from rfl,
            Jvm.runJvmRes_nonbranch (mkBackstackStateHooks 3 120) 114 BackstackStateKt_getPreviousEntryId_prog _ _ rfl rfl,
            hstep5']
        rfl
      have hstep6 : Jvm.stepInstr bsHooks
          (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "getPreviousEntryId"
            "(Lcom/alexvanyo/composelife/navigation/BackstackState;)Lkotlin/uuid/Uuid;")
          { st0 with pc := 6, stack := [.heapRef 4, .heapRef 3] } =
          .inl (some { st0 with pc := 7, stack := [.ext (.uuid idA), .heapRef 3] }) := by
        have h := stepInstr_mkBackstackStateHooks_resolved 3 120
          { st0 with pc := 6, stack := [.heapRef 4, .heapRef 3] }
          "com/alexvanyo/composelife/navigation/BackstackStateKt" "getPreviousEntryId"
          "(Lcom/alexvanyo/composelife/navigation/BackstackState;)Lkotlin/uuid/Uuid;"
          BackstackStateKt_getPreviousEntryId_prog 1 false rfl rfl (Nat.le_succ 1) _ (.ext (.uuid idA)) _ hInner
        rw [show (3 + 1 : Nat) = 4 from rfl] at h
        exact h
      have hstep7 : Jvm.stepInstr bsHooks
          (.invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { st0 with pc := 7, stack := [.ext (.uuid idA), .heapRef 3] } =
          .inl (some { st0 with pc := 8, stack := [.heapRef 0] }) := by
        have h7' : Jvm.stepInstr bsHooks
            (.invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
            { st0 with pc := 7, stack := [.ext (.uuid idA), .heapRef 3] } =
            match mapLookup? h3 #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idA)) with
            | some optV => .inl (some { st0 with pc := 8, stack := [optV.getD .null] })
            | none => .inr none := rfl
        rw [h7', mapLookup_pair_fst_uuid]; rfl
      rw [show (30 : Nat) = 24 + 6 from rfl, h0to6 24,
          show (24 : Nat) = 23 + 1 from rfl,
          Jvm.runJvm_nonbranch bsHooks 23 BackstackStateKt_getPreviousEntry_prog _ _ rfl rfl, hstep6]
      dsimp only
      rw [show (23 : Nat) = 22 + 1 from rfl,
          Jvm.runJvm_nonbranch bsHooks 22 BackstackStateKt_getPreviousEntry_prog _ _ rfl rfl, hstep7]
      rfl
    exact (congrArg (Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntry_prog) (rfl : _ = st0)).trans hrun

private abbrev mapSerLam0Tag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.BackstackMapSerializer$lambda$0:(Lkotlin/jvm/functions/Function1;Ljava/util/Map;)Ljava/util/List;"

private abbrev mapSerLam1Tag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.BackstackMapSerializer$lambda$1:(Ljava/util/List;)Ljava/util/Map;"

private abbrev remMapStateLamTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;"

set_option maxHeartbeats 600000 in
private theorem remMapState_lam10_step_inner (idA valA : String) (hp : BsHeap) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let h91 : Jvm.JvmHeap BsExt := { objects := hInit.objects.push (.objArray "java/lang/Object" #[]) }
    ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 180 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef 2)] h91 hp) = some (.heapRef 5, endSt) ∧
      getMapEntries? endSt.jvmHeap 5 = some #[(.ext (.uuid idA), .heapRef 0)] ∧
      endSt.heap = hp := by
  let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)]] }
  let h91 : Jvm.JvmHeap BsExt := { objects := hInit.objects.push (.objArray "java/lang/Object" #[]) }
  let st0 := initBsSt [(0, .heapRef 2)] h91 hp
  let h30 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)]
      ] }
  let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 1 (.heapRef 5)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 5))
    6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 7)) 10 (.i32 0)
  let h54 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
        .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
      ] }
  let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
    11 (.heapRef 8)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 7)) 15 (.i32 0)
  have h0to30 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 30) p st0 =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } :=
    fun _ => rfl
  have h30to54 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 27) p
        { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } :=
    fun _ => rfl
  have h54end : ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 123 p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } =
        some (.heapRef 5, endSt) ∧
      getMapEntries? endSt.jvmHeap 5 = some #[(.ext (.uuid idA), .heapRef 0)] ∧
      endSt.heap = hp :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endSt, hrun, hm, hhp⟩ := h54end
  refine ⟨endSt, ?_, hm, hhp⟩
  rw [h0to30 150, h30to54 123, hrun]

set_option maxHeartbeats 1000000 in
private theorem remMapState_lam10_step_outer (idA valA : String) (o3 : Jvm.HeapObj BsExt) (hp : BsHeap) :
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)], o3] }
    let h91 : Jvm.JvmHeap BsExt := { objects := hInit.objects.push (.objArray "java/lang/Object" #[]) }
    ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 180 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef 2)] h91 hp) = some (.heapRef 6, endSt) ∧
      getMapEntries? endSt.jvmHeap 6 = some #[(.ext (.uuid idA), .heapRef 0)] ∧
      endSt.heap = hp := by
  let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)], o3] }
  let h91 : Jvm.JvmHeap BsExt := { objects := hInit.objects.push (.objArray "java/lang/Object" #[]) }
  let st0 := initBsSt [(0, .heapRef 2)] h91 hp
  let h30 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 5)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 7)]
      ] }
  let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 1 (.heapRef 6)) 2 (.heapRef 6)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 6))
    6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 8)) 10 (.i32 0)
  let h54 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 5)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 7)],
        .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
      ] }
  let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
    11 (.heapRef 9)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 8)) 15 (.i32 0)
  have h0to30 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 30) p st0 =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } :=
    fun _ => rfl
  have h30to54 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 27) p
        { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } :=
    fun _ => rfl
  have h54end : ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 123 p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } =
        some (.heapRef 6, endSt) ∧
      getMapEntries? endSt.jvmHeap 6 = some #[(.ext (.uuid idA), .heapRef 0)] ∧
      endSt.heap = hp :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endSt, hrun, hm, hhp⟩ := h54end
  refine ⟨endSt, ?_, hm, hhp⟩
  rw [h0to30 150, h30to54 123, hrun]

private theorem remMapState_1_run (d fuel : Nat) (hf : 95 ≤ fuel) (idA : String)
    (hInit : Jvm.JvmHeap BsExt) (serVal : BsVal) (hp : BsHeap) (mapIdx : Nat)
    (hstat : hInit.statics = [])
    (hrem : hp.rememberedSlots = [])
    (hser : bsSerOk { objects := hInit.objects.push (.objArray "java/lang/Object" #[]) } serVal = true)
    (hlam : ∃ endLam,
      Jvm.runJvmRes mkBsBaseHooks 180 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef 2)]
          { objects := hInit.objects.push (.objArray "java/lang/Object" #[]) }
          { hp with writtenRemembered := hp.writtenRemembered ++ [.ext (.fn0 remMapStateLamTag [.heapRef 2])] }) =
        some (.heapRef mapIdx, endLam) ∧
      getMapEntries? endLam.jvmHeap mapIdx = some #[(.ext (.uuid idA), .heapRef 0)]) :
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (d + 1) 180) fuel BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef 2), (1, serVal), (2, .ext (.composer 0)), (3, .i32 0)] hInit hp) =
        some (.heapRef mapIdx, endSt) ∧
      getMapEntries? endSt.jvmHeap mapIdx = some #[(.ext (.uuid idA), .heapRef 0)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases hInit with ⟨objs, statics⟩
  rcases hp with ⟨bi, ba, rem, wr, ln, rp, ye, sp⟩
  simp only at hstat hrem hser hlam; subst hstat; subst hrem
  let hooks := mkBackstackStateHooks (d + 1) 180
  let p := BackstackStateKt_rememberBackstackMap_1_prog
  let hInit' : Jvm.JvmHeap BsExt := { objects := objs }
  let h91 : Jvm.JvmHeap BsExt := { objects := objs.push (.objArray "java/lang/Object" #[]) }
  let hp0 : BsHeap := ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
  let hpOut : BsHeap := { hp0 with writtenRemembered := wr ++ [.ext (.fn0 remMapStateLamTag [.heapRef 2])] }
  let st0 := initBsSt [(0, .heapRef 2), (1, serVal), (2, .ext (.composer 0)), (3, .i32 0)] hInit' hp0
  let stk91 : List BsVal :=
    [.i32 4, .i32 0, .ext (.composer 0), .ext (.fn0 remMapStateLamTag [.heapRef 2]),
     .null, serVal, .heapRef objs.size]
  have h0to91 :
      ∃ locs91 : Nat → BsVal,
        locs91 2 = .ext (.composer 0) ∧
        (∀ m, Jvm.runJvmRes hooks (m + 83) p st0 =
          Jvm.runJvmRes hooks m p ⟨91, stk91, locs91, h91, hpOut⟩) := by
    cases serVal with
    | heapRef _ => exact ⟨_, rfl, fun _ => rfl⟩
    | ext e =>
      cases e with
      | kser _ => exact ⟨_, rfl, fun _ => rfl⟩
      | _ => simp [bsSerOk] at hser
    | _ => simp [bsSerOk] at hser
  obtain ⟨locs91, hloc2, hreach91⟩ := h0to91
  obtain ⟨endLam, hLamRun, hLamMap⟩ := hlam
  have hstep91 := stepInstr_mkBackstackStateHooks_rememberSerializable_map d 180
    ⟨91, stk91, locs91, h91, hpOut⟩ 0 2 serVal (.heapRef objs.size) (.i32 4) (.i32 0) .null []
    rfl hser (.heapRef mapIdx) endLam hLamRun
  have h92to97 :
      Jvm.runJvmRes hooks (k + 11) p ⟨92, [.heapRef mapIdx], locs91, endLam.jvmHeap, endLam.heap⟩ =
      Jvm.runJvmRes hooks (k + 7) p ⟨97, [], setLocal locs91 4 (.heapRef mapIdx), endLam.jvmHeap, endLam.heap⟩ := by
    have hchk : endLam.jvmHeap.checkCast "java/util/Map" mapIdx bsIsSubtype =
        some (.heapRef mapIdx) := by
      unfold getMapEntries? bsHeapGetField? at hLamMap
      cases hg : endLam.jvmHeap.get? mapIdx with
      | none => simp [hg] at hLamMap
      | some obj =>
        simp only [hg] at hLamMap
        cases obj with
        | «instance» cls fields =>
          simp only [Jvm.HeapObj.getField?] at hLamMap
          split at hLamMap
          · rename_i hm
            simp only [Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, Jvm.HeapObj.matchesType, hg]
            have hm' : ("java/util/Map" == cls || "java/util/Map" == "java/lang/Object" ||
                bsIsSubtype cls "java/util/Map") = true := by
              cases h1 : (cls == "java/util/Map")
              · simp only [h1, Bool.false_or] at hm
                cases h2 : bsIsSubtype cls "java/util/Map"
                · simp [h2] at hm
                · simp
              · have h1' : ("java/util/Map" == cls) = true := by
                  simp only [beq_iff_eq] at h1 ⊢
                  exact h1.symm
                simp [h1']
            rw [hm']
            rfl
          · simp at hLamMap
        | _ => simp [Jvm.HeapObj.getField?] at hLamMap
    have hstep92 :
        Jvm.stepInstr hooks (.checkcast "java/util/Map")
          ⟨92, [.heapRef mapIdx], locs91, endLam.jvmHeap, endLam.heap⟩ =
        Sum.inl (some ⟨93, [.heapRef mapIdx], locs91, endLam.jvmHeap, endLam.heap⟩) := by
      have hgen : ∀ (h : Jvm.JvmHooks BsExt BsHeap), h.isSubtypeOf = bsIsSubtype →
          Jvm.stepInstr h (.checkcast "java/util/Map")
            ⟨92, [.heapRef mapIdx], locs91, endLam.jvmHeap, endLam.heap⟩ =
          Sum.inl (some ⟨93, [.heapRef mapIdx], locs91, endLam.jvmHeap, endLam.heap⟩) := by
        intro h hsub
        unfold Jvm.stepInstr Jvm.evalCheckCast
        dsimp only
        rw [hsub, hchk]
      exact hgen hooks rfl
    rw [Jvm.runJvmRes_nonbranch hooks (k + 10) p _ _ rfl rfl, hstep92]
    rfl
  have hloc2' : setLocal locs91 4 (.heapRef mapIdx) 2 = .ext (.composer 0) := by
    simp [setLocal, hloc2]
  have h97to98 :
      Jvm.runJvmRes hooks (k + 7) p ⟨97, [], setLocal locs91 4 (.heapRef mapIdx), endLam.jvmHeap, endLam.heap⟩ =
      Jvm.runJvmRes hooks (k + 6) p
        ⟨98, [.ext (.composer 0)], setLocal locs91 4 (.heapRef mapIdx), endLam.jvmHeap, endLam.heap⟩ := by
    rw [Jvm.runJvmRes_nonbranch hooks (k + 6) p _ _ rfl rfl]
    change Jvm.runJvmRes hooks (k + 6) p
      ⟨98, [setLocal locs91 4 (.heapRef mapIdx) 2], setLocal locs91 4 (.heapRef mapIdx), endLam.jvmHeap, endLam.heap⟩ = _
    rw [hloc2']
  have h98end :
      ∃ endSt,
        Jvm.runJvmRes hooks (k + 6) p
          ⟨98, [.ext (.composer 0)], setLocal locs91 4 (.heapRef mapIdx), endLam.jvmHeap, endLam.heap⟩ =
          some (.heapRef mapIdx, endSt) ∧
        endSt.jvmHeap = endLam.jvmHeap :=
    ⟨_, rfl, rfl⟩
  obtain ⟨endSt, hrun, hjh⟩ := h98end
  refine ⟨endSt, ?_, by rw [hjh]; exact hLamMap⟩
  rw [show k + 95 = (k + 12) + 83 by omega, hreach91 (k + 12),
      Jvm.runJvmRes_nonbranch hooks (k + 11) p _ _ rfl rfl, hstep91]
  dsimp only
  rw [h92to97, h97to98, hrun]

/-- Verifies `rememberBackstackMap` and `BackstackMapSerializer` overloads, asserting both the
returned object AND every stored field on the constructed `$inlined$SurrogatingSerializer$1`
(`serialName`, `$surrogateSerializer`, `$convertFromSurrogate`, and `$convertToSurrogate`
preserving the captured `convertToSurrogate` function). -/
theorem backstackState_remember_and_serializer_equiv (convTag idA valA : String) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    (∃ mapAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 180)) 100 BackstackStateKt_rememberBackstackMap_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
        some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef e0)]) ∧
    (∃ mapAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 180)) 150 BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
        some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef e0)]) ∧
    (∃ serAddr endSt,
      Jvm.runJvmRes bsHooks 30 BackstackStateKt_BackstackMapSerializer_prog
        (initBsSt [(0, .ext (.fn1 convTag))] h1) = some (.heapRef serAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "descriptor" =
        some (.ext (.serialDesc "com.alexvanyo.composelife.navigation.BackstackMap" "ListSerializer")) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$surrogateSerializer" =
        some (.ext (.kser "ListSerializer")) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertFromSurrogate" =
        some (.ext (.fn1 mapSerLam1Tag [])) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertToSurrogate" =
        some (.ext (.fn1 mapSerLam0Tag [.fn1 convTag]))) ∧
    (∃ serAddr endSt,
      Jvm.runJvmRes bsHooks 40 BackstackStateKt_BackstackMapSerializer_1_prog
        (initBsSt [(0, .ext (.fn1 convTag)), (1, .ext (.kser "ser"))] h1) = some (.heapRef serAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "descriptor" =
        some (.ext (.serialDesc "com.alexvanyo.composelife.navigation.BackstackMap" "ListSerializer")) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$surrogateSerializer" =
        some (.ext (.kser "ListSerializer")) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertFromSurrogate" =
        some (.ext (.fn1 mapSerLam1Tag [])) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertToSurrogate" =
        some (.ext (.fn1 mapSerLam0Tag [.fn1 convTag]))) := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · let hooks := mkBackstackStateHooks 4 180
    let p := BackstackStateKt_rememberBackstackMap_prog
    let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let st0 := initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hInit
    have h0to72 :
        ∃ locs72 o3 hp72,
          locs72 2 = .ext (.composer 0) ∧
          bsSerOk { objects := (hInit.objects.push o3).push (.objArray "java/lang/Object" #[]) } (.heapRef 3) = true ∧
          hp72.rememberedSlots = [] ∧
          ∀ m, Jvm.runJvmRes hooks (m + 63) p st0 =
            Jvm.runJvmRes hooks m p
              ⟨72, [.i32 0, .ext (.composer 0), .heapRef 3, .heapRef 2], locs72,
               { objects := hInit.objects.push o3 }, hp72⟩ :=
      ⟨_, _, _, rfl, rfl, rfl, fun _ => rfl⟩
    obtain ⟨locs72, o3, hp72, hloc2, hser3, hrem72, hreach72⟩ := h0to72
    obtain ⟨endLam, hLamRun, hLamMap, _⟩ := remMapState_lam10_step_outer idA valA o3
      { hp72 with writtenRemembered := hp72.writtenRemembered ++ [.ext (.fn0 remMapStateLamTag [.heapRef 2])] }
    obtain ⟨endMap, hMapRun, hMapEntries⟩ := remMapState_1_run 2 180 (by omega) idA
      { objects := hInit.objects.push o3 } (.heapRef 3) hp72 6 rfl hrem72 hser3 ⟨endLam, hLamRun, hLamMap⟩
    have hstep72 := stepInstr_mkBackstackStateHooks_resolved_fast 3 180
      ⟨72, [.i32 0, .ext (.composer 0), .heapRef 3, .heapRef 2], locs72, { objects := hInit.objects.push o3 }, hp72⟩
      "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;"
      BackstackStateKt_rememberBackstackMap_1_prog 4 false rfl rfl (Nat.le_refl 4) _ (.heapRef 6) endMap hMapRun
    have h73to74 :
        Jvm.runJvmRes hooks 36 p ⟨73, [.heapRef 6], locs72, endMap.jvmHeap, endMap.heap⟩ =
        Jvm.runJvmRes hooks 34 p
          ⟨75, [.ext (.composer 0)], setLocal locs72 6 (.heapRef 6), endMap.jvmHeap, endMap.heap⟩ := by
      rw [Jvm.runJvmRes_nonbranch hooks 35 p _ _ rfl rfl]
      change Jvm.runJvmRes hooks 35 p
        ⟨74, [], setLocal locs72 6 (.heapRef 6), endMap.jvmHeap, endMap.heap⟩ = _
      rw [Jvm.runJvmRes_nonbranch hooks 34 p _ _ rfl rfl]
      change Jvm.runJvmRes hooks 34 p
        ⟨75, [setLocal locs72 6 (.heapRef 6) 2], setLocal locs72 6 (.heapRef 6), endMap.jvmHeap, endMap.heap⟩ = _
      simp [setLocal, hloc2]
    have h75end :
        ∃ endSt,
          Jvm.runJvmRes hooks 34 p
            ⟨75, [.ext (.composer 0)], setLocal locs72 6 (.heapRef 6), endMap.jvmHeap, endMap.heap⟩ =
            some (.heapRef 6, endSt) ∧
          endSt.jvmHeap = endMap.jvmHeap :=
      ⟨_, rfl, rfl⟩
    obtain ⟨endSt, hrun, hjh⟩ := h75end
    refine ⟨6, endSt, ?_, by rw [hjh]; exact hMapEntries⟩
    change Jvm.runJvmRes hooks 100 p st0 = some (.heapRef 6, endSt)
    rw [hreach72 37, Jvm.runJvmRes_nonbranch hooks 36 p _ _ rfl rfl, hstep72]
    exact h73to74.trans hrun
  · let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    obtain ⟨endLam, hLamRun, hLamMap, _⟩ := remMapState_lam10_step_inner idA valA
      { writtenRemembered := [.ext (.fn0 remMapStateLamTag [.heapRef 2])] }
    obtain ⟨endSt, hrun, hm⟩ := remMapState_1_run 3 150 (by omega) idA hInit (.ext (.kser "mapSer"))
      {} 5 rfl rfl rfl ⟨endLam, hLamRun, hLamMap⟩
    exact ⟨5, endSt, hrun, hm⟩
  · let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let serObj : Jvm.HeapObj BsExt :=
      .instance surrSerCls [
        ("descriptor", .ext (.serialDesc "com.alexvanyo.composelife.navigation.BackstackMap" "ListSerializer")),
        ("$convertToSurrogate", .ext (.fn1 mapSerLam0Tag [.fn1 convTag])),
        ("$convertFromSurrogate", .ext (.fn1 mapSerLam1Tag [])),
        ("$surrogateSerializer", .ext (.kser "ListSerializer"))
      ]
    let hSer : Jvm.JvmHeap BsExt := { objects := hInit.objects.push serObj }
    let st0 := initBsSt [(0, .ext (.fn1 convTag))] hInit
    let endSt : BsState := { st0 with pc := 14, locals := setLocal st0.locals 1 (.i32 0), stack := [.heapRef 3], jvmHeap := hSer }
    have hrun : Jvm.runJvmResFast bsHooks 30 BackstackStateKt_BackstackMapSerializer_prog 0
        BackstackStateKt_BackstackMapSerializer_prog st0 = some (.heapRef 3, endSt) := rfl
    exact ⟨3, endSt, Jvm.runJvmRes_of_runJvmResFast0 bsHooks 30 _ _ _ rfl hrun, rfl, rfl, rfl, rfl⟩
  · let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let serObj : Jvm.HeapObj BsExt :=
      .instance surrSerCls [
        ("descriptor", .ext (.serialDesc "com.alexvanyo.composelife.navigation.BackstackMap" "ListSerializer")),
        ("$convertToSurrogate", .ext (.fn1 mapSerLam0Tag [.fn1 convTag])),
        ("$convertFromSurrogate", .ext (.fn1 mapSerLam1Tag [])),
        ("$surrogateSerializer", .ext (.kser "ListSerializer"))
      ]
    let hSer : Jvm.JvmHeap BsExt := { objects := hInit.objects.push serObj }
    let st0 := initBsSt [(0, .ext (.fn1 convTag)), (1, .ext (.kser "ser"))] hInit
    let locs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      2 (.ext (.kser "ListSerializer")))
      3 (.str "com.alexvanyo.composelife.navigation.BackstackMap"))
      4 (.ext (.fn1 mapSerLam0Tag [.fn1 convTag])))
      5 (.ext (.fn1 mapSerLam1Tag [])))
      6 (.ext (.kser "ListSerializer")))
      7 (.i32 0)
    let endSt : BsState := { st0 with pc := 32, locals := locs, stack := [.heapRef 3], jvmHeap := hSer }
    have hrun : Jvm.runJvmResFast bsHooks 40 BackstackStateKt_BackstackMapSerializer_1_prog 0
        BackstackStateKt_BackstackMapSerializer_1_prog st0 = some (.heapRef 3, endSt) := rfl
    exact ⟨3, endSt, Jvm.runJvmRes_of_runJvmResFast0 bsHooks 40 _ _ _ rfl hrun, rfl, rfl, rfl, rfl⟩

private theorem rememberBackstackMap_lam10_0_30 (idA valA : String) (m : Nat) :
    let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
    let h1 : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let st0 := initBsSt [(0, .heapRef 2)] h1
    let h30 : Jvm.JvmHeap BsExt :=
      { objects := h1.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
          .objArray "java/lang/Object" #[],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 5)]
        ] }
    let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 1 (.heapRef 4)) 2 (.heapRef 4)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 4))
      6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 6)) 10 (.i32 0)
    Jvm.runJvmRes bsHooks (m + 30) p st0 =
      Jvm.runJvmRes bsHooks m p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } := rfl

private theorem rememberBackstackMap_lam10_30_54 (idA valA : String) (m : Nat) :
    let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
    let h1 : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let st0 := initBsSt [(0, .heapRef 2)] h1
    let h30 : Jvm.JvmHeap BsExt :=
      { objects := h1.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
          .objArray "java/lang/Object" #[],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 5)]
        ] }
    let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 1 (.heapRef 4)) 2 (.heapRef 4)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 4))
      6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 6)) 10 (.i32 0)
    let h54 : Jvm.JvmHeap BsExt :=
      { objects := h1.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 5)],
          .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
        ] }
    let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
      11 (.heapRef 7)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 6)) 15 (.i32 0)
    Jvm.runJvmRes bsHooks (m + 27) p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } =
      Jvm.runJvmRes bsHooks m p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } := rfl

theorem backstackState_rememberBackstackMap_lambda_1_0_equiv (idA valA : String) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    ∃ mapAddr endSt,
      Jvm.runJvmRes bsHooks 120 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef lAddr)] h1) = some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef e0)] := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
  let h1 : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)]] }
  let st0 := initBsSt [(0, .heapRef 2)] h1
  let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 1 (.heapRef 4)) 2 (.heapRef 4)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 4))
    6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 6)) 10 (.i32 0)
  let h54 : Jvm.JvmHeap BsExt :=
    { objects := h1.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 5)],
        .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
      ] }
  let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
    11 (.heapRef 7)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 6)) 15 (.i32 0)
  let hEnd : Jvm.JvmHeap BsExt :=
    { objects := h1.objects ++ #[
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 3)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 5)],
        .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
      ] }
  let endSt : BsState := { st0 with pc := 62, locals := locs54, stack := [.heapRef 4], jvmHeap := hEnd }
  have h54_end : Jvm.runJvmRes bsHooks 63 p
      { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } =
      some (.heapRef 4, endSt) := rfl
  refine ⟨4, endSt, ?_, rfl⟩
  have hrun : Jvm.runJvmRes bsHooks 120 p st0 = some (.heapRef 4, endSt) := by
    rw [show (120 : Nat) = 90 + 30 from rfl, rememberBackstackMap_lam10_0_30 idA valA 90,
        show (90 : Nat) = 63 + 27 from rfl, rememberBackstackMap_lam10_30_54 idA valA 63]
    exact h54_end
  exact (congrArg (Jvm.runJvmRes bsHooks 120 p) (rfl : _ = st0)).trans hrun

private theorem lam10_two_0_30 (idA idB valA valB : String) (m : Nat) :
    let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
    let h2 : Jvm.JvmHeap BsExt :=
      { objects := #[
          .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
          .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
          .instance "java/util/List" [("arr", .heapRef 2)]
        ] }
    let st0 := initBsSt [(0, .heapRef 3)] h2
    let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 1 (.heapRef 5)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 3)) 5 (.heapRef 5))
      6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 3)) 9 (.heapRef 7)) 10 (.i32 0)
    let h30 : Jvm.JvmHeap BsExt :=
      { objects := h2.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
          .objArray "java/lang/Object" #[],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)]
        ] }
    Jvm.runJvmRes bsHooks (m + 30) p st0 =
      Jvm.runJvmRes bsHooks m p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } := rfl

private theorem lam10_two_30_33 (idA idB valA valB : String) (m : Nat) :
    let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
    let h2 : Jvm.JvmHeap BsExt :=
      { objects := #[
          .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
          .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
          .instance "java/util/List" [("arr", .heapRef 2)]
        ] }
    let st0 := initBsSt [(0, .heapRef 3)] h2
    let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 1 (.heapRef 5)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 3)) 5 (.heapRef 5))
      6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 3)) 9 (.heapRef 7)) 10 (.i32 0)
    let h30 : Jvm.JvmHeap BsExt :=
      { objects := h2.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
          .objArray "java/lang/Object" #[],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)]
        ] }
    let locs33_1 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
      11 (.heapRef 8)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 7)) 15 (.i32 0)
    let h33_1 : Jvm.JvmHeap BsExt :=
      { objects := h2.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
          .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 1)]
        ] }
    Jvm.runJvmRes bsHooks (m + 24) p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } =
      Jvm.runJvmRes bsHooks m p { st0 with pc := 33, locals := locs33_1, stack := [], jvmHeap := h33_1 } := rfl

private theorem lam10_two_33_51 (idA idB valA valB : String) (m : Nat) :
    let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
    let h2 : Jvm.JvmHeap BsExt :=
      { objects := #[
          .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
          .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
          .instance "java/util/List" [("arr", .heapRef 2)]
        ] }
    let st0 := initBsSt [(0, .heapRef 3)] h2
    let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 1 (.heapRef 5)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 3)) 5 (.heapRef 5))
      6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 3)) 9 (.heapRef 7)) 10 (.i32 0)
    let locs33_1 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
      11 (.heapRef 8)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 7)) 15 (.i32 0)
    let h33_1 : Jvm.JvmHeap BsExt :=
      { objects := h2.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
          .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 1)]
        ] }
    let locs51_2 := setLocal (setLocal (setLocal (setLocal locs33_1
      12 (.heapRef 1)) 13 (.heapRef 1)) 14 (.heapRef 7)) 15 (.i32 0)
    let h51_2 : Jvm.JvmHeap BsExt :=
      { objects := h2.objects ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
          .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)]
        ] }
    Jvm.runJvmRes bsHooks (m + 18) p { st0 with pc := 33, locals := locs33_1, stack := [], jvmHeap := h33_1 } =
      Jvm.runJvmRes bsHooks m p
        { st0 with pc := 51, locals := locs51_2, stack := [.heapRef 1, .ext (.uuid idB), .heapRef 7], jvmHeap := h51_2 } := rfl

set_option maxHeartbeats 400000 in
/-- Verifies `rememberBackstackMap$lambda$1$0` on a 2-element `initialBackstackEntries` list `[e0, e1]`
with distinct UUIDs `idA ≠ idB`, proving both entries are inserted in order into the returned `SnapshotStateMap`. -/
theorem backstackState_rememberBackstackMap_lambda_1_0_two_entries_equiv
    (idA idB valA valB : String) (hne : (idA == idB) = false) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
    let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0), ("value", .str valB)])
    let (lAddr, h2) := allocColl h1 "java/util/List" #[.heapRef e0, .heapRef e1]
    ∃ mapAddr endSt,
      Jvm.runJvmRes bsHooks 180 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef lAddr)] h2) = some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)] := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
  let h2 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)]
      ] }
  let st0 := initBsSt [(0, .heapRef 3)] h2
  let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 1 (.heapRef 5)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 3)) 5 (.heapRef 5))
    6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 3)) 9 (.heapRef 7)) 10 (.i32 0)
  let locs33_1 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
    11 (.heapRef 8)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 7)) 15 (.i32 0)
  let locs51_2 := setLocal (setLocal (setLocal (setLocal locs33_1
    12 (.heapRef 1)) 13 (.heapRef 1)) 14 (.heapRef 7)) 15 (.i32 0)
  let h51_2 : Jvm.JvmHeap BsExt :=
    { objects := h2.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)]
      ] }
  let h52_2 : Jvm.JvmHeap BsExt :=
    { objects := h2.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0), .pair (.ext (.uuid idB)) (.heapRef 1)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)]
      ] }
  let hEnd : Jvm.JvmHeap BsExt :=
    { objects := h2.objects ++ #[
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0), .pair (.ext (.uuid idB)) (.heapRef 1)],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0), .pair (.ext (.uuid idB)) (.heapRef 1)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)]
      ] }
  have hStep51 : Jvm.stepInstr bsHooks
      (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
      { st0 with pc := 51, locals := locs51_2, stack := [.heapRef 1, .ext (.uuid idB), .heapRef 7], jvmHeap := h51_2 } =
      .inl (some { st0 with pc := 52, locals := locs51_2, stack := [.null], jvmHeap := h52_2 }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with pc := 51, locals := locs51_2, stack := [.heapRef 1, .ext (.uuid idB), .heapRef 7], jvmHeap := h51_2 } =
        match mapLookup? h51_2 #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idB)),
              mapPut? h51_2 7 (.ext (.uuid idB)) (.heapRef 1) with
        | some prevOpt, some h' =>
          .inl (some { st0 with pc := 52, locals := locs51_2, stack := [prevOpt.getD .null], jvmHeap := h' })
        | _, _ => .inr none := rfl
    have hlookup : mapLookup? h51_2 #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idB)) = some none := by
      simp [mapLookup?, mapLookupList?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne]
    have hput : mapPut? h51_2 7 (.ext (.uuid idB)) (.heapRef 1) = some h52_2 := by
      have hputRaw : mapPut? h51_2 7 (.ext (.uuid idB)) (.heapRef 1) =
          match mapFilterEntries? h51_2 (.ext (.uuid idB)) [.pair (.ext (.uuid idA)) (.heapRef 0)] with
          | some filtered => some (bsSetHeapAt h51_2 6 (.objArray "java/lang/Object"
              (Array.mk (filtered ++ [.pair (.ext (.uuid idB)) (.heapRef 1)]))))
          | none => none := rfl
      rw [hputRaw]; simp [mapFilterEntries?, hne]; rfl
    rw [hraw, hlookup, hput]; rfl
  have h52to58 : ∀ m, Jvm.runJvmRes bsHooks (m + 9) p
      { st0 with pc := 52, locals := locs51_2, stack := [.null], jvmHeap := h52_2 } =
      Jvm.runJvmRes bsHooks m p
        { st0 with pc := 58, locals := locs51_2, stack := [.heapRef 7, .heapRef 5], jvmHeap := h52_2 } := fun _ => rfl
  have hStep58 : Jvm.stepInstr bsHooks
      (.invokevirtual "androidx/compose/runtime/snapshots/SnapshotStateMap" "putAll" "(Ljava/util/Map;)V")
      { st0 with pc := 58, locals := locs51_2, stack := [.heapRef 7, .heapRef 5], jvmHeap := h52_2 } =
      .inl (some { st0 with pc := 59, locals := locs51_2, stack := [], jvmHeap := hEnd }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokevirtual "androidx/compose/runtime/snapshots/SnapshotStateMap" "putAll" "(Ljava/util/Map;)V")
        { st0 with pc := 58, locals := locs51_2, stack := [.heapRef 7, .heapRef 5], jvmHeap := h52_2 } =
        match mapPutAll? h52_2 5 [(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] with
        | some h' => .inl (some { st0 with pc := 59, locals := locs51_2, stack := [], jvmHeap := h' })
        | none => .inr none := rfl
    have hput : mapPutAll? h52_2 5 [(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] = some hEnd := by
      let hMid : Jvm.JvmHeap BsExt :=
        { objects := h2.objects ++ #[
            .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
            .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
            .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0), .pair (.ext (.uuid idB)) (.heapRef 1)],
            .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
            .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)]
          ] }
      have hMidEq : mapPut? h52_2 5 (.ext (.uuid idA)) (.heapRef 0) = some hMid := rfl
      have hputRaw : mapPut? hMid 5 (.ext (.uuid idB)) (.heapRef 1) =
          match mapFilterEntries? hMid (.ext (.uuid idB)) [.pair (.ext (.uuid idA)) (.heapRef 0)] with
          | some filtered => some (bsSetHeapAt hMid 4
              (.objArray "java/lang/Object"
                (Array.mk (filtered ++ [.pair (.ext (.uuid idB)) (.heapRef 1)]))))
          | none => none := rfl
      have hEndEq : mapPut? hMid 5 (.ext (.uuid idB)) (.heapRef 1) = some hEnd := by
        rw [hputRaw]; simp [mapFilterEntries?, hne]; rfl
      simp [mapPutAll?, hMidEq, hEndEq]
    rw [hraw, hput]
  let endSt : BsState := { st0 with pc := 62, locals := locs51_2, stack := [.heapRef 5], jvmHeap := hEnd }
  have hRun : Jvm.runJvmRes bsHooks 180 p st0 = some (.heapRef 5, endSt) := by
    rw [show (180 : Nat) = 150 + 30 from rfl, lam10_two_0_30 idA idB valA valB 150,
        show (150 : Nat) = 126 + 24 from rfl, lam10_two_30_33 idA idB valA valB 126,
        show (126 : Nat) = 108 + 18 from rfl, lam10_two_33_51 idA idB valA valB 108,
        show (108 : Nat) = 107 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 107 _ _ _ rfl rfl, hStep51]
    dsimp only
    rw [show (107 : Nat) = 98 + 9 from rfl, h52to58 98,
        show (98 : Nat) = 97 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 97 _ _ _ rfl rfl, hStep58]
    rfl
  refine ⟨5, endSt, ?_, rfl⟩
  exact (congrArg (Jvm.runJvmRes bsHooks 180 p) (rfl : _ = st0)).trans hRun

/-- Verifies `rememberBackstackMap` recomposition & saved-state restoration paths:
(1) when `Composer.changedInstance` is `true`, updates the remembered init lambda and returns the
restored `savedMap` from `rememberSerializable`;
(2) when `Composer.changedInstance` is `false` and the composer slot already holds a cached init lambda,
skips `updateRememberedValue` (`writtenRemembered = []`) and returns the restored `savedMap`. -/
theorem backstackState_rememberBackstackMap_recompose_restored_equiv (idA idSaved : String) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    let (savedMapAddr, h2) := allocMap h1 "androidx/compose/runtime/snapshots/SnapshotStateMap"
      #[(.ext (.uuid idSaved), .heapRef e0)]
    let cachedLam : BsVal := .ext (.fn0 remMapStateLamTag [.heapRef lAddr])
    (∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (changedInstanceResult := true) (restoredMap? := some (.heapRef savedMapAddr)))
        150 BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h2
          { rememberedSlots := [cachedLam] }) = some (.heapRef savedMapAddr, endSt) ∧
      endSt.heap.writtenRemembered = [cachedLam] ∧
      getMapEntries? endSt.jvmHeap savedMapAddr = some #[(.ext (.uuid idSaved), .heapRef e0)]) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (changedInstanceResult := false) (restoredMap? := some (.heapRef savedMapAddr)))
        150 BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h2
          { rememberedSlots := [cachedLam] }) = some (.heapRef savedMapAddr, endSt) ∧
      endSt.heap.writtenRemembered = [] ∧
      getMapEntries? endSt.jvmHeap savedMapAddr = some #[(.ext (.uuid idSaved), .heapRef e0)]) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

private def extractBsUuidStr? : BsVal → Option String
  | .ext (.uuid s) => some s
  | _ => none

/-- Cross-module contract discharge for `MutableBackstackNavigationControllerKt.getCanNavigateBack`
    and `BackstackStateKt.getPreviousEntryId` (calling `NavigationStateKt.getCurrentEntry`). -/
theorem backstackStateQueries_satisfies_contract :
    ComposeLife.Navigation.Contract.BackstackStateQueriesContract
      (fun idA =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
        let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
        Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
          (initBsSt [(0, .heapRef cAddr)] h2))
      (fun idA idB =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
        let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
        let (cAddr, h3) := h2.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
        Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
          (initBsSt [(0, .heapRef cAddr)] h3))
      (fun idA =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
        let (sAddr, h2) := h1.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
        Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog
          (initBsSt [(0, .heapRef sAddr)] h2))
      (fun idA idB =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
        let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
        let (sAddr, h3) := h2.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
        Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog
          (initBsSt [(0, .heapRef sAddr)] h3))
      extractBsUuidStr? := by
  intro idA idB hne
  have hcan := controller_getCanNavigateBack_equiv idA idB hne
  have hprev := backstackState_previous_equiv idA idB hne
  exact ⟨hcan.1, hcan.2, hprev.1, .ext (.uuid idA), hprev.2.1, rfl⟩

end Navigation.KotlinJvmVerification
