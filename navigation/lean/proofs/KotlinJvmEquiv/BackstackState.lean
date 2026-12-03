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
        match mapLookup? #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idB)) with
        | some e => .inl (some ⟨6, [e], locs, h3, {}⟩)
        | none => .inr none := rfl
    rw [hraw, mapLookup_pair_snd_uuid idA idB _ _ hne]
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
            match mapLookup? #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) with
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
              match mapLookup? #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idB)) with
              | some e => .inl (some ⟨6, [e], st0.locals, h3, {}⟩)
              | none => .inr none := rfl
          rw [hraw, mapLookup_pair_snd_uuid idA idB _ _ hne]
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
            .inl (some { st0 with
              pc := 8
              stack := [(mapLookup? #[(.ext (.uuid idA), .heapRef 0), (.ext (.uuid idB), .heapRef 1)] (.ext (.uuid idA))).getD .null] }) := rfl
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

set_option maxHeartbeats 600000 in
/-- Verifies `rememberBackstackMap` and `BackstackMapSerializer` overloads, asserting both the
returned object AND every stored field on the constructed `$inlined$SurrogatingSerializer$1`
(`serialName`, `$surrogateSerializer`, `$convertFromSurrogate`, and `$convertToSurrogate`
preserving the captured `convertToSurrogate` function). -/
theorem backstackState_remember_and_serializer_equiv (convTag : String) :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    (∃ mapAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 180)) 100 BackstackStateKt_rememberBackstackMap_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
        some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[]) ∧
    (∃ mapAddr endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (subFuel := 180)) 150 BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
        some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[]) ∧
    (∃ serAddr endSt,
      Jvm.runJvmRes bsHooks 30 BackstackStateKt_BackstackMapSerializer_prog
        (initBsSt [(0, .ext (.fn1 convTag))] h1) = some (.heapRef serAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "serialName" =
        some (.str "com.alexvanyo.composelife.navigation.BackstackMap") ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$surrogateSerializer" =
        some (.ext (.kser "ListSerializer")) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertFromSurrogate" =
        some (.ext (.fn1 mapSerLam1Tag [])) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertToSurrogate" =
        some (.ext (.fn1 mapSerLam0Tag [.fn1 convTag]))) ∧
    (∃ serAddr endSt,
      Jvm.runJvmRes bsHooks 40 BackstackStateKt_BackstackMapSerializer_1_prog
        (initBsSt [(0, .ext (.fn1 convTag)), (1, .ext (.kser "ser"))] h1) = some (.heapRef serAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "serialName" =
        some (.str "com.alexvanyo.composelife.navigation.BackstackMap") ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$surrogateSerializer" =
        some (.ext (.kser "ListSerializer")) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertFromSurrogate" =
        some (.ext (.fn1 mapSerLam1Tag [])) ∧
      bsHeapGetField? endSt.jvmHeap serAddr surrSerCls "$convertToSurrogate" =
        some (.ext (.fn1 mapSerLam0Tag [.fn1 convTag]))) := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfast :
        ∃ mapAddr endSt,
          Jvm.runJvmResFast (mkBackstackStateHooks (subFuel := 180)) 100
            BackstackStateKt_rememberBackstackMap_prog 0
            BackstackStateKt_rememberBackstackMap_prog
            (initBsSt [(0, .heapRef 2), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)]
              { objects := #[.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")],
                  .objArray "java/lang/Object" #[.heapRef 0],
                  .instance "java/util/List" [("arr", .heapRef 1)]] }) =
            some (.heapRef mapAddr, endSt) ∧
          getMapEntries? endSt.jvmHeap mapAddr = some #[] :=
      ⟨6, _, rfl, rfl⟩
    rcases hfast with ⟨mapAddr, endSt, hrun, hm⟩
    exact ⟨mapAddr, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ 100 _ _ _ rfl hrun, hm⟩
  · have hfast :
        ∃ mapAddr endSt,
          Jvm.runJvmResFast (mkBackstackStateHooks (subFuel := 180)) 150
            BackstackStateKt_rememberBackstackMap_1_prog 0
            BackstackStateKt_rememberBackstackMap_1_prog
            (initBsSt [(0, .heapRef 2), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)]
              { objects := #[.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")],
                  .objArray "java/lang/Object" #[.heapRef 0],
                  .instance "java/util/List" [("arr", .heapRef 1)]] }) =
            some (.heapRef mapAddr, endSt) ∧
          getMapEntries? endSt.jvmHeap mapAddr = some #[] :=
      ⟨5, _, rfl, rfl⟩
    rcases hfast with ⟨mapAddr, endSt, hrun, hm⟩
    exact ⟨mapAddr, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ 150 _ _ _ rfl hrun, hm⟩
  · let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let serObj : Jvm.HeapObj BsExt :=
      .instance surrSerCls [
        ("$convertToSurrogate", .ext (.fn1 mapSerLam0Tag [.fn1 convTag])),
        ("$convertFromSurrogate", .ext (.fn1 mapSerLam1Tag [])),
        ("$surrogateSerializer", .ext (.kser "ListSerializer")),
        ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackMap")
      ]
    let hSer : Jvm.JvmHeap BsExt := { objects := hInit.objects.push serObj }
    let st0 := initBsSt [(0, .ext (.fn1 convTag))] hInit
    let endSt : BsState := { st0 with pc := 14, locals := setLocal st0.locals 1 (.i32 0), stack := [.heapRef 3], jvmHeap := hSer }
    have hrun : Jvm.runJvmResFast bsHooks 30 BackstackStateKt_BackstackMapSerializer_prog 0
        BackstackStateKt_BackstackMapSerializer_prog st0 = some (.heapRef 3, endSt) := rfl
    exact ⟨3, endSt, Jvm.runJvmRes_of_runJvmResFast0 bsHooks 30 _ _ _ rfl hrun, rfl, rfl, rfl, rfl⟩
  · let hInit : Jvm.JvmHeap BsExt :=
      { objects := #[.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")],
          .objArray "java/lang/Object" #[.heapRef 0],
          .instance "java/util/List" [("arr", .heapRef 1)]] }
    let serObj : Jvm.HeapObj BsExt :=
      .instance surrSerCls [
        ("$convertToSurrogate", .ext (.fn1 mapSerLam0Tag [.fn1 convTag])),
        ("$convertFromSurrogate", .ext (.fn1 mapSerLam1Tag [])),
        ("$surrogateSerializer", .ext (.kser "ListSerializer")),
        ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackMap")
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

end Navigation.KotlinJvmVerification
