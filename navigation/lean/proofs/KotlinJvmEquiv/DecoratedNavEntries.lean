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

private abbrev decRetainedCls : String :=
  "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator"

private abbrev decRetainedOnPopTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$0:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Ljava/lang/Object;)Lkotlin/Unit;"

private abbrev decRetainedDecorateTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$1:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def decoratedNavInnerHooks : Jvm.JvmHooks DecExt DecHeap :=
  { decBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator", "<init>",
          "(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;)V",
          reg :: recv :: rest =>
        match Jvm.runJvmRes decBaseHooks 20 RetainedValuesStoreNavEntryDecorator_init_prog
            (initDecJvmState [(0, recv), (1, reg)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => decBaseHooks.stepInvokeSpecial st cls method desc }

def decoratedNavHooks : Jvm.JvmHooks DecExt DecHeap :=
  { decoratedNavInnerHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecoratorKt",
          "rememberRetainedValuesStoreNavEntryDecorator",
          "(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Landroidx/compose/runtime/Composer;II)Lcom/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator;",
          vDef :: vCh :: comp :: reg :: rest =>
        match Jvm.runJvmRes decoratedNavInnerHooks 85
            RetainedValuesStoreNavEntryDecoratorKt_rememberRetainedValuesStoreNavEntryDecorator_prog
            (initDecJvmState [(0, reg), (1, comp), (2, vCh), (3, vDef)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => decBaseHooks.stepInvokeStatic st cls method desc }

/-! ### `DecoratedNavEntriesKt` (5 progs) -/

theorem decoratedNavEntries_annotations_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 5 DecoratedNavEntriesKt_getNavigationEntry_annotations_prog
      (initDecJvmState [] hp {}) = some .unit ∧
    Jvm.runJvm decBaseHooks 5 DecoratedNavEntriesKt_getNavKeyMetadataKey_annotations_prog
      (initDecJvmState [] hp {}) = some .unit :=
  ⟨rfl, rfl⟩

/-- Verifies `NavEntry.navigationEntry` looks up `navKeyMetadataKey` in `entry.metadata`
and returns the stored `BackstackEntry`, matching `navigationEntryOf`. -/
theorem decoratedNavEntries_getNavigationEntry_equiv
    (eid ck : Nat) (md : List (String × Nat)) (targetEid : Nat) (hp : DecHeap)
    (hmd : assocLookup md navKeyMetadataKey = some targetEid) :
    Jvm.runJvm decBaseHooks 20 DecoratedNavEntriesKt_getNavigationEntry_prog
      (initDecJvmState [(0, .ext (.navEntry eid (.uuid ck) md))] hp {}) =
    some (.ext (.backstackEntry targetEid)) := by
  have hstep :
      Jvm.runJvm decBaseHooks 20 DecoratedNavEntriesKt_getNavigationEntry_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.uuid ck) md))] hp {}) =
      Jvm.runJvm decBaseHooks 13 DecoratedNavEntriesKt_getNavigationEntry_prog
        { pc := 7
          stack := [match assocLookup md navKeyMetadataKey with
            | some e => .ext (.backstackEntry e) | none => .null]
          locals := (initDecJvmState [(0, .ext (.navEntry eid (.uuid ck) md))] hp {}).locals
          jvmHeap := {}
          heap := hp } := rfl
  rw [hstep, hmd]
  rfl

theorem decoratedNavEntries_lambda0_0_exec_equiv (pid eid compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 75 DecoratedNavEntriesKt_rememberDecoratedNavEntries_lambda_0_0_prog
        (initDecJvmState
          [(0, .ext (.paneFn pid)), (1, .ext (.backstackEntry eid)),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := true, changedFlag := false, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastPaneEntry = some eid ∧
      endSt.heap.skippedToGroupEnd = false :=
  ⟨_, rfl, rfl, rfl⟩

theorem decoratedNavEntries_lambda0_0_skip_equiv (pid eid compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50 DecoratedNavEntriesKt_rememberDecoratedNavEntries_lambda_0_0_prog
        (initDecJvmState
          [(0, .ext (.paneFn pid)), (1, .ext (.backstackEntry eid)),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := false, changedFlag := false, lastPaneEntry := none, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.lastPaneEntry = none :=
  ⟨_, rfl, rfl, rfl⟩

private def wrapNavExt (eid : Nat) : DecExt :=
  .navEntry eid (.uuid eid) [(navKeyMetadataKey, eid)]

private def decLoop1Locs (allEids chainEids : List Nat) (decId pid compId : Nat)
    (v14 v15 v16 v29 : DecVal) : Nat → DecVal :=
  fun i =>
    match i with
    | 0 => .ext (.navigationState allEids chainEids)
    | 1 => .ext (.decoratorList decId)
    | 2 => .ext (.paneFn pid)
    | 3 => .ext (.composer compId)
    | 4 => .i32 0
    | 5 => .i32 0
    | 8 => .ext (.navEntryValues allEids)
    | 9 => .i32 0
    | 10 => .ext (.navEntryValues allEids)
    | 11 => .ext (.mutListRef 0)
    | 12 => .i32 0
    | 13 => .ext (.iterRef 0)
    | 14 => v14
    | 15 => v15
    | 16 => v16
    | 29 => v29
    | _ => .i32 0

private theorem decLoop1Locs_set (allEids chainEids : List Nat) (decId pid compId : Nat)
    (v14 v15 v16 v29 w14 w15 w16 w29 : DecVal) :
    setLocal (setLocal (setLocal (setLocal (decLoop1Locs allEids chainEids decId pid compId v14 v15 v16 v29)
      14 w14) 15 w15) 29 w29) 16 w16 =
    decLoop1Locs allEids chainEids decId pid compId w14 w15 w16 w29 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
  | n + 30 => simp [setLocal, decLoop1Locs]

private theorem decLoop1_exec (allEids chainEids rem : List Nat) (acc : List DecVal)
    (decId pid compId : Nat) (v14 v15 v16 v29 : DecVal) (hp : DecHeap) (fuel : Nat) :
    ∃ w14 w15 w16 w29,
      Jvm.runJvmRes decBaseHooks (fuel + 37 * rem.length + 3)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 71
          stack := []
          locals := decLoop1Locs allEids chainEids decId pid compId v14 v15 v16 v29
          jvmHeap := {}
          heap := { hp with
            mutLists := #[acc]
            iters := #[rem.map fun e => .ext (.backstackEntry e)] } } =
      Jvm.runJvmRes decBaseHooks fuel
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 108
          stack := []
          locals := decLoop1Locs allEids chainEids decId pid compId w14 w15 w16 w29
          jvmHeap := {}
          heap := { hp with
            mutLists := #[acc ++ rem.map fun e => .ext (wrapNavExt e)]
            iters := #[[]] } } := by
  induction rem generalizing acc v14 v15 v16 v29 with
  | nil =>
    refine ⟨v14, v15, v16, v29, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.map_nil, List.append_nil]
    rfl
  | cons hd tl ih =>
    have hstep :
        Jvm.runJvmRes decBaseHooks (fuel + 37 * (tl.length + 1) + 3)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 71
            stack := []
            locals := decLoop1Locs allEids chainEids decId pid compId v14 v15 v16 v29
            jvmHeap := {}
            heap := { hp with
              mutLists := #[acc]
              iters := #[.ext (.backstackEntry hd) :: tl.map fun e => .ext (.backstackEntry e)] } } =
        Jvm.runJvmRes decBaseHooks (fuel + 37 * tl.length + 3)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 71
            stack := []
            locals := setLocal (setLocal (setLocal (setLocal
              (decLoop1Locs allEids chainEids decId pid compId v14 v15 v16 v29)
              14 (.ext (.backstackEntry hd))) 15 (.ext (.backstackEntry hd)))
              29 (.ext (.mutListRef 0))) 16 (.i32 0)
            jvmHeap := {}
            heap := { hp with
              mutLists := #[acc ++ [.ext (wrapNavExt hd)]]
              iters := #[tl.map fun e => .ext (.backstackEntry e)] } } := by
      have hf : fuel + 37 * (tl.length + 1) + 3 = (fuel + 37 * tl.length + 3) + 37 := by omega
      rw [hf]
      rfl
    rw [decLoop1Locs_set] at hstep
    obtain ⟨w14, w15, w16, w29, htl⟩ := ih (acc ++ [.ext (wrapNavExt hd)])
      (.ext (.backstackEntry hd)) (.ext (.backstackEntry hd)) (.i32 0) (.ext (.mutListRef 0))
    refine ⟨w14, w15, w16, w29, ?_⟩
    simpa [List.append_assoc] using hstep.trans htl

private theorem assocLookup_mapExt (m : List (Nat × DecExt)) (k : Nat) :
    assocLookup (m.map fun (a, b) => (a, Jvm.JvmVal.ext b)) k = (assocLookup m k).map Jvm.JvmVal.ext := by
  unfold assocLookup
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h : hd.1 = k
    · simp only [List.map_cons, List.find?_cons, decide_eq_true h, Option.map_some]
    · simp only [List.map_cons, List.find?_cons, decide_eq_false h]
      exact ih

private theorem assocPut_mapExt (m : List (Nat × DecExt)) (k : Nat) (v : DecExt) :
    assocPut (m.map fun (a, b) => (a, Jvm.JvmVal.ext b)) k (.ext v) =
    (assocPut m k v).map fun (a, b) => (a, Jvm.JvmVal.ext b) := by
  unfold assocPut assocRemove
  simp only [List.map_cons, List.filter_map]
  rfl

private def decLoop2Locs (allEids chainEids : List Nat) (decId pid compId : Nat)
    (v14 v15 v23 v24 v25 v26 v29 : DecVal) : Nat → DecVal :=
  fun i =>
    match i with
    | 0 => .ext (.navigationState allEids chainEids)
    | 1 => .ext (.decoratorList decId)
    | 2 => .ext (.paneFn pid)
    | 3 => .ext (.composer compId)
    | 4 => .i32 0
    | 5 => .i32 0
    | 6 => .ext (.mutListRef 0)
    | 7 => .ext (.backstackList chainEids.reverse)
    | 8 => .ext (.navEntryValues allEids)
    | 9 => .i32 0
    | 10 => .ext (.composer compId)
    | 11 => .i32 0
    | 12 => .i32 0
    | 13 => .ext .composerEmpty
    | 14 => v14
    | 15 => v15
    | 16 => .ext (.mutListRef 0)
    | 17 => .i32 0
    | 18 => .i32 (if (UInt32.ofNat allEids.length).toBitVec.slt 16#32 then 16 else UInt32.ofNat allEids.length)
    | 19 => .ext (.mutListRef 0)
    | 20 => .ext (.navMapRef 0)
    | 21 => .i32 0
    | 22 => .ext (.iterRef 1)
    | 23 => v23
    | 24 => v24
    | 25 => v25
    | 26 => v26
    | 29 => v29
    | _ => .i32 0

private theorem decLoop2Locs_set (allEids chainEids : List Nat) (decId pid compId : Nat)
    (v14 v15 v23 v24 v25 v26 v29 w23 w24 w25 w26 : DecVal) :
    setLocal (setLocal (setLocal (setLocal
      (decLoop2Locs allEids chainEids decId pid compId v14 v15 v23 v24 v25 v26 v29)
      23 w23) 24 w24) 25 w25) 26 w26 =
    decLoop2Locs allEids chainEids decId pid compId v14 v15 w23 w24 w25 w26 v29 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
  | n + 30 => simp [setLocal, decLoop2Locs]

private theorem decLoop2_exec (allEids chainEids rem : List Nat) (m : List (Nat × DecExt))
    (decId pid compId : Nat) (v14 v15 v23 v24 v25 v26 v29 : DecVal) (hp : DecHeap) (fuel : Nat) :
    ∃ w23 w24 w25 w26,
      Jvm.runJvmRes decBaseHooks (fuel + 25 * rem.length + 3)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 184
          stack := []
          locals := decLoop2Locs allEids chainEids decId pid compId v14 v15 v23 v24 v25 v26 v29
          jvmHeap := {}
          heap := { hp with
            navMaps := #[m.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
            iters := #[[], rem.map fun e => .ext (wrapNavExt e)] } } =
      Jvm.runJvmRes decBaseHooks fuel
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 209
          stack := []
          locals := decLoop2Locs allEids chainEids decId pid compId v14 v15 w23 w24 w25 w26 v29
          jvmHeap := {}
          heap := { hp with
            navMaps := #[(rem.foldl (fun acc e => assocPut acc e (wrapNavExt e)) m).map
              fun (k, e) => (k, Jvm.JvmVal.ext e)]
            iters := #[[], []] } } := by
  induction rem generalizing m v23 v24 v25 v26 with
  | nil =>
    refine ⟨v23, v24, v25, v26, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.map_nil, List.foldl_nil]
    rfl
  | cons hd tl ih =>
    let navHd : DecVal := .ext (wrapNavExt hd)
    have hf : fuel + 25 * (tl.length + 1) + 3 = (fuel + 25 * tl.length + 5) + 23 := by omega
    have hstep1 :
        Jvm.runJvmRes decBaseHooks ((fuel + 25 * tl.length + 5) + 23)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 184
            stack := []
            locals := decLoop2Locs allEids chainEids decId pid compId v14 v15 v23 v24 v25 v26 v29
            jvmHeap := {}
            heap := { hp with
              navMaps := #[m.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], navHd :: tl.map fun e => .ext (wrapNavExt e)] } } =
        Jvm.runJvmRes decBaseHooks (fuel + 25 * tl.length + 5)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 207
            stack := [match assocLookup (m.map fun (k, e) => (k, Jvm.JvmVal.ext e)) hd with
              | some v0 => v0 | none => .null]
            locals := setLocal (setLocal (setLocal (setLocal
              (decLoop2Locs allEids chainEids decId pid compId v14 v15 v23 v24 v25 v26 v29)
              23 navHd) 24 navHd) 25 (.ext (.navMapRef 0))) 26 (.i32 0)
            jvmHeap := {}
            heap := { hp with
              navMaps := #[assocPut (m.map fun (k, e) => (k, Jvm.JvmVal.ext e)) hd navHd]
              iters := #[[], tl.map fun e => .ext (wrapNavExt e)] } } := rfl
    rw [decLoop2Locs_set, assocLookup_mapExt, assocPut_mapExt] at hstep1
    have hstep2 :
        Jvm.runJvmRes decBaseHooks (fuel + 25 * tl.length + 5)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 207
            stack := [match (assocLookup m hd).map Jvm.JvmVal.ext with | some v0 => v0 | none => .null]
            locals := decLoop2Locs allEids chainEids decId pid compId v14 v15 navHd navHd (.ext (.navMapRef 0)) (.i32 0) v29
            jvmHeap := {}
            heap := { hp with
              navMaps := #[(assocPut m hd (wrapNavExt hd)).map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], tl.map fun e => .ext (wrapNavExt e)] } } =
        Jvm.runJvmRes decBaseHooks (fuel + 25 * tl.length + 3)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 184
            stack := []
            locals := decLoop2Locs allEids chainEids decId pid compId v14 v15 navHd navHd (.ext (.navMapRef 0)) (.i32 0) v29
            jvmHeap := {}
            heap := { hp with
              navMaps := #[(assocPut m hd (wrapNavExt hd)).map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], tl.map fun e => .ext (wrapNavExt e)] } } := by
      cases assocLookup m hd with
      | none => rfl
      | some e0 => rfl
    obtain ⟨w23, w24, w25, w26, htl⟩ := ih (assocPut m hd (wrapNavExt hd)) navHd navHd (.ext (.navMapRef 0)) (.i32 0)
    refine ⟨w23, w24, w25, w26, ?_⟩
    simp only [List.length_cons, List.map_cons, List.foldl_cons]
    rw [hf, hstep1, hstep2]
    exact htl

private def decLoop3Locs (allEids chainEids : List Nat) (decId pid compId : Nat)
    (v14 v15 v22 v23 v24 v25 v26 v29 : DecVal) : Nat → DecVal :=
  fun i =>
    match i with
    | 0 => .ext (.navigationState allEids chainEids)
    | 1 => .ext (.decoratorList decId)
    | 2 => .ext (.paneFn pid)
    | 3 => .ext (.composer compId)
    | 4 => .i32 0
    | 5 => .i32 0
    | 6 => .ext (.mutListRef 0)
    | 7 => .ext (.backstackList chainEids.reverse)
    | 8 => .ext (.navEntryValues allEids)
    | 9 => .i32 0
    | 10 => .ext (.composer compId)
    | 11 => .i32 0
    | 12 => .i32 0
    | 13 => .ext .composerEmpty
    | 14 => v14
    | 15 => v15
    | 16 => .ext (.backstackList chainEids.reverse)
    | 17 => .i32 0
    | 18 => .ext (.backstackList chainEids.reverse)
    | 19 => .ext (.mutListRef 1)
    | 20 => .i32 0
    | 21 => .ext (.iterRef 2)
    | 22 => v22
    | 23 => v23
    | 24 => v24
    | 25 => v25
    | 26 => v26
    | 27 => .ext (.navMapRef 0)
    | 29 => v29
    | _ => .i32 0

private theorem decLoop3Locs_set (allEids chainEids : List Nat) (decId pid compId : Nat)
    (v14 v15 v22 v23 v24 v25 v26 v29 w22 w23 w24 w25 : DecVal) :
    setLocal (setLocal (setLocal (setLocal
      (decLoop3Locs allEids chainEids decId pid compId v14 v15 v22 v23 v24 v25 v26 v29)
      22 w22) 23 w23) 25 w25) 24 w24 =
    decLoop3Locs allEids chainEids decId pid compId v14 v15 w22 w23 w24 w25 v26 v29 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
  | n + 30 => simp [setLocal, decLoop3Locs]

private theorem decLoop3_exec (allEids chainEids rem : List Nat)
    (wrappedAll accOut : List DecVal) (m : List (Nat × DecExt))
    (decId pid compId : Nat) (v14 v15 v22 v23 v24 v25 v26 v29 : DecVal) (hp : DecHeap)
    (hfound : ∀ e ∈ rem, assocLookup m e = some (wrapNavExt e)) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks (23 * rem.length + 35)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 232
          stack := []
          locals := decLoop3Locs allEids chainEids decId pid compId v14 v15 v22 v23 v24 v25 v26 v29
          jvmHeap := {}
          heap := { hp with
            mutLists := #[wrappedAll, accOut]
            navMaps := #[m.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
            iters := #[[], [], rem.map fun e => .ext (.backstackEntry e)] } } =
        some (.ext (.mutListRef 1), endSt) ∧
      endSt.heap.mutLists[1]? = some (accOut ++ rem.map fun e => .ext (wrapNavExt e)) ∧
      endSt.heap.lastDecoratedCount = hp.lastDecoratedCount ∧
      endSt.heap.updatedRememberedVal = some (.ext (.mutListRef 1)) := by
  induction rem generalizing accOut v22 v23 v24 v25 with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.map_nil, List.append_nil]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
    have hhd : assocLookup (m.map fun (k, e) => (k, Jvm.JvmVal.ext e)) hd = some (.ext (wrapNavExt hd)) := by
      rw [assocLookup_mapExt, hfound hd (List.mem_cons_self ..)]
      rfl
    have hf : 23 * (tl.length + 1) + 35 = (23 * tl.length + 41) + 17 := by omega
    let locsNext := decLoop3Locs allEids chainEids decId pid compId v14 v15
      (.ext (.backstackEntry hd)) (.ext (.backstackEntry hd)) (.i32 0) (.ext (.mutListRef 1)) v26 v29
    let hpStep : DecHeap := { hp with
      mutLists := #[wrappedAll, accOut]
      navMaps := #[m.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
      iters := #[[], [], tl.map fun e => .ext (.backstackEntry e)] }
    have hpre :
        Jvm.runJvmRes decBaseHooks ((23 * tl.length + 41) + 17)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 232
            stack := []
            locals := decLoop3Locs allEids chainEids decId pid compId v14 v15 v22 v23 v24 v25 v26 v29
            jvmHeap := {}
            heap := { hp with
              mutLists := #[wrappedAll, accOut]
              navMaps := #[m.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], [], .ext (.backstackEntry hd) :: tl.map fun e => .ext (.backstackEntry e)] } } =
        Jvm.runJvmRes decBaseHooks ((23 * tl.length + 41) + 1)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 248
            stack := [.ext (.uuid hd), .ext (.navMapRef 0)]
            locals := setLocal (setLocal (setLocal (setLocal
              (decLoop3Locs allEids chainEids decId pid compId v14 v15 v22 v23 v24 v25 v26 v29)
              22 (.ext (.backstackEntry hd))) 23 (.ext (.backstackEntry hd)))
              25 (.ext (.mutListRef 1))) 24 (.i32 0)
            jvmHeap := {}
            heap := hpStep } := rfl
    rw [decLoop3Locs_set] at hpre
    have hget :
        Jvm.runJvmRes decBaseHooks ((23 * tl.length + 41) + 1)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 248, stack := [.ext (.uuid hd), .ext (.navMapRef 0)], locals := locsNext, jvmHeap := {}, heap := hpStep } =
        Jvm.runJvmRes decBaseHooks (23 * tl.length + 41)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 249, stack := [.ext (wrapNavExt hd)], locals := locsNext, jvmHeap := {}, heap := hpStep } := by
      rw [Jvm.runJvmRes_nonbranch decBaseHooks (23 * tl.length + 41)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        _ (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        rfl rfl]
      have hs : Jvm.stepInstr decBaseHooks
          (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 248, stack := [.ext (.uuid hd), .ext (.navMapRef 0)], locals := locsNext, jvmHeap := {}, heap := hpStep } =
          .inl (some ({ pc := 249, stack := [.ext (wrapNavExt hd)], locals := locsNext, jvmHeap := {}, heap := hpStep } : DecState)) := by
        change (match assocLookup (m.map fun (k, e) => (k, Jvm.JvmVal.ext e)) hd with
          | some v => Sum.inl (some ({ pc := 249, stack := [v], locals := locsNext, jvmHeap := {}, heap := hpStep } : DecState))
          | none => Sum.inr none) = _
        rw [hhd]
      rw [hs]
    have hstep2 :
        Jvm.runJvmRes decBaseHooks (23 * tl.length + 41)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 249, stack := [.ext (wrapNavExt hd)], locals := locsNext, jvmHeap := {}, heap := hpStep } =
        Jvm.runJvmRes decBaseHooks (23 * tl.length + 35)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 232
            stack := []
            locals := locsNext
            jvmHeap := {}
            heap := { hp with
              mutLists := #[wrappedAll, accOut ++ [.ext (wrapNavExt hd)]]
              navMaps := #[m.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], [], tl.map fun e => .ext (.backstackEntry e)] } } := rfl
    obtain ⟨endSt, hrun, hlist, hcnt, hrem⟩ := ih (accOut ++ [.ext (wrapNavExt hd)])
      (.ext (.backstackEntry hd)) (.ext (.backstackEntry hd)) (.i32 0) (.ext (.mutListRef 1))
      (fun e he => hfound e (List.mem_cons_of_mem hd he))
    refine ⟨endSt, ?_, ?_, hcnt, hrem⟩
    · simp only [List.length_cons, List.map_cons]
      rw [hf, hpre, hget, hstep2]
      exact hrun
    · simpa [List.append_assoc] using hlist

private theorem foldl_assocPut_wrap_lookup (xs : List Nat) (init : List (Nat × DecExt)) (e : Nat)
    (hmem : e ∈ xs) (hnodup : xs.Nodup) :
    assocLookup (xs.foldl (fun acc x => assocPut acc x (wrapNavExt x)) init) e = some (wrapNavExt e) := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hNotInTl, hTlNodup⟩ := hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hInTl
    · clear ih
      have hPres : ∀ (ys : List Nat) (acc : List (Nat × DecExt)),
          (∀ y ∈ ys, y ≠ e) →
          assocLookup acc e = some (wrapNavExt e) →
          assocLookup (ys.foldl (fun a y => assocPut a y (wrapNavExt y)) acc) e = some (wrapNavExt e) := by
        intro ys
        induction ys with
        | nil => intro acc _ hacc; exact hacc
        | cons y ys' ihy =>
          intro acc hall hacc
          simp only [List.foldl_cons]
          apply ihy
          · intro z hz; exact hall z (List.mem_cons_of_mem y hz)
          · have hne : e ≠ y := Ne.symm (hall y (List.mem_cons_self ..))
            have hb : decide (y = e) = false := decide_eq_false (Ne.symm hne)
            unfold assocLookup at hacc
            unfold assocLookup assocPut assocRemove
            simp only [List.find?_cons, hb]
            clear ihy hall
            induction acc with
            | nil => cases hacc
            | cons p ps ihp =>
              by_cases h1 : p.1 = y
              · have h2 : p.1 ≠ e := fun heq => hne (heq ▸ h1)
                have hb1 : decide (p.1 = y) = true := decide_eq_true h1
                have hb2 : decide (p.1 = e) = false := decide_eq_false h2
                simp only [List.filter_cons, hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [List.find?_cons, hb2] at hacc
                exact ihp hacc
              · have hb1 : decide (p.1 = y) = false := decide_eq_false h1
                by_cases h2 : p.1 = e
                · have hb2 : decide (p.1 = e) = true := decide_eq_true h2
                  simp only [List.filter_cons, hb1, Bool.not_false, ↓reduceIte, List.find?_cons, hb2]
                  simp only [List.find?_cons, hb2] at hacc
                  exact hacc
                · have hb2 : decide (p.1 = e) = false := decide_eq_false h2
                  simp only [List.filter_cons, hb1, Bool.not_false, ↓reduceIte, List.find?_cons, hb2]
                  simp only [List.find?_cons, hb2] at hacc
                  exact ihp hacc
      apply hPres tl (assocPut init e (wrapNavExt e))
      · intro y hy heq; exact hNotInTl (heq ▸ hy)
      · simp [assocLookup, assocPut]
    · exact ih (assocPut init hd (wrapNavExt hd)) hInTl hTlNodup

/-- Full symbolic JVM equivalence proof for `DecoratedNavEntriesKt.rememberDecoratedNavEntries`:
for EVERY deduplicated entry pool `allEids` and history chain `chainEids` whose entries appear in `allEids`,
the lifted bytecode wraps every entry with `contentKey = id` and `metadata = [(NavKeyMetadataKey, entry)]`,
indexes them by `Uuid`, and returns the projected history in reversed (root-to-current) order. -/
theorem decoratedNavEntries_remember_equiv
    (allEids chainEids : List Nat) (decId pid compId : Nat) (hp : DecHeap)
    (hsub : ∀ e ∈ chainEids, e ∈ allEids)
    (hnodup : allEids.Nodup) :
    let fuel := 37 * allEids.length + 25 * allEids.length + 23 * chainEids.length + 184
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks fuel DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        (initDecJvmState
          [(0, .ext (.navigationState allEids chainEids)), (1, .ext (.decoratorList decId)),
           (2, .ext (.paneFn pid)), (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 0)]
          { hp with mutLists := #[], navMaps := #[], iters := #[],
                    rememberedVal := .ext .composerEmpty, changedFlag := false } {}) =
        some (.ext (.mutListRef 1), endSt) ∧
      endSt.heap.mutLists[1]? = some (chainEids.reverse.map fun e => .ext (wrapNavExt e)) ∧
      endSt.heap.lastDecoratedCount = some allEids.length ∧
      endSt.heap.updatedRememberedVal = some (.ext (.mutListRef 1)) := by
  let hp0 := { hp with mutLists := #[], navMaps := #[], iters := #[],
                       rememberedVal := .ext .composerEmpty, changedFlag := false }
  let st0 := initDecJvmState
    [(0, .ext (.navigationState allEids chainEids)), (1, .ext (.decoratorList decId)),
     (2, .ext (.paneFn pid)), (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 0)]
    hp0 {}
  let remFuel2 := 23 * chainEids.length + 58
  let remFuel1 := remFuel2 + 25 * allEids.length + 3 + 76
  have hf0 : 37 * allEids.length + 25 * allEids.length + 23 * chainEids.length + 184 =
      (remFuel1 + 37 * allEids.length + 3) + 44 := by omega
  have hloc1 :
      setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
        8 (.ext (.navEntryValues allEids))) 9 (.i32 0)) 10 (.ext (.navEntryValues allEids)))
        11 (.ext (.mutListRef 0))) 12 (.i32 0)) 13 (.ext (.iterRef 0)) =
      decLoop1Locs allEids chainEids decId pid compId (.i32 0) (.i32 0) (.i32 0) (.i32 0) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
    | n + 30 => simp [setLocal, decLoop1Locs, st0, initDecJvmState, Jvm.initJvmState]
  have hpre1 :
      Jvm.runJvmRes decBaseHooks ((remFuel1 + 37 * allEids.length + 3) + 44)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog st0 =
      Jvm.runJvmRes decBaseHooks (remFuel1 + 37 * allEids.length + 3)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 71
          stack := []
          locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
            8 (.ext (.navEntryValues allEids))) 9 (.i32 0)) 10 (.ext (.navEntryValues allEids)))
            11 (.ext (.mutListRef 0))) 12 (.i32 0)) 13 (.ext (.iterRef 0))
          jvmHeap := {}
          heap := { hp0 with mutLists := #[[]], iters := #[allEids.map fun e => .ext (.backstackEntry e)] } } := rfl
  rw [hloc1] at hpre1
  obtain ⟨w14, w15, w16, w29, hloop1⟩ :=
    decLoop1_exec allEids chainEids allEids [] decId pid compId (.i32 0) (.i32 0) (.i32 0) (.i32 0) hp0 remFuel1
  simp only [List.nil_append] at hloop1
  let wrappedAll : List DecVal := allEids.map fun e => .ext (wrapNavExt e)
  let hpBase : DecHeap := { hp0 with mutLists := #[wrappedAll], lastDecoratedCount := some allEids.length }
  have hlenWrap : wrappedAll.length = allEids.length := List.length_map _
  have hmid12 :
      Jvm.runJvmRes decBaseHooks remFuel1
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 108
          stack := []
          locals := decLoop1Locs allEids chainEids decId pid compId w14 w15 w16 w29
          jvmHeap := {}
          heap := { hp0 with mutLists := #[wrappedAll], iters := #[[]] } } =
      Jvm.runJvmRes decBaseHooks (remFuel2 + 25 * allEids.length + 3)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 184
          stack := []
          locals := decLoop2Locs allEids chainEids decId pid compId (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) w29
          jvmHeap := {}
          heap := { hpBase with navMaps := #[[]], iters := #[[], wrappedAll] } } := by
    let locs123 : Nat → DecVal :=
      setLocal (setLocal (decLoop1Locs allEids chainEids decId pid compId w14 w15 w16 w29)
        7 (.ext (.mutListRef 0))) 6 (.ext (.mutListRef 0))
    let locs142 : Nat → DecVal :=
      setLocal (setLocal locs123 7 (.ext (.backstackList chainEids.reverse))) 10 (.ext (.composer compId))
    have hraw1a : ∀ f,
        Jvm.runJvmRes decBaseHooks (f + 15)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 108
            stack := []
            locals := decLoop1Locs allEids chainEids decId pid compId w14 w15 w16 w29
            jvmHeap := {}
            heap := { hp0 with mutLists := #[wrappedAll], iters := #[[]] } } =
        Jvm.runJvmRes decBaseHooks f
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 123
            stack := []
            locals := locs123
            jvmHeap := {}
            heap := { hp0 with mutLists := #[wrappedAll], lastDecoratedCount := some wrappedAll.length, iters := #[[]] } } :=
      fun _ => rfl
    have hraw1b : ∀ f,
        Jvm.runJvmRes decBaseHooks (f + 13)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 123
            stack := []
            locals := locs123
            jvmHeap := {}
            heap := { hpBase with iters := #[[]] } } =
        Jvm.runJvmRes decBaseHooks f
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 136
            stack := []
            locals := locs142
            jvmHeap := {}
            heap := { hpBase with iters := #[[]] } } := fun _ => rfl
    have hraw1c : ∀ f,
        Jvm.runJvmRes decBaseHooks (f + 6)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 136
            stack := []
            locals := locs142
            jvmHeap := {}
            heap := { hpBase with iters := #[[]] } } =
        Jvm.runJvmRes decBaseHooks f
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 142
            stack := [.bool false, .bool false]
            locals := locs142
            jvmHeap := {}
            heap := { hpBase with iters := #[[]] } } := fun _ => rfl
    have hraw2 : ∀ f,
        Jvm.runJvmRes decBaseHooks (f + 42)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 142
            stack := [.bool false, .bool false]
            locals := locs142
            jvmHeap := {}
            heap := { hpBase with iters := #[[]] } } =
        Jvm.runJvmRes decBaseHooks f
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 184
            stack := []
            locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
              (setLocal (setLocal locs142
              11 (.i32 0)) 12 (.i32 0))
              13 (.ext .composerEmpty)) 14 (.i32 0)) 15 (.i32 0))
              16 (.ext (.mutListRef 0))) 17 (.i32 0))
              18 (.i32 (if (UInt32.ofNat wrappedAll.length).toBitVec.slt 16#32 then 16 else UInt32.ofNat wrappedAll.length)))
              19 (.ext (.mutListRef 0))) 20 (.ext (.navMapRef 0))) 21 (.i32 0)) 22 (.ext (.iterRef 1))
            jvmHeap := {}
            heap := { hpBase with navMaps := #[[]], iters := #[[], wrappedAll] } } := fun _ => rfl
    change Jvm.runJvmRes decBaseHooks ((((remFuel2 + 25 * allEids.length + 3) + 42) + 19) + 15) _ _ = _
    rw [hraw1a, hlenWrap]
    change Jvm.runJvmRes decBaseHooks ((((remFuel2 + 25 * allEids.length + 3) + 42) + 6) + 13)
      DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
      { pc := 123, stack := [], locals := locs123, jvmHeap := {}, heap := { hpBase with iters := #[[]] } } = _
    rw [hraw1b, hraw1c, hraw2, hlenWrap]
    congr 2
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
    | n + 30 => simp [setLocal, locs142, locs123, decLoop1Locs, decLoop2Locs]
  obtain ⟨w23, w24, w25, w26, hloop2⟩ :=
    decLoop2_exec allEids chainEids allEids [] decId pid compId
      (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) w29 hpBase remFuel2
  simp only [List.map_nil] at hloop2
  let finalMap : List (Nat × DecExt) := allEids.foldl (fun acc e => assocPut acc e (wrapNavExt e)) []
  have hf2 : remFuel2 = (23 * chainEids.reverse.length + 35) + 23 := by
    simp only [remFuel2, List.length_reverse]
  have hmid23 :
      Jvm.runJvmRes decBaseHooks ((23 * chainEids.reverse.length + 35) + 23)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 209
          stack := []
          locals := decLoop2Locs allEids chainEids decId pid compId (.i32 0) (.i32 0) w23 w24 w25 w26 w29
          jvmHeap := {}
          heap := { hpBase with
            navMaps := #[finalMap.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
            iters := #[[], []] } } =
      Jvm.runJvmRes decBaseHooks (23 * chainEids.reverse.length + 35)
        DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 232
          stack := []
          locals := decLoop3Locs allEids chainEids decId pid compId (.i32 0) (.i32 0)
            (.ext (.iterRef 1)) w23 w24 w25 w26 w29
          jvmHeap := {}
          heap := { hpBase with
            mutLists := #[wrappedAll, []]
            navMaps := #[finalMap.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
            iters := #[[], [], chainEids.reverse.map fun e => .ext (.backstackEntry e)] } } := by
    have hraw : ∀ f,
        Jvm.runJvmRes decBaseHooks (f + 23)
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 209
            stack := []
            locals := decLoop2Locs allEids chainEids decId pid compId (.i32 0) (.i32 0) w23 w24 w25 w26 w29
            jvmHeap := {}
            heap := { hpBase with
              navMaps := #[finalMap.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], []] } } =
        Jvm.runJvmRes decBaseHooks f
          DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
          { pc := 232
            stack := []
            locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
              (decLoop2Locs allEids chainEids decId pid compId (.i32 0) (.i32 0) w23 w24 w25 w26 w29)
              27 (.ext (.navMapRef 0))) 16 (.ext (.backstackList chainEids.reverse)))
              17 (.i32 0)) 18 (.ext (.backstackList chainEids.reverse)))
              19 (.ext (.mutListRef 1))) 20 (.i32 0)) 21 (.ext (.iterRef 2))
            jvmHeap := {}
            heap := { hpBase with
              mutLists := #[wrappedAll, []]
              navMaps := #[finalMap.map fun (k, e) => (k, Jvm.JvmVal.ext e)]
              iters := #[[], [], chainEids.reverse.map fun e => .ext (.backstackEntry e)] } } := fun _ => rfl
    rw [hraw]
    congr 2
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
    | n + 30 => simp [setLocal, decLoop2Locs, decLoop3Locs]
  have hfound : ∀ e ∈ chainEids.reverse, assocLookup finalMap e = some (wrapNavExt e) := by
    intro e he
    have he' : e ∈ chainEids := List.mem_reverse.mp he
    exact foldl_assocPut_wrap_lookup allEids [] e (hsub e he') hnodup
  obtain ⟨endSt, hloop3, hlist, hcnt, hrem⟩ :=
    decLoop3_exec allEids chainEids chainEids.reverse wrappedAll [] finalMap decId pid compId
      (.i32 0) (.i32 0) (.ext (.iterRef 1)) w23 w24 w25 w26 w29 hpBase hfound
  simp only [List.nil_append] at hlist
  refine ⟨endSt, ?_, hlist, hcnt, hrem⟩
  change Jvm.runJvmRes decBaseHooks (37 * allEids.length + 25 * allEids.length + 23 * chainEids.length + 184)
    DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog st0 = _
  rw [hf0, hpre1, hloop1, hmid12, hloop2, hf2, hmid23]
  exact hloop3

private def decDefaultJhAfterDefault : Jvm.JvmHeap DecExt :=
  { objects := #[
      .objArray "androidx/navigation3/runtime/NavEntryDecorator" #[.ext .saveableDecorator, .heapRef 1],
      .instance decRetainedCls
        [("decorate", .ext (.lambda3 decRetainedDecorateTag (some 0))),
         ("onPop", .ext (.lambda1 decRetainedOnPopTag 0))],
      .instance "java/util/List" [("arr", .heapRef 0)]] }

private theorem decDefault_0_36 (pid compId f : Nat) (hp : DecHeap) :
    let hp0 := { hp with mutLists := #[], navMaps := #[], iters := #[], registries := #[],
                         rememberedVal := .ext .composerEmpty, changedFlag := false }
    let st0 := initDecJvmState
      [(0, .ext (.navigationState [] [])), (1, .null), (2, .ext (.paneFn pid)),
       (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 2)] hp0 {}
    let locs36 := setLocal (setLocal st0.locals 6 (.heapRef 0)) 1 (.heapRef 2)
    let hp36 := { hp0 with registries := #[[]], updatedRememberedVal := some (.heapRef 1) }
    Jvm.runJvmRes decoratedNavHooks (f + 36) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog st0 =
    Jvm.runJvmRes decoratedNavHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
      { pc := 36, stack := [], locals := locs36, jvmHeap := decDefaultJhAfterDefault, heap := hp36 } := by
  intro hp0 st0 locs36 hp36
  let jhPreRet : Jvm.JvmHeap DecExt :=
    { objects := #[.objArray "androidx/navigation3/runtime/NavEntryDecorator" #[.ext .saveableDecorator, .null]] }
  let locs31 := setLocal st0.locals 6 (.heapRef 0)
  have h0_31 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 31) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog st0 =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 31
          stack := [.i32 1, .i32 0, .ext (.composer compId), .null, .i32 1, .heapRef 0]
          locals := locs31
          jvmHeap := jhPreRet
          heap := hp0 } := fun _ => rfl
  let jhAfterRet : Jvm.JvmHeap DecExt :=
    { objects := #[
        .objArray "androidx/navigation3/runtime/NavEntryDecorator" #[.ext .saveableDecorator, .null],
        .instance decRetainedCls
          [("decorate", .ext (.lambda3 decRetainedDecorateTag (some 0))),
           ("onPop", .ext (.lambda1 decRetainedOnPopTag 0))]] }
  have h31_32 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 1) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 31
          stack := [.i32 1, .i32 0, .ext (.composer compId), .null, .i32 1, .heapRef 0]
          locals := locs31
          jvmHeap := jhPreRet
          heap := hp0 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 32
          stack := [.heapRef 1, .i32 1, .heapRef 0]
          locals := locs31
          jvmHeap := jhAfterRet
          heap := hp36 } := fun _ => rfl
  have h32_36 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 4) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 32
          stack := [.heapRef 1, .i32 1, .heapRef 0]
          locals := locs31
          jvmHeap := jhAfterRet
          heap := hp36 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 36, stack := [], locals := locs36, jvmHeap := decDefaultJhAfterDefault, heap := hp36 } := fun _ => rfl
  change Jvm.runJvmRes decoratedNavHooks (((f + 4) + 1) + 31) _ _ = _
  rw [h0_31, h31_32, h32_36]

private theorem decDefault_36_156 (pid compId f : Nat) (hp : DecHeap) :
    let hp0 := { hp with mutLists := #[], navMaps := #[], iters := #[], registries := #[],
                         rememberedVal := .ext .composerEmpty, changedFlag := false }
    let st0 := initDecJvmState
      [(0, .ext (.navigationState [] [])), (1, .null), (2, .ext (.paneFn pid)),
       (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 2)] hp0 {}
    let locs36 := setLocal (setLocal st0.locals 6 (.heapRef 0)) 1 (.heapRef 2)
    let hp36 := { hp0 with registries := #[[]], updatedRememberedVal := some (.heapRef 1) }
    let locs108 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs36
      8 (.ext (.navEntryValues []))) 9 (.i32 0)) 10 (.ext (.navEntryValues [])))
      11 (.ext (.mutListRef 0))) 12 (.i32 0)) 13 (.ext (.iterRef 0))
    let locs123 := setLocal (setLocal locs108 7 (.ext (.mutListRef 0))) 6 (.ext (.mutListRef 0))
    let locs142 := setLocal (setLocal locs123 7 (.ext (.backstackList []))) 10 (.ext (.composer compId))
    let locs156 := setLocal (setLocal (setLocal (setLocal locs142
      11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0)
    let hp123 := { hp36 with mutLists := #[[]], iters := #[[]], lastDecoratedCount := some 0 }
    Jvm.runJvmRes decoratedNavHooks (f + 81) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
      { pc := 36, stack := [], locals := locs36, jvmHeap := decDefaultJhAfterDefault, heap := hp36 } =
    Jvm.runJvmRes decoratedNavHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
      { pc := 156, stack := [.ext .composerEmpty, .ext .composerEmpty], locals := locs156,
        jvmHeap := decDefaultJhAfterDefault, heap := hp123 } := by
  intro hp0 st0 locs36 hp36 locs108 locs123 locs142 locs156 hp123
  let hp108 := { hp36 with mutLists := #[[]], iters := #[[]] }
  have h36_108 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 33) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 36, stack := [], locals := locs36, jvmHeap := decDefaultJhAfterDefault, heap := hp36 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 108, stack := [], locals := locs108, jvmHeap := decDefaultJhAfterDefault, heap := hp108 } := fun _ => rfl
  have h108_123 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 15) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 108, stack := [], locals := locs108, jvmHeap := decDefaultJhAfterDefault, heap := hp108 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 123, stack := [], locals := locs123, jvmHeap := decDefaultJhAfterDefault, heap := hp123 } := fun _ => rfl
  have h123_136 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 13) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 123, stack := [], locals := locs123, jvmHeap := decDefaultJhAfterDefault, heap := hp123 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 136, stack := [], locals := locs142, jvmHeap := decDefaultJhAfterDefault, heap := hp123 } := fun _ => rfl
  have h136_142 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 6) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 136, stack := [], locals := locs142, jvmHeap := decDefaultJhAfterDefault, heap := hp123 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 142, stack := [.bool false, .bool false], locals := locs142,
          jvmHeap := decDefaultJhAfterDefault, heap := hp123 } := fun _ => rfl
  have h142_156 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 14) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 142, stack := [.bool false, .bool false], locals := locs142,
          jvmHeap := decDefaultJhAfterDefault, heap := hp123 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 156, stack := [.ext .composerEmpty, .ext .composerEmpty], locals := locs156,
          jvmHeap := decDefaultJhAfterDefault, heap := hp123 } := fun _ => rfl
  change Jvm.runJvmRes decoratedNavHooks (((((f + 14) + 6) + 13) + 15) + 33) _ _ = _
  rw [h36_108, h108_123, h123_136, h136_142, h142_156]

private theorem decDefault_156_280 (pid compId : Nat) (hp : DecHeap) :
    let hp0 := { hp with mutLists := #[], navMaps := #[], iters := #[], registries := #[],
                         rememberedVal := .ext .composerEmpty, changedFlag := false }
    let st0 := initDecJvmState
      [(0, .ext (.navigationState [] [])), (1, .null), (2, .ext (.paneFn pid)),
       (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 2)] hp0 {}
    let locs36 := setLocal (setLocal st0.locals 6 (.heapRef 0)) 1 (.heapRef 2)
    let hp36 := { hp0 with registries := #[[]], updatedRememberedVal := some (.heapRef 1) }
    let locs108 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs36
      8 (.ext (.navEntryValues []))) 9 (.i32 0)) 10 (.ext (.navEntryValues [])))
      11 (.ext (.mutListRef 0))) 12 (.i32 0)) 13 (.ext (.iterRef 0))
    let locs123 := setLocal (setLocal locs108 7 (.ext (.mutListRef 0))) 6 (.ext (.mutListRef 0))
    let locs142 := setLocal (setLocal locs123 7 (.ext (.backstackList []))) 10 (.ext (.composer compId))
    let locs156 := setLocal (setLocal (setLocal (setLocal locs142
      11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0)
    let hp123 := { hp36 with mutLists := #[[]], iters := #[[]], lastDecoratedCount := some 0 }
    ∃ endSt,
      Jvm.runJvmRes decoratedNavHooks 123 DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 156, stack := [.ext .composerEmpty, .ext .composerEmpty], locals := locs156,
          jvmHeap := decDefaultJhAfterDefault, heap := hp123 } =
        some (.ext (.mutListRef 1), endSt) ∧
      endSt.heap.mutLists[1]? = some [] ∧
      endSt.heap.lastDecoratedCount = some 0 ∧
      endSt.heap.updatedRememberedVal = some (.ext (.mutListRef 1)) := by
  intro hp0 st0 locs36 hp36 locs108 locs123 locs142 locs156 hp123
  let locs209 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs156
    15 (.i32 0)) 16 (.ext (.mutListRef 0))) 17 (.i32 0)) 18 (.i32 16))
    19 (.ext (.mutListRef 0))) 20 (.ext (.navMapRef 0))) 21 (.i32 0)) 22 (.ext (.iterRef 1))
  let hp209 := { hp123 with navMaps := #[[]], iters := #[[], []] }
  have h156_209 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 31) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 156, stack := [.ext .composerEmpty, .ext .composerEmpty], locals := locs156,
          jvmHeap := decDefaultJhAfterDefault, heap := hp123 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 209, stack := [], locals := locs209, jvmHeap := decDefaultJhAfterDefault, heap := hp209 } := fun _ => rfl
  let locs255 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs209
    27 (.ext (.navMapRef 0))) 16 (.ext (.backstackList []))) 17 (.i32 0))
    18 (.ext (.backstackList []))) 19 (.ext (.mutListRef 1))) 20 (.i32 0)) 21 (.ext (.iterRef 2))
  let hp255 := { hp209 with mutLists := #[[], []], iters := #[[], [], []] }
  have h209_255 : ∀ n,
      Jvm.runJvmRes decoratedNavHooks (n + 26) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 209, stack := [], locals := locs209, jvmHeap := decDefaultJhAfterDefault, heap := hp209 } =
      Jvm.runJvmRes decoratedNavHooks n DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 255, stack := [], locals := locs255, jvmHeap := decDefaultJhAfterDefault, heap := hp255 } := fun _ => rfl
  change ∃ endSt, Jvm.runJvmRes decoratedNavHooks ((66 + 26) + 31) _ _ = _ ∧ _
  rw [h156_209, h209_255]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Verifies `DecoratedNavEntriesKt.rememberDecoratedNavEntries` on the default `entryDecorators`
branch (`defaultMask = 2`, invoking both `SaveableStateHolder` and `RetainedValuesStore` decorators). -/
theorem decoratedNavEntries_remember_default_equiv (pid compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decoratedNavHooks 240 DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        (initDecJvmState
          [(0, .ext (.navigationState [] [])), (1, .null), (2, .ext (.paneFn pid)),
           (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 2)]
          { hp with mutLists := #[], navMaps := #[], iters := #[], registries := #[],
                    rememberedVal := .ext .composerEmpty, changedFlag := false } {}) =
        some (.ext (.mutListRef 1), endSt) ∧
      endSt.heap.mutLists[1]? = some [] ∧
      endSt.heap.lastDecoratedCount = some 0 ∧
      endSt.heap.updatedRememberedVal = some (.ext (.mutListRef 1)) := by
  have h1 := decDefault_0_36 pid compId 204 hp
  have h2 := decDefault_36_156 pid compId 123 hp
  obtain ⟨endSt, h3, hm, hc, hu⟩ := decDefault_156_280 pid compId hp
  exact ⟨endSt, (h1.trans h2).trans h3, hm, hc, hu⟩

/-- Verifies `DecoratedNavEntriesKt.rememberDecoratedNavEntries` returns the remembered list
directly on `remember(entryList, history)` cache hit. -/
theorem decoratedNavEntries_remember_hit_equiv (decId pid compId cachedListId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 200 DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        (initDecJvmState
          [(0, .ext (.navigationState [] [])), (1, .ext (.decoratorList decId)), (2, .ext (.paneFn pid)),
           (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 0)]
          { hp with mutLists := #[], navMaps := #[], iters := #[],
                    rememberedVal := .ext (.mutListRef cachedListId), updatedRememberedVal := none,
                    changedFlag := false } {}) =
        some (.ext (.mutListRef cachedListId), endSt) ∧
      endSt.heap.lastDecoratedCount = some 0 ∧
      endSt.heap.updatedRememberedVal = none := by
  let hp0 := { hp with mutLists := #[], navMaps := #[], iters := #[],
                       rememberedVal := .ext (.mutListRef cachedListId), updatedRememberedVal := none,
                       changedFlag := false }
  let st0 := initDecJvmState
    [(0, .ext (.navigationState [] [])), (1, .ext (.decoratorList decId)), (2, .ext (.paneFn pid)),
     (3, .ext (.composer compId)), (4, .i32 0), (5, .i32 0)] hp0 {}
  let locs108 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    8 (.ext (.navEntryValues []))) 9 (.i32 0)) 10 (.ext (.navEntryValues [])))
    11 (.ext (.mutListRef 0))) 12 (.i32 0)) 13 (.ext (.iterRef 0))
  let hp108 := { hp0 with mutLists := #[[]], iters := #[[]] }
  have h0_108 : ∀ f,
      Jvm.runJvmRes decBaseHooks (f + 47) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog st0 =
      Jvm.runJvmRes decBaseHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 108, stack := [], locals := locs108, jvmHeap := {}, heap := hp108 } := fun _ => rfl
  let locs123 := setLocal (setLocal locs108 7 (.ext (.mutListRef 0))) 6 (.ext (.mutListRef 0))
  let hp123 := { hp108 with lastDecoratedCount := some 0 }
  have h108_123 : ∀ f,
      Jvm.runJvmRes decBaseHooks (f + 15) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 108, stack := [], locals := locs108, jvmHeap := {}, heap := hp108 } =
      Jvm.runJvmRes decBaseHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 123, stack := [], locals := locs123, jvmHeap := {}, heap := hp123 } := fun _ => rfl
  let locs142 := setLocal (setLocal locs123 7 (.ext (.backstackList []))) 10 (.ext (.composer compId))
  have h123_136 : ∀ f,
      Jvm.runJvmRes decBaseHooks (f + 13) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 123, stack := [], locals := locs123, jvmHeap := {}, heap := hp123 } =
      Jvm.runJvmRes decBaseHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 136, stack := [], locals := locs142, jvmHeap := {}, heap := hp123 } := fun _ => rfl
  have h136_142 : ∀ f,
      Jvm.runJvmRes decBaseHooks (f + 6) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 136, stack := [], locals := locs142, jvmHeap := {}, heap := hp123 } =
      Jvm.runJvmRes decBaseHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 142, stack := [.bool false, .bool false], locals := locs142,
          jvmHeap := {}, heap := hp123 } := fun _ => rfl
  let locs156 := setLocal (setLocal (setLocal (setLocal locs142
    11 (.i32 0)) 12 (.i32 0)) 13 (.ext (.mutListRef cachedListId))) 14 (.i32 0)
  have h142_156 : ∀ f,
      Jvm.runJvmRes decBaseHooks (f + 14) DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 142, stack := [.bool false, .bool false], locals := locs142,
          jvmHeap := {}, heap := hp123 } =
      Jvm.runJvmRes decBaseHooks f DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog
        { pc := 156, stack := [.ext .composerEmpty, .ext (.mutListRef cachedListId)], locals := locs156,
          jvmHeap := {}, heap := hp123 } := fun _ => rfl
  change ∃ endSt, Jvm.runJvmRes decBaseHooks 200 DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog st0 = _ ∧ _
  rw [h0_108 153, h108_123 138, h123_136 125, h136_142 119, h142_156 105]
  exact ⟨_, rfl, rfl, rfl⟩

end Navigation.KotlinJvmVerification
