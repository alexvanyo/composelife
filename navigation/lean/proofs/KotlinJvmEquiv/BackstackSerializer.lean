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

import proofs.KotlinJvmEquiv.BackstackState

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel
open Jvm (setLocal)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

private def mkTwoNodeAddEntryHeap (idA idB valA valB : String)
    (remElems listElems : Array BsVal) (extraObjs : Array (Jvm.HeapObj BsExt) := #[]) :
    Jvm.JvmHeap BsExt :=
  { objects := #[
      .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
      .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
      .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
      .instance "java/util/Map" [("entries", .heapRef 2)],
      .objArray "java/lang/Object" remElems,
      .instance "java/util/Set" [("arr", .heapRef 4)],
      .objArray "java/lang/Object" listElems,
      .instance "java/util/List" [("arr", .heapRef 6)]
    ] ++ extraObjs }

private def mkTwoNodeAddEntryHeapSwapped (idA idB valA valB : String)
    (remElems listElems : Array BsVal) (extraObjs : Array (Jvm.HeapObj BsExt) := #[]) :
    Jvm.JvmHeap BsExt :=
  { objects := #[
      .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
      .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
      .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
      .instance "java/util/Map" [("entries", .heapRef 2)],
      .objArray "java/lang/Object" listElems,
      .instance "java/util/List" [("arr", .heapRef 4)],
      .objArray "java/lang/Object" #[.ext (.uuid idB), .ext (.uuid idA)],
      .instance "java/util/Set" [("arr", .heapRef 6)],
      .objArray "java/lang/Object" remElems,
      .instance "java/util/Set" [("arr", .heapRef 8)]
    ] ++ extraObjs }

/-- Symbolic helper for `BackstackMapSerializer$lambda$0$0$addEntry` on a 2-node chain (`root idA` -> `child idB`),
parameterized by `remArrAddr`/`listArrAddr` layout (works for both direct `addEntry` and `lambda$0`). -/
private theorem runJvmRes_addEntry_2node_root (depth fuel : Nat) (hf : 40 ≤ fuel)
    (idA idB valA _valB : String) (hne : (idB == idA) = false)
    (hBase : Jvm.JvmHeap BsExt) (remAddr listAddr : Nat)
    (hSet : getColl? hBase remAddr "java/util/Set" = some #[.ext (.uuid idB), .ext (.uuid idA)])
    (hMap : getMapEntries? hBase 3 = some #[(.ext (.uuid idB), .heapRef 1), (.ext (.uuid idA), .heapRef 0)])
    (hRoot : hBase.get? 0 = some (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)]))
    (hList : getColl? hBase listAddr "java/util/List" = some #[])
    (hRemSet : setColl (setColl ({ hBase with objects := hBase.objects.push (.instance surrCls [
        ("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]) })
        listAddr "java/util/List" #[.heapRef hBase.objects.size])
        remAddr "java/util/Set" #[.ext (.uuid idB)] =
      hEnd) :
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks depth 120) fuel
        BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        (initBsSt [(0, .heapRef remAddr), (1, .heapRef 3), (2, .heapRef listAddr),
          (3, .ext (.fn1 "conv")), (4, .ext (.uuid idA))] hBase) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = hEnd ∧
      endSt.heap = {} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  let hooks := mkBackstackStateHooks depth 120
  let st0 := initBsSt [(0, .heapRef remAddr), (1, .heapRef 3), (2, .heapRef listAddr),
    (3, .ext (.fn1 "conv")), (4, .ext (.uuid idA))] hBase
  have h0to2 : ∀ m, Jvm.runJvmRes hooks (m + 2) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 2, stack := [.ext (.uuid idA), .heapRef remAddr] } := fun _ => rfl
  have hStep2 : Jvm.stepInstr hooks
      (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
      { st0 with pc := 2, stack := [.ext (.uuid idA), .heapRef remAddr] } =
      .inl (some { st0 with pc := 3, stack := [.i32 1] }) := by
    have hraw : Jvm.stepInstr hooks
        (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
        { st0 with pc := 2, stack := [.ext (.uuid idA), .heapRef remAddr] } =
        match getColl? hBase remAddr "java/util/Set" with
        | some elems =>
          match bsListAnyEq? hBase elems.toList (.ext (.uuid idA)) with
          | some found => .inl (some { st0 with pc := 3, stack := [.i32 (if found then 1 else 0)] })
          | none => .inr none
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, hSet]
    simp [bsListAnyEq?, bsListAnyEqAux?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne]
  have h3to7 : ∀ m, Jvm.runJvmRes hooks (m + 3) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 3, stack := [.i32 1] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 7, stack := [.ext (.uuid idA), .heapRef 3] } := fun _ => by cases depth <;> rfl
  have hStep7 : Jvm.stepInstr hooks
      (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
      { st0 with pc := 7, stack := [.ext (.uuid idA), .heapRef 3] } =
      .inl (some { st0 with pc := 8, stack := [.heapRef 0] }) := by
    have hraw : Jvm.stepInstr hooks
        (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with pc := 7, stack := [.ext (.uuid idA), .heapRef 3] } =
        match getMapEntries? hBase 3 with
        | some entries =>
          match mapLookup? hBase entries (.ext (.uuid idA)) with
          | some (some v) => .inl (some { st0 with pc := 8, stack := [v] })
          | _ => .inr none
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, hMap]
    dsimp only
    rw [mapLookup_pair_snd_uuid hBase idB idA _ _ hne]
  let locs8 := setLocal st0.locals 5 (.heapRef 0)
  let hAfterSurr : Jvm.JvmHeap BsExt :=
    { hBase with objects := hBase.objects.push (.instance surrCls [
        ("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]) }
  have h8to10 : ∀ m, Jvm.runJvmRes hooks (m + 3) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 8, stack := [.heapRef 0] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 11, locals := locs8, stack := [.heapRef 0] } := by
    intro m
    have h8to9 : Jvm.runJvmRes hooks (m + 3) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 8, stack := [.heapRef 0] } =
        Jvm.runJvmRes hooks (m + 2) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
          { st0 with pc := 9, stack := [.heapRef 0] } := by
      rw [Jvm.runJvmRes_nonbranch hooks (m + 2) _ _ _ rfl rfl]
      have hcc : Jvm.stepInstr hooks (.checkcast entryCls) { st0 with pc := 8, stack := [.heapRef 0] } =
          .inl (some { st0 with pc := 9, stack := [.heapRef 0] }) := by
        have hraw : Jvm.evalCheckCast hooks hBase entryCls (.heapRef 0) = some (.heapRef 0) := by
          unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
          dsimp only
          rw [hRoot]
          cases depth <;> rfl
        unfold Jvm.stepInstr
        dsimp only [st0, initBsSt, Jvm.initJvmState]
        rw [hraw]
      rw [hcc]
    rw [h8to9]; rfl
  have hStep11 : Jvm.stepInstr hooks
      (.invokevirtual entryCls "getPrevious" "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;")
      { st0 with pc := 11, locals := locs8, stack := [.heapRef 0] } =
      .inl (some { st0 with pc := 12, locals := locs8, stack := [.null] }) := by
    have hraw : Jvm.stepInstr hooks
        (.invokevirtual entryCls "getPrevious" "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;")
        { st0 with pc := 11, locals := locs8, stack := [.heapRef 0] } =
        match bsHeapGetField? hBase 0 entryCls "previous" with
        | some v => .inl (some { st0 with pc := 12, locals := locs8, stack := [v] })
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, bsHeapGetField?, hRoot]; rfl
  have h12to33 : ∀ m, Jvm.runJvmRes hooks (m + 8) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 12, locals := locs8, stack := [.null] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with
          pc := 33
          locals := locs8
          stack := [.heapRef 0, .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr]
          jvmHeap := { hBase with objects := hBase.objects.push (.instance surrCls []) } } := fun _ => by cases depth <;> rfl
  have hGet0Push : ({ hBase with objects := hBase.objects.push (.instance surrCls []) }).get? 0 =
      some (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)]) := by
    have hlt : 0 < hBase.objects.size := by
      cases hsz : hBase.objects.size with
      | zero =>
        simp [Jvm.JvmHeap.get?, hsz] at hRoot
      | succ n => omega
    unfold Jvm.JvmHeap.get? at hRoot ⊢
    rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
    exact hRoot
  let hPush := ({ hBase with objects := hBase.objects.push (.instance surrCls []) })
  have hStep33 : Jvm.stepInstr hooks (.invokevirtual entryCls "getId" "()Lkotlin/uuid/Uuid;")
      { st0 with pc := 33, locals := locs8, stack := [.heapRef 0, .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      .inl (some { st0 with pc := 34, locals := locs8, stack := [.ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush }) := by
    have hraw : Jvm.stepInstr hooks (.invokevirtual entryCls "getId" "()Lkotlin/uuid/Uuid;")
        { st0 with pc := 33, locals := locs8, stack := [.heapRef 0, .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
        match bsHeapGetField? hPush 0 entryCls "id" with
        | some v => .inl (some { st0 with pc := 34, locals := locs8, stack := [v, .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush })
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, bsHeapGetField?, hGet0Push]; rfl
  have hStep35 : Jvm.stepInstr hooks (.invokevirtual entryCls "getPrevious" "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;")
      { st0 with pc := 35, locals := locs8, stack := [.heapRef 0, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      .inl (some { st0 with pc := 36, locals := locs8, stack := [.null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush }) := by
    have hraw : Jvm.stepInstr hooks (.invokevirtual entryCls "getPrevious" "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;")
        { st0 with pc := 35, locals := locs8, stack := [.heapRef 0, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
        match bsHeapGetField? hPush 0 entryCls "previous" with
        | some v => .inl (some { st0 with pc := 36, locals := locs8, stack := [v, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush })
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, bsHeapGetField?, hGet0Push]; rfl
  have hStep44 : Jvm.stepInstr hooks (.invokevirtual entryCls "getValue" "()Ljava/lang/Object;")
      { st0 with pc := 44, locals := locs8, stack := [.heapRef 0, .ext (.fn1 "conv"), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      .inl (some { st0 with pc := 45, locals := locs8, stack := [.str valA, .ext (.fn1 "conv"), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush }) := by
    have hraw : Jvm.stepInstr hooks (.invokevirtual entryCls "getValue" "()Ljava/lang/Object;")
        { st0 with pc := 44, locals := locs8, stack := [.heapRef 0, .ext (.fn1 "conv"), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
        match bsHeapGetField? hPush 0 entryCls "value" with
        | some v => .inl (some { st0 with pc := 45, locals := locs8, stack := [v, .ext (.fn1 "conv"), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush })
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, bsHeapGetField?, hGet0Push]; rfl
  have hStep46 : Jvm.stepInstr hooks
      (.invokespecial surrCls "<init>" "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V")
      { st0 with pc := 46, locals := locs8, stack := [.ext (.surrogate valA), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      .inl (some { st0 with pc := 47, locals := locs8, stack := [.heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hAfterSurr }) := by
    have hgetLast : hPush.get? hBase.objects.size = some (.instance surrCls []) := by
      simp [hPush, Jvm.JvmHeap.get?]
    have hsetPush' : ∀ o1 o2, bsSetHeapAt { hBase with objects := hBase.objects.push o1 } hBase.objects.size o2 =
        { hBase with objects := hBase.objects.push o2 } := by
      intro o1 o2
      cases hBase with
      | mk objs st =>
        simp only [bsSetHeapAt, Array.push, Array.size]
        congr 1
        simp [List.set_append_right]
    have hsetPush : ∀ obj, bsSetHeapAt hPush hBase.objects.size obj =
        { hBase with objects := hBase.objects.push obj } :=
      fun obj => hsetPush' (.instance surrCls []) obj
    have hgetPush' : ∀ o, ({ hBase with objects := hBase.objects.push o } : Jvm.JvmHeap BsExt).get? hBase.objects.size = some o := by
      intro o; simp [Jvm.JvmHeap.get?]
    have h1 : bsHeapSetField? hPush hBase.objects.size surrCls "id" (.ext (.uuid idA)) =
        some { hBase with objects := hBase.objects.push (.instance surrCls [("id", .ext (.uuid idA))]) } := by
      unfold bsHeapSetField?; rw [hgetLast]; dsimp only [Jvm.HeapObj.setField]
      rw [show (surrCls == surrCls || bsIsSubtype surrCls surrCls) = true from rfl]
      simp [hsetPush]
    have h2 : bsHeapSetField? { hBase with objects := hBase.objects.push (.instance surrCls [("id", .ext (.uuid idA))]) }
        hBase.objects.size surrCls "previousId" .null =
        some { hBase with objects := hBase.objects.push (.instance surrCls [("previousId", .null), ("id", .ext (.uuid idA))]) } := by
      unfold bsHeapSetField?; rw [hgetPush']; dsimp only [Jvm.HeapObj.setField]
      rw [show (surrCls == surrCls || bsIsSubtype surrCls surrCls) = true from rfl]
      simp [hsetPush']
    have h3 : bsHeapSetField? { hBase with objects := hBase.objects.push (.instance surrCls [("previousId", .null), ("id", .ext (.uuid idA))]) }
        hBase.objects.size surrCls "surrogate" (.ext (.surrogate valA)) = some hAfterSurr := by
      unfold bsHeapSetField?; rw [hgetPush']; dsimp only [Jvm.HeapObj.setField]
      rw [show (surrCls == surrCls || bsIsSubtype surrCls surrCls) = true from rfl]
      simp [hsetPush', hAfterSurr]
    have hraw : Jvm.stepInstr hooks
        (.invokespecial surrCls "<init>" "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V")
        { st0 with pc := 46, locals := locs8, stack := [.ext (.surrogate valA), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
        match bsHeapSetField? hPush hBase.objects.size surrCls "id" (.ext (.uuid idA)) with
        | some ha =>
          match bsHeapSetField? ha hBase.objects.size surrCls "previousId" .null with
          | some hb =>
            match bsHeapSetField? hb hBase.objects.size surrCls "surrogate" (.ext (.surrogate valA)) with
            | some hc => .inl (some { st0 with pc := 47, locals := locs8, stack := [.heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hc })
            | none => .inr none
          | none => .inr none
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  have hGetPushLt : ∀ (a : Nat) (v : Jvm.HeapObj BsExt), hBase.get? a = some v → hAfterSurr.get? a = some v := by
    intro a v hv
    have hlt : a < hBase.objects.size :=
      match Nat.lt_or_ge a hBase.objects.size with
      | .inl h => h
      | .inr hge => by
        have hnone : hBase.objects[a]? = none := Array.getElem?_eq_none hge
        simp [Jvm.JvmHeap.get?, hnone] at hv
    dsimp only [hAfterSurr]
    unfold Jvm.JvmHeap.get? at hv ⊢
    rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
    exact hv
  have hListAfterSurr : getColl? hAfterSurr listAddr "java/util/List" = some #[] := by
    unfold getColl? bsHeapGetField? at hList ⊢
    cases hg : hBase.get? listAddr with
    | none => simp [hg] at hList
    | some obj =>
      rw [hGetPushLt listAddr obj hg]
      dsimp only
      simp [hg] at hList
      cases hfld : obj.getField? bsIsSubtype "java/util/List" "arr" with
      | none => simp [hfld] at hList
      | some v =>
        simp [hfld] at hList
        cases v with
        | heapRef arrAddr =>
          simp at hList
          dsimp only
          cases ha : hBase.get? arrAddr with
          | none => simp [ha] at hList
          | some aobj =>
            rw [hGetPushLt arrAddr aobj ha]
            simpa [ha] using hList
        | _ => simp at hList
  let hAfterAdd := setColl hAfterSurr listAddr "java/util/List" #[.heapRef hBase.objects.size]
  have hStep47 : Jvm.stepInstr hooks
      (.invokeinterface "java/util/List" "add" "(Ljava/lang/Object;)Z")
      { st0 with pc := 47, locals := locs8, stack := [.heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hAfterSurr } =
      .inl (some { st0 with pc := 48, locals := locs8, stack := [.i32 1], jvmHeap := hAfterAdd }) := by
    have hraw : Jvm.stepInstr hooks
        (.invokeinterface "java/util/List" "add" "(Ljava/lang/Object;)Z")
        { st0 with pc := 47, locals := locs8, stack := [.heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hAfterSurr } =
        match getColl? hAfterSurr listAddr "java/util/List" with
        | some elems =>
          .inl (some { st0 with pc := 48, locals := locs8, stack := [.i32 1], jvmHeap := setColl hAfterSurr listAddr "java/util/List" (Array.mk (elems.toList ++ [.heapRef hBase.objects.size])) })
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, hListAfterSurr]; rfl
  have hSetAfterAdd : getColl? hAfterAdd remAddr "java/util/Set" = some #[.ext (.uuid idB), .ext (.uuid idA)] := by
    -- `hAfterAdd` only modifies `listAddr`'s backing array, which is distinct from `remAddr` (a `java/util/Set` vs `java/util/List`).
    have hSetAfterSurr : getColl? hAfterSurr remAddr "java/util/Set" = some #[.ext (.uuid idB), .ext (.uuid idA)] := by
      unfold getColl? bsHeapGetField? at hSet ⊢
      cases hg : hBase.get? remAddr with
      | none => simp [hg] at hSet
      | some obj =>
        rw [hGetPushLt remAddr obj hg]
        dsimp only
        simp [hg] at hSet
        cases hfld : obj.getField? bsIsSubtype "java/util/Set" "arr" with
        | none => simp [hfld] at hSet
        | some v =>
          simp [hfld] at hSet
          cases v with
          | heapRef arrAddr =>
            simp at hSet
            dsimp only
            cases ha : hBase.get? arrAddr with
            | none => simp [ha] at hSet
            | some aobj =>
              rw [hGetPushLt arrAddr aobj ha]
              simpa [ha] using hSet
          | _ => simp at hSet
    -- Extract the list's array addr and prove it differs from remAddr and remAddr's array addr.
    unfold hAfterAdd setColl
    cases hl : bsHeapGetField? hAfterSurr listAddr "java/util/List" "arr" with
    | none => exact hSetAfterSurr
    | some v =>
      cases v with
      | heapRef lArr =>
        unfold getColl? bsHeapGetField? at hSetAfterSurr hListAfterSurr ⊢
        simp [bsHeapGetField?] at hl
        cases hr : hAfterSurr.get? remAddr with
        | none => simp [hr] at hSetAfterSurr
        | some rObj =>
          simp [hr] at hSetAfterSurr
          cases hrf : rObj.getField? bsIsSubtype "java/util/Set" "arr" with
          | none => simp [hrf] at hSetAfterSurr
          | some rv =>
            simp [hrf] at hSetAfterSurr
            cases rv with
            | heapRef rArr =>
              simp at hSetAfterSurr
              cases hra : hAfterSurr.get? rArr with
              | none => simp [hra] at hSetAfterSurr
              | some rArrObj =>
                simp [hra] at hSetAfterSurr
                cases rArrObj with
                | objArray _ rElems =>
                  simp at hSetAfterSurr
                  subst hSetAfterSurr
                  have hneRem : remAddr ≠ lArr := by
                    intro heq; subst heq
                    rw [hl] at hListAfterSurr
                    dsimp only at hListAfterSurr
                    rw [hr] at hListAfterSurr
                    cases rObj with
                    | objArray _ _ => simp [Jvm.HeapObj.getField?] at hrf
                    | _ => simp at hListAfterSurr
                  have hneArr : rArr ≠ lArr := by
                    intro heq; subst heq
                    rw [hl] at hListAfterSurr
                    dsimp only at hListAfterSurr
                    rw [hra] at hListAfterSurr
                    simp at hListAfterSurr
                  have hGetSet : ∀ a, a ≠ lArr → (bsSetHeapAt hAfterSurr lArr (.objArray "java/lang/Object" #[.heapRef hBase.objects.size])).get? a = hAfterSurr.get? a := by
                    intro a hneA
                    simp [bsSetHeapAt, Jvm.JvmHeap.get?, List.getElem?_set_ne (Ne.symm hneA)]
                  dsimp only
                  rw [hGetSet remAddr hneRem, hr]
                  dsimp only
                  rw [hrf]
                  dsimp only
                  rw [hGetSet rArr hneArr, hra]
                | _ => simp at hSetAfterSurr
            | _ => simp at hSetAfterSurr
      | _ => exact hSetAfterSurr
  have hStep51 : Jvm.stepInstr hooks
      (.invokeinterface "java/util/Set" "remove" "(Ljava/lang/Object;)Z")
      { st0 with pc := 51, locals := locs8, stack := [.ext (.uuid idA), .heapRef remAddr], jvmHeap := hAfterAdd } =
      .inl (some { st0 with pc := 52, locals := locs8, stack := [.i32 1], jvmHeap := hEnd }) := by
    have hraw : Jvm.stepInstr hooks
        (.invokeinterface "java/util/Set" "remove" "(Ljava/lang/Object;)Z")
        { st0 with pc := 51, locals := locs8, stack := [.ext (.uuid idA), .heapRef remAddr], jvmHeap := hAfterAdd } =
        match getColl? hAfterAdd remAddr "java/util/Set" with
        | some elems =>
          match bsListAnyEq? hAfterAdd elems.toList (.ext (.uuid idA)),
                bsListFilterNeq? hAfterAdd elems.toList (.ext (.uuid idA)) with
          | some present, some filtered =>
            .inl (some { st0 with pc := 52, locals := locs8, stack := [.i32 (if present then 1 else 0)], jvmHeap := setColl hAfterAdd remAddr "java/util/Set" (Array.mk filtered) })
          | _, _ => .inr none
        | none => .inr none := by cases depth <;> rfl
    rw [hraw, hSetAfterAdd]
    simp [bsListAnyEq?, bsListAnyEqAux?, bsListFilterNeq?, bsListFilterNeqAux?,
      Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne, hAfterAdd, hAfterSurr, hRemSet]
  rw [h0to2 (k + 38),
      Jvm.runJvmRes_nonbranch hooks (k + 37) _ _ _ rfl rfl, hStep2]
  dsimp only
  rw [h3to7 (k + 34),
      Jvm.runJvmRes_nonbranch hooks (k + 33) _ _ _ rfl rfl, hStep7]
  dsimp only
  rw [h8to10 (k + 30),
      Jvm.runJvmRes_nonbranch hooks (k + 29) _ _ _ rfl rfl, hStep11]
  dsimp only
  rw [h12to33 (k + 21),
      Jvm.runJvmRes_nonbranch hooks (k + 20) _ _ _ rfl rfl, hStep33]
  dsimp only
  have h34to35 : ∀ m, Jvm.runJvmRes hooks (m + 1) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 34, locals := locs8, stack := [.ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 35, locals := locs8, stack := [.heapRef 0, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } := fun _ => rfl
  rw [h34to35 (k + 19), Jvm.runJvmRes_nonbranch hooks (k + 18) _ _ _ rfl rfl, hStep35]
  dsimp only
  have h36to44 : ∀ m, Jvm.runJvmRes hooks (m + 6) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 36, locals := locs8, stack := [.null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 44, locals := locs8, stack := [.heapRef 0, .ext (.fn1 "conv"), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } := fun _ => rfl
  rw [h36to44 (k + 12), Jvm.runJvmRes_nonbranch hooks (k + 11) _ _ _ rfl rfl, hStep44]
  dsimp only
  have h45to46 : ∀ m, Jvm.runJvmRes hooks (m + 1) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 45, locals := locs8, stack := [.str valA, .ext (.fn1 "conv"), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 46, locals := locs8, stack := [.ext (.surrogate valA), .null, .ext (.uuid idA), .heapRef hBase.objects.size, .heapRef hBase.objects.size, .heapRef listAddr], jvmHeap := hPush } :=
    fun _ => by cases depth <;> rfl
  rw [h45to46 (k + 10), Jvm.runJvmRes_nonbranch hooks (k + 9) _ _ _ rfl rfl, hStep46]
  dsimp only
  rw [Jvm.runJvmRes_nonbranch hooks (k + 8) _ _ _ rfl rfl, hStep47]
  dsimp only
  have h48to51 : ∀ m, Jvm.runJvmRes hooks (m + 3) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 48, locals := locs8, stack := [.i32 1], jvmHeap := hAfterAdd } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 51, locals := locs8, stack := [.ext (.uuid idA), .heapRef remAddr], jvmHeap := hAfterAdd } := fun _ => rfl
  rw [h48to51 (k + 5), Jvm.runJvmRes_nonbranch hooks (k + 4) _ _ _ rfl rfl, hStep51]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Symbolic helper for `BackstackMapSerializer$lambda$0$0$addEntry` starting from child `idB`
on an unswapped 2-node chain heap (`remAddr = 5, listAddr = 7`), recursively invoking lifted `addEntry` on `idA`. -/
private theorem runJvmRes_addEntry_2node_child_false (depth fuel : Nat) (hf : 60 ≤ fuel)
    (idA idB valA valB : String) (hne : (idB == idA) = false) :
    let h0 := mkTwoNodeAddEntryHeap idA idB valA valB #[.ext (.uuid idB), .ext (.uuid idA)] #[]
    let surr0 := .instance surrCls [("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]
    let surr1 := .instance surrCls [("surrogate", .ext (.surrogate valB)), ("previousId", .ext (.uuid idA)), ("id", .ext (.uuid idB))]
    let hFinal := mkTwoNodeAddEntryHeap idA idB valA valB #[] #[.heapRef 8, .heapRef 9] #[surr0, surr1]
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (depth + 1) 120) fuel
        BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        (initBsSt [(0, .heapRef 5), (1, .heapRef 3), (2, .heapRef 7),
          (3, .ext (.fn1 "conv")), (4, .ext (.uuid idB))] h0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = hFinal ∧
      endSt.heap = {} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  let hooks := mkBackstackStateHooks (depth + 1) 120
  let surr0 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]
  let surr1 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valB)), ("previousId", .ext (.uuid idA)), ("id", .ext (.uuid idB))]
  let h0 := mkTwoNodeAddEntryHeap idA idB valA valB #[.ext (.uuid idB), .ext (.uuid idA)] #[]
  let hMid := mkTwoNodeAddEntryHeap idA idB valA valB #[.ext (.uuid idB)] #[.heapRef 8] #[surr0]
  let hFinal := mkTwoNodeAddEntryHeap idA idB valA valB #[] #[.heapRef 8, .heapRef 9] #[surr0, surr1]
  let st0 := initBsSt [(0, .heapRef 5), (1, .heapRef 3), (2, .heapRef 7), (3, .ext (.fn1 "conv")), (4, .ext (.uuid idB))] h0
  have h0to2 : ∀ m, Jvm.runJvmRes hooks (m + 2) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 2, stack := [.ext (.uuid idB), .heapRef 5] } := fun _ => rfl
  have hStep2 : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
      { st0 with pc := 2, stack := [.ext (.uuid idB), .heapRef 5] } =
      .inl (some { st0 with pc := 3, stack := [.i32 1] }) := by
    have hraw : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
        { st0 with pc := 2, stack := [.ext (.uuid idB), .heapRef 5] } =
        match bsListAnyEq? h0 [.ext (.uuid idB), .ext (.uuid idA)] (.ext (.uuid idB)) with
        | some found => .inl (some { st0 with pc := 3, stack := [.i32 (if found then 1 else 0)] })
        | none => .inr none := rfl
    rw [hraw]; simp [bsListAnyEq?, bsListAnyEqAux?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled]
  have h3to7 : ∀ m, Jvm.runJvmRes hooks (m + 3) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 3, stack := [.i32 1] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 7, stack := [.ext (.uuid idB), .heapRef 3] } := fun _ => rfl
  have hStep7 : Jvm.stepInstr hooks (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
      { st0 with pc := 7, stack := [.ext (.uuid idB), .heapRef 3] } =
      .inl (some { st0 with pc := 8, stack := [.heapRef 1] }) := by
    have hraw : Jvm.stepInstr hooks (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with pc := 7, stack := [.ext (.uuid idB), .heapRef 3] } =
        match mapLookup? h0 #[(.ext (.uuid idB), .heapRef 1), (.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idB)) with
        | some (some v) => .inl (some { st0 with pc := 8, stack := [v] })
        | _ => .inr none := rfl
    rw [hraw, mapLookup_pair_fst_uuid]
  let locs24 := setLocal (setLocal (setLocal st0.locals 5 (.heapRef 1)) 6 (.ext (.uuid idA))) 7 (.i32 0)
  have h8to25 : ∀ m, Jvm.runJvmRes hooks (m + 17) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 8, stack := [.heapRef 1] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 25, locals := locs24, stack := [.ext (.uuid idA), .ext (.fn1 "conv"), .heapRef 7, .heapRef 3, .heapRef 5] } := fun _ => rfl
  obtain ⟨endRec, hRec, hRecHeap, hRecAux⟩ :=
    runJvmRes_addEntry_2node_root depth 120 (by omega) idA idB valA valB hne h0 5 7 rfl rfl rfl rfl rfl
  have hStep25 : Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
        "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V")
      { st0 with pc := 25, locals := locs24, stack := [.ext (.uuid idA), .ext (.fn1 "conv"), .heapRef 7, .heapRef 3, .heapRef 5] } =
      .inl (some { st0 with pc := 26, locals := locs24, stack := [], jvmHeap := hMid }) := by
    have h := stepInstr_mkBackstackStateHooks_resolved depth 120
      { st0 with pc := 25, locals := locs24, stack := [.ext (.uuid idA), .ext (.fn1 "conv"), .heapRef 7, .heapRef 3, .heapRef 5] }
      "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
      "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V"
      BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog 5 true rfl rfl (Nat.le_refl 5) _ .unit endRec hRec
    rw [hRecHeap, hRecAux] at h
    exact h
  let hMidPush : Jvm.JvmHeap BsExt := { hMid with objects := hMid.objects.push (.instance surrCls []) }
  have h26to42 : ∀ m, Jvm.runJvmRes hooks (m + 12) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 26, locals := locs24, stack := [], jvmHeap := hMid } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 42, locals := locs24, stack := [.ext (.uuid idA), .ext (.uuid idB), .heapRef 9, .heapRef 9, .heapRef 7], jvmHeap := hMidPush } := fun _ => rfl
  let hMid2 := mkTwoNodeAddEntryHeap idA idB valA valB #[.ext (.uuid idB)] #[.heapRef 8, .heapRef 9] #[surr0, surr1]
  have h42to51 : ∀ m, Jvm.runJvmRes hooks (m + 9) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 42, locals := locs24, stack := [.ext (.uuid idA), .ext (.uuid idB), .heapRef 9, .heapRef 9, .heapRef 7], jvmHeap := hMidPush } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 51, locals := locs24, stack := [.ext (.uuid idB), .heapRef 5], jvmHeap := hMid2 } := fun _ => rfl
  have hStep51 : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "remove" "(Ljava/lang/Object;)Z")
      { st0 with pc := 51, locals := locs24, stack := [.ext (.uuid idB), .heapRef 5], jvmHeap := hMid2 } =
      .inl (some { st0 with pc := 52, locals := locs24, stack := [.i32 1], jvmHeap := hFinal }) := by
    have hraw : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "remove" "(Ljava/lang/Object;)Z")
        { st0 with pc := 51, locals := locs24, stack := [.ext (.uuid idB), .heapRef 5], jvmHeap := hMid2 } =
        match bsListAnyEq? hMid2 [.ext (.uuid idB)] (.ext (.uuid idB)),
              bsListFilterNeq? hMid2 [.ext (.uuid idB)] (.ext (.uuid idB)) with
        | some present, some filtered =>
          .inl (some { st0 with pc := 52, locals := locs24, stack := [.i32 (if present then 1 else 0)], jvmHeap := setColl hMid2 5 "java/util/Set" (Array.mk filtered) })
        | _, _ => .inr none := rfl
    rw [hraw]
    simp [bsListAnyEq?, bsListAnyEqAux?, bsListFilterNeq?, bsListFilterNeqAux?,
      Jvm.JvmVal.equalsModeled, bsExtEqualsModeled]
    rfl
  dsimp only
  change ∃ endSt, Jvm.runJvmRes hooks (k + 60) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      some (.unit, endSt) ∧ endSt.jvmHeap = hFinal ∧ endSt.heap = {}
  rw [show (k + 60 : Nat) = (k + 58) + 2 by omega, h0to2 (k + 58),
      Jvm.runJvmRes_nonbranch hooks (k + 57) _ _ _ rfl rfl, hStep2]
  dsimp only
  rw [h3to7 (k + 54),
      Jvm.runJvmRes_nonbranch hooks (k + 53) _ _ _ rfl rfl, hStep7]
  dsimp only
  rw [h8to25 (k + 36),
      Jvm.runJvmRes_nonbranch hooks (k + 35) _ _ _ rfl rfl, hStep25]
  dsimp only
  rw [h26to42 (k + 23), h42to51 (k + 14),
      Jvm.runJvmRes_nonbranch hooks (k + 13) _ _ _ rfl rfl, hStep51]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Symbolic helper for `BackstackMapSerializer$lambda$0$0$addEntry` starting from child `idB`
on a swapped 2-node chain heap (`remAddr = 9, listAddr = 5`), recursively invoking lifted `addEntry` on `idA`. -/
private theorem runJvmRes_addEntry_2node_child_true (depth fuel : Nat) (hf : 60 ≤ fuel)
    (idA idB valA valB : String) (hne : (idB == idA) = false) :
    let h0 := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[.ext (.uuid idB), .ext (.uuid idA)] #[]
    let surr0 := .instance surrCls [("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]
    let surr1 := .instance surrCls [("surrogate", .ext (.surrogate valB)), ("previousId", .ext (.uuid idA)), ("id", .ext (.uuid idB))]
    let hFinal := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[] #[.heapRef 10, .heapRef 11] #[surr0, surr1]
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (depth + 1) 120) fuel
        BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        (initBsSt [(0, .heapRef 9), (1, .heapRef 3), (2, .heapRef 5),
          (3, .ext (.fn1 "conv")), (4, .ext (.uuid idB))] h0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = hFinal ∧
      endSt.heap = {} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  let hooks := mkBackstackStateHooks (depth + 1) 120
  let surr0 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]
  let surr1 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valB)), ("previousId", .ext (.uuid idA)), ("id", .ext (.uuid idB))]
  let h0 := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[.ext (.uuid idB), .ext (.uuid idA)] #[]
  let hMid := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[.ext (.uuid idB)] #[.heapRef 10] #[surr0]
  let hFinal := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[] #[.heapRef 10, .heapRef 11] #[surr0, surr1]
  let st0 := initBsSt [(0, .heapRef 9), (1, .heapRef 3), (2, .heapRef 5), (3, .ext (.fn1 "conv")), (4, .ext (.uuid idB))] h0
  have h0to2 : ∀ m, Jvm.runJvmRes hooks (m + 2) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 2, stack := [.ext (.uuid idB), .heapRef 9] } := fun _ => rfl
  have hStep2 : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
      { st0 with pc := 2, stack := [.ext (.uuid idB), .heapRef 9] } =
      .inl (some { st0 with pc := 3, stack := [.i32 1] }) := by
    have hraw : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
        { st0 with pc := 2, stack := [.ext (.uuid idB), .heapRef 9] } =
        match bsListAnyEq? h0 [.ext (.uuid idB), .ext (.uuid idA)] (.ext (.uuid idB)) with
        | some found => .inl (some { st0 with pc := 3, stack := [.i32 (if found then 1 else 0)] })
        | none => .inr none := rfl
    rw [hraw]; simp [bsListAnyEq?, bsListAnyEqAux?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled]
  have h3to7 : ∀ m, Jvm.runJvmRes hooks (m + 3) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 3, stack := [.i32 1] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 7, stack := [.ext (.uuid idB), .heapRef 3] } := fun _ => rfl
  have hStep7 : Jvm.stepInstr hooks (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
      { st0 with pc := 7, stack := [.ext (.uuid idB), .heapRef 3] } =
      .inl (some { st0 with pc := 8, stack := [.heapRef 1] }) := by
    have hraw : Jvm.stepInstr hooks (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with pc := 7, stack := [.ext (.uuid idB), .heapRef 3] } =
        match mapLookup? h0 #[(.ext (.uuid idB), .heapRef 1), (.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idB)) with
        | some (some v) => .inl (some { st0 with pc := 8, stack := [v] })
        | _ => .inr none := rfl
    rw [hraw, mapLookup_pair_fst_uuid]
  let locs24 := setLocal (setLocal (setLocal st0.locals 5 (.heapRef 1)) 6 (.ext (.uuid idA))) 7 (.i32 0)
  have h8to25 : ∀ m, Jvm.runJvmRes hooks (m + 17) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 8, stack := [.heapRef 1] } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 25, locals := locs24, stack := [.ext (.uuid idA), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9] } := fun _ => rfl
  obtain ⟨endRec, hRec, hRecHeap, hRecAux⟩ :=
    runJvmRes_addEntry_2node_root depth 120 (by omega) idA idB valA valB hne h0 9 5 rfl rfl rfl rfl rfl
  have hStep25 : Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
        "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V")
      { st0 with pc := 25, locals := locs24, stack := [.ext (.uuid idA), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9] } =
      .inl (some { st0 with pc := 26, locals := locs24, stack := [], jvmHeap := hMid }) := by
    have h := stepInstr_mkBackstackStateHooks_resolved depth 120
      { st0 with pc := 25, locals := locs24, stack := [.ext (.uuid idA), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9] }
      "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
      "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V"
      BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog 5 true rfl rfl (Nat.le_refl 5) _ .unit endRec hRec
    rw [hRecHeap, hRecAux] at h
    exact h
  let hMidPush : Jvm.JvmHeap BsExt := { hMid with objects := hMid.objects.push (.instance surrCls []) }
  have h26to42 : ∀ m, Jvm.runJvmRes hooks (m + 12) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 26, locals := locs24, stack := [], jvmHeap := hMid } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 42, locals := locs24, stack := [.ext (.uuid idA), .ext (.uuid idB), .heapRef 11, .heapRef 11, .heapRef 5], jvmHeap := hMidPush } := fun _ => rfl
  let hMid2 := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[.ext (.uuid idB)] #[.heapRef 10, .heapRef 11] #[surr0, surr1]
  have h42to51 : ∀ m, Jvm.runJvmRes hooks (m + 9) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
      { st0 with pc := 42, locals := locs24, stack := [.ext (.uuid idA), .ext (.uuid idB), .heapRef 11, .heapRef 11, .heapRef 5], jvmHeap := hMidPush } =
      Jvm.runJvmRes hooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 51, locals := locs24, stack := [.ext (.uuid idB), .heapRef 9], jvmHeap := hMid2 } := fun _ => rfl
  have hStep51 : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "remove" "(Ljava/lang/Object;)Z")
      { st0 with pc := 51, locals := locs24, stack := [.ext (.uuid idB), .heapRef 9], jvmHeap := hMid2 } =
      .inl (some { st0 with pc := 52, locals := locs24, stack := [.i32 1], jvmHeap := hFinal }) := by
    have hraw : Jvm.stepInstr hooks (.invokeinterface "java/util/Set" "remove" "(Ljava/lang/Object;)Z")
        { st0 with pc := 51, locals := locs24, stack := [.ext (.uuid idB), .heapRef 9], jvmHeap := hMid2 } =
        match bsListAnyEq? hMid2 [.ext (.uuid idB)] (.ext (.uuid idB)),
              bsListFilterNeq? hMid2 [.ext (.uuid idB)] (.ext (.uuid idB)) with
        | some present, some filtered =>
          .inl (some { st0 with pc := 52, locals := locs24, stack := [.i32 (if present then 1 else 0)], jvmHeap := setColl hMid2 9 "java/util/Set" (Array.mk filtered) })
        | _, _ => .inr none := rfl
    rw [hraw]
    simp [bsListAnyEq?, bsListAnyEqAux?, bsListFilterNeq?, bsListFilterNeqAux?,
      Jvm.JvmVal.equalsModeled, bsExtEqualsModeled]
    rfl
  dsimp only
  change ∃ endSt, Jvm.runJvmRes hooks (k + 60) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      some (.unit, endSt) ∧ endSt.jvmHeap = hFinal ∧ endSt.heap = {}
  rw [show (k + 60 : Nat) = (k + 58) + 2 by omega, h0to2 (k + 58),
      Jvm.runJvmRes_nonbranch hooks (k + 57) _ _ _ rfl rfl, hStep2]
  dsimp only
  rw [h3to7 (k + 54),
      Jvm.runJvmRes_nonbranch hooks (k + 53) _ _ _ rfl rfl, hStep7]
  dsimp only
  rw [h8to25 (k + 36),
      Jvm.runJvmRes_nonbranch hooks (k + 35) _ _ _ rfl rfl, hStep25]
  dsimp only
  rw [h26to42 (k + 23), h42to51 (k + 14),
      Jvm.runJvmRes_nonbranch hooks (k + 13) _ _ _ rfl rfl, hStep51]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Verifies recursive parent-before-child execution of `BackstackMapSerializer$lambda$0$0$addEntry`
symbolically over arbitrary distinct UUIDs `idA`, `idB` and values `valA`, `valB` on a 2-node chain
(`root idA` -> `child idB`), starting from child `idB`: proves `addEntry` recursively invokes its
own lifted bytecode on `idA` first and emits `[surrogate(idA, prev=null), surrogate(idB, prev=idA)]`. -/
theorem backstackMapSerializer_addEntry_chain_equiv (idA idB valA valB : String)
    (hne : (idB == idA) = false) :
    let (eRoot, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
    let (eChild, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef eRoot), ("value", .str valB)])
    let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idB), .heapRef eChild), (.ext (.uuid idA), .heapRef eRoot)]
    let (remAddr, h3) := allocColl h2 "java/util/Set" #[.ext (.uuid idB), .ext (.uuid idA)]
    let (listAddr, h4) := allocColl h3 "java/util/List" #[]
    ∃ endSt s0 s1,
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        (initBsSt [(0, .heapRef remAddr), (1, .heapRef mAddr), (2, .heapRef listAddr), (3, .ext (.fn1 "conv")), (4, .ext (.uuid idB))] h4) =
        some (.unit, endSt) ∧
      getColl? endSt.jvmHeap remAddr "java/util/Set" = some #[] ∧
      getColl? endSt.jvmHeap listAddr "java/util/List" = some #[.heapRef s0, .heapRef s1] ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "id" = some (.ext (.uuid idA)) ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "previousId" = some .null ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "surrogate" = some (.ext (.surrogate valA)) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "id" = some (.ext (.uuid idB)) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "previousId" = some (.ext (.uuid idA)) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "surrogate" = some (.ext (.surrogate valB)) ∧
      isTopologicallyOrdered [⟨idA, none, valA⟩, ⟨idB, some idA, valB⟩] = true := by
  obtain ⟨endSt, hRun, hHeap, _⟩ := runJvmRes_addEntry_2node_child_false 3 80 (by omega) idA idB valA valB hne
  rw [show (3 + 1 : Nat) = 4 from rfl] at hRun
  have hTopo : isTopologicallyOrdered [⟨idA, none, valA⟩, ⟨idB, some idA, valB⟩] = true := by
    simp [isTopologicallyOrdered, isTopologicallyOrdered.go]
  refine ⟨endSt, 8, 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTopo⟩
  · exact (congrArg (Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog)
      (rfl : _ = _)).trans hRun
  all_goals (rw [hHeap]; rfl)

/-- Verifies `BackstackMapSerializer$lambda$0` symbolically over arbitrary distinct UUIDs `idA`, `idB`
and values `valA`, `valB` on a child-first 2-node map (`idB` before `idA`), dispatching to real
recursive `addEntry` bytecode and asserting parent-before-child topological ordering! -/
theorem backstackMapSerializer_lambda_0_chain_equiv (idA idB valA valB : String)
    (hne : (idB == idA) = false) :
    let (eRoot, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
    let (eChild, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef eRoot), ("value", .str valB)])
    let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idB), .heapRef eChild), (.ext (.uuid idA), .heapRef eRoot)]
    ∃ listAddr endSt s0 s1,
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        (initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef mAddr)] h2) = some (.heapRef listAddr, endSt) ∧
      getColl? endSt.jvmHeap listAddr "java/util/List" = some #[.heapRef s0, .heapRef s1] ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "id" = some (.ext (.uuid idA)) ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "previousId" = some .null ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "surrogate" = some (.ext (.surrogate valA)) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "id" = some (.ext (.uuid idB)) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "previousId" = some (.ext (.uuid idA)) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "surrogate" = some (.ext (.surrogate valB)) := by
  dsimp only [allocMap, Jvm.JvmHeap.alloc]
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/Map" [("entries", .heapRef 2)]
      ] }
  let st0 := initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef 3)] hInit
  let hPre := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[.ext (.uuid idB), .ext (.uuid idA)] #[]
  let surr0 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]
  let surr1 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valB)), ("previousId", .ext (.uuid idA)), ("id", .ext (.uuid idB))]
  let hPost := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[] #[.heapRef 10, .heapRef 11] #[surr0, surr1]
  let locs12 := setLocal (setLocal (setLocal st0.locals 2 (.heapRef 5)) 3 (.heapRef 5)) 4 (.i32 0)
  let h12 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/Map" [("entries", .heapRef 2)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/List" [("arr", .heapRef 4)],
        .objArray "java/lang/Object" #[.ext (.uuid idB), .ext (.uuid idA)],
        .instance "java/util/Set" [("arr", .heapRef 6)]
      ] }
  let locs27 := setLocal locs12 5 (.heapRef 9)
  have h0to12 : ∀ m, Jvm.runJvmRes bsHooks (m + 12) BackstackStateKt_BackstackMapSerializer_lambda_0_prog st0 =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        { st0 with pc := 12, locals := locs12, stack := [.heapRef 7], jvmHeap := h12 } := fun _ => rfl
  have hStep12 : Jvm.stepInstr bsHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "toMutableSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
      { st0 with pc := 12, locals := locs12, stack := [.heapRef 7], jvmHeap := h12 } =
      .inl (some { st0 with pc := 13, locals := locs12, stack := [.heapRef 9], jvmHeap := hPre }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokestatic "kotlin/collections/CollectionsKt" "toMutableSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
        { st0 with pc := 12, locals := locs12, stack := [.heapRef 7], jvmHeap := h12 } =
        match bsListDedup? h12 [.ext (.uuid idB), .ext (.uuid idA)] with
        | some dedup =>
          let (setAddr, h') := allocColl h12 "java/util/Set" (Array.mk dedup)
          .inl (some { st0 with pc := 13, locals := locs12, stack := [.heapRef setAddr], jvmHeap := h' })
        | none => .inr none := rfl
    rw [hraw]
    simp [bsListDedup?, bsListDedupAux?, bsListAnyEq?, bsListAnyEqAux?,
      Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne, allocColl, Jvm.JvmHeap.alloc, h12, hPre,
      mkTwoNodeAddEntryHeapSwapped]
  have h13to27 : ∀ m, Jvm.runJvmRes bsHooks (m + 14) BackstackStateKt_BackstackMapSerializer_lambda_0_prog
      { st0 with pc := 13, locals := locs12, stack := [.heapRef 9], jvmHeap := hPre } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre } := fun _ => rfl
  have h0to27 : ∀ m, Jvm.runJvmRes bsHooks (m + 27) BackstackStateKt_BackstackMapSerializer_lambda_0_prog st0 =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre } := by
    intro m
    rw [show m + 27 = (m + 15) + 12 by omega, h0to12 (m + 15),
        show m + 15 = (m + 14) + 1 by omega,
        Jvm.runJvmRes_nonbranch bsHooks (m + 14) _ _ _ rfl rfl, hStep12]
    exact h13to27 m
  obtain ⟨endAdd, hAdd, hAddHeap, hAddAux⟩ :=
    runJvmRes_addEntry_2node_child_true 2 120 (by omega) idA idB valA valB hne
  rw [show (2 + 1 : Nat) = 3 from rfl] at hAdd
  have hStep27 : Jvm.stepInstr bsHooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
        "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V")
      { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre } =
      .inl (some { st0 with pc := 28, locals := locs27, stack := [], jvmHeap := hPost }) := by
    have h := stepInstr_mkBackstackStateHooks_resolved 3 120
      { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre }
      "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
      "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V"
      BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog 5 true rfl rfl (Nat.le_refl 5) _ .unit endAdd hAdd
    rw [show (3 + 1 : Nat) = 4 from rfl, hAddHeap, hAddAux] at h
    exact h
  have hFinal :
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog st0 =
      some (.heapRef 5, { st0 with pc := 32, locals := locs27, stack := [.heapRef 5], jvmHeap := hPost }) := by
    rw [show (80 : Nat) = 53 + 27 from rfl, h0to27 53,
        show (53 : Nat) = 52 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 52 _ _ _ rfl rfl, hStep27]
    rfl
  refine ⟨5, { st0 with pc := 32, locals := locs27, stack := [.heapRef 5], jvmHeap := hPost }, 10, 11, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact (congrArg (Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog) (rfl : _ = st0)).trans hFinal

/-- Verifies `BackstackMapSerializer$lambda$1` symbolically over arbitrary distinct UUIDs `idA`, `idB`
and values `valA`, `valB`: deserializes a topologically-ordered 2-node surrogate chain
(`root idA` -> `child idB`) into a map whose entries have the exact restored `value`, `id`, and
`previous` pointers! -/
theorem backstackMapSerializer_lambda_1_equiv (idA idB valA valB : String)
    (hne : (idA == idB) = false) :
    let (s0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))])
    let (s1, h1) := h0.alloc (.instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))])
    let (listAddr, h2) := allocColl h1 "java/util/List" #[.heapRef s0, .heapRef s1]
    ∃ mapAddr endSt e0 e1,
      Jvm.runJvmRes bsHooks 120 BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        (initBsSt [(0, .heapRef listAddr)] h2) = some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)] ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "id" = some (.ext (.uuid idA)) ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "value" = some (.str valA) ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "previous" = some .null ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "id" = some (.ext (.uuid idB)) ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "value" = some (.str valB) ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "previous" = some (.heapRef e0) ∧
      endSt.heap.restoredPrevs = [(valA, .null), (valB, .heapRef e0)] := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))],
        .instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)]
      ] }
  let st0 := initBsSt [(0, .heapRef 3)] hInit
  let e0Obj : Jvm.HeapObj BsExt := .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)]
  let e1Obj : Jvm.HeapObj BsExt := .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 7), ("value", .str valB)]
  let h40 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))],
        .instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)],
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 1)]
      ] }
  let locs40 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    1 (.heapRef 5)) 2 (.heapRef 3)) 3 (.i32 0)) 4 (.heapRef 6)) 5 (.heapRef 0)) 6 (.heapRef 0)) 7 (.i32 0)) 8 (.ext (.uuid idA))
  have h0to40 : ∀ m, Jvm.runJvmRes bsHooks (m + 31) BackstackStateKt_BackstackMapSerializer_lambda_1_prog st0 =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st0 with pc := 40, locals := locs40, stack := [.null], jvmHeap := h40 } := fun _ => rfl
  let h13 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))],
        .instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 7)],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 1)],
        e0Obj
      ] }
  let hp13 : BsHeap := { restoredPrevs := [(valA, .null)] }
  let locs13 := setLocal (setLocal locs40 11 .null) 12 (.str valA)
  have h40to13 : ∀ m, Jvm.runJvmRes bsHooks (m + 23) BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      { st0 with pc := 40, locals := locs40, stack := [.null], jvmHeap := h40 } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st0 with pc := 13, locals := locs13, stack := [], jvmHeap := h13, heap := hp13 } := fun _ => rfl
  let hPre37 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))],
        .instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 7)],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)],
        e0Obj
      ] }
  let locs37 := setLocal (setLocal locs13 5 (.heapRef 1)) 6 (.heapRef 1)
  let locs37' := setLocal (setLocal (setLocal (setLocal locs37 7 (.i32 0)) 8 (.ext (.uuid idB))) 9 (.ext (.uuid idA))) 10 (.i32 0)
  have h13to37 : ∀ m, Jvm.runJvmRes bsHooks (m + 24) BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      { st0 with pc := 13, locals := locs13, stack := [], jvmHeap := h13, heap := hp13 } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st0 with pc := 37, locals := locs37', stack := [.ext (.uuid idA), .heapRef 5], jvmHeap := hPre37, heap := hp13 } := fun _ => rfl
  have hStep37 : Jvm.stepInstr bsHooks
      (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
      { st0 with pc := 37, locals := locs37', stack := [.ext (.uuid idA), .heapRef 5], jvmHeap := hPre37, heap := hp13 } =
      .inl (some { st0 with pc := 38, locals := locs37', stack := [.heapRef 7], jvmHeap := hPre37, heap := hp13 }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with pc := 37, locals := locs37', stack := [.ext (.uuid idA), .heapRef 5], jvmHeap := hPre37, heap := hp13 } =
        match mapLookup? hPre37 #[(.ext (.uuid idA), .heapRef 7)] (.ext (.uuid idA)) with
        | some (some v) => .inl (some { st0 with pc := 38, locals := locs37', stack := [v], jvmHeap := hPre37, heap := hp13 })
        | _ => .inr none := rfl
    rw [hraw, mapLookup_single_uuid]
  let hPre58 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))],
        .instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 7)],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)],
        e0Obj, e1Obj
      ] }
  let hp58 : BsHeap := { restoredPrevs := [(valA, .null), (valB, .heapRef 7)] }
  let locs58 := setLocal (setLocal locs37' 11 (.heapRef 7)) 12 (.str valB)
  have h38to58 : ∀ m, Jvm.runJvmRes bsHooks (m + 18) BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      { st0 with pc := 38, locals := locs37', stack := [.heapRef 7], jvmHeap := hPre37, heap := hp13 } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st0 with pc := 58, locals := locs58, stack := [.heapRef 8, .ext (.uuid idB), .heapRef 5], jvmHeap := hPre58, heap := hp58 } := fun _ => rfl
  let hPost58 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance surrCls [("id", .ext (.uuid idA)), ("previousId", .null), ("surrogate", .ext (.surrogate valA))],
        .instance surrCls [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idA)), ("surrogate", .ext (.surrogate valB))],
        .objArray "java/lang/Object" #[.heapRef 0, .heapRef 1],
        .instance "java/util/List" [("arr", .heapRef 2)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 7), .pair (.ext (.uuid idB)) (.heapRef 8)],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 2)],
        e0Obj, e1Obj
      ] }
  have hStep58 : Jvm.stepInstr bsHooks
      (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
      { st0 with pc := 58, locals := locs58, stack := [.heapRef 8, .ext (.uuid idB), .heapRef 5], jvmHeap := hPre58, heap := hp58 } =
      .inl (some { st0 with pc := 59, locals := locs58, stack := [.null], jvmHeap := hPost58, heap := hp58 }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with pc := 58, locals := locs58, stack := [.heapRef 8, .ext (.uuid idB), .heapRef 5], jvmHeap := hPre58, heap := hp58 } =
        match mapLookup? hPre58 #[(.ext (.uuid idA), .heapRef 7)] (.ext (.uuid idB)),
              mapPut? hPre58 5 (.ext (.uuid idB)) (.heapRef 8) with
        | some prevOpt, some h' =>
          .inl (some { st0 with pc := 59, locals := locs58, stack := [prevOpt.getD .null], jvmHeap := h', heap := hp58 })
        | _, _ => .inr none := rfl
    have hlookup : mapLookup? hPre58 #[(.ext (.uuid idA), .heapRef 7)] (.ext (.uuid idB)) = some none := by
      simp [mapLookup?, mapLookupList?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne]
    have hput : mapPut? hPre58 5 (.ext (.uuid idB)) (.heapRef 8) = some hPost58 := by
      have hputRaw : mapPut? hPre58 5 (.ext (.uuid idB)) (.heapRef 8) =
          match mapFilterEntries? hPre58 (.ext (.uuid idB)) [.pair (.ext (.uuid idA)) (.heapRef 7)] with
          | some filtered => some (bsSetHeapAt hPre58 4 (.objArray "java/lang/Object"
              (Array.mk (filtered ++ [.pair (.ext (.uuid idB)) (.heapRef 8)]))))
          | none => none := rfl
      rw [hputRaw]
      simp [mapFilterEntries?, hne]
      rfl
    rw [hraw, hlookup, hput]; rfl
  have hRun : Jvm.runJvmRes bsHooks 120 BackstackStateKt_BackstackMapSerializer_lambda_1_prog st0 =
      some (.heapRef 5, { st0 with pc := 66, locals := locs58, stack := [.heapRef 5], jvmHeap := hPost58, heap := hp58 }) := by
    rw [show (120 : Nat) = 89 + 31 from rfl, h0to40 89,
        show (89 : Nat) = 66 + 23 from rfl, h40to13 66,
        show (66 : Nat) = 42 + 24 from rfl, h13to37 42,
        show (42 : Nat) = 41 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 41 _ _ _ rfl rfl, hStep37]
    dsimp only
    rw [show (41 : Nat) = 23 + 18 from rfl, h38to58 23,
        show (23 : Nat) = 22 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 22 _ _ _ rfl rfl, hStep58]
    rfl
  refine ⟨5, { st0 with pc := 66, locals := locs58, stack := [.heapRef 5], jvmHeap := hPost58, heap := hp58 }, 7, 8, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact (congrArg (Jvm.runJvmRes bsHooks 120 BackstackStateKt_BackstackMapSerializer_lambda_1_prog) (rfl : _ = st0)).trans hRun

/-- Composed serialize → deserialize round-trip theorem for `BackstackMapSerializer`:
serializes a child-first 2-node map (`idB` child of `idA`) via `BackstackMapSerializer$lambda$0`
(dispatching to real recursive `addEntry`), then feeds the resulting surrogate list directly into
`BackstackMapSerializer$lambda$1`, proving the reconstructed map preserves both entries' `id`,
`value`, `previous` links, and exact `createFromSurrogate(previous)` arguments! -/
theorem backstackMapSerializer_roundtrip_equiv (idA idB valA valB : String)
    (hne : (idB == idA) = false) :
    let (eRoot, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
    let (eChild, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef eRoot), ("value", .str valB)])
    let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idB), .heapRef eChild), (.ext (.uuid idA), .heapRef eRoot)]
    ∃ listAddr midSt mapAddr endSt e0 e1,
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        (initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef mAddr)] h2) = some (.heapRef listAddr, midSt) ∧
      Jvm.runJvmRes bsHooks 120 BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        (initBsSt [(0, .heapRef listAddr)] midSt.jvmHeap) = some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)] ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "id" = some (.ext (.uuid idA)) ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "value" = some (.str valA) ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "previous" = some .null ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "id" = some (.ext (.uuid idB)) ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "value" = some (.str valB) ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "previous" = some (.heapRef e0) ∧
      endSt.heap.restoredPrevs = [(valA, .null), (valB, .heapRef e0)] := by
  dsimp only [allocMap, Jvm.JvmHeap.alloc]
  let hInit : Jvm.JvmHeap BsExt :=
    { objects := #[
        .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/Map" [("entries", .heapRef 2)]
      ] }
  let surr0 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valA)), ("previousId", .null), ("id", .ext (.uuid idA))]
  let surr1 : Jvm.HeapObj BsExt :=
    .instance surrCls [("surrogate", .ext (.surrogate valB)), ("previousId", .ext (.uuid idA)), ("id", .ext (.uuid idB))]
  let hMid := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[] #[.heapRef 10, .heapRef 11] #[surr0, surr1]
  have hSer : ∃ midSt,
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        (initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef 3)] hInit) = some (.heapRef 5, midSt) ∧
      midSt.jvmHeap = hMid := by
    let st0 := initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef 3)] hInit
    let hPre := mkTwoNodeAddEntryHeapSwapped idA idB valA valB #[.ext (.uuid idB), .ext (.uuid idA)] #[]
    let locs12 := setLocal (setLocal (setLocal st0.locals 2 (.heapRef 5)) 3 (.heapRef 5)) 4 (.i32 0)
    let h12 : Jvm.JvmHeap BsExt :=
      { objects := #[
          .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
          .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
          .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
          .instance "java/util/Map" [("entries", .heapRef 2)],
          .objArray "java/lang/Object" #[],
          .instance "java/util/List" [("arr", .heapRef 4)],
          .objArray "java/lang/Object" #[.ext (.uuid idB), .ext (.uuid idA)],
          .instance "java/util/Set" [("arr", .heapRef 6)]
        ] }
    let locs27 := setLocal locs12 5 (.heapRef 9)
    have h0to12 : ∀ m, Jvm.runJvmRes bsHooks (m + 12) BackstackStateKt_BackstackMapSerializer_lambda_0_prog st0 =
        Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_prog
          { st0 with pc := 12, locals := locs12, stack := [.heapRef 7], jvmHeap := h12 } := fun _ => rfl
    have hStep12 : Jvm.stepInstr bsHooks
        (.invokestatic "kotlin/collections/CollectionsKt" "toMutableSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
        { st0 with pc := 12, locals := locs12, stack := [.heapRef 7], jvmHeap := h12 } =
        .inl (some { st0 with pc := 13, locals := locs12, stack := [.heapRef 9], jvmHeap := hPre }) := by
      have hraw : Jvm.stepInstr bsHooks
          (.invokestatic "kotlin/collections/CollectionsKt" "toMutableSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
          { st0 with pc := 12, locals := locs12, stack := [.heapRef 7], jvmHeap := h12 } =
          match bsListDedup? h12 [.ext (.uuid idB), .ext (.uuid idA)] with
          | some dedup =>
            let (setAddr, h') := allocColl h12 "java/util/Set" (Array.mk dedup)
            .inl (some { st0 with pc := 13, locals := locs12, stack := [.heapRef setAddr], jvmHeap := h' })
          | none => .inr none := rfl
      rw [hraw]
      simp [bsListDedup?, bsListDedupAux?, bsListAnyEq?, bsListAnyEqAux?,
        Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne, allocColl, Jvm.JvmHeap.alloc, h12, hPre,
        mkTwoNodeAddEntryHeapSwapped]
    have h13to27 : ∀ m, Jvm.runJvmRes bsHooks (m + 14) BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        { st0 with pc := 13, locals := locs12, stack := [.heapRef 9], jvmHeap := hPre } =
        Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_prog
          { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre } := fun _ => rfl
    have h0to27 : ∀ m, Jvm.runJvmRes bsHooks (m + 27) BackstackStateKt_BackstackMapSerializer_lambda_0_prog st0 =
        Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_prog
          { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre } := by
      intro m
      rw [show m + 27 = (m + 15) + 12 by omega, h0to12 (m + 15),
          show m + 15 = (m + 14) + 1 by omega,
          Jvm.runJvmRes_nonbranch bsHooks (m + 14) _ _ _ rfl rfl, hStep12]
      exact h13to27 m
    obtain ⟨endAdd, hAdd, hAddHeap, hAddAux⟩ :=
      runJvmRes_addEntry_2node_child_true 2 120 (by omega) idA idB valA valB hne
    rw [show (2 + 1 : Nat) = 3 from rfl] at hAdd
    have hStep27 : Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
          "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V")
        { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre } =
        .inl (some { st0 with pc := 28, locals := locs27, stack := [], jvmHeap := hMid }) := by
      have h := stepInstr_mkBackstackStateHooks_resolved 3 120
        { st0 with pc := 27, locals := locs27, stack := [.ext (.uuid idB), .ext (.fn1 "conv"), .heapRef 5, .heapRef 3, .heapRef 9], jvmHeap := hPre }
        "com/alexvanyo/composelife/navigation/BackstackStateKt" "BackstackMapSerializer$lambda$0$0$addEntry"
        "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V"
        BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog 5 true rfl rfl (Nat.le_refl 5) _ .unit endAdd hAdd
      rw [show (3 + 1 : Nat) = 4 from rfl, hAddHeap, hAddAux] at h
      exact h
    refine ⟨{ st0 with pc := 32, locals := locs27, stack := [.heapRef 5], jvmHeap := hMid }, ?_, rfl⟩
    rw [show (80 : Nat) = 53 + 27 from rfl, h0to27 53,
        show (53 : Nat) = 52 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 52 _ _ _ rfl rfl, hStep27]
    rfl
  obtain ⟨midSt, hSerRun, hMidEq⟩ := hSer
  have hneSym : (idA == idB) = false := str_beq_symm hne
  let st1 := initBsSt [(0, .heapRef 5)] hMid
  let e0Obj : Jvm.HeapObj BsExt := .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)]
  let e1Obj : Jvm.HeapObj BsExt := .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 15), ("value", .str valB)]
  let mkRt (entries : Array BsVal) (iterIdx : UInt32) (tail : List (Jvm.HeapObj BsExt)) : Jvm.JvmHeap BsExt :=
    { objects := Array.mk ([
        .instance entryCls [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)],
        .instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef 0), ("value", .str valB)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idB)) (.heapRef 1), .pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/Map" [("entries", .heapRef 2)],
        .objArray "java/lang/Object" #[.heapRef 10, .heapRef 11],
        .instance "java/util/List" [("arr", .heapRef 4)],
        .objArray "java/lang/Object" #[.ext (.uuid idB), .ext (.uuid idA)],
        .instance "java/util/Set" [("arr", .heapRef 6)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/Set" [("arr", .heapRef 8)],
        surr0, surr1,
        .objArray "java/lang/Object" entries,
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 12)],
        .instance "java/util/Iterator" [("arr", .heapRef 4), ("idx", .i32 iterIdx)]
      ] ++ tail) }
  let h40 := mkRt #[] 1 []
  let locs40 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st1.locals
    1 (.heapRef 13)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 14)) 5 (.heapRef 10)) 6 (.heapRef 10)) 7 (.i32 0)) 8 (.ext (.uuid idA))
  have h0to40 : ∀ m, Jvm.runJvmRes bsHooks (m + 31) BackstackStateKt_BackstackMapSerializer_lambda_1_prog st1 =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st1 with pc := 40, locals := locs40, stack := [.null], jvmHeap := h40 } := fun _ => rfl
  let h13 := mkRt #[.pair (.ext (.uuid idA)) (.heapRef 15)] 1 [e0Obj]
  let hp13 : BsHeap := { restoredPrevs := [(valA, .null)] }
  let locs13 := setLocal (setLocal locs40 11 .null) 12 (.str valA)
  have h40to13 : ∀ m, Jvm.runJvmRes bsHooks (m + 23) BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      { st1 with pc := 40, locals := locs40, stack := [.null], jvmHeap := h40 } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st1 with pc := 13, locals := locs13, stack := [], jvmHeap := h13, heap := hp13 } := fun _ => rfl
  let hPre37 := mkRt #[.pair (.ext (.uuid idA)) (.heapRef 15)] 2 [e0Obj]
  let locs37 := setLocal (setLocal locs13 5 (.heapRef 11)) 6 (.heapRef 11)
  let locs37' := setLocal (setLocal (setLocal (setLocal locs37 7 (.i32 0)) 8 (.ext (.uuid idB))) 9 (.ext (.uuid idA))) 10 (.i32 0)
  have h13to37 : ∀ m, Jvm.runJvmRes bsHooks (m + 24) BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      { st1 with pc := 13, locals := locs13, stack := [], jvmHeap := h13, heap := hp13 } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st1 with pc := 37, locals := locs37', stack := [.ext (.uuid idA), .heapRef 13], jvmHeap := hPre37, heap := hp13 } := fun _ => rfl
  have hStep37 : Jvm.stepInstr bsHooks
      (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
      { st1 with pc := 37, locals := locs37', stack := [.ext (.uuid idA), .heapRef 13], jvmHeap := hPre37, heap := hp13 } =
      .inl (some { st1 with pc := 38, locals := locs37', stack := [.heapRef 15], jvmHeap := hPre37, heap := hp13 }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st1 with pc := 37, locals := locs37', stack := [.ext (.uuid idA), .heapRef 13], jvmHeap := hPre37, heap := hp13 } =
        match mapLookup? hPre37 #[(.ext (.uuid idA), .heapRef 15)] (.ext (.uuid idA)) with
        | some (some v) => .inl (some { st1 with pc := 38, locals := locs37', stack := [v], jvmHeap := hPre37, heap := hp13 })
        | _ => .inr none := rfl
    rw [hraw, mapLookup_single_uuid]
  let hPre58 := mkRt #[.pair (.ext (.uuid idA)) (.heapRef 15)] 2 [e0Obj, e1Obj]
  let hp58 : BsHeap := { restoredPrevs := [(valA, .null), (valB, .heapRef 15)] }
  let locs58 := setLocal (setLocal locs37' 11 (.heapRef 15)) 12 (.str valB)
  have h38to58 : ∀ m, Jvm.runJvmRes bsHooks (m + 18) BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      { st1 with pc := 38, locals := locs37', stack := [.heapRef 15], jvmHeap := hPre37, heap := hp13 } =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        { st1 with pc := 58, locals := locs58, stack := [.heapRef 16, .ext (.uuid idB), .heapRef 13], jvmHeap := hPre58, heap := hp58 } := fun _ => rfl
  let hPost58 := mkRt #[.pair (.ext (.uuid idA)) (.heapRef 15), .pair (.ext (.uuid idB)) (.heapRef 16)] 2 [e0Obj, e1Obj]
  have hStep58 : Jvm.stepInstr bsHooks
      (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
      { st1 with pc := 58, locals := locs58, stack := [.heapRef 16, .ext (.uuid idB), .heapRef 13], jvmHeap := hPre58, heap := hp58 } =
      .inl (some { st1 with pc := 59, locals := locs58, stack := [.null], jvmHeap := hPost58, heap := hp58 }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
        { st1 with pc := 58, locals := locs58, stack := [.heapRef 16, .ext (.uuid idB), .heapRef 13], jvmHeap := hPre58, heap := hp58 } =
        match mapLookup? hPre58 #[(.ext (.uuid idA), .heapRef 15)] (.ext (.uuid idB)),
              mapPut? hPre58 13 (.ext (.uuid idB)) (.heapRef 16) with
        | some prevOpt, some h' =>
          .inl (some { st1 with pc := 59, locals := locs58, stack := [prevOpt.getD .null], jvmHeap := h', heap := hp58 })
        | _, _ => .inr none := rfl
    have hlookup : mapLookup? hPre58 #[(.ext (.uuid idA), .heapRef 15)] (.ext (.uuid idB)) = some none := by
      simp [mapLookup?, mapLookupList?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hneSym]
    have hput : mapPut? hPre58 13 (.ext (.uuid idB)) (.heapRef 16) = some hPost58 := by
      have hputRaw : mapPut? hPre58 13 (.ext (.uuid idB)) (.heapRef 16) =
          match mapFilterEntries? hPre58 (.ext (.uuid idB)) [.pair (.ext (.uuid idA)) (.heapRef 15)] with
          | some filtered => some (bsSetHeapAt hPre58 12 (.objArray "java/lang/Object"
              (Array.mk (filtered ++ [.pair (.ext (.uuid idB)) (.heapRef 16)]))))
          | none => none := rfl
      rw [hputRaw]
      simp [mapFilterEntries?, hneSym]
      rfl
    rw [hraw, hlookup, hput]; rfl
  have hDeser : Jvm.runJvmRes bsHooks 120 BackstackStateKt_BackstackMapSerializer_lambda_1_prog st1 =
      some (.heapRef 13, { st1 with pc := 66, locals := locs58, stack := [.heapRef 13], jvmHeap := hPost58, heap := hp58 }) := by
    rw [show (120 : Nat) = 89 + 31 from rfl, h0to40 89,
        show (89 : Nat) = 66 + 23 from rfl, h40to13 66,
        show (66 : Nat) = 42 + 24 from rfl, h13to37 42,
        show (42 : Nat) = 41 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 41 _ _ _ rfl rfl, hStep37]
    dsimp only
    rw [show (41 : Nat) = 23 + 18 from rfl, h38to58 23,
        show (23 : Nat) = 22 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 22 _ _ _ rfl rfl, hStep58]
    rfl
  refine ⟨5, midSt, 13, { st1 with pc := 66, locals := locs58, stack := [.heapRef 13], jvmHeap := hPost58, heap := hp58 }, 15, 16, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (congrArg (Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog)
      (rfl : _ = initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef 3)] hInit)).trans hSerRun
  · rw [hMidEq]
    exact hDeser

/-- Verifies the early-return branch (`if (key !in remainingKeys) return`) of
`BackstackMapSerializer$lambda$0$0$addEntry`: when `idVisited` is absent from `remainingKeys`,
`addEntry` returns immediately without mutating `jvmHeap` or `heap`. -/
theorem backstackMapSerializer_addEntry_already_visited_equiv (idVisited idOther : String)
    (hne : (idOther == idVisited) = false) (hp : BsHeap) :
    let (mAddr, h0) := allocMap {} "java/util/Map" #[]
    let (remAddr, h1) := allocColl h0 "java/util/Set" #[.ext (.uuid idOther)]
    let (listAddr, h2) := allocColl h1 "java/util/List" #[]
    ∃ endSt,
      Jvm.runJvmRes bsHooks 20 BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        (initBsSt [(0, .heapRef remAddr), (1, .heapRef mAddr), (2, .heapRef listAddr),
          (3, .ext (.fn1 "conv")), (4, .ext (.uuid idVisited))] h2 hp) = some (.unit, endSt) ∧
      endSt.jvmHeap = h2 ∧
      endSt.heap = hp := by
  dsimp only [allocMap, allocColl, Jvm.JvmHeap.alloc]
  let h2 : Jvm.JvmHeap BsExt :=
    { objects := #[
        .objArray "java/lang/Object" #[],
        .instance "java/util/Map" [("entries", .heapRef 0)],
        .objArray "java/lang/Object" #[.ext (.uuid idOther)],
        .instance "java/util/Set" [("arr", .heapRef 2)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/List" [("arr", .heapRef 4)]
      ] }
  let st0 := initBsSt [(0, .heapRef 3), (1, .heapRef 1), (2, .heapRef 5),
    (3, .ext (.fn1 "conv")), (4, .ext (.uuid idVisited))] h2 hp
  have h0to2 : ∀ m, Jvm.runJvmRes bsHooks (m + 2) BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      Jvm.runJvmRes bsHooks m BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        { st0 with pc := 2, stack := [.ext (.uuid idVisited), .heapRef 3] } := fun _ => rfl
  have hStep2 : Jvm.stepInstr bsHooks
      (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
      { st0 with pc := 2, stack := [.ext (.uuid idVisited), .heapRef 3] } =
      .inl (some { st0 with pc := 3, stack := [.i32 0] }) := by
    have hraw : Jvm.stepInstr bsHooks
        (.invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z")
        { st0 with pc := 2, stack := [.ext (.uuid idVisited), .heapRef 3] } =
        match bsListAnyEq? h2 [.ext (.uuid idOther)] (.ext (.uuid idVisited)) with
        | some found => .inl (some { st0 with pc := 3, stack := [.i32 (if found then 1 else 0)] })
        | none => .inr none := rfl
    rw [hraw]
    simp [bsListAnyEq?, bsListAnyEqAux?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne]
  have hRun : Jvm.runJvmRes bsHooks 20 BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog st0 =
      some (.unit, { st0 with pc := 4, stack := [] }) := by
    rw [show (20 : Nat) = 18 + 2 from rfl, h0to2 18,
        show (18 : Nat) = 17 + 1 from rfl,
        Jvm.runJvmRes_nonbranch bsHooks 17 _ _ _ rfl rfl, hStep2]
    rfl
  refine ⟨{ st0 with pc := 4, stack := [] }, ?_, rfl, rfl⟩
  exact (congrArg (Jvm.runJvmRes bsHooks 20 BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog)
    (rfl : _ = st0)).trans hRun

/-- Verifies `BackstackMapSerializer$lambda$1` traps (`none`, `NoSuchElementException` from `MapsKt.getValue`)
when a surrogate references a `previousId` that is missing from the map (non-topological input). -/
theorem backstackMapSerializer_lambda_1_missing_prev_traps (idB idMissing valB : String) :
    let (s0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance surrCls
      [("id", .ext (.uuid idB)), ("previousId", .ext (.uuid idMissing)), ("surrogate", .ext (.surrogate valB))])
    let (listAddr, h1) := allocColl h0 "java/util/List" #[.heapRef s0]
    Jvm.runJvm bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_1_prog
      (initBsSt [(0, .heapRef listAddr)] h1) = none := rfl

end Navigation.KotlinJvmVerification
