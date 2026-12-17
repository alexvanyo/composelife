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

import proofs.KotlinJvmEquiv.PeriodUntil

namespace TimeUtil.KotlinJvmVerification

open TimeUtil.JvmVerification
open TimeUtil.KotlinJvmBytecode
open TimeUtil.Model

/-! # `@Composable` `periodUntil` / `progressivePeriodUntil`: initial composition

On the first composition (an empty slot table: no groups, no open group frame), each of the four composables

* reads the clock exactly once and computes its initial value with the (separately verified) helper
  `periodUntilWithUnit` / `periodUntilWithProgressiveUnits`,
* remembers that value, allocates the `produceState` producer closure capturing its arguments, and
* returns the produced state's initial value, i.e. the helper's model value for that clock reading,

for every trace flag and every `$changed` bit pattern (the `$changed` bits only decide whether the clock or unit
list is also recorded with `changedInstance`, which does not affect the result). The producer coroutine that later
updates the state is a separate class and is not modeled.

The proofs step the lifted bytecode with the `time_step_blk` block stepper and dedicated step lemmas for each
Compose runtime operation on the slot-table model (`startMovableGroup`, `rememberedValue`, `updateRememberedValue`,
`changedInstance`, `produceState`, `State.getValue`, `endMovableGroup`). The trace prologue/epilogue and the
`$changed`-bit segments are stated generically with the composer state in closed form, so no proof case-splits on
the symbolic trace flag or `$changed` bits.
-/

section ComposerSteps

theorem iface_composer_eq (hooks : Jvm.JvmHooks TimeExt TimeHeap) (st : JvmState) (m desc : String) :
    Jvm.stepInvokeInterfaceGeneric hooks st "androidx/compose/runtime/Composer" m desc =
      hooks.stepInvokeInterface st "androidx/compose/runtime/Composer" m desc := by
  unfold Jvm.stepInvokeInterfaceGeneric
  split <;> first | rfl | (exfalso; simp_all)

theorem iface_state_eq (hooks : Jvm.JvmHooks TimeExt TimeHeap) (st : JvmState) (m desc : String) :
    Jvm.stepInvokeInterfaceGeneric hooks st "androidx/compose/runtime/State" m desc =
      hooks.stepInvokeInterface st "androidx/compose/runtime/State" m desc := by
  unfold Jvm.stepInvokeInterfaceGeneric
  split <;> first | rfl | (exfalso; simp_all)

theorem stepComposer_getValue (st : JvmState) (desc : String) :
    stepComposerInterface st "getValue" desc = .inr none := by
  unfold stepComposerInterface
  split <;> first | rfl | (exfalso; simp_all)

variable {resolveProg : String → Option (List JvmInstr)} {d subFuel f pc pc0 : Nat}
  {prog rest : List JvmInstr} {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap TimeExt}
  {ins tr : Bool} {cells : List (Nat × JvmVal)} {nid : Nat} {cl : Array (String × List JvmVal)} {r : Nat}
  {now : Nat → Int64} {ut : Int64 → Int64 → Model.DateTimeUnit → String → Int64}
  {utm : Int64 → Int64 → Model.TimeBasedUnit → Int64} {si : TimeExt → Bool} {ceq : Nat → Nat → Bool}
  {gs : List (Compose.GroupEntry JvmVal)}
  {gst : List (Compose.ActiveGroupFrame JvmVal)}

/-! #### Key construction, structural equality, and list-slot helpers -/

theorem isModeledKeyExtList_map_timeUnit (us : List DateTimeUnit) :
    isModeledKeyExt.isModeledKeyExtList (us.map TimeExt.timeUnit) = true := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [isModeledKeyExt.isModeledKeyExtList, isModeledKeyExt, ih]

theorem isModeledKeyExtList_map_timeBasedUnit (us : List TimeBasedUnit) :
    isModeledKeyExt.isModeledKeyExtList (us.map fun u => TimeExt.timeUnit (.timeBased u)) = true := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [isModeledKeyExt.isModeledKeyExtList, isModeledKeyExt, ih]

theorem composerBeqVal?_refl_ext (ceq : Nat → Nat → Bool) (e : TimeExt)
    (h : isModeledKeyExt e = true := by
      simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit]) :
    composerBeqVal? ceq (.ext e) (.ext e) = some true :=
  composerBeqTimeExt?_refl ceq e h

theorem beqTimeRef_clock (sameInst : TimeExt → Bool) (c : Nat) :
    beqTimeRef (refEqWith sameInst) (.ext (.clock c)) (.ext (.clock c)) = true := by
  simp [beqTimeRef, Jvm.JvmVal.refEq?, refEqWith, beqRefTimeExt]

theorem beqTimeRef_ext_of_same (sameInst : TimeExt → Bool) (e : TimeExt)
    (hs : sameInst e = true) :
    beqTimeRef (refEqWith sameInst) (.ext e) (.ext e) = true := by
  unfold beqTimeRef Jvm.JvmVal.refEq? refEqWith
  cases h : beqRefTimeExt e e with
  | some b =>
    cases e <;> simp [beqRefTimeExt] at h <;> subst h <;> simp [beqRefTimeExt]
  | none =>
    simp [h, hs, beqTimeExt_refl]

theorem mapM_valToKeyExtAux_ext (jh : Jvm.JvmHeap TimeExt) (fuel : Nat) (es : List TimeExt) :
    (es.map (fun e => Jvm.JvmVal.ext e)).mapM (valToKeyExtAux jh (fuel + 1)) = some es := by
  induction es with
  | nil => rfl
  | cons e tl ih =>
    simp [List.mapM_cons, valToKeyExtAux, ih]

theorem valToKeyExt_arrayList_units {listAddr arrAddr : Nat} {units : List DateTimeUnit}
    {jh : Jvm.JvmHeap TimeExt}
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit"
        (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray)) :
    valToKeyExt? jh (.heapRef listAddr) = some (.keyList (units.map TimeExt.timeUnit)) := by
  unfold valToKeyExt? valToKeyExtAux
  rw [hlist]
  simp only [List.lookup, BEq.rfl, harr]
  have hmap : (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)) =
      (units.map TimeExt.timeUnit).map (fun e => Jvm.JvmVal.ext e) := by
    simp [List.map_map]
  rw [hmap, mapM_valToKeyExtAux_ext jh 6 (units.map TimeExt.timeUnit)]
  rfl

theorem valToKeyExt_arrayList_timeUnits {listAddr arrAddr : Nat} {units : List TimeBasedUnit}
    {jh : Jvm.JvmHeap TimeExt}
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray)) :
    valToKeyExt? jh (.heapRef listAddr) =
      some (.keyList (units.map fun u => TimeExt.timeUnit (.timeBased u))) := by
  unfold valToKeyExt? valToKeyExtAux
  rw [hlist]
  simp only [List.lookup, BEq.rfl, harr]
  have hmap : (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))) =
      (units.map fun u => TimeExt.timeUnit (.timeBased u)).map (fun e => Jvm.JvmVal.ext e) := by
    simp [List.map_map]
  rw [hmap, mapM_valToKeyExtAux_ext jh 6 (units.map fun u => TimeExt.timeUnit (.timeBased u))]
  rfl

theorem runFast_joinKey_ext_list {left : TimeExt} {right : JvmVal} {rk : TimeExt} {hp : TimeHeap}
    (hr : valToKeyExt? jh right = some rk) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "joinKey"
          "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" :: rest)
        ⟨pc0, right :: .ext left :: .ext .composer :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.joinedKey left rk) :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface, valToKeyExt?, valToKeyExtAux]
  rw [show valToKeyExtAux jh 8 right = some rk from hr]

theorem listSetAt_eq_self {α : Type} (xs : List α) (idx : Nat) (v : α) (h : xs[idx]? = some v) :
    Compose.listSetAt xs idx v = xs := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
    cases idx with
    | zero =>
      simp at h
      subst h
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      dsimp only [Compose.listSetAt]
      rw [ih k h]

abbrev periodUntilDataKey (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String) : JvmVal :=
  .ext (.joinedKey (.joinedKey (.joinedKey (.instant start) (.clock clockId)) (.timeUnit u)) (.timeZone tz))

abbrev periodUntil1DataKey (start : Int64) (clockId : Nat) (tu : TimeBasedUnit) : JvmVal :=
  .ext (.joinedKey (.joinedKey (.instant start) (.clock clockId)) (.timeUnit (.timeBased tu)))

abbrev progressivePeriodUntilDataKey (start : Int64) (clockId : Nat) (units : List DateTimeUnit) (tz : String) :
    JvmVal :=
  .ext (.joinedKey (.joinedKey (.joinedKey (.instant start) (.clock clockId))
    (.keyList (units.map TimeExt.timeUnit))) (.timeZone tz))

abbrev progressivePeriodUntil1DataKey (start : Int64) (clockId : Nat) (units : List TimeBasedUnit) : JvmVal :=
  .ext (.joinedKey (.joinedKey (.instant start) (.clock clockId))
    (.keyList (units.map fun u => TimeExt.timeUnit (.timeBased u))))

theorem joinedKey4_beq_false (ceq : Nat → Nat → Bool)
    {s1 s2 : Int64} {c1 c2 : Nat} {u1 u2 : DateTimeUnit} {tz1 tz2 : String}
    (hne : s1 ≠ s2 ∨ clockEqWith ceq c1 c2 = false ∨ u1 ≠ u2 ∨ tz1 ≠ tz2) :
    composerBeqVal? ceq (periodUntilDataKey s1 c1 u1 tz1) (periodUntilDataKey s2 c2 u2 tz2) = some false := by
  dsimp only [periodUntilDataKey, composerBeqVal?, composerBeqTimeExt?]
  rcases hne with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

theorem joinedKey3_beq_false (ceq : Nat → Nat → Bool)
    {s1 s2 : Int64} {c1 c2 : Nat} {tu1 tu2 : TimeBasedUnit}
    (hne : s1 ≠ s2 ∨ clockEqWith ceq c1 c2 = false ∨ tu1 ≠ tu2) :
    composerBeqVal? ceq (periodUntil1DataKey s1 c1 tu1) (periodUntil1DataKey s2 c2 tu2) = some false := by
  dsimp only [periodUntil1DataKey, composerBeqVal?, composerBeqTimeExt?]
  rcases hne with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

theorem composerBeqTimeExtList?_map_timeUnit (ceq : Nat → Nat → Bool)
    (u1 u2 : List DateTimeUnit) :
    composerBeqTimeExt?.composerBeqTimeExtList? ceq (u1.map TimeExt.timeUnit) (u2.map TimeExt.timeUnit) =
      some (decide (u1 = u2)) := by
  induction u1 generalizing u2 with
  | nil =>
    cases u2 with
    | nil => rfl
    | cons _ _ => rfl
  | cons a as ih =>
    cases u2 with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, composerBeqTimeExt?.composerBeqTimeExtList?, composerBeqTimeExt?, ih bs]
      by_cases hab : a = b <;> by_cases htl : as = bs <;> simp [hab, htl]

theorem composerBeqTimeExtList?_map_timeBasedUnit (ceq : Nat → Nat → Bool)
    (u1 u2 : List TimeBasedUnit) :
    composerBeqTimeExt?.composerBeqTimeExtList? ceq
      (u1.map fun u => TimeExt.timeUnit (.timeBased u))
      (u2.map fun u => TimeExt.timeUnit (.timeBased u)) =
      some (decide (u1 = u2)) := by
  induction u1 generalizing u2 with
  | nil =>
    cases u2 with
    | nil => rfl
    | cons _ _ => rfl
  | cons a as ih =>
    cases u2 with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, composerBeqTimeExt?.composerBeqTimeExtList?, composerBeqTimeExt?, ih bs]
      by_cases hab : a = b <;> by_cases htl : as = bs <;> simp [hab, htl]

theorem joinedKey4_list_beq_false (ceq : Nat → Nat → Bool)
    {s1 s2 : Int64} {c1 c2 : Nat} {u1 u2 : List DateTimeUnit} {tz1 tz2 : String}
    (hne : s1 ≠ s2 ∨ clockEqWith ceq c1 c2 = false ∨ u1 ≠ u2 ∨ tz1 ≠ tz2) :
    composerBeqVal? ceq
      (progressivePeriodUntilDataKey s1 c1 u1 tz1) (progressivePeriodUntilDataKey s2 c2 u2 tz2) = some false := by
  dsimp only [progressivePeriodUntilDataKey, composerBeqVal?, composerBeqTimeExt?]
  rw [composerBeqTimeExtList?_map_timeUnit]
  rcases hne with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

theorem joinedKey3_list_beq_false (ceq : Nat → Nat → Bool)
    {s1 s2 : Int64} {c1 c2 : Nat} {u1 u2 : List TimeBasedUnit}
    (hne : s1 ≠ s2 ∨ clockEqWith ceq c1 c2 = false ∨ u1 ≠ u2) :
    composerBeqVal? ceq
      (progressivePeriodUntil1DataKey s1 c1 u1) (progressivePeriodUntil1DataKey s2 c2 u2) = some false := by
  dsimp only [progressivePeriodUntil1DataKey, composerBeqVal?, composerBeqTimeExt?]
  rw [composerBeqTimeExtList?_map_timeBasedUnit]
  rcases hne with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

/-! #### Compose runtime operations on the slot-table model -/

theorem runFast_startMovableGroup_fresh {dk : JvmVal} {key : UInt32} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "startMovableGroup" "(ILjava/lang/Object;)V" :: rest)
        ⟨pc0, dk :: .i32 key :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [], [], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh,
          ⟨⟨ins, [⟨key.toInt32, dk, []⟩], [⟨key.toInt32, dk, ([] : List JvmVal).length, none⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rfl

theorem runFast_startMovableGroup_hit {dk : JvmVal} {key : UInt32} {sl : List JvmVal}
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "startMovableGroup" "(ILjava/lang/Object;)V" :: rest)
        ⟨pc0, dk :: .i32 key :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨key.toInt32, dk, sl⟩], [], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh,
          ⟨⟨ins, [⟨key.toInt32, dk, sl⟩], [⟨key.toInt32, dk, 0, none⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface, Jvm.JvmVal.asI32?]
  have h : Compose.startMovableGroup? (composerBeqVal? ceq)
      (⟨ins, [⟨key.toInt32, dk, sl⟩], [], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) key.toInt32 dk =
      some ⟨ins, [⟨key.toInt32, dk, sl⟩], [⟨key.toInt32, dk, 0, none⟩], cells, nid, tr⟩ := by
    simp [Compose.startMovableGroup?, Compose.upsertGroup?, hdk]
  rw [h]

theorem runFast_startMovableGroup_miss {dk0 dk : JvmVal} {key : UInt32} {sl0 : List JvmVal}
    (hne : composerBeqVal? ceq dk0 dk = some false) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "startMovableGroup" "(ILjava/lang/Object;)V" :: rest)
        ⟨pc0, dk :: .i32 key :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨key.toInt32, dk0, sl0⟩], [], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh,
          ⟨⟨ins, [⟨key.toInt32, dk, []⟩], [⟨key.toInt32, dk, ([] : List JvmVal).length, none⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface, Jvm.JvmVal.asI32?]
  have h : Compose.startMovableGroup? (composerBeqVal? ceq)
      (⟨ins, [⟨key.toInt32, dk0, sl0⟩], [], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) key.toInt32 dk =
      some ⟨ins, [⟨key.toInt32, dk, []⟩], [⟨key.toInt32, dk, ([] : List JvmVal).length, none⟩], cells, nid, tr⟩ := by
    simp [Compose.startMovableGroup?, Compose.upsertGroup?, hne]
  rw [h]

theorem runFast_startMovableGroup_freshOrReset {dk : JvmVal} {key : UInt32}
    (hgroups : gs = [] ∨ ∃ dk0 sl0, gs = [⟨key.toInt32, dk0, sl0⟩] ∧
      composerBeqVal? ceq dk0 dk = some false) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "startMovableGroup" "(ILjava/lang/Object;)V" :: rest)
        ⟨pc0, dk :: .i32 key :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, gs, [], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh,
          ⟨⟨ins, [⟨key.toInt32, dk, []⟩], [⟨key.toInt32, dk, ([] : List JvmVal).length, none⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  rcases hgroups with rfl | ⟨dk0, sl0, rfl, hne⟩
  · exact runFast_startMovableGroup_fresh
  · exact runFast_startMovableGroup_miss hne

theorem runFast_rememberedValue {K : Int32} {dk : JvmVal} {sl : List JvmVal} {li : Option Nat}
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "rememberedValue" "()Ljava/lang/Object;" :: rest)
        ⟨pc0, .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext .composerEmpty :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length + 1, some sl.length⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface]
  have h : Compose.readRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) =
      some (none, ⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length + 1, some sl.length⟩], cells, nid, tr⟩) := by
    simp [Compose.readRememberSlot?, Compose.findGroup?, hdk]
  rw [h]
  rfl

theorem runFast_rememberedValue_hit {K : Int32} {dk v : JvmVal} {sl : List JvmVal} {idx : Nat} {li : Option Nat}
    (hslot : sl[idx]? = some v)
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "rememberedValue" "()Ljava/lang/Object;" :: rest)
        ⟨pc0, .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, v :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx + 1, some idx⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface]
  have h : Compose.readRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) =
      some (some v, ⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx + 1, some idx⟩], cells, nid, tr⟩) := by
    simp [Compose.readRememberSlot?, Compose.findGroup?, hdk, hslot]
  rw [h]
  rfl

theorem runFast_updateRememberedValue {K : Int32} {dk v : JvmVal} {sl : List JvmVal}
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "updateRememberedValue" "(Ljava/lang/Object;)V" ::
          rest)
        ⟨pc0, v :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length + 1, some sl.length⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl ++ [v]⟩], [⟨K, dk, (sl ++ [v]).length, none⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface]
  have h : Compose.writeRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length + 1, some sl.length⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) v =
      some ⟨ins, [⟨K, dk, sl ++ [v]⟩], [⟨K, dk, (sl ++ [v]).length, none⟩], cells, nid, tr⟩ := by
    simp [Compose.writeRememberSlot?, Compose.findGroup?, Compose.updateGroup?, hdk]
  rw [h]

theorem runFast_changedInstance {K : Int32} {dk v : JvmVal} {sl : List JvmVal} {li : Option Nat}
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "changedInstance" "(Ljava/lang/Object;)Z" :: rest)
        ⟨pc0, v :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 1 :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl ++ [v]⟩], [⟨K, dk, (sl ++ [v]).length, li⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface]
  have h : Compose.checkChangedSlot? (composerBeqVal? ceq) (beqTimeRef (refEqWith si))
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) v =
      some (true, ⟨ins, [⟨K, dk, sl ++ [v]⟩], [⟨K, dk, (sl ++ [v]).length, li⟩], cells, nid, tr⟩) := by
    simp [Compose.checkChangedSlot?, Compose.findGroup?, Compose.updateGroup?, hdk]
  rw [h]
  rfl

theorem runFast_changedInstance_hit {K : Int32} {dk v : JvmVal} {sl : List JvmVal} {idx : Nat} {li : Option Nat}
    (hslot : sl[idx]? = some v)
    (hv : beqTimeRef (refEqWith si) v v = true)
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "changedInstance" "(Ljava/lang/Object;)Z" :: rest)
        ⟨pc0, v :: .ext .composer :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 0 :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx + 1, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_composer_eq]
  dsimp only [mkTimeHooks]
  simp only [stepComposerInterface]
  have hset : Compose.listSetAt sl idx v = sl := listSetAt_eq_self sl idx v hslot
  have h : Compose.checkChangedSlot? (composerBeqVal? ceq) (beqTimeRef (refEqWith si))
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) v =
      some (false, ⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx + 1, li⟩], cells, nid, tr⟩) := by
    simp [Compose.checkChangedSlot?, Compose.findGroup?, Compose.updateGroup?, hdk, hslot, hv, hset]
  rw [h]
  rfl

theorem runFast_clockNow {C : Compose.ComposerModel JvmVal} {cid : Nat} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "kotlin/time/Clock" "now" "()Lkotlin/time/Instant;" :: rest)
        ⟨pc0, .ext (.clock cid) :: stk, locs, jh, ⟨C, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.instant (now r)) :: stk, locs, jh, ⟨C, cl, r + 1, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rfl

theorem runFast_produceState {K : Int32} {dk ch init : JvmVal} {sl : List JvmVal} {li : Option Nat} {cid : Nat}
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "androidx/compose/runtime/SnapshotStateKt" "produceState"
          "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;" ::
          rest)
        ⟨pc0, ch :: .ext .composer :: .ext (.closureRef cid) :: init :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.stateRef nid) :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl ++ [.ext (.stateRef nid)]⟩],
            [⟨K, dk, (sl ++ [Jvm.JvmVal.ext (TimeExt.stateRef nid)]).length, none⟩],
            (nid, init) :: cells, nid + 1, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step
  have hread : Compose.readRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) =
      some (none, ⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length + 1, some sl.length⟩], cells, nid, tr⟩) := by
    simp [Compose.readRememberSlot?, Compose.findGroup?, hdk]
  have hwrite : Compose.writeRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length + 1, some sl.length⟩], (nid, init) :: cells, nid + 1, tr⟩ :
        Compose.ComposerModel JvmVal) (.ext (.stateRef nid)) =
      some ⟨ins, [⟨K, dk, sl ++ [.ext (.stateRef nid)]⟩],
        [⟨K, dk, (sl ++ [Jvm.JvmVal.ext (TimeExt.stateRef nid)]).length, none⟩], (nid, init) :: cells, nid + 1, tr⟩ := by
    simp [Compose.writeRememberSlot?, Compose.findGroup?, Compose.updateGroup?, hdk]
  change (match Compose.readRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) with
    | some (some (Jvm.JvmVal.ext (TimeExt.stateRef sid)), comp1) =>
      Sum.inl (some (Jvm.JvmState.mk (pc + 1) (Jvm.JvmVal.ext (TimeExt.stateRef sid) :: stk) locs jh
        (TimeHeap.mk comp1 cl r now ut utm si ceq)))
    | some (_, comp1) =>
      match Compose.allocState comp1 init with
      | (sid, comp2) =>
        match Compose.writeRememberSlot? (composerBeqVal? ceq) comp2 (Jvm.JvmVal.ext (TimeExt.stateRef sid)) with
        | some comp3 =>
          Sum.inl (some (Jvm.JvmState.mk (pc + 1) (Jvm.JvmVal.ext (TimeExt.stateRef sid) :: stk) locs jh
            (TimeHeap.mk comp3 cl r now ut utm si ceq)))
        | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hread]
  dsimp only [Compose.allocState]
  rw [hwrite]

theorem runFast_produceState_hit {K : Int32} {dk ch init : JvmVal} {sl : List JvmVal} {idx sid cid : Nat}
    {li : Option Nat}
    (hslot : sl[idx]? = some (.ext (.stateRef sid)))
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "androidx/compose/runtime/SnapshotStateKt" "produceState"
          "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;" ::
          rest)
        ⟨pc0, ch :: .ext .composer :: .ext (.closureRef cid) :: init :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.stateRef sid) :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx + 1, some idx⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step
  have hread : Compose.readRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) =
      some (some (.ext (.stateRef sid)), ⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx + 1, some idx⟩], cells, nid, tr⟩) := by
    simp [Compose.readRememberSlot?, Compose.findGroup?, hdk, hslot]
  change (match Compose.readRememberSlot? (composerBeqVal? ceq)
      (⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩ : Compose.ComposerModel JvmVal) with
    | some (some (Jvm.JvmVal.ext (TimeExt.stateRef sid0)), comp1) =>
      Sum.inl (some (Jvm.JvmState.mk (pc + 1) (Jvm.JvmVal.ext (TimeExt.stateRef sid0) :: stk) locs jh
        (TimeHeap.mk comp1 cl r now ut utm si ceq)))
    | some (_, comp1) =>
      match Compose.allocState comp1 init with
      | (sid0, comp2) =>
        match Compose.writeRememberSlot? (composerBeqVal? ceq) comp2 (Jvm.JvmVal.ext (TimeExt.stateRef sid0)) with
        | some comp3 =>
          Sum.inl (some (Jvm.JvmState.mk (pc + 1) (Jvm.JvmVal.ext (TimeExt.stateRef sid0) :: stk) locs jh
            (TimeHeap.mk comp3 cl r now ut utm si ceq)))
        | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hread]

theorem runFast_stateGetValue {sid nid' : Nat} {v : JvmVal} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/State" "getValue" "()Ljava/lang/Object;" :: rest)
        ⟨pc0, .ext (.stateRef sid) :: stk, locs, jh,
          ⟨⟨ins, gs, gst, (sid, v) :: cells, nid', tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, v :: stk, locs, jh, ⟨⟨ins, gs, gst, (sid, v) :: cells, nid', tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rw [iface_state_eq]
  dsimp only [mkTimeHooks]
  rw [stepComposer_getValue]
  have h : Compose.readState (⟨ins, gs, gst, (sid, v) :: cells, nid', tr⟩ : Compose.ComposerModel JvmVal) sid =
      some v := by
    simp [Compose.readState]
  simp only [h]

theorem runFast_endMovableGroup {fr : Compose.ActiveGroupFrame JvmVal} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "androidx/compose/runtime/Composer" "endMovableGroup" "()V" :: rest)
        ⟨pc0, .ext .composer :: stk, locs, jh,
          ⟨⟨ins, gs, fr :: gst, cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, ⟨⟨ins, gs, gst, cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step
  rfl

/-! #### Simple instruction steps with explicit results -/

theorem runFast_load {n : Nat} {v : JvmVal} {hp : TimeHeap} (instr : JvmInstr)
    (hi : instr = .iload n ∨ instr = .aload n) (hv : locs n = v) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (instr :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  rcases hi with rfl | rfl <;>
  · apply Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) _ rfl
    rw [← hv]
    rfl

theorem runFast_iconst {c : UInt32} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.iconst c :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 c :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) rfl rfl

theorem runFast_iand {a b : UInt32} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.iand :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a &&& b) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) rfl rfl

theorem runFast_ixor {a b : UInt32} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.ixor :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a ^^^ b) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) rfl rfl

theorem runFast_goto' {t : Nat} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.goto t :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog t (prog.drop t) ⟨t, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl)]
  rfl

theorem runFast_if_icmple' {t : Nat} {a b : UInt32} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.if_icmple t :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      if a.toBitVec.sle b.toBitVec then
        Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog t (prog.drop t) ⟨t, stk, locs, jh, hp⟩
      else Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmple]

theorem runFast_if_icmpne' {t : Nat} {a b : UInt32} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.if_icmpne t :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      if !(a == b) then
        Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog t (prog.drop t) ⟨t, stk, locs, jh, hp⟩
      else Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmpne]

theorem runFast_ifne_one {t : Nat} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.ifne t :: rest)
        ⟨pc0, .i32 1 :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog t (prog.drop t) ⟨t, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifne]
  rfl

theorem runFast_ifne_nz {t : Nat} {v : UInt32} {hp : TimeHeap} (hnz : (v == 0) = false) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.ifne t :: rest)
        ⟨pc0, .i32 v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog t (prog.drop t) ⟨t, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifne, hnz]
  rfl

theorem runFast_ifne_zero {t : Nat} {v : UInt32} {hp : TimeHeap} (hz : (v == 0) = true := by rfl) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.ifne t :: rest)
        ⟨pc0, .i32 v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifne, hz]
  rfl

theorem runFast_isTrace {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if hp.composer.traceEnabled then 1 else 0) :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step
  rfl

theorem runFast_ifeq_lit {t : Nat} {c : UInt32} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.ifeq t :: rest)
        ⟨pc0, .i32 c :: stk, locs, jh, hp⟩ =
      if c == 0 then
        Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog t (prog.drop t) ⟨t, stk, locs, jh, hp⟩
      else Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifeq]

theorem runFast_traceEventStart {a b c e : JvmVal} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "androidx/compose/runtime/ComposerKt" "traceEventStart" "(IIILjava/lang/String;)V" :: rest)
        ⟨pc0, a :: b :: c :: e :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step
  rfl

theorem runFast_traceEventEnd {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "androidx/compose/runtime/ComposerKt" "traceEventEnd" "()V" :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step
  rfl

theorem runFast_markerEnd {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "androidx/compose/runtime/ComposerKt" "sourceInformationMarkerEnd"
          "(Landroidx/compose/runtime/Composer;)V" :: rest)
        ⟨pc0, .ext .composer :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step
  rfl

theorem runFast_areturn' {v : JvmVal} {hp : TimeHeap} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg d subFuel) (f + 1) prog pc (.areturn :: rest)
        ⟨pc0, v :: stk, locs, jh, hp⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, hp⟩) := by
  rw [Jvm.runJvmResFast_step_nonbranch _ f prog pc .areturn rest _ rfl (by simp)]
  cases d <;> rfl

/-! #### Trace prologue/epilogue and `$changed`-bit segments -/

/-- Whether the `$changed` bits leave the parameter's stability uncertain, so the composable calls
`changedInstance` on it (the `$changed & m1 ^ x1 > c1` test). -/
def changedSlotChecked (changed m1 x1 c1 : UInt32) : Bool :=
  !(((changed &&& m1) ^^^ x1).toBitVec.sle c1.toBitVec)

/-- The value the `$changed`-bit segment pushes on the first composition (where `changedInstance` is true). -/
def changedBit (changed m1 x1 c1 m2 c2 : UInt32) : UInt32 :=
  if changedSlotChecked changed m1 x1 c1 then 1 else if (changed &&& m2) == c2 then 1 else 0

/-- The remember slots after the `$changed`-bit segment. -/
def slotsAfterChanged (changed m1 x1 c1 : UInt32) (sl : List JvmVal) (v : JvmVal) : List JvmVal :=
  if changedSlotChecked changed m1 x1 c1 then sl ++ [v] else sl

theorem runFast_traceStart {F t n : Nat} {K X : UInt32} {s : String}
    (ht : t = pc + 7) (hrest : prog.drop t = rest) (hF : F = f + 7) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) F prog pc
        (.invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: .ifeq t ::
          .iconst K :: .iload n :: .iconst X :: .ldcStr s ::
          .invokestatic "androidx/compose/runtime/ComposerKt" "traceEventStart" "(IIILjava/lang/String;)V" :: rest)
        ⟨pc0, stk, locs, jh, ⟨⟨ins, gs, gst, cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel)
        ((if tr then 0 else 5) + f) prog t (prog.drop t)
        ⟨t, stk, locs, jh, ⟨⟨ins, gs, gst, cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  subst hF
  rw [runFast_isTrace, runFast_ifeq_lit]
  cases tr
  · simp only [Bool.false_eq_true, ↓reduceIte, Jvm.ui32_beq_0_0]
    rw [Nat.add_comm 5 f]
  · simp only [↓reduceIte, Jvm.ui32_beq_1_0, Bool.false_eq_true]
    rw [runFast_iconst, runFast_load _ (Or.inl rfl) rfl, runFast_iconst,
      Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) rfl rfl, runFast_traceEventStart, Nat.zero_add]
    subst ht
    rw [hrest]

theorem runFast_traceEnd {F t c ret : Nat} {v : JvmVal} {hp : TimeHeap} {rest' : List JvmInstr}
    (ht : t = pc + 3)
    (hrest : prog.drop t = .aload c ::
      .invokestatic "androidx/compose/runtime/ComposerKt" "sourceInformationMarkerEnd"
        "(Landroidx/compose/runtime/Composer;)V" :: .aload ret :: .areturn :: rest')
    (hc : locs c = .ext .composer) (hv : locs ret = v) (hF : F = f + 7) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) F prog pc
        (.invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: .ifeq t ::
          .invokestatic "androidx/compose/runtime/ComposerKt" "traceEventEnd" "()V" :: .aload c ::
          .invokestatic "androidx/compose/runtime/ComposerKt" "sourceInformationMarkerEnd"
            "(Landroidx/compose/runtime/Composer;)V" :: .aload ret :: .areturn :: rest')
        ⟨pc0, stk, locs, jh, hp⟩ =
      some (v, ⟨t + 3, v :: stk, locs, jh, hp⟩) := by
  subst ht hF
  rw [runFast_isTrace, runFast_ifeq_lit]
  cases htr : hp.composer.traceEnabled
  · simp only [Bool.false_eq_true, ↓reduceIte, Jvm.ui32_beq_0_0]
    rw [hrest, runFast_load _ (Or.inr rfl) hc, runFast_markerEnd, runFast_load _ (Or.inr rfl) hv,
      runFast_areturn']
  · simp only [↓reduceIte, Jvm.ui32_beq_1_0, Bool.false_eq_true]
    rw [runFast_traceEventEnd, runFast_load _ (Or.inr rfl) hc, runFast_markerEnd,
      runFast_load _ (Or.inr rfl) hv, runFast_areturn']

theorem runFast_changedSeg {F q p0 n c a : Nat} {changed m1 x1 c1 m2 c2 : UInt32} {va dk : JvmVal}
    {K : Int32} {sl : List JvmVal} {li : Option Nat}
    (hn : locs n = .i32 changed) (hc : locs c = .ext .composer) (ha : locs a = va)
    (hd1 : prog.drop (q + 5) = .iload n :: .iconst m2 :: .iand :: .iconst c2 :: .if_icmpne (q + 12) ::
      .iconst 1 :: .goto (q + 13) :: .iconst 0 :: rest)
    (hd2 : prog.drop (q + 10) = .iconst 1 :: .goto (q + 13) :: .iconst 0 :: rest)
    (hd3 : prog.drop (q + 12) = .iconst 0 :: rest)
    (hd4 : prog.drop (q + 13) = rest) (hF : F = f + 8)
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) F prog q
        (.if_icmple (q + 5) :: .aload c :: .aload a ::
          .invokeinterface "androidx/compose/runtime/Composer" "changedInstance" "(Ljava/lang/Object;)Z" ::
          .ifne (q + 10) :: .iload n :: .iconst m2 :: .iand :: .iconst c2 :: .if_icmpne (q + 12) ::
          .iconst 1 :: .goto (q + 13) :: .iconst 0 :: rest)
        ⟨p0, .i32 c1 :: .i32 ((changed &&& m1) ^^^ x1) :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, sl.length, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel)
        ((if !changedSlotChecked changed m1 x1 c1 && (changed &&& m2) == c2 then 0 else 1) + f) prog (q + 13)
        rest
        ⟨q + 13, .i32 (changedBit changed m1 x1 c1 m2 c2) :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, slotsAfterChanged changed m1 x1 c1 sl va⟩],
            [⟨K, dk, (slotsAfterChanged changed m1 x1 c1 sl va).length, li⟩], cells, nid, tr⟩,
            cl, r, now, ut, utm, si, ceq⟩⟩ := by
  subst hF
  rw [runFast_if_icmple']
  cases hA : changedSlotChecked changed m1 x1 c1
  · have hle : ((changed &&& m1) ^^^ x1).toBitVec.sle c1.toBitVec = true := by
      simpa [changedSlotChecked] using hA
    simp only [hle, ↓reduceIte]
    rw [hd1, runFast_load _ (Or.inl rfl) hn, runFast_iconst, runFast_iand, runFast_iconst,
      runFast_if_icmpne']
    cases hB : (changed &&& m2) == c2
    · simp only [Bool.not_false, ↓reduceIte]
      rw [hd3, runFast_iconst]
      simp only [changedBit, slotsAfterChanged, hA, hB, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      rw [Nat.add_comm 1 f]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runFast_iconst, runFast_goto', hd4]
      simp only [changedBit, slotsAfterChanged, hA, hB, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.and_self, Nat.zero_add]
  · have hle : ((changed &&& m1) ^^^ x1).toBitVec.sle c1.toBitVec = false := by
      simpa [changedSlotChecked] using hA
    simp only [hle, Bool.false_eq_true, ↓reduceIte]
    rw [runFast_load _ (Or.inr rfl) hc, runFast_load _ (Or.inr rfl) ha, runFast_changedInstance hdk, runFast_ifne_one,
      hd2, runFast_iconst, runFast_goto', hd4]
    simp only [changedBit, slotsAfterChanged, hA, ↓reduceIte, Bool.not_true, Bool.false_and,
      Bool.false_eq_true]
    rw [Nat.add_comm 1 f]

theorem runFast_changedSeg_hit {F q p0 n c a idx : Nat} {changed m1 x1 c1 m2 c2 : UInt32} {va dk : JvmVal}
    {K : Int32} {sl : List JvmVal} {li : Option Nat}
    (hn : locs n = .i32 changed) (hc : locs c = .ext .composer) (ha : locs a = va)
    (hnotForce : ((changed &&& m2) == c2) = false)
    (hslot : changedSlotChecked changed m1 x1 c1 = true → sl[idx]? = some va)
    (hd1 : prog.drop (q + 5) = .iload n :: .iconst m2 :: .iand :: .iconst c2 :: .if_icmpne (q + 12) ::
      .iconst 1 :: .goto (q + 13) :: .iconst 0 :: rest)
    (hd3 : prog.drop (q + 12) = .iconst 0 :: rest)
    (hF : F = f + 12)
    (hva : beqTimeRef (refEqWith si) va va = true)
    (hdk : composerBeqVal? ceq dk dk = some true := by
      exact composerBeqVal?_refl_ext _ _ (by
        simp [isModeledKeyExt, isModeledKeyExtList_map_timeUnit, isModeledKeyExtList_map_timeBasedUnit])) :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) F prog q
        (.if_icmple (q + 5) :: .aload c :: .aload a ::
          .invokeinterface "androidx/compose/runtime/Composer" "changedInstance" "(Ljava/lang/Object;)Z" ::
          .ifne (q + 10) :: .iload n :: .iconst m2 :: .iand :: .iconst c2 :: .if_icmpne (q + 12) ::
          .iconst 1 :: .goto (q + 13) :: .iconst 0 :: rest)
        ⟨p0, .i32 c1 :: .i32 ((changed &&& m1) ^^^ x1) :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩], [⟨K, dk, idx, li⟩], cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel)
        ((if changedSlotChecked changed m1 x1 c1 then 1 else 5) + f) prog (q + 13) rest
        ⟨q + 13, .i32 0 :: stk, locs, jh,
          ⟨⟨ins, [⟨K, dk, sl⟩],
            [⟨K, dk, idx + (if changedSlotChecked changed m1 x1 c1 then 1 else 0), li⟩],
            cells, nid, tr⟩, cl, r, now, ut, utm, si, ceq⟩⟩ := by
  subst hF
  rw [runFast_if_icmple']
  cases hA : changedSlotChecked changed m1 x1 c1
  · have hle : ((changed &&& m1) ^^^ x1).toBitVec.sle c1.toBitVec = true := by
      simpa [changedSlotChecked] using hA
    simp only [hle, ↓reduceIte]
    rw [hd1, runFast_load _ (Or.inl rfl) hn, runFast_iconst, runFast_iand, runFast_iconst,
      runFast_if_icmpne', hnotForce]
    simp only [Bool.not_false, ↓reduceIte]
    rw [hd3, runFast_iconst]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.add_comm 5 f]
  · have hle : ((changed &&& m1) ^^^ x1).toBitVec.sle c1.toBitVec = false := by
      simpa [changedSlotChecked] using hA
    simp only [hle, Bool.false_eq_true, ↓reduceIte]
    rw [runFast_load _ (Or.inr rfl) hc, runFast_load _ (Or.inr rfl) ha,
      runFast_changedInstance_hit (hslot hA) hva hdk, runFast_ifne_zero,
      runFast_load _ (Or.inl rfl) hn, runFast_iconst, runFast_iand, runFast_iconst,
      runFast_if_icmpne', hnotForce]
    simp only [Bool.not_false, ↓reduceIte]
    rw [hd3, runFast_iconst]
    rw [Nat.add_comm 1 f]

set_option maxRecDepth 2048 in
theorem runFast_initClosure_periodUntil {cont clockV tzV thisV unitV : JvmVal}
    {C : Compose.ComposerModel JvmVal} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokespecial "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "<init>"
          "(Lkotlinx/datetime/DateTimeUnit;Lkotlin/time/Instant;Lkotlinx/datetime/TimeZone;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V" ::
          rest)
        ⟨pc0, cont :: clockV :: tzV :: thisV :: unitV ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" :: stk, locs, jh,
          ⟨C, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.closureRef cl.size) :: stk, locs, jh,
          ⟨C, cl.push ("PeriodUntilKt$periodUntil$2$1", [unitV, thisV, tzV, clockV]), r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokespecial_step
  rfl

theorem runFast_initClosure_periodUntil_1 {cont clockV unitV thisV : JvmVal}
    {C : Compose.ComposerModel JvmVal} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokespecial "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "<init>"
          "(Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V" ::
          rest)
        ⟨pc0, cont :: clockV :: unitV :: thisV ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" :: stk, locs, jh,
          ⟨C, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.closureRef cl.size) :: stk, locs, jh,
          ⟨C, cl.push ("PeriodUntilKt$periodUntil$4$1", [thisV, unitV, clockV]), r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokespecial_step
  rfl

theorem runFast_initClosure_progressivePeriodUntil {cont tzV thisV clockV listV : JvmVal}
    {C : Compose.ComposerModel JvmVal} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokespecial "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "<init>"
          "(Ljava/util/List;Lkotlin/time/Clock;Lkotlin/time/Instant;Lkotlinx/datetime/TimeZone;Lkotlin/coroutines/Continuation;)V" ::
          rest)
        ⟨pc0, cont :: tzV :: thisV :: clockV :: listV ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" :: stk, locs, jh,
          ⟨C, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.closureRef cl.size) :: stk, locs, jh,
          ⟨C, cl.push ("PeriodUntilKt$progressivePeriodUntil$2$1", [listV, clockV, thisV, tzV]),
            r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokespecial_step
  rfl

theorem runFast_initClosure_progressivePeriodUntil_1 {cont thisV clockV listV : JvmVal}
    {C : Compose.ComposerModel JvmVal} :
    Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokespecial "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "<init>"
          "(Ljava/util/List;Lkotlin/time/Clock;Lkotlin/time/Instant;Lkotlin/coroutines/Continuation;)V" ::
          rest)
        ⟨pc0, cont :: thisV :: clockV :: listV ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" ::
          .allocRef "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" :: stk, locs, jh,
          ⟨C, cl, r, now, ut, utm, si, ceq⟩⟩ =
      Jvm.runJvmResFast (mkTimeHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.closureRef cl.size) :: stk, locs, jh,
          ⟨C, cl.push ("PeriodUntilKt$progressivePeriodUntil$4$1", [listV, clockV, thisV]),
            r, now, ut, utm, si, ceq⟩⟩ := by
  apply Jvm.runJvmResFast_invokespecial_step
  rfl

end ComposerSteps



/-! ### Calls to the progressive helpers from a composable -/

theorem lookup_periodUntilWithProgressiveUnits :
    timeProgLookup
      "PeriodUntilKt.periodUntilWithProgressiveUnits:(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;" =
      some PeriodUntilKt_periodUntilWithProgressiveUnits_prog := by
  simp only [timeProgLookup, String.reduceEq, ↓reduceIte]

theorem lookup_periodUntilWithProgressiveUnits_1 :
    timeProgLookup
      "PeriodUntilKt.periodUntilWithProgressiveUnits:(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;" =
      some PeriodUntilKt_periodUntilWithProgressiveUnits_1_prog := by
  simp only [timeProgLookup, String.reduceEq, ↓reduceIte]

set_option maxRecDepth 4096 in
theorem tags_periodUntilWithProgressiveUnits :
    Jvm.parseMethodParamTags
      "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;" =
      ['L', 'L', 'L', 'L'] := by decide

set_option maxRecDepth 4096 in
theorem tags_periodUntilWithProgressiveUnits_1 :
    Jvm.parseMethodParamTags "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;" =
      ['L', 'L', 'L'] := by decide

/-- Calling `periodUntilWithProgressiveUnits` (with a time zone) from a composable: the call returns the model's
pair; the JVM heap afterwards (holding the helper's temporary lists) keeps clean statics. -/
theorem runFast_call_periodUntilWithProgressiveUnits {resolveProg : String → Option (List JvmInstr)}
    (hext : ExtendsTimeProgs resolveProg) {d1 subFuel : Nat} (hd1 : 3 ≤ d1) (hsf : 50 ≤ subFuel)
    {start other : Int64} {units : List DateTimeUnit} {tz : String}
    (hneUnits : units ≠ []) (hlen31 : units.length < 2 ^ 31) (hfuel : 70 * units.length + 70 ≤ subFuel)
    {hp : TimeHeap}
    (hNotMin : ∀ u ∈ units, periodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start other u tz) u) u)
    {listAddr arrAddr : Nat} {jh : Jvm.JvmHeap TimeExt} (hc : HasTimeStaticsClean jh)
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit" (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray)) :
    ∃ resPair jh',
      periodUntilWithProgressiveUnitsModel
          (units.map fun u => (u, periodUntilWithUnitModel (hp.untilTz start other u tz) u)) = some resPair ∧
      HasTimeStaticsClean jh' ∧
      (∀ a < jh.objects.size, jh'.get? a = jh.get? a) ∧
      ∀ (f pc pc0 : Nat) (prog rest : List JvmInstr) (stk : List JvmVal) (locs : Nat → JvmVal),
        Jvm.runJvmResFast (mkTimeHooks resolveProg (d1 + 1) subFuel) (f + 1) prog pc
            (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
              "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;" ::
              rest)
            ⟨pc0, .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: stk,
              locs, jh, hp⟩ =
          Jvm.runJvmResFast (mkTimeHooks resolveProg (d1 + 1) subFuel) f prog (pc + 1) rest
            ⟨pc + 1, .pair (.ext (.timeUnit resPair.1)) (.ext (.period resPair.2)) :: stk, locs, jh', hp⟩ := by
  obtain ⟨resPair, endSt, hmod, hrun, hcEnd, hhp, hpres⟩ :=
    periodUntilWithProgressiveUnits_equiv resolveProg hext d1 subFuel subFuel hd1 hsf start other units tz
      hneUnits hlen31 hfuel hp hNotMin listAddr arrAddr jh hc hlist harr
  refine ⟨resPair, endSt.jvmHeap, hmod, hcEnd, hpres, ?_⟩
  intro f pc pc0 prog rest stk locs
  have hprog : resolveProg
      "PeriodUntilKt.periodUntilWithProgressiveUnits:(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;" =
      some PeriodUntilKt_periodUntilWithProgressiveUnits_prog := hext _ _ lookup_periodUntilWithProgressiveUnits
  have hstep : Jvm.stepInstr (mkTimeHooks resolveProg (d1 + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
        "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;")
      ⟨pc, .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: stk,
        locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .pair (.ext (.timeUnit resPair.1)) (.ext (.period resPair.2)) :: stk, locs,
        endSt.jvmHeap, hp⟩) := by
    dsimp only [Jvm.stepInstr]
    have hs := stepPeriodUntilKtStatic (resolveProg := resolveProg) (d1 := d1) (subFuel := subFuel)
      (st := ⟨pc, .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: stk,
        locs, jh, hp⟩)
      (method := "periodUntilWithProgressiveUnits")
      (desc := "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;")
      (tags := ['L', 'L', 'L', 'L'])
      (args := [.ext (.instant start), .ext (.instant other), .heapRef listAddr, .ext (.timeZone tz)])
      (stkRest := stk) (res := unitPairVal resPair.1 resPair.2) (endSt := endSt)
      tags_periodUntilWithProgressiveUnits rfl rfl hprog hrun
    rw [hs, hhp]
    rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (mkTimeHooks resolveProg (d1 + 1) subFuel) rfl (by simp) hstep rfl

/-- Calling `periodUntilWithProgressiveUnits` (`TimeBased` units) from a composable. -/
theorem runFast_call_periodUntilWithProgressiveUnits_1 {resolveProg : String → Option (List JvmInstr)}
    (hext : ExtendsTimeProgs resolveProg) {d1 subFuel : Nat} (hd1 : 3 ≤ d1) (hsf : 50 ≤ subFuel)
    {start other : Int64} {units : List TimeBasedUnit}
    (hneUnits : units ≠ []) (hlen31 : units.length < 2 ^ 31) (hfuel : 70 * units.length + 70 ≤ subFuel)
    {hp : TimeHeap}
    (hNotMin : ∀ u ∈ units, timePeriodNoAbsMin (periodUntilWithUnitTimeModel (hp.untilTime start other u) u) u)
    {listAddr arrAddr : Nat} {jh : Jvm.JvmHeap TimeExt} (hc : HasTimeStaticsClean jh)
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray)) :
    ∃ resPair jh',
      periodUntilWithProgressiveUnitsTimeModel
          (units.map fun u => (u, periodUntilWithUnitTimeModel (hp.untilTime start other u) u)) = some resPair ∧
      HasTimeStaticsClean jh' ∧
      (∀ a < jh.objects.size, jh'.get? a = jh.get? a) ∧
      ∀ (f pc pc0 : Nat) (prog rest : List JvmInstr) (stk : List JvmVal) (locs : Nat → JvmVal),
        Jvm.runJvmResFast (mkTimeHooks resolveProg (d1 + 1) subFuel) (f + 1) prog pc
            (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
              "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;" :: rest)
            ⟨pc0, .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: stk, locs, jh, hp⟩ =
          Jvm.runJvmResFast (mkTimeHooks resolveProg (d1 + 1) subFuel) f prog (pc + 1) rest
            ⟨pc + 1, .pair (.ext (.timeUnit (.timeBased resPair.1))) (.ext (.period resPair.2)) :: stk, locs, jh',
              hp⟩ := by
  obtain ⟨resPair, endSt, hmod, hrun, hcEnd, hhp, hpres⟩ :=
    periodUntilWithProgressiveUnits_1_equiv resolveProg hext d1 subFuel subFuel hd1 hsf start other units
      hneUnits hlen31 hfuel hp hNotMin listAddr arrAddr jh hc hlist harr
  refine ⟨resPair, endSt.jvmHeap, hmod, hcEnd, hpres, ?_⟩
  intro f pc pc0 prog rest stk locs
  have hprog : resolveProg
      "PeriodUntilKt.periodUntilWithProgressiveUnits:(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;" =
      some PeriodUntilKt_periodUntilWithProgressiveUnits_1_prog := hext _ _ lookup_periodUntilWithProgressiveUnits_1
  have hstep : Jvm.stepInstr (mkTimeHooks resolveProg (d1 + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
        "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;")
      ⟨pc, .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .pair (.ext (.timeUnit (.timeBased resPair.1))) (.ext (.period resPair.2)) :: stk, locs,
        endSt.jvmHeap, hp⟩) := by
    dsimp only [Jvm.stepInstr]
    have hs := stepPeriodUntilKtStatic (resolveProg := resolveProg) (d1 := d1) (subFuel := subFuel)
      (st := ⟨pc, .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: stk, locs, jh, hp⟩)
      (method := "periodUntilWithProgressiveUnits")
      (desc := "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;")
      (tags := ['L', 'L', 'L'])
      (args := [.ext (.instant start), .ext (.instant other), .heapRef listAddr])
      (stkRest := stk) (res := unitTimePairVal resPair.1 resPair.2) (endSt := endSt)
      tags_periodUntilWithProgressiveUnits_1 rfl rfl hprog hrun
    rw [hs, hhp]
    rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (mkTimeHooks resolveProg (d1 + 1) subFuel) rfl (by simp) hstep rfl

section Tactics

open Lean Elab Tactic Meta

/-- Closes every goal after the main one by `rfl` (default transparency), keeping the main goal first. -/
elab "close_side_rfl" : tactic => do
  let gs ← getGoals
  match gs with
  | [] => return
  | g :: rest =>
    let mut keep : Array MVarId := #[g]
    for s in rest do
      if ← s.isAssigned then continue
      try s.refl catch _ => keep := keep.push s
    setGoals (← keep.toList.filterM fun m => return !(← m.isAssigned))

/-- Runs `tac` on every goal after the main one, keeping the goals it does not close. -/
elab "side_goals " tac:tacticSeq : tactic => do
  let gs ← getGoals
  match gs with
  | [] => return
  | g :: rest =>
    let mut keep : Array MVarId := #[g]
    for s in rest do
      if ← s.isAssigned then continue
      setGoals [s]
      try
        evalTactic tac
        keep := keep ++ (← getGoals).toArray
      catch _ => keep := keep.push s
    setGoals keep.toList

/-- Normalizes the fast-run arguments, rewrites with the given step lemmas, closes their side conditions by `rfl`,
and continues with the block stepper. -/
macro "trw " "[" ts:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (time_norm_run_args; rw [$ts,*]; close_side_rfl; time_step_blk))

/-- `time_rfl_step` after normalizing the fast-run arguments. -/
macro "trfl" : tactic => `(tactic| (time_norm_run_args; time_rfl_step))

end Tactics

/-! #### Initial / key-reset composition helpers and theorems -/

def periodUntilSlots (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (closureIdx stateId : Nat) : List JvmVal :=
  (slotsAfterChanged changed 112 48 32
    [.ext (.period p0), .ext (.timeUnit u), .ext (.instant start), .ext (.timeZone tz)]
    (.ext (.clock clockId)) ++ [.ext (.closureRef closureIdx)]) ++ [.ext (.stateRef stateId)]

def periodUntil1Slots (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (closureIdx stateId : Nat) : List JvmVal :=
  (slotsAfterChanged changed 112 48 32
    [.ext (.period p0), .ext (.instant start), .ext (.timeUnit (.timeBased tu))]
    (.ext (.clock clockId)) ++ [.ext (.closureRef closureIdx)]) ++ [.ext (.stateRef stateId)]

theorem periodUntil_freshOrReset_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 50 ≤ subFuel) (hf : 200 ≤ fuel)
    (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String) (changed : UInt32)
    (hp : TimeHeap) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = [] ∨
      ∃ dk0 sl0, hp.composer.groups = [⟨(2218068038 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? hp.clockEq dk0 (periodUntilDataKey start clockId u tz) = some false)
    (hstack : hp.composer.groupStack = []) :
    let p0 := periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u
    ∃ endSt,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit u)), (3, .ext (.timeZone tz)), (4, .ext .composer), (5, .i32 changed)] hp jh) =
        some (.ext (.period p0), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.clockNow = hp.clockNow ∧
      endSt.heap.untilTz = hp.untilTz ∧
      endSt.heap.untilTime = hp.untilTime ∧
      endSt.heap.sameInstance = hp.sameInstance ∧
      endSt.heap.clockEq = hp.clockEq ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$periodUntil$2$1",
        [.ext (.timeUnit u), .ext (.instant start), .ext (.timeZone tz), .ext (.clock clockId)]) ∧
      endSt.heap.composer.groups =
        [⟨(2218068038 : UInt32).toInt32, periodUntilDataKey start clockId u tz,
          periodUntilSlots start clockId u tz changed p0 hp.closures.size hp.composer.nextStateId⟩] ∧
      endSt.heap.composer.stateCells =
        (hp.composer.nextStateId, .ext (.period p0)) :: hp.composer.stateCells ∧
      endSt.heap.composer.nextStateId = hp.composer.nextStateId + 1 ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨⟨ins, groups, gstack, cells, nid, trace⟩, closures, reads, now, untilTz, untilTime, sameInst, clockEq⟩ := hp
  dsimp only at hgroups hstack ⊢
  subst hstack
  apply Exists.intro
  refine ⟨Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, ?_⟩
  simp only [initTimeJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
  conv => lhs; arg 5; dsimp only [PeriodUntilKt_periodUntil_prog]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  trfl
  trw [runFast_traceStart rfl]
  trfl
  trfl
  trfl
  trw [runFast_startMovableGroup_freshOrReset hgroups]
  trfl
  trfl
  trw [runFast_rememberedValue]
  trw [runFast_getstatic_clean (hc _ _) (by rfl)]
  trfl
  trw [runFast_if_acmpne_fallthrough rfl]
  trw [runFast_clockNow]
  trw [runFast_call_periodUntilWithUnit hext (by omega) hsf]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_markerEnd]
  trfl
  trw [runFast_changedInstance]
  trw [runFast_changedInstance]
  trw [runFast_changedInstance]
  trw [runFast_changedSeg (changed := changed) (va := .ext (.clock clockId))]
  trw [runFast_rememberedValue]
  trw [runFast_ifne_nz]
  side_goals (unfold changedBit; split <;> (try split) <;> rfl)
  trfl
  trw [runFast_initClosure_periodUntil]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_markerEnd]
  trw [runFast_produceState]
  trw [runFast_stateGetValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_endMovableGroup]
  trw [runFast_traceEnd rfl]
  all_goals first
    | (with_unfolding_all rfl)
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Instant.periodUntil(clock, unit, timeZone)` on its first composition returns the period of whole `unit`s from
`this` to one clock reading, remembers it as the produced state's initial value, and allocates the producer. -/
theorem periodUntil_initialComposition_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 50 ≤ subFuel) (hf : 200 ≤ fuel)
    (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String) (changed : UInt32)
    (hp : TimeHeap) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    ∃ endSt,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit u)), (3, .ext (.timeZone tz)), (4, .ext .composer), (5, .i32 changed)] hp jh) =
        some (.ext (.period (periodUntilWithUnitModel
          (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u)), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$periodUntil$2$1",
        [.ext (.timeUnit u), .ext (.instant start), .ext (.timeZone tz), .ext (.clock clockId)]) ∧
      endSt.heap.composer.stateCells = (hp.composer.nextStateId, .ext (.period (periodUntilWithUnitModel
          (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u))) :: hp.composer.stateCells ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨endSt, hrun, hjh, hreads, _, _, _, _, _, hcl, _, hcells, _, hgst⟩ :=
    periodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start clockId u tz changed
      hp jh hc (Or.inl hgroups) hstack
  exact ⟨endSt, hrun, hjh, hreads, hcl, hcells, hgst⟩

theorem periodUntil_1_freshOrReset_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 40 ≤ subFuel) (hf : 200 ≤ fuel)
    (start : Int64) (clockId : Nat) (tu : TimeBasedUnit) (changed : UInt32)
    (hp : TimeHeap) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = [] ∨
      ∃ dk0 sl0, hp.composer.groups = [⟨(2244346796 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? hp.clockEq dk0 (periodUntil1DataKey start clockId tu) = some false)
    (hstack : hp.composer.groupStack = []) :
    let p0 := periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) tu) tu
    ∃ endSt,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit (.timeBased tu))), (3, .ext .composer), (4, .i32 changed)] hp jh) =
        some (.ext (.period p0), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.clockNow = hp.clockNow ∧
      endSt.heap.untilTz = hp.untilTz ∧
      endSt.heap.untilTime = hp.untilTime ∧
      endSt.heap.sameInstance = hp.sameInstance ∧
      endSt.heap.clockEq = hp.clockEq ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$periodUntil$4$1",
        [.ext (.instant start), .ext (.timeUnit (.timeBased tu)), .ext (.clock clockId)]) ∧
      endSt.heap.composer.groups =
        [⟨(2244346796 : UInt32).toInt32, periodUntil1DataKey start clockId tu,
          periodUntil1Slots start clockId tu changed p0 hp.closures.size hp.composer.nextStateId⟩] ∧
      endSt.heap.composer.stateCells =
        (hp.composer.nextStateId, .ext (.period p0)) :: hp.composer.stateCells ∧
      endSt.heap.composer.nextStateId = hp.composer.nextStateId + 1 ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨⟨ins, groups, gstack, cells, nid, trace⟩, closures, reads, now, untilTz, untilTime, sameInst, clockEq⟩ := hp
  dsimp only at hgroups hstack ⊢
  subst hstack
  apply Exists.intro
  refine ⟨Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, ?_⟩
  simp only [initTimeJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
  conv => lhs; arg 5; dsimp only [PeriodUntilKt_periodUntil_1_prog]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  trfl
  trw [runFast_traceStart rfl]
  trfl
  trfl
  trw [runFast_startMovableGroup_freshOrReset hgroups]
  trfl
  trfl
  trw [runFast_rememberedValue]
  trw [runFast_getstatic_clean (hc _ _) (by rfl)]
  trfl
  trw [runFast_if_acmpne_fallthrough rfl]
  trw [runFast_clockNow]
  trw [runFast_call_periodUntilWithUnit_1 hext (by omega) hsf]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_markerEnd]
  trfl
  trw [runFast_changedInstance]
  trw [runFast_changedInstance]
  trw [runFast_changedSeg (changed := changed) (va := .ext (.clock clockId))]
  trw [runFast_rememberedValue]
  trw [runFast_ifne_nz]
  side_goals (unfold changedBit; split <;> (try split) <;> rfl)
  trfl
  trw [runFast_initClosure_periodUntil_1]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_markerEnd]
  trw [runFast_produceState]
  trw [runFast_stateGetValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_endMovableGroup]
  trw [runFast_traceEnd rfl]
  all_goals first
    | (with_unfolding_all rfl)
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Instant.periodUntil(clock, unit: TimeBased)` on its first composition. -/
theorem periodUntil_1_initialComposition_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 40 ≤ subFuel) (hf : 200 ≤ fuel)
    (start : Int64) (clockId : Nat) (tu : TimeBasedUnit) (changed : UInt32)
    (hp : TimeHeap) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    ∃ endSt,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit (.timeBased tu))), (3, .ext .composer), (4, .i32 changed)] hp jh) =
        some (.ext (.period (periodUntilWithUnitTimeModel
          (hp.untilTime start (hp.clockNow hp.clockReads) tu) tu)), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$periodUntil$4$1",
        [.ext (.instant start), .ext (.timeUnit (.timeBased tu)), .ext (.clock clockId)]) ∧
      endSt.heap.composer.stateCells = (hp.composer.nextStateId, .ext (.period (periodUntilWithUnitTimeModel
          (hp.untilTime start (hp.clockNow hp.clockReads) tu) tu))) :: hp.composer.stateCells ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨endSt, hrun, hjh, hreads, _, _, _, _, _, hcl, _, hcells, _, hgst⟩ :=
    periodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start clockId tu changed
      hp jh hc (Or.inl hgroups) hstack
  exact ⟨endSt, hrun, hjh, hreads, hcl, hcells, hgst⟩

theorem progressivePeriodUntil_freshOrReset_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hf : 220 ≤ fuel)
    (start : Int64) (clockId : Nat) (units : List DateTimeUnit) (tz : String) (changed : UInt32)
    (hneUnits : units ≠ []) (hlen31 : units.length < 2 ^ 31) (hfuel : 70 * units.length + 70 ≤ subFuel)
    (hp : TimeHeap)
    (hNotMin : ∀ u ∈ units,
      periodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u) u)
    (listAddr arrAddr : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit" (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray))
    (hgroups : hp.composer.groups = [] ∨
      ∃ dk0 sl0, hp.composer.groups = [⟨(787717454 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? hp.clockEq dk0 (progressivePeriodUntilDataKey start clockId units tz) = some false)
    (hstack : hp.composer.groupStack = []) :
    let pairs := units.map fun u =>
      (u, periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u)
    ∃ resPair endSt slEnd,
      periodUntilWithProgressiveUnitsModel pairs = some resPair ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)), (2, .heapRef listAddr),
          (3, .ext (.timeZone tz)), (4, .ext .composer), (5, .i32 changed)] hp jh) =
        some (unitPairVal resPair.1 resPair.2, endSt) ∧
      HasTimeStaticsClean endSt.jvmHeap ∧
      (∀ a < jh.objects.size, endSt.jvmHeap.get? a = jh.get? a) ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.clockNow = hp.clockNow ∧
      endSt.heap.untilTz = hp.untilTz ∧
      endSt.heap.untilTime = hp.untilTime ∧
      endSt.heap.sameInstance = hp.sameInstance ∧
      endSt.heap.clockEq = hp.clockEq ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$progressivePeriodUntil$2$1",
        [.heapRef listAddr, .ext (.clock clockId), .ext (.instant start), .ext (.timeZone tz)]) ∧
      endSt.heap.composer.groups =
        [⟨(787717454 : UInt32).toInt32, progressivePeriodUntilDataKey start clockId units tz, slEnd⟩] ∧
      endSt.heap.composer.stateCells =
        (hp.composer.nextStateId, unitPairVal resPair.1 resPair.2) :: hp.composer.stateCells ∧
      endSt.heap.composer.nextStateId = hp.composer.nextStateId + 1 ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨⟨ins, groups, gstack, cells, nid, trace⟩, closures, reads, now, untilTz, untilTime, sameInst, clockEq⟩ := hp
  dsimp only at hgroups hstack hNotMin ⊢
  subst hstack
  let dk := progressivePeriodUntilDataKey start clockId units tz
  obtain ⟨resPair, jh', hmod, hc', hpres', hcall⟩ :=
    runFast_call_periodUntilWithProgressiveUnits hext (d1 := d1) (by omega) (by omega) hneUnits hlen31 hfuel
      (other := now reads)
      (hp := ⟨⟨ins, [⟨(787717454 : UInt32).toInt32, dk, []⟩],
        [⟨(787717454 : UInt32).toInt32, dk, ([] : List JvmVal).length + 1, some ([] : List JvmVal).length⟩],
        cells, nid, trace⟩, closures, reads + 1, now, untilTz, untilTime, sameInst, clockEq⟩) hNotMin hc hlist harr
  refine ⟨resPair, ?_⟩
  apply Exists.intro
  apply Exists.intro
  refine ⟨hmod, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, ?_⟩
  simp only [initTimeJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
  conv => lhs; arg 5; dsimp only [PeriodUntilKt_progressivePeriodUntil_prog]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  trfl
  trw [runFast_traceStart rfl]
  trfl
  trw [runFast_joinKey_ext_list (valToKeyExt_arrayList_units hlist harr)]
  trfl
  trw [runFast_startMovableGroup_freshOrReset hgroups]
  trfl
  trfl
  trw [runFast_rememberedValue]
  trw [runFast_getstatic_clean (hc _ _) (by rfl)]
  trfl
  trw [runFast_if_acmpne_fallthrough rfl]
  trw [runFast_clockNow]
  trw [hcall]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_pair]
  trw [runFast_markerEnd]
  trfl
  trw [runFast_changedSeg (changed := changed) (va := .heapRef listAddr)]
  trw [runFast_changedInstance]
  trw [runFast_changedInstance]
  trw [runFast_changedSeg (changed := changed) (va := .ext (.clock clockId))]
  trw [runFast_rememberedValue]
  trw [runFast_ifne_nz]
  side_goals (unfold changedBit; split <;> (try split) <;> (try split) <;> (try split) <;> rfl)
  trfl
  trw [runFast_initClosure_progressivePeriodUntil]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_markerEnd]
  trw [runFast_produceState]
  trw [runFast_stateGetValue]
  trw [runFast_checkcast_pair]
  trw [runFast_endMovableGroup]
  trw [runFast_traceEnd rfl]
  all_goals first
    | (with_unfolding_all rfl)
    | exact ⟨hc', hpres', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Instant.progressivePeriodUntil(clock, unitProgression, timeZone)` on its first composition returns the
progressive model's `(unit, period)` pair for one clock reading. The domain conditions are those of
`periodUntilWithProgressiveUnits_equiv`. -/
theorem progressivePeriodUntil_initialComposition_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hf : 220 ≤ fuel)
    (start : Int64) (clockId : Nat) (units : List DateTimeUnit) (tz : String) (changed : UInt32)
    (hneUnits : units ≠ []) (hlen31 : units.length < 2 ^ 31) (hfuel : 70 * units.length + 70 ≤ subFuel)
    (hp : TimeHeap)
    (hNotMin : ∀ u ∈ units,
      periodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u) u)
    (listAddr arrAddr : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit" (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray))
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    let pairs := units.map fun u =>
      (u, periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u)
    ∃ resPair endSt,
      periodUntilWithProgressiveUnitsModel pairs = some resPair ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)), (2, .heapRef listAddr),
          (3, .ext (.timeZone tz)), (4, .ext .composer), (5, .i32 changed)] hp jh) =
        some (unitPairVal resPair.1 resPair.2, endSt) ∧
      HasTimeStaticsClean endSt.jvmHeap ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$progressivePeriodUntil$2$1",
        [.heapRef listAddr, .ext (.clock clockId), .ext (.instant start), .ext (.timeZone tz)]) ∧
      endSt.heap.composer.stateCells =
        (hp.composer.nextStateId, unitPairVal resPair.1 resPair.2) :: hp.composer.stateCells ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨resPair, endSt, _, hmod, hrun, hc', _, hreads, _, _, _, _, _, hcl, _, hcells, _, hgst⟩ :=
    progressivePeriodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hf start clockId units tz changed
      hneUnits hlen31 hfuel hp hNotMin listAddr arrAddr jh hc hlist harr (Or.inl hgroups) hstack
  exact ⟨resPair, endSt, hmod, hrun, hc', hreads, hcl, hcells, hgst⟩

theorem progressivePeriodUntil_1_freshOrReset_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hf : 220 ≤ fuel)
    (start : Int64) (clockId : Nat) (units : List TimeBasedUnit) (changed : UInt32)
    (hneUnits : units ≠ []) (hlen31 : units.length < 2 ^ 31) (hfuel : 70 * units.length + 70 ≤ subFuel)
    (hp : TimeHeap)
    (hNotMin : ∀ u ∈ units,
      timePeriodNoAbsMin (periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) u) u) u)
    (listAddr arrAddr : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray))
    (hgroups : hp.composer.groups = [] ∨
      ∃ dk0 sl0, hp.composer.groups = [⟨(251854803 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? hp.clockEq dk0 (progressivePeriodUntil1DataKey start clockId units) = some false)
    (hstack : hp.composer.groupStack = []) :
    let pairs := units.map fun u =>
      (u, periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) u) u)
    ∃ resPair endSt slEnd,
      periodUntilWithProgressiveUnitsTimeModel pairs = some resPair ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)), (2, .heapRef listAddr),
          (3, .ext .composer), (4, .i32 changed)] hp jh) =
        some (unitTimePairVal resPair.1 resPair.2, endSt) ∧
      HasTimeStaticsClean endSt.jvmHeap ∧
      (∀ a < jh.objects.size, endSt.jvmHeap.get? a = jh.get? a) ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.clockNow = hp.clockNow ∧
      endSt.heap.untilTz = hp.untilTz ∧
      endSt.heap.untilTime = hp.untilTime ∧
      endSt.heap.sameInstance = hp.sameInstance ∧
      endSt.heap.clockEq = hp.clockEq ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$progressivePeriodUntil$4$1",
        [.heapRef listAddr, .ext (.clock clockId), .ext (.instant start)]) ∧
      endSt.heap.composer.groups =
        [⟨(251854803 : UInt32).toInt32, progressivePeriodUntil1DataKey start clockId units, slEnd⟩] ∧
      endSt.heap.composer.stateCells =
        (hp.composer.nextStateId, unitTimePairVal resPair.1 resPair.2) :: hp.composer.stateCells ∧
      endSt.heap.composer.nextStateId = hp.composer.nextStateId + 1 ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨⟨ins, groups, gstack, cells, nid, trace⟩, closures, reads, now, untilTz, untilTime, sameInst, clockEq⟩ := hp
  dsimp only at hgroups hstack hNotMin ⊢
  subst hstack
  let dk := progressivePeriodUntil1DataKey start clockId units
  obtain ⟨resPair, jh', hmod, hc', hpres', hcall⟩ :=
    runFast_call_periodUntilWithProgressiveUnits_1 hext (d1 := d1) (by omega) (by omega) hneUnits hlen31 hfuel
      (other := now reads)
      (hp := ⟨⟨ins, [⟨(251854803 : UInt32).toInt32, dk, []⟩],
        [⟨(251854803 : UInt32).toInt32, dk, ([] : List JvmVal).length + 1, some ([] : List JvmVal).length⟩],
        cells, nid, trace⟩, closures, reads + 1, now, untilTz, untilTime, sameInst, clockEq⟩) hNotMin hc hlist harr
  refine ⟨resPair, ?_⟩
  apply Exists.intro
  apply Exists.intro
  refine ⟨hmod, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, ?_⟩
  simp only [initTimeJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
  conv => lhs; arg 5; dsimp only [PeriodUntilKt_progressivePeriodUntil_1_prog]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  rw [runFast_checkNotNull (by rfl)]
  time_step_blk
  trfl
  trw [runFast_traceStart rfl]
  trfl
  trw [runFast_joinKey_ext_list (valToKeyExt_arrayList_timeUnits hlist harr)]
  trw [runFast_startMovableGroup_freshOrReset hgroups]
  trfl
  trfl
  trw [runFast_rememberedValue]
  trw [runFast_getstatic_clean (hc _ _) (by rfl)]
  trfl
  trw [runFast_if_acmpne_fallthrough rfl]
  trw [runFast_clockNow]
  trw [hcall]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_pair]
  trw [runFast_markerEnd]
  trfl
  trw [runFast_changedSeg (changed := changed) (va := .heapRef listAddr)]
  trw [runFast_changedInstance]
  trw [runFast_changedSeg (changed := changed) (va := .ext (.clock clockId))]
  trw [runFast_rememberedValue]
  trw [runFast_ifne_nz]
  side_goals (unfold changedBit; split <;> (try split) <;> (try split) <;> (try split) <;> rfl)
  trfl
  trw [runFast_initClosure_progressivePeriodUntil_1]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_updateRememberedValue]
  trw [runFast_checkcast_ext rfl]
  trw [runFast_markerEnd]
  trw [runFast_produceState]
  trw [runFast_stateGetValue]
  trw [runFast_checkcast_pair]
  trw [runFast_endMovableGroup]
  trw [runFast_traceEnd rfl]
  all_goals first
    | (with_unfolding_all rfl)
    | exact ⟨hc', hpres', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Instant.progressivePeriodUntil(clock, unitProgression: List<TimeBased>)` on its first composition. The domain
conditions are those of `periodUntilWithProgressiveUnits_1_equiv`. -/
theorem progressivePeriodUntil_1_initialComposition_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hf : 220 ≤ fuel)
    (start : Int64) (clockId : Nat) (units : List TimeBasedUnit) (changed : UInt32)
    (hneUnits : units ≠ []) (hlen31 : units.length < 2 ^ 31) (hfuel : 70 * units.length + 70 ≤ subFuel)
    (hp : TimeHeap)
    (hNotMin : ∀ u ∈ units,
      timePeriodNoAbsMin (periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) u) u) u)
    (listAddr arrAddr : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray))
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    let pairs := units.map fun u =>
      (u, periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) u) u)
    ∃ resPair endSt,
      periodUntilWithProgressiveUnitsTimeModel pairs = some resPair ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)), (2, .heapRef listAddr),
          (3, .ext .composer), (4, .i32 changed)] hp jh) =
        some (unitTimePairVal resPair.1 resPair.2, endSt) ∧
      HasTimeStaticsClean endSt.jvmHeap ∧
      endSt.heap.clockReads = hp.clockReads + 1 ∧
      endSt.heap.closures = hp.closures.push ("PeriodUntilKt$progressivePeriodUntil$4$1",
        [.heapRef listAddr, .ext (.clock clockId), .ext (.instant start)]) ∧
      endSt.heap.composer.stateCells =
        (hp.composer.nextStateId, unitTimePairVal resPair.1 resPair.2) :: hp.composer.stateCells ∧
      endSt.heap.composer.groupStack = [] := by
  obtain ⟨resPair, endSt, _, hmod, hrun, hc', _, hreads, _, _, _, _, _, hcl, _, hcells, _, hgst⟩ :=
    progressivePeriodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hf start clockId units changed
      hneUnits hlen31 hfuel hp hNotMin listAddr arrAddr jh hc hlist harr (Or.inl hgroups) hstack
  exact ⟨resPair, endSt, hmod, hrun, hc', hreads, hcl, hcells, hgst⟩

/-! #### Recomposition: same-key cache hits and changed-key invalidation -/

theorem periodUntilSlots_get0 (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[0]? = some (.ext (.period p0)) := by
  unfold periodUntilSlots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntilSlots_get1 (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[1]? = some (.ext (.timeUnit u)) := by
  unfold periodUntilSlots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntilSlots_get2 (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[2]? = some (.ext (.instant start)) := by
  unfold periodUntilSlots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntilSlots_get3 (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[3]? = some (.ext (.timeZone tz)) := by
  unfold periodUntilSlots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntilSlots_getClock (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat)
    (h : changedSlotChecked changed 112 48 32 = true) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[4]? = some (.ext (.clock clockId)) := by
  unfold periodUntilSlots slotsAfterChanged
  rw [h]
  rfl

theorem periodUntilSlots_getClosure (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[
      4 + (if changedSlotChecked changed 112 48 32 then 1 else 0)]? = some (.ext (.closureRef cid)) := by
  unfold periodUntilSlots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntilSlots_getState (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntilSlots start clockId u tz changed p0 cid sid)[
      4 + (if changedSlotChecked changed 112 48 32 then 1 else 0) + 1]? = some (.ext (.stateRef sid)) := by
  unfold periodUntilSlots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntil1Slots_get0 (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntil1Slots start clockId tu changed p0 cid sid)[0]? = some (.ext (.period p0)) := by
  unfold periodUntil1Slots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntil1Slots_get1 (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntil1Slots start clockId tu changed p0 cid sid)[1]? = some (.ext (.instant start)) := by
  unfold periodUntil1Slots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntil1Slots_get2 (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntil1Slots start clockId tu changed p0 cid sid)[2]? = some (.ext (.timeUnit (.timeBased tu))) := by
  unfold periodUntil1Slots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntil1Slots_getClock (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat)
    (h : changedSlotChecked changed 112 48 32 = true) :
    (periodUntil1Slots start clockId tu changed p0 cid sid)[3]? = some (.ext (.clock clockId)) := by
  unfold periodUntil1Slots slotsAfterChanged
  rw [h]
  rfl

theorem periodUntil1Slots_getClosure (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntil1Slots start clockId tu changed p0 cid sid)[
      3 + (if changedSlotChecked changed 112 48 32 then 1 else 0)]? = some (.ext (.closureRef cid)) := by
  unfold periodUntil1Slots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

theorem periodUntil1Slots_getState (start : Int64) (clockId : Nat) (tu : TimeBasedUnit)
    (changed : UInt32) (p0 : DateTimePeriodModel) (cid sid : Nat) :
    (periodUntil1Slots start clockId tu changed p0 cid sid)[
      3 + (if changedSlotChecked changed 112 48 32 then 1 else 0) + 1]? = some (.ext (.stateRef sid)) := by
  unfold periodUntil1Slots slotsAfterChanged
  cases changedSlotChecked changed 112 48 32 <;> rfl

/-- Same-key recomposition of `Instant.periodUntil(clock, unit, timeZone)`: after an initial composition,
recomposing with the same `(this, clock, unit, timeZone)` keys hits the movable group and remembered slots,
skipping `Clock.now()`, `periodUntilWithUnit`, closure allocation, and state-cell allocation, and returning the
cached state value. -/
theorem periodUntil_sameKey_recompose_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 50 ≤ subFuel) (hf : 200 ≤ fuel)
    (start : Int64) (clockId : Nat) (u : DateTimeUnit) (tz : String) (changed : UInt32)
    (hnotForce : ((changed &&& 48) == 32) = false)
    (hp : TimeHeap)
    (hSameInst : hp.sameInstance (.instant start) = true)
    (hSameUnit : hp.sameInstance (.timeUnit u) = true)
    (hSameTz : hp.sameInstance (.timeZone tz) = true)
    (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    let p0 := periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u
    ∃ endSt1 endSt2,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit u)), (3, .ext (.timeZone tz)), (4, .ext .composer), (5, .i32 changed)] hp jh) =
        some (.ext (.period p0), endSt1) ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit u)), (3, .ext (.timeZone tz)), (4, .ext .composer), (5, .i32 changed)]
          endSt1.heap endSt1.jvmHeap) =
        some (.ext (.period p0), endSt2) ∧
      endSt2.jvmHeap = jh ∧
      endSt2.heap.clockReads = hp.clockReads + 1 ∧
      endSt2.heap.closures = endSt1.heap.closures ∧
      endSt2.heap.composer.stateCells = endSt1.heap.composer.stateCells ∧
      endSt2.heap.composer.nextStateId = endSt1.heap.composer.nextStateId ∧
      endSt2.heap.composer.groups = endSt1.heap.composer.groups ∧
      endSt2.heap.composer.groupStack = [] := by
  obtain ⟨endSt1, hrun1, hjh1, hreads1, hnow1, hutz1, hutm1, hsi1, hceq1, hcl1, hgrp1, hcells1, hnid1, hgst1⟩ :=
    periodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start clockId u tz changed
      hp jh hc (Or.inl hgroups) hstack
  dsimp only at hrun1 hgrp1 hcells1 ⊢
  refine ⟨endSt1, ?_⟩
  obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hhp1 : endSt1.heap =
      ⟨⟨endSt1.heap.composer.inserting,
        [⟨(2218068038 : UInt32).toInt32, periodUntilDataKey start clockId u tz,
          periodUntilSlots start clockId u tz changed
            (periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u)
            hp.closures.size hp.composer.nextStateId⟩],
        [],
        (hp.composer.nextStateId, .ext (.period (periodUntilWithUnitModel
          (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u))) :: hp.composer.stateCells,
        hp.composer.nextStateId + 1,
        endSt1.heap.composer.traceEnabled⟩,
       endSt1.heap.closures, hp.clockReads + 1, hp.clockNow, hp.untilTz, hp.untilTime, hp.sameInstance, hp.clockEq⟩ := by
    cases hst1 : endSt1.heap with
    | mk comp cl r now ut utm si0 ceq0 =>
      cases comp with
      | mk ins gs gst cells nid tr =>
        simp only [hst1] at hreads1 hnow1 hutz1 hutm1 hsi1 hceq1 hgrp1 hcells1 hnid1 hgst1 ⊢
        simp only [hreads1, hnow1, hutz1, hutm1, hsi1, hceq1, hgrp1, hcells1, hnid1, hgst1]
  apply Exists.intro
  refine ⟨hrun1, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, ?_⟩
  · rw [hjh1, hhp1]
    simp only [initTimeJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
    conv => lhs; arg 5; dsimp only [PeriodUntilKt_periodUntil_prog]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    trfl
    trw [runFast_traceStart rfl]
    trfl
    trfl
    trfl
    trw [runFast_startMovableGroup_hit]
    trfl
    trfl
    trw [runFast_rememberedValue_hit (periodUntilSlots_get0 start clockId u tz changed _ _ _)]
    trw [runFast_getstatic_clean (hc _ _) (by rfl)]
    trfl
    trw [runFast_if_acmpne_branch rfl]
    trw [runFast_checkcast_ext rfl]
    trw [runFast_markerEnd]
    trfl
    trw [runFast_changedInstance_hit (periodUntilSlots_get1 start clockId u tz changed _ _ _)
      (beqTimeRef_ext_of_same hp.sameInstance _ hSameUnit)]
    trw [runFast_changedInstance_hit (periodUntilSlots_get2 start clockId u tz changed _ _ _)
      (beqTimeRef_ext_of_same hp.sameInstance _ hSameInst)]
    trw [runFast_changedInstance_hit (periodUntilSlots_get3 start clockId u tz changed _ _ _)
      (beqTimeRef_ext_of_same hp.sameInstance _ hSameTz)]
    trw [runFast_changedSeg_hit (changed := changed) (va := .ext (.clock clockId))
      (hnotForce := hnotForce) (hslot := periodUntilSlots_getClock start clockId u tz changed _ _ _)
      (hva := beqTimeRef_clock hp.sameInstance clockId)]
    trw [runFast_rememberedValue_hit (periodUntilSlots_getClosure start clockId u tz changed _ _ _)]
    trw [runFast_ifne_zero]
    trw [runFast_getstatic_clean (hc _ _) (by rfl)]
    trfl
    trw [runFast_if_acmpne_branch rfl]
    trw [runFast_checkcast_ext rfl]
    trw [runFast_markerEnd]
    trw [runFast_produceState_hit (periodUntilSlots_getState start clockId u tz changed _ _ _)]
    trw [runFast_stateGetValue]
    trw [runFast_checkcast_ext rfl]
    trw [runFast_endMovableGroup]
    trw [runFast_traceEnd rfl]
    all_goals with_unfolding_all rfl
  · exact ⟨rfl, rfl, rfl, hcells1.symm, hnid1.symm, hgrp1.symm, rfl⟩

/-- Same-key recomposition of `Instant.periodUntil(clock, unit: TimeBased)`. -/
theorem periodUntil_1_sameKey_recompose_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 40 ≤ subFuel) (hf : 200 ≤ fuel)
    (start : Int64) (clockId : Nat) (tu : TimeBasedUnit) (changed : UInt32)
    (hnotForce : ((changed &&& 48) == 32) = false)
    (hp : TimeHeap)
    (hSameInst : hp.sameInstance (.instant start) = true)
    (hSameUnit : hp.sameInstance (.timeUnit (.timeBased tu)) = true)
    (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    let p0 := periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) tu) tu
    ∃ endSt1 endSt2,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit (.timeBased tu))), (3, .ext .composer), (4, .i32 changed)] hp jh) =
        some (.ext (.period p0), endSt1) ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
          (2, .ext (.timeUnit (.timeBased tu))), (3, .ext .composer), (4, .i32 changed)]
          endSt1.heap endSt1.jvmHeap) =
        some (.ext (.period p0), endSt2) ∧
      endSt2.jvmHeap = jh ∧
      endSt2.heap.clockReads = hp.clockReads + 1 ∧
      endSt2.heap.closures = endSt1.heap.closures ∧
      endSt2.heap.composer.stateCells = endSt1.heap.composer.stateCells ∧
      endSt2.heap.composer.nextStateId = endSt1.heap.composer.nextStateId ∧
      endSt2.heap.composer.groups = endSt1.heap.composer.groups ∧
      endSt2.heap.composer.groupStack = [] := by
  obtain ⟨endSt1, hrun1, hjh1, hreads1, hnow1, hutz1, hutm1, hsi1, hceq1, hcl1, hgrp1, hcells1, hnid1, hgst1⟩ :=
    periodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start clockId tu changed
      hp jh hc (Or.inl hgroups) hstack
  dsimp only at hrun1 hgrp1 hcells1 ⊢
  refine ⟨endSt1, ?_⟩
  obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hhp1 : endSt1.heap =
      ⟨⟨endSt1.heap.composer.inserting,
        [⟨(2244346796 : UInt32).toInt32, periodUntil1DataKey start clockId tu,
          periodUntil1Slots start clockId tu changed
            (periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) tu) tu)
            hp.closures.size hp.composer.nextStateId⟩],
        [],
        (hp.composer.nextStateId, .ext (.period (periodUntilWithUnitTimeModel
          (hp.untilTime start (hp.clockNow hp.clockReads) tu) tu))) :: hp.composer.stateCells,
        hp.composer.nextStateId + 1,
        endSt1.heap.composer.traceEnabled⟩,
       endSt1.heap.closures, hp.clockReads + 1, hp.clockNow, hp.untilTz, hp.untilTime, hp.sameInstance, hp.clockEq⟩ := by
    cases hst1 : endSt1.heap with
    | mk comp cl r now ut utm si0 ceq0 =>
      cases comp with
      | mk ins gs gst cells nid tr =>
        simp only [hst1] at hreads1 hnow1 hutz1 hutm1 hsi1 hceq1 hgrp1 hcells1 hnid1 hgst1 ⊢
        simp only [hreads1, hnow1, hutz1, hutm1, hsi1, hceq1, hgrp1, hcells1, hnid1, hgst1]
  apply Exists.intro
  refine ⟨hrun1, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, ?_⟩
  · rw [hjh1, hhp1]
    simp only [initTimeJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
    conv => lhs; arg 5; dsimp only [PeriodUntilKt_periodUntil_1_prog]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    rw [runFast_checkNotNull (by rfl)]
    time_step_blk
    trfl
    trw [runFast_traceStart rfl]
    trfl
    trfl
    trw [runFast_startMovableGroup_hit]
    trfl
    trfl
    trw [runFast_rememberedValue_hit (periodUntil1Slots_get0 start clockId tu changed _ _ _)]
    trw [runFast_getstatic_clean (hc _ _) (by rfl)]
    trfl
    trw [runFast_if_acmpne_branch rfl]
    trw [runFast_checkcast_ext rfl]
    trw [runFast_markerEnd]
    trfl
    trw [runFast_changedInstance_hit (periodUntil1Slots_get1 start clockId tu changed _ _ _)
      (beqTimeRef_ext_of_same hp.sameInstance _ hSameInst)]
    trw [runFast_changedInstance_hit (periodUntil1Slots_get2 start clockId tu changed _ _ _)
      (beqTimeRef_ext_of_same hp.sameInstance _ hSameUnit)]
    trw [runFast_changedSeg_hit (changed := changed) (va := .ext (.clock clockId))
      (hnotForce := hnotForce) (hslot := periodUntil1Slots_getClock start clockId tu changed _ _ _)
      (hva := beqTimeRef_clock hp.sameInstance clockId)]
    trw [runFast_rememberedValue_hit (periodUntil1Slots_getClosure start clockId tu changed _ _ _)]
    trw [runFast_ifne_zero]
    trw [runFast_getstatic_clean (hc _ _) (by rfl)]
    trfl
    trw [runFast_if_acmpne_branch rfl]
    trw [runFast_checkcast_ext rfl]
    trw [runFast_markerEnd]
    trw [runFast_produceState_hit (periodUntil1Slots_getState start clockId tu changed _ _ _)]
    trw [runFast_stateGetValue]
    trw [runFast_checkcast_ext rfl]
    trw [runFast_endMovableGroup]
    trw [runFast_traceEnd rfl]
    all_goals with_unfolding_all rfl
  · exact ⟨rfl, rfl, rfl, hcells1.symm, hnid1.symm, hgrp1.symm, rfl⟩

/-- Changed-key recomposition of `Instant.periodUntil(clock, unit, timeZone)`: changing ANY of `this`, `clock`,
`unit`, or `timeZone` produces a distinct nested `joinKey` tree, invalidating and resetting the movable group,
re-reading the clock, recomputing the initial period, and allocating a fresh producer closure and state cell. -/
theorem periodUntil_changedKey_recompose_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 50 ≤ subFuel) (hf : 200 ≤ fuel)
    (start1 start2 : Int64) (clockId1 clockId2 : Nat) (u1 u2 : DateTimeUnit) (tz1 tz2 : String)
    (changed1 changed2 : UInt32) (hp : TimeHeap)
    (hKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨ u1 ≠ u2 ∨ tz1 ≠ tz2)
    (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    let p1 := periodUntilWithUnitModel (hp.untilTz start1 (hp.clockNow hp.clockReads) u1 tz1) u1
    let p2 := periodUntilWithUnitModel (hp.untilTz start2 (hp.clockNow (hp.clockReads + 1)) u2 tz2) u2
    ∃ endSt1 endSt2,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
          (2, .ext (.timeUnit u1)), (3, .ext (.timeZone tz1)), (4, .ext .composer), (5, .i32 changed1)] hp jh) =
        some (.ext (.period p1), endSt1) ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)),
          (2, .ext (.timeUnit u2)), (3, .ext (.timeZone tz2)), (4, .ext .composer), (5, .i32 changed2)]
          endSt1.heap endSt1.jvmHeap) =
        some (.ext (.period p2), endSt2) ∧
      endSt2.jvmHeap = jh ∧
      endSt2.heap.clockReads = hp.clockReads + 2 ∧
      endSt2.heap.closures = endSt1.heap.closures.push ("PeriodUntilKt$periodUntil$2$1",
        [.ext (.timeUnit u2), .ext (.instant start2), .ext (.timeZone tz2), .ext (.clock clockId2)]) ∧
      endSt2.heap.composer.stateCells =
        (hp.composer.nextStateId + 1, .ext (.period p2)) :: endSt1.heap.composer.stateCells ∧
      endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
      endSt2.heap.composer.groupStack = [] := by
  obtain ⟨endSt1, hrun1, hjh1, hreads1, hnow1, hutz1, _, _, hceq1, _, hgrp1, _, hnid1, hgst1⟩ :=
    periodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start1 clockId1 u1 tz1 changed1
      hp jh hc (Or.inl hgroups) hstack
  have hgrp1' : endSt1.heap.composer.groups = [] ∨
      ∃ dk0 sl0, endSt1.heap.composer.groups = [⟨(2218068038 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? endSt1.heap.clockEq dk0 (periodUntilDataKey start2 clockId2 u2 tz2) = some false :=
    Or.inr ⟨periodUntilDataKey start1 clockId1 u1 tz1, _, hgrp1, by
      rw [hceq1]; exact joinedKey4_beq_false hp.clockEq hKeyChanged⟩
  have hc1 : HasTimeStaticsClean endSt1.jvmHeap := by rw [hjh1]; exact hc
  obtain ⟨endSt2, hrun2, hjh2, hreads2, _, _, _, _, _, hcl2, _, hcells2, hnid2, hgst2⟩ :=
    periodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start2 clockId2 u2 tz2 changed2
      endSt1.heap endSt1.jvmHeap hc1 hgrp1' hgst1
  simp only [hreads1, hnow1, hutz1, hnid1, Nat.add_assoc] at hrun2 hreads2 hcells2 hnid2
  rw [hjh1] at hjh2
  exact ⟨endSt1, endSt2, hrun1, hrun2, hjh2, hreads2, hcl2, hcells2, hnid2, hgst2⟩

/-- Changed-key recomposition of `Instant.periodUntil(clock, unit: TimeBased)`: changing ANY of `this`, `clock`,
or `unit` invalidates and resets the movable group. -/
theorem periodUntil_1_changedKey_recompose_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsf : 40 ≤ subFuel) (hf : 200 ≤ fuel)
    (start1 start2 : Int64) (clockId1 clockId2 : Nat) (tu1 tu2 : TimeBasedUnit)
    (changed1 changed2 : UInt32) (hp : TimeHeap)
    (hKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨ tu1 ≠ tu2)
    (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
    let p1 := periodUntilWithUnitTimeModel (hp.untilTime start1 (hp.clockNow hp.clockReads) tu1) tu1
    let p2 := periodUntilWithUnitTimeModel (hp.untilTime start2 (hp.clockNow (hp.clockReads + 1)) tu2) tu2
    ∃ endSt1 endSt2,
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
          (2, .ext (.timeUnit (.timeBased tu1))), (3, .ext .composer), (4, .i32 changed1)] hp jh) =
        some (.ext (.period p1), endSt1) ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_periodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)),
          (2, .ext (.timeUnit (.timeBased tu2))), (3, .ext .composer), (4, .i32 changed2)]
          endSt1.heap endSt1.jvmHeap) =
        some (.ext (.period p2), endSt2) ∧
      endSt2.jvmHeap = jh ∧
      endSt2.heap.clockReads = hp.clockReads + 2 ∧
      endSt2.heap.closures = endSt1.heap.closures.push ("PeriodUntilKt$periodUntil$4$1",
        [.ext (.instant start2), .ext (.timeUnit (.timeBased tu2)), .ext (.clock clockId2)]) ∧
      endSt2.heap.composer.stateCells =
        (hp.composer.nextStateId + 1, .ext (.period p2)) :: endSt1.heap.composer.stateCells ∧
      endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
      endSt2.heap.composer.groupStack = [] := by
  obtain ⟨endSt1, hrun1, hjh1, hreads1, hnow1, _, hutm1, _, hceq1, _, hgrp1, _, hnid1, hgst1⟩ :=
    periodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start1 clockId1 tu1 changed1
      hp jh hc (Or.inl hgroups) hstack
  have hgrp1' : endSt1.heap.composer.groups = [] ∨
      ∃ dk0 sl0, endSt1.heap.composer.groups = [⟨(2244346796 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? endSt1.heap.clockEq dk0 (periodUntil1DataKey start2 clockId2 tu2) = some false :=
    Or.inr ⟨periodUntil1DataKey start1 clockId1 tu1, _, hgrp1, by
      rw [hceq1]; exact joinedKey3_beq_false hp.clockEq hKeyChanged⟩
  have hc1 : HasTimeStaticsClean endSt1.jvmHeap := by rw [hjh1]; exact hc
  obtain ⟨endSt2, hrun2, hjh2, hreads2, _, _, _, _, _, hcl2, _, hcells2, hnid2, hgst2⟩ :=
    periodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hsf hf start2 clockId2 tu2 changed2
      endSt1.heap endSt1.jvmHeap hc1 hgrp1' hgst1
  simp only [hreads1, hnow1, hutm1, hnid1, Nat.add_assoc] at hrun2 hreads2 hcells2 hnid2
  rw [hjh1] at hjh2
  exact ⟨endSt1, endSt2, hrun1, hrun2, hjh2, hreads2, hcl2, hcells2, hnid2, hgst2⟩

/-- Changed-key recomposition of `Instant.progressivePeriodUntil(clock, unitProgression, timeZone)`: changing ANY of
`this`, `clock`, `unitProgression`, or `timeZone` invalidates and resets the movable group. -/
theorem progressivePeriodUntil_changedKey_recompose_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hf : 220 ≤ fuel)
    (start1 start2 : Int64) (clockId1 clockId2 : Nat)
    (units1 units2 : List DateTimeUnit) (tz1 tz2 : String) (changed1 changed2 : UInt32)
    (hne1 : units1 ≠ []) (hlen1 : units1.length < 2 ^ 31) (hfuel1 : 70 * units1.length + 70 ≤ subFuel)
    (hne2 : units2 ≠ []) (hlen2 : units2.length < 2 ^ 31) (hfuel2 : 70 * units2.length + 70 ≤ subFuel)
    (hp : TimeHeap)
    (hNotMin1 : ∀ u ∈ units1,
      periodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start1 (hp.clockNow hp.clockReads) u tz1) u) u)
    (hNotMin2 : ∀ u ∈ units2,
      periodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start2 (hp.clockNow (hp.clockReads + 1)) u tz2) u) u)
    (listAddr1 arrAddr1 listAddr2 arrAddr2 : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hlist1 : jh.get? listAddr1 = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr1)]))
    (harr1 : jh.get? arrAddr1 =
      some (.objArray "kotlinx/datetime/DateTimeUnit"
        (units1.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray))
    (hKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨ units1 ≠ units2 ∨ tz1 ≠ tz2)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = [])
    (hlist2 : jh.get? listAddr2 = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr2)]))
    (harr2 : jh.get? arrAddr2 =
      some (.objArray "kotlinx/datetime/DateTimeUnit"
        (units2.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray)) :
    let pairs1 := units1.map fun u =>
      (u, periodUntilWithUnitModel (hp.untilTz start1 (hp.clockNow hp.clockReads) u tz1) u)
    let pairs2 := units2.map fun u =>
      (u, periodUntilWithUnitModel (hp.untilTz start2 (hp.clockNow (hp.clockReads + 1)) u tz2) u)
    ∃ resPair1 resPair2 endSt1 endSt2,
      periodUntilWithProgressiveUnitsModel pairs1 = some resPair1 ∧
      periodUntilWithProgressiveUnitsModel pairs2 = some resPair2 ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)), (2, .heapRef listAddr1),
          (3, .ext (.timeZone tz1)), (4, .ext .composer), (5, .i32 changed1)] hp jh) =
        some (unitPairVal resPair1.1 resPair1.2, endSt1) ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_prog
        (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)), (2, .heapRef listAddr2),
          (3, .ext (.timeZone tz2)), (4, .ext .composer), (5, .i32 changed2)]
          endSt1.heap endSt1.jvmHeap) =
        some (unitPairVal resPair2.1 resPair2.2, endSt2) ∧
      HasTimeStaticsClean endSt2.jvmHeap ∧
      endSt2.heap.clockReads = hp.clockReads + 2 ∧
      endSt2.heap.closures = endSt1.heap.closures.push ("PeriodUntilKt$progressivePeriodUntil$2$1",
        [.heapRef listAddr2, .ext (.clock clockId2), .ext (.instant start2), .ext (.timeZone tz2)]) ∧
      endSt2.heap.composer.stateCells =
        (hp.composer.nextStateId + 1, unitPairVal resPair2.1 resPair2.2) :: endSt1.heap.composer.stateCells ∧
      endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
      endSt2.heap.composer.groupStack = [] := by
  obtain ⟨resPair1, endSt1, _, hmod1, hrun1, hc1, hpres1, hreads1, hnow1, hutz1, _, _, hceq1, _, hgrp1, _, hnid1, hgst1⟩ :=
    progressivePeriodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hf start1 clockId1 units1 tz1
      changed1 hne1 hlen1 hfuel1 hp hNotMin1 listAddr1 arrAddr1 jh hc hlist1 harr1 (Or.inl hgroups) hstack
  have hgrp1' : endSt1.heap.composer.groups = [] ∨
      ∃ dk0 sl0, endSt1.heap.composer.groups = [⟨(787717454 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? endSt1.heap.clockEq dk0 (progressivePeriodUntilDataKey start2 clockId2 units2 tz2) = some false :=
    Or.inr ⟨progressivePeriodUntilDataKey start1 clockId1 units1 tz1, _, hgrp1, by
      rw [hceq1]; exact joinedKey4_list_beq_false hp.clockEq hKeyChanged⟩
  have hNotMin2' : ∀ u ∈ units2,
      periodNoAbsMin
        (periodUntilWithUnitModel (endSt1.heap.untilTz start2 (endSt1.heap.clockNow endSt1.heap.clockReads) u tz2) u)
        u := by
    rw [hreads1, hnow1, hutz1]
    exact hNotMin2
  have hlist2' : endSt1.jvmHeap.get? listAddr2 =
      some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr2)]) := by
    rw [hpres1 listAddr2 (Array.getElem?_eq_some_iff.mp hlist2).1]
    exact hlist2
  have harr2' : endSt1.jvmHeap.get? arrAddr2 =
      some (.objArray "kotlinx/datetime/DateTimeUnit"
        (units2.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray) := by
    rw [hpres1 arrAddr2 (Array.getElem?_eq_some_iff.mp harr2).1]
    exact harr2
  obtain ⟨resPair2, endSt2, _, hmod2, hrun2, hc2, _, hreads2, _, _, _, _, _, hcl2, _, hcells2, hnid2, hgst2⟩ :=
    progressivePeriodUntil_freshOrReset_equiv resolveProg hext d subFuel fuel hd hf start2 clockId2 units2 tz2
      changed2 hne2 hlen2 hfuel2 endSt1.heap hNotMin2' listAddr2 arrAddr2 endSt1.jvmHeap hc1 hlist2' harr2'
      hgrp1' hgst1
  simp only [hreads1, hnow1, hutz1] at hmod2
  simp only [hreads1, hnid1, Nat.add_assoc] at hreads2 hcells2 hnid2
  exact ⟨resPair1, resPair2, endSt1, endSt2, hmod1, hmod2, hrun1, hrun2, hc2, hreads2, hcl2, hcells2, hnid2, hgst2⟩

/-- Changed-key recomposition of `Instant.progressivePeriodUntil(clock, unitProgression: List<TimeBased>)`:
changing ANY of `this`, `clock`, or `unitProgression` contents invalidates and resets the movable group. -/
theorem progressivePeriodUntil_1_changedKey_recompose_equiv (resolveProg : String → Option (List JvmInstr))
    (hext : ExtendsTimeProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hf : 220 ≤ fuel)
    (start1 start2 : Int64) (clockId1 clockId2 : Nat)
    (units1 units2 : List TimeBasedUnit) (changed1 changed2 : UInt32)
    (hne1 : units1 ≠ []) (hlen1 : units1.length < 2 ^ 31) (hfuel1 : 70 * units1.length + 70 ≤ subFuel)
    (hne2 : units2 ≠ []) (hlen2 : units2.length < 2 ^ 31) (hfuel2 : 70 * units2.length + 70 ≤ subFuel)
    (hp : TimeHeap)
    (hNotMin1 : ∀ u ∈ units1,
      timePeriodNoAbsMin (periodUntilWithUnitTimeModel (hp.untilTime start1 (hp.clockNow hp.clockReads) u) u) u)
    (hNotMin2 : ∀ u ∈ units2,
      timePeriodNoAbsMin
        (periodUntilWithUnitTimeModel (hp.untilTime start2 (hp.clockNow (hp.clockReads + 1)) u) u) u)
    (listAddr1 arrAddr1 listAddr2 arrAddr2 : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
    (hlist1 : jh.get? listAddr1 = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr1)]))
    (harr1 : jh.get? arrAddr1 =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units1.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray))
    (hKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨ units1 ≠ units2)
    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = [])
    (hlist2 : jh.get? listAddr2 = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr2)]))
    (harr2 : jh.get? arrAddr2 =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units2.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray)) :
    let pairs1 := units1.map fun u =>
      (u, periodUntilWithUnitTimeModel (hp.untilTime start1 (hp.clockNow hp.clockReads) u) u)
    let pairs2 := units2.map fun u =>
      (u, periodUntilWithUnitTimeModel (hp.untilTime start2 (hp.clockNow (hp.clockReads + 1)) u) u)
    ∃ resPair1 resPair2 endSt1 endSt2,
      periodUntilWithProgressiveUnitsTimeModel pairs1 = some resPair1 ∧
      periodUntilWithProgressiveUnitsTimeModel pairs2 = some resPair2 ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)), (2, .heapRef listAddr1),
          (3, .ext .composer), (4, .i32 changed1)] hp jh) =
        some (unitTimePairVal resPair1.1 resPair1.2, endSt1) ∧
      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) fuel PeriodUntilKt_progressivePeriodUntil_1_prog
        (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)), (2, .heapRef listAddr2),
          (3, .ext .composer), (4, .i32 changed2)]
          endSt1.heap endSt1.jvmHeap) =
        some (unitTimePairVal resPair2.1 resPair2.2, endSt2) ∧
      HasTimeStaticsClean endSt2.jvmHeap ∧
      endSt2.heap.clockReads = hp.clockReads + 2 ∧
      endSt2.heap.closures = endSt1.heap.closures.push ("PeriodUntilKt$progressivePeriodUntil$4$1",
        [.heapRef listAddr2, .ext (.clock clockId2), .ext (.instant start2)]) ∧
      endSt2.heap.composer.stateCells =
        (hp.composer.nextStateId + 1, unitTimePairVal resPair2.1 resPair2.2) :: endSt1.heap.composer.stateCells ∧
      endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
      endSt2.heap.composer.groupStack = [] := by
  obtain ⟨resPair1, endSt1, _, hmod1, hrun1, hc1, hpres1, hreads1, hnow1, _, hutm1, _, hceq1, _, hgrp1, _, hnid1, hgst1⟩ :=
    progressivePeriodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hf start1 clockId1 units1
      changed1 hne1 hlen1 hfuel1 hp hNotMin1 listAddr1 arrAddr1 jh hc hlist1 harr1 (Or.inl hgroups) hstack
  have hgrp1' : endSt1.heap.composer.groups = [] ∨
      ∃ dk0 sl0, endSt1.heap.composer.groups = [⟨(251854803 : UInt32).toInt32, dk0, sl0⟩] ∧
        composerBeqVal? endSt1.heap.clockEq dk0 (progressivePeriodUntil1DataKey start2 clockId2 units2) = some false :=
    Or.inr ⟨progressivePeriodUntil1DataKey start1 clockId1 units1, _, hgrp1, by
      rw [hceq1]; exact joinedKey3_list_beq_false hp.clockEq hKeyChanged⟩
  have hNotMin2' : ∀ u ∈ units2,
      timePeriodNoAbsMin
        (periodUntilWithUnitTimeModel
          (endSt1.heap.untilTime start2 (endSt1.heap.clockNow endSt1.heap.clockReads) u) u) u := by
    rw [hreads1, hnow1, hutm1]
    exact hNotMin2
  have hlist2' : endSt1.jvmHeap.get? listAddr2 =
      some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr2)]) := by
    rw [hpres1 listAddr2 (Array.getElem?_eq_some_iff.mp hlist2).1]
    exact hlist2
  have harr2' : endSt1.jvmHeap.get? arrAddr2 =
      some (.objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        (units2.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray) := by
    rw [hpres1 arrAddr2 (Array.getElem?_eq_some_iff.mp harr2).1]
    exact harr2
  obtain ⟨resPair2, endSt2, _, hmod2, hrun2, hc2, _, hreads2, _, _, _, _, _, hcl2, _, hcells2, hnid2, hgst2⟩ :=
    progressivePeriodUntil_1_freshOrReset_equiv resolveProg hext d subFuel fuel hd hf start2 clockId2 units2
      changed2 hne2 hlen2 hfuel2 endSt1.heap hNotMin2' listAddr2 arrAddr2 endSt1.jvmHeap hc1 hlist2' harr2'
      hgrp1' hgst1
  simp only [hreads1, hnow1, hutm1] at hmod2
  simp only [hreads1, hnid1, Nat.add_assoc] at hreads2 hcells2 hnid2
  exact ⟨resPair1, resPair2, endSt1, endSt2, hmod1, hmod2, hrun1, hrun2, hc2, hreads2, hcl2, hcells2, hnid2, hgst2⟩

end TimeUtil.KotlinJvmVerification
