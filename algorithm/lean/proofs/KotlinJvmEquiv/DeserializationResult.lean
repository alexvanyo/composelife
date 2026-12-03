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

import Jvm.Proofs
import KotlinJvmBytecode
import models.DeserializationResultModel
import theorems.DeserializationResultModelTheorems

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

private abbrev DrVal := Jvm.JvmVal Empty
private abbrev DrState := Jvm.JvmState Empty Unit

private def initDrState (slots : List (Nat × DrVal)) (jh : Jvm.JvmHeap Empty := {}) : DrState :=
  Jvm.initJvmState slots (.i32 0) () jh

private def drGetField? (h : Jvm.JvmHeap Empty) (addr : Nat) (cls field : String) : Option DrVal :=
  match h.get? addr with
  | some obj => obj.getField? (fun a b => a == b) cls field
  | none => none

private def drSetField (h : Jvm.JvmHeap Empty) (addr : Nat) (cls field : String) (v : DrVal) : Jvm.JvmHeap Empty :=
  match h.get? addr with
  | some obj =>
    match obj.setField (fun a b => a == b) cls field v with
    | some obj' => h.set addr obj'
    | none => h
  | none => h

/-- Java `String.hashCode()` over UTF-16 code units (`h = 31 * h + u`), encoding supplementary code points
as surrogate pairs `(0xD800 + (cp - 0x10000) / 0x400, 0xDC00 + (cp - 0x10000) % 0x400)`. -/
def javaStringHashCode (s : String) : UInt32 :=
  s.toList.foldl (fun h c =>
    let cp := c.toNat
    if cp < 0x10000 then
      h * 31 + UInt32.ofNat cp
    else
      let v := cp - 0x10000
      let hi := 0xD800 + v / 0x400
      let lo := 0xDC00 + v % 0x400
      (h * 31 + UInt32.ofNat hi) * 31 + UInt32.ofNat lo) 0

private def deserCls : String := "com/alexvanyo/composelife/model/DeserializationResult"
private def succCls : String := "com/alexvanyo/composelife/model/DeserializationResult$Successful"
private def unsuccCls : String := "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"

/-- Encode `CellStateFormatModel` as its JVM singleton `INSTANCE` reference. -/
def formatVal : CellStateFormatModel → DrVal
  | .plaintext => .allocRef "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext"
  | .life => .allocRef "com/alexvanyo/composelife/model/CellStateFormat$Life"
  | .runLengthEncoding => .allocRef "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding"
  | .macrocell => .allocRef "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell"
  | .unknown => .allocRef "com/alexvanyo/composelife/model/CellStateFormat$Unknown"

/-- Heap object encoding a `DeserResultModel`. -/
def deserResultObj : DeserResultModel → Jvm.HeapObj Empty
  | .successful clean id =>
    .instance succCls [("warningsEmpty", .i32 (if clean then 1 else 0)), ("id", .i32 (UInt32.ofNat id))]
  | .unsuccessful id =>
    .instance unsuccCls [("id", .i32 (UInt32.ofNat id))]

/-- Encode `DeserResultModel` onto the JVM heap as a `Successful` or `Unsuccessful` instance. -/
def allocDeserResult (jh : Jvm.JvmHeap Empty) (r : DeserResultModel) : Nat × Jvm.JvmHeap Empty :=
  jh.alloc (deserResultObj r)

/-- Allocate a list of `DeserResultModel` values onto the JVM heap, returning `(pairs, heap')`. -/
def allocDeserResults (jh : Jvm.JvmHeap Empty) :
    List DeserResultModel → List (Nat × DeserResultModel) × Jvm.JvmHeap Empty
  | [] => ([], jh)
  | r :: rs =>
    let (a, h1) := allocDeserResult jh r
    let (rest, h2) := allocDeserResults h1 rs
    ((a, r) :: rest, h2)

/-- Hooks for `DeserializationResultKt` and `CellStateFormatKt`. -/
def deserHooks : Jvm.JvmHooks Empty Unit where
  isSubtypeOf sub sup :=
    sub == sup ||
    (sub == succCls && sup == deserCls) ||
    (sub == unsuccCls && sup == deserCls) ||
    sup == "java/lang/Object"
  checkCast cls v :=
    match cls, v with
    | _, .null => some .null
    | "com/alexvanyo/composelife/model/CellStateFormat",
        .allocRef "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext" => some v
    | "com/alexvanyo/composelife/model/CellStateFormat",
        .allocRef "com/alexvanyo/composelife/model/CellStateFormat$Life" => some v
    | "com/alexvanyo/composelife/model/CellStateFormat",
        .allocRef "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding" => some v
    | "com/alexvanyo/composelife/model/CellStateFormat",
        .allocRef "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell" => some v
    | "com/alexvanyo/composelife/model/CellStateFormat",
        .allocRef "com/alexvanyo/composelife/model/CellStateFormat$Unknown" => some v
    | "java/lang/Object", v => if v.isRef then some v else none
    | _, _ => none
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext", "INSTANCE" =>
      some (formatVal .plaintext)
    | "com/alexvanyo/composelife/model/CellStateFormat$Life", "INSTANCE" =>
      some (formatVal .life)
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding", "INSTANCE" =>
      some (formatVal .runLengthEncoding)
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell", "INSTANCE" =>
      some (formatVal .macrocell)
    | "com/alexvanyo/composelife/model/CellStateFormat$Unknown", "INSTANCE" =>
      some (formatVal .unknown)
    | _, _ => none
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/UnsupportedOperationException", "<init>", "(Ljava/lang/String;)V",
        .str _ :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/UnsupportedOperationException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/NoWhenBranchMatchedException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "getWarnings",
        "()Ljava/util/List;", .heapRef addr :: rest =>
      match drGetField? st.jvmHeap addr succCls "warningsEmpty" with
      | some w => .inl (some { st with pc := st.pc + 1, stack := w :: rest })
      | none => .inr none
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (javaStringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", .str b :: .str a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/util/List", "isEmpty", "()Z", .i32 flag :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 flag :: rest })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .heapRef listAddr :: rest =>
      let (itAddr, h') := st.jvmHeap.alloc (.instance "Iterator" [("idx", .i32 0), ("list", .heapRef listAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := h' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef itAddr :: rest =>
      match drGetField? st.jvmHeap itAddr "Iterator" "list", drGetField? st.jvmHeap itAddr "Iterator" "idx" with
      | some (.heapRef listAddr), some (.i32 idx) =>
        match st.jvmHeap.get? listAddr with
        | some (.objArray _ elems) =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if idx.toNat < elems.size then 1 else 0) :: rest })
        | _ => .inr none
      | _, _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef itAddr :: rest =>
      match drGetField? st.jvmHeap itAddr "Iterator" "list", drGetField? st.jvmHeap itAddr "Iterator" "idx" with
      | some (.heapRef listAddr), some (.i32 idx) =>
        match st.jvmHeap.get? listAddr with
        | some (.objArray _ elems) =>
          match elems[idx.toNat]? with
          | some elem =>
            let h' := drSetField st.jvmHeap itAddr "Iterator" "idx" (.i32 (idx + 1))
            .inl (some { st with pc := st.pc + 1, stack := elem :: rest, jvmHeap := h' })
          | none => .inr none
        | _ => .inr none
      | _, _ => .inr none
    | _, _, _, _ => .inr none

/-! ### DeserializationResultKt.isSuccessful -/

theorem deserializationResult_isSuccessful_equiv (r : DeserResultModel) :
    let (addr, h) := allocDeserResult {} r
    Jvm.runJvm deserHooks 30 DeserializationResultKt_isSuccessful_prog
      (initDrState [(0, .heapRef addr)] h) =
      some (.i32 (if r.isSuccessful then 1 else 0)) := by
  cases r with
  | successful clean id => cases clean <;> rfl
  | unsuccessful id => rfl

/-! ### DeserializationResultKt.reduceToSuccessful (universal over arbitrary lists) -/

/-- Binary reduction over `(heapAddr, model)` pairs, tracking both address and model. -/
def reduceToSuccessfulAddrStep (a b : Nat × DeserResultModel) : Nat × DeserResultModel :=
  if reduceToSuccessfulPicksFirst a.2 b.2 then a else b

theorem reduceToSuccessfulAddrStep_snd (x : Nat × DeserResultModel) (xs : List (Nat × DeserResultModel)) :
    (xs.foldl reduceToSuccessfulAddrStep x).2 =
      (xs.map Prod.snd).foldl reduceToSuccessfulStep x.2 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    unfold reduceToSuccessfulAddrStep reduceToSuccessfulStep
    cases reduceToSuccessfulPicksFirst x.2 y.2 <;> rfl

theorem deserializationResult_reduceToSuccessful_empty_throws :
    let (listAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.objArray "java/lang/Iterable" #[])
    Jvm.runJvm deserHooks 40 DeserializationResultKt_reduceToSuccessful_prog
      (initDrState [(0, .heapRef listAddr)] h) = none := rfl

private theorem dr_get_alloc_self (h : Jvm.JvmHeap Empty) (obj : Jvm.HeapObj Empty) :
    (h.alloc obj).2.get? (h.alloc obj).1 = some obj := by
  simp [Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]

private theorem dr_get_alloc_lt (h : Jvm.JvmHeap Empty) (obj : Jvm.HeapObj Empty) {a : Nat}
    (hlt : a < h.objects.size) :
    (h.alloc obj).2.get? a = h.get? a := by
  simp [Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, Array.getElem?_push_lt hlt]

private theorem dr_get_set_ne (h : Jvm.JvmHeap Empty) {addr a : Nat} (obj : Jvm.HeapObj Empty)
    (hne : a ≠ addr) :
    (h.set addr obj).get? a = h.get? a := by
  simp only [Jvm.JvmHeap.set, Jvm.JvmHeap.get?]
  split
  · next hlt => exact Array.getElem?_set_ne hlt (Ne.symm hne)
  · rfl

private theorem dr_get_set_eq (h : Jvm.JvmHeap Empty) {addr : Nat} (obj : Jvm.HeapObj Empty)
    (hlt : addr < h.objects.size) :
    (h.set addr obj).get? addr = some obj := by
  simp [Jvm.JvmHeap.set, Jvm.JvmHeap.get?, hlt]

private theorem dr_set_size (h : Jvm.JvmHeap Empty) (addr : Nat) (obj : Jvm.HeapObj Empty) :
    (h.set addr obj).objects.size = h.objects.size := by
  simp only [Jvm.JvmHeap.set]
  split <;> simp

private theorem dr_allocDeserResults_inv (h : Jvm.JvmHeap Empty) (rs : List DeserResultModel) :
    let (ps, h') := allocDeserResults h rs
    ps.map Prod.snd = rs ∧
    h.objects.size ≤ h'.objects.size ∧
    (∀ p ∈ ps, p.1 < h'.objects.size ∧ h'.get? p.1 = some (deserResultObj p.2)) ∧
    (∀ a, a < h.objects.size → h'.get? a = h.get? a) := by
  induction rs generalizing h with
  | nil =>
    refine ⟨rfl, Nat.le_refl _, ?_, fun _ _ => rfl⟩
    intro p hp; cases hp
  | cons r rest ih =>
    simp only [allocDeserResults, allocDeserResult]
    let res1 := h.alloc (deserResultObj r)
    have ha_lt : res1.1 < res1.2.objects.size := by
      change h.objects.size < (h.objects.push (deserResultObj r)).size; simp
    have ha_get : res1.2.get? res1.1 = some (deserResultObj r) := dr_get_alloc_self h (deserResultObj r)
    have h1_pres : ∀ x, x < h.objects.size → res1.2.get? x = h.get? x := fun x hx =>
      dr_get_alloc_lt h (deserResultObj r) hx
    have h1_le : h.objects.size ≤ res1.2.objects.size := by
      change h.objects.size ≤ (h.objects.push (deserResultObj r)).size; simp
    obtain ⟨hmap, hle, hall, hpres⟩ := ih res1.2
    refine ⟨?_, Nat.le_trans h1_le hle, ?_, fun x hx => ?_⟩
    · show List.map Prod.snd ((res1.1, r) :: (allocDeserResults res1.2 rest).1) = r :: rest
      simp [hmap]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨Nat.lt_of_lt_of_le ha_lt hle, (hpres res1.1 ha_lt).trans ha_get⟩
      · exact hall p hp'
    · exact (hpres x (Nat.lt_of_lt_of_le hx h1_le)).trans (h1_pres x hx)

private theorem dr_step_one {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : DrState} {instr : Jvm.JvmInstr}
    (hget : prog[st.pc]? = some instr)
    (hnb : Jvm.isBranchInstr instr = false)
    (hs : Jvm.stepInstr deserHooks instr st = .inl (some st')) :
    Jvm.runJvm deserHooks (fuel + 1) prog st = Jvm.runJvm deserHooks fuel prog st' := by
  rw [Jvm.runJvm, hget]
  cases instr <;> simp_all [Jvm.isBranchInstr]

private theorem dr_step_ifeq_zero {fuel target : Nat} {prog : List Jvm.JvmInstr} {pc : Nat}
    {rest : List DrVal} {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty}
    (hget : prog[pc]? = some (.ifeq target)) :
    Jvm.runJvm deserHooks (fuel + 1) prog ⟨pc, .i32 0 :: rest, locs, h, ()⟩ =
      Jvm.runJvm deserHooks fuel prog ⟨target, rest, locs, h, ()⟩ := by
  rw [Jvm.runJvm, hget]; dsimp only [deserHooks, Jvm.JvmVal.asI32?]; rw [Jvm.defaultIteVal_eq_if]; rfl

private theorem dr_step_ifeq_one {fuel target : Nat} {prog : List Jvm.JvmInstr} {pc : Nat}
    {rest : List DrVal} {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty}
    (hget : prog[pc]? = some (.ifeq target)) :
    Jvm.runJvm deserHooks (fuel + 1) prog ⟨pc, .i32 1 :: rest, locs, h, ()⟩ =
      Jvm.runJvm deserHooks fuel prog ⟨pc + 1, rest, locs, h, ()⟩ := by
  rw [Jvm.runJvm, hget]; dsimp only [deserHooks, Jvm.JvmVal.asI32?]; rw [Jvm.defaultIteVal_eq_if]; rfl

private theorem dr_step_ifne_one {fuel target : Nat} {prog : List Jvm.JvmInstr} {pc : Nat}
    {rest : List DrVal} {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty}
    (hget : prog[pc]? = some (.ifne target)) :
    Jvm.runJvm deserHooks (fuel + 1) prog ⟨pc, .i32 1 :: rest, locs, h, ()⟩ =
      Jvm.runJvm deserHooks fuel prog ⟨target, rest, locs, h, ()⟩ := by
  rw [Jvm.runJvm, hget]; dsimp only [deserHooks, Jvm.JvmVal.asI32?]; rw [Jvm.defaultIteVal_eq_if]; rfl

private theorem dr_step_aload {pc slot : Nat} {stk : List DrVal} {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty}
    {v : DrVal} (hl : locs slot = v) :
    Jvm.stepInstr deserHooks (.aload slot) ⟨pc, stk, locs, h, ()⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, h, ()⟩) := by
  have hraw : Jvm.stepInstr deserHooks (.aload slot) ⟨pc, stk, locs, h, ()⟩ =
      Sum.inl (some ⟨pc + 1, locs slot :: stk, locs, h, ()⟩) := rfl
  rw [hraw, hl]

private theorem dr_step_instanceof {pc addr : Nat} {cls : String} {rest : List DrVal}
    {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty} {obj : Jvm.HeapObj Empty}
    (hget : h.get? addr = some obj) :
    Jvm.stepInstr deserHooks (.instanceof cls) ⟨pc, .heapRef addr :: rest, locs, h, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (if obj.matchesType deserHooks.isSubtypeOf cls then 1 else 0) :: rest, locs, h, ()⟩) := by
  have hraw : Jvm.stepInstr deserHooks (.instanceof cls) ⟨pc, .heapRef addr :: rest, locs, h, ()⟩ =
      match Jvm.evalInstanceOf? deserHooks h cls (.heapRef addr) with
      | some res => .inl (some ⟨pc + 1, .i32 (if res then 1 else 0) :: rest, locs, h, ()⟩)
      | none => .inr none := rfl
  rw [hraw]
  simp [Jvm.evalInstanceOf?, hget]

private theorem dr_step_checkcast_gen {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {pc addr : Nat} {cls : String} {rest : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {h : Jvm.JvmHeap Ext} {hp : Heap} {obj : Jvm.HeapObj Ext}
    (hget : h.get? addr = some obj)
    (hm : obj.matchesType hooks.isSubtypeOf cls = true) :
    Jvm.stepInstr hooks (.checkcast cls) ⟨pc, .heapRef addr :: rest, locs, h, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, h, hp⟩) := by
  have hraw : Jvm.stepInstr hooks (.checkcast cls) ⟨pc, .heapRef addr :: rest, locs, h, hp⟩ =
      match Jvm.evalCheckCast hooks h cls (.heapRef addr) with
      | some v => .inl (some ⟨pc + 1, v :: rest, locs, h, hp⟩)
      | none => .inr none := rfl
  rw [hraw]
  simp only [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, hget, hm, ↓reduceIte]

private theorem dr_step_checkcast {pc addr : Nat} {cls : String} {rest : List DrVal}
    {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty} {obj : Jvm.HeapObj Empty}
    (hget : h.get? addr = some obj)
    (hm : obj.matchesType deserHooks.isSubtypeOf cls = true) :
    Jvm.stepInstr deserHooks (.checkcast cls) ⟨pc, .heapRef addr :: rest, locs, h, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, h, ()⟩) :=
  dr_step_checkcast_gen deserHooks hget hm

private theorem dr_step_getWarnings {pc addr : Nat} {rest : List DrVal}
    {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty} {clean : Bool} {id : Nat}
    (hget : h.get? addr = some (deserResultObj (.successful clean id))) :
    Jvm.stepInstr deserHooks (.invokevirtual succCls "getWarnings" "()Ljava/util/List;")
        ⟨pc, .heapRef addr :: rest, locs, h, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (if clean then 1 else 0) :: rest, locs, h, ()⟩) := by
  have hraw : Jvm.stepInstr deserHooks (.invokevirtual succCls "getWarnings" "()Ljava/util/List;")
        ⟨pc, .heapRef addr :: rest, locs, h, ()⟩ =
      match drGetField? h addr succCls "warningsEmpty" with
      | some w => .inl (some ⟨pc + 1, w :: rest, locs, h, ()⟩)
      | none => .inr none := rfl
  rw [hraw]
  simp [drGetField?, hget, deserResultObj, Jvm.HeapObj.getField?]

private theorem dr_step_hasNext {pc itAddr listAddr : Nat} {idx : UInt32} {rest : List DrVal}
    {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty} {elems : Array DrVal}
    (hit : h.get? itAddr = some (.instance "Iterator" [("idx", .i32 idx), ("list", .heapRef listAddr)]))
    (hlist : h.get? listAddr = some (.objArray "java/lang/Iterable" elems)) :
    Jvm.stepInstr deserHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
        ⟨pc, .heapRef itAddr :: rest, locs, h, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (if idx.toNat < elems.size then 1 else 0) :: rest, locs, h, ()⟩) := by
  have hraw : Jvm.stepInstr deserHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
        ⟨pc, .heapRef itAddr :: rest, locs, h, ()⟩ =
      Jvm.stepInvokeInterfaceGeneric deserHooks ⟨pc, .heapRef itAddr :: rest, locs, h, ()⟩
        "java/util/Iterator" "hasNext" "()Z" := rfl
  rw [hraw]
  simp only [Jvm.stepInvokeInterfaceGeneric, hit]
  change (match drGetField? h itAddr "Iterator" "list", drGetField? h itAddr "Iterator" "idx" with
    | some (.heapRef listAddr), some (.i32 idx) =>
      match h.get? listAddr with
      | some (.objArray _ elems) =>
        Sum.inl (some ({ pc := pc + 1, stack := .i32 (if idx.toNat < elems.size then 1 else 0) :: rest, locals := locs, jvmHeap := h, heap := () } : DrState))
      | _ => Sum.inr none
    | _, _ => Sum.inr none) = _
  have hl : drGetField? h itAddr "Iterator" "list" = some (.heapRef listAddr) := by
    simp [drGetField?, hit, Jvm.HeapObj.getField?]
  have hi : drGetField? h itAddr "Iterator" "idx" = some (.i32 idx) := by
    simp [drGetField?, hit, Jvm.HeapObj.getField?]
  rw [hl, hi]
  dsimp only
  rw [hlist]

private theorem dr_step_next {pc itAddr listAddr : Nat} {idx : UInt32} {rest : List DrVal}
    {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty} {elems : Array DrVal} {elem : DrVal}
    (hit : h.get? itAddr = some (.instance "Iterator" [("idx", .i32 idx), ("list", .heapRef listAddr)]))
    (hlist : h.get? listAddr = some (.objArray "java/lang/Iterable" elems))
    (helem : elems[idx.toNat]? = some elem) :
    Jvm.stepInstr deserHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
        ⟨pc, .heapRef itAddr :: rest, locs, h, ()⟩ =
      .inl (some ⟨pc + 1, elem :: rest, locs,
        h.set itAddr (.instance "Iterator" [("idx", .i32 (idx + 1)), ("list", .heapRef listAddr)]), ()⟩) := by
  have hraw : Jvm.stepInstr deserHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
        ⟨pc, .heapRef itAddr :: rest, locs, h, ()⟩ =
      Jvm.stepInvokeInterfaceGeneric deserHooks ⟨pc, .heapRef itAddr :: rest, locs, h, ()⟩
        "java/util/Iterator" "next" "()Ljava/lang/Object;" := rfl
  rw [hraw]
  simp only [Jvm.stepInvokeInterfaceGeneric, hit]
  change (match drGetField? h itAddr "Iterator" "list", drGetField? h itAddr "Iterator" "idx" with
    | some (.heapRef listAddr), some (.i32 idx) =>
      match h.get? listAddr with
      | some (.objArray _ elems) =>
        match elems[idx.toNat]? with
        | some elem =>
          Sum.inl (some ({ pc := pc + 1, stack := elem :: rest, locals := locs, jvmHeap := drSetField h itAddr "Iterator" "idx" (.i32 (idx + 1)), heap := () } : DrState))
        | none => Sum.inr none
      | _ => Sum.inr none
    | _, _ => Sum.inr none) = _
  have hl : drGetField? h itAddr "Iterator" "list" = some (.heapRef listAddr) := by
    simp [drGetField?, hit, Jvm.HeapObj.getField?]
  have hi : drGetField? h itAddr "Iterator" "idx" = some (.i32 idx) := by
    simp [drGetField?, hit, Jvm.HeapObj.getField?]
  have hs : drSetField h itAddr "Iterator" "idx" (.i32 (idx + 1)) =
      h.set itAddr (.instance "Iterator" [("idx", .i32 (idx + 1)), ("list", .heapRef listAddr)]) := by
    simp [drSetField, hit, Jvm.HeapObj.setField]
  rw [hl, hi]
  dsimp only
  rw [hlist]
  dsimp only
  rw [helem]
  dsimp only
  rw [hs]

private theorem dr_step_iterator {pc listAddr : Nat} {rest : List DrVal}
    {locs : Nat → DrVal} {h : Jvm.JvmHeap Empty} {elems : Array DrVal}
    (hlist : h.get? listAddr = some (.objArray "java/lang/Iterable" elems)) :
    Jvm.stepInstr deserHooks (.invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;")
        ⟨pc, .heapRef listAddr :: rest, locs, h, ()⟩ =
      let p := h.alloc (.instance "Iterator" [("idx", .i32 0), ("list", .heapRef listAddr)])
      .inl (some ⟨pc + 1, .heapRef p.1 :: rest, locs, p.2, ()⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  simp only [Jvm.extractListArray?, hlist, deserHooks]

private theorem dr_reduceLoop_step_body (remFuel : Nat) (acc cur : Nat × DeserResultModel)
    (locs : Nat → DrVal) (h : Jvm.JvmHeap Empty)
    (hacc : h.get? acc.1 = some (deserResultObj acc.2))
    (hcur : h.get? cur.1 = some (deserResultObj cur.2))
    (hl5 : locs 5 = .heapRef cur.1) :
    ∃ locs' k,
      locs' 3 = locs 3 ∧
      locs' 4 = .heapRef (reduceToSuccessfulAddrStep acc cur).1 ∧
      k ≤ 30 ∧
      Jvm.runJvm deserHooks (remFuel + 30) DeserializationResultKt_reduceToSuccessful_prog
        ⟨31, [], Jvm.setLocal locs 6 (.heapRef acc.1), h, ()⟩ =
      Jvm.runJvm deserHooks (remFuel + (30 - k)) DeserializationResultKt_reduceToSuccessful_prog
        ⟨21, [], locs', h, ()⟩ := by
  let locs6 := Jvm.setLocal locs 6 (.heapRef acc.1)
  let locs8 := Jvm.setLocal (Jvm.setLocal locs6 7 (.i32 0)) 8 (.heapRef acc.1)
  have h31 : Jvm.runJvm deserHooks (remFuel + 30) DeserializationResultKt_reduceToSuccessful_prog
      ⟨31, [], locs6, h, ()⟩ =
    Jvm.runJvm deserHooks (remFuel + 25) DeserializationResultKt_reduceToSuccessful_prog
      ⟨36, [.heapRef acc.1], locs8, h, ()⟩ := rfl
  cases ha : acc.2 with
  | unsuccessful idA =>
    rw [ha] at hacc
    have hrun :
        Jvm.runJvm deserHooks (remFuel + 30) DeserializationResultKt_reduceToSuccessful_prog
          ⟨31, [], locs6, h, ()⟩ =
        Jvm.runJvm deserHooks (remFuel + 18) DeserializationResultKt_reduceToSuccessful_prog
          ⟨21, [], Jvm.setLocal locs8 4 (.heapRef cur.1), h, ()⟩ := by
      rw [h31]
      rw [dr_step_one rfl rfl (dr_step_instanceof hacc)]
      change Jvm.runJvm deserHooks (remFuel + 24) DeserializationResultKt_reduceToSuccessful_prog
        ⟨37, [.i32 1], locs8, h, ()⟩ = _
      rw [dr_step_ifeq_one rfl]
      have hl5' : locs8 5 = .heapRef cur.1 := by simp [locs8, locs6, Jvm.setLocal, hl5]
      rw [dr_step_one rfl rfl (dr_step_aload hl5')]
      have hfin : Jvm.runJvm deserHooks (remFuel + 22) DeserializationResultKt_reduceToSuccessful_prog
          ⟨39, [.heapRef cur.1], locs8, h, ()⟩ =
        Jvm.runJvm deserHooks (remFuel + 18) DeserializationResultKt_reduceToSuccessful_prog
          ⟨21, [], Jvm.setLocal locs8 4 (.heapRef cur.1), h, ()⟩ := rfl
      exact hfin
    exact ⟨_, 12, by simp [locs8, locs6, Jvm.setLocal],
      by simp [Jvm.setLocal, reduceToSuccessfulAddrStep, reduceToSuccessfulPicksFirst, ha],
      by omega, hrun⟩
  | successful cleanA idA =>
    rw [ha] at hacc
    let locs9 := Jvm.setLocal locs8 9 (.heapRef cur.1)
    have h36_46 :
        Jvm.runJvm deserHooks (remFuel + 25) DeserializationResultKt_reduceToSuccessful_prog
          ⟨36, [.heapRef acc.1], locs8, h, ()⟩ =
        Jvm.runJvm deserHooks (remFuel + 17) DeserializationResultKt_reduceToSuccessful_prog
          ⟨46, [.heapRef cur.1], locs9, h, ()⟩ := by
      rw [dr_step_one rfl rfl (dr_step_instanceof hacc)]
      change Jvm.runJvm deserHooks (remFuel + 24) DeserializationResultKt_reduceToSuccessful_prog
        ⟨37, [.i32 0], locs8, h, ()⟩ = _
      rw [dr_step_ifeq_zero rfl]
      have h40 : Jvm.runJvm deserHooks (remFuel + 23) DeserializationResultKt_reduceToSuccessful_prog
          ⟨40, [], locs8, h, ()⟩ =
        Jvm.runJvm deserHooks (remFuel + 22) DeserializationResultKt_reduceToSuccessful_prog
          ⟨41, [.heapRef acc.1], locs8, h, ()⟩ := rfl
      rw [h40, dr_step_one rfl rfl (dr_step_instanceof hacc)]
      change Jvm.runJvm deserHooks (remFuel + 21) DeserializationResultKt_reduceToSuccessful_prog
        ⟨42, [.i32 1], locs8, h, ()⟩ = _
      rw [dr_step_ifeq_one rfl]
      have hl5' : locs8 5 = .heapRef cur.1 := by simp [locs8, locs6, Jvm.setLocal, hl5]
      rw [dr_step_one rfl rfl (dr_step_aload hl5')]
      have hfin : Jvm.runJvm deserHooks (remFuel + 19) DeserializationResultKt_reduceToSuccessful_prog
          ⟨44, [.heapRef cur.1], locs8, h, ()⟩ =
        Jvm.runJvm deserHooks (remFuel + 17) DeserializationResultKt_reduceToSuccessful_prog
          ⟨46, [.heapRef cur.1], locs9, h, ()⟩ := rfl
      exact hfin
    cases hc : cur.2 with
    | unsuccessful idB =>
      rw [hc] at hcur
      have h46_21 :
          Jvm.runJvm deserHooks (remFuel + 17) DeserializationResultKt_reduceToSuccessful_prog
            ⟨46, [.heapRef cur.1], locs9, h, ()⟩ =
          Jvm.runJvm deserHooks (remFuel + 4) DeserializationResultKt_reduceToSuccessful_prog
            ⟨21, [], Jvm.setLocal locs9 4 (.heapRef acc.1), h, ()⟩ := by
        rw [dr_step_one rfl rfl (dr_step_instanceof hcur)]
        change Jvm.runJvm deserHooks (remFuel + 16) DeserializationResultKt_reduceToSuccessful_prog
          ⟨47, [.i32 0], locs9, h, ()⟩ = _
        rw [dr_step_ifeq_zero rfl]
        have h59 : Jvm.runJvm deserHooks (remFuel + 15) DeserializationResultKt_reduceToSuccessful_prog
            ⟨59, [], locs9, h, ()⟩ =
          Jvm.runJvm deserHooks (remFuel + 14) DeserializationResultKt_reduceToSuccessful_prog
            ⟨60, [.heapRef cur.1], locs9, h, ()⟩ := rfl
        rw [h59, dr_step_one rfl rfl (dr_step_instanceof hcur)]
        change Jvm.runJvm deserHooks (remFuel + 13) DeserializationResultKt_reduceToSuccessful_prog
          ⟨61, [.i32 1], locs9, h, ()⟩ = _
        rw [dr_step_ifeq_one rfl]
        have h62 : Jvm.runJvm deserHooks (remFuel + 12) DeserializationResultKt_reduceToSuccessful_prog
            ⟨62, [], locs9, h, ()⟩ =
          Jvm.runJvm deserHooks (remFuel + 11) DeserializationResultKt_reduceToSuccessful_prog
            ⟨63, [.heapRef acc.1], locs9, h, ()⟩ := rfl
        rw [h62, dr_step_one rfl rfl (dr_step_checkcast hacc rfl)]
        have h64 : Jvm.runJvm deserHooks (remFuel + 10) DeserializationResultKt_reduceToSuccessful_prog
            ⟨64, [.heapRef acc.1], locs9, h, ()⟩ =
          Jvm.runJvm deserHooks (remFuel + 9) DeserializationResultKt_reduceToSuccessful_prog
            ⟨69, [.heapRef acc.1], locs9, h, ()⟩ := rfl
        rw [h64, dr_step_one rfl rfl (dr_step_checkcast hacc rfl)]
        rfl
      exact ⟨_, 26, by simp [locs9, locs8, locs6, Jvm.setLocal],
        by simp [Jvm.setLocal, reduceToSuccessfulAddrStep, reduceToSuccessfulPicksFirst, ha, hc],
        by omega, h31.trans (h36_46.trans h46_21)⟩
    | successful cleanB idB =>
      rw [hc] at hcur
      have h46_52 :
          Jvm.runJvm deserHooks (remFuel + 17) DeserializationResultKt_reduceToSuccessful_prog
            ⟨46, [.heapRef cur.1], locs9, h, ()⟩ =
          Jvm.runJvm deserHooks (remFuel + 11) DeserializationResultKt_reduceToSuccessful_prog
            ⟨52, [.i32 (if cleanA then 1 else 0)], locs9, h, ()⟩ := by
        rw [dr_step_one rfl rfl (dr_step_instanceof hcur)]
        change Jvm.runJvm deserHooks (remFuel + 16) DeserializationResultKt_reduceToSuccessful_prog
          ⟨47, [.i32 1], locs9, h, ()⟩ = _
        rw [dr_step_ifeq_one rfl]
        have h48 : Jvm.runJvm deserHooks (remFuel + 15) DeserializationResultKt_reduceToSuccessful_prog
            ⟨48, [], locs9, h, ()⟩ =
          Jvm.runJvm deserHooks (remFuel + 14) DeserializationResultKt_reduceToSuccessful_prog
            ⟨49, [.heapRef acc.1], locs9, h, ()⟩ := rfl
        rw [h48, dr_step_one rfl rfl (dr_step_checkcast hacc rfl)]
        rw [dr_step_one rfl rfl (dr_step_getWarnings hacc)]
        rfl
      cases cleanA
      · have h52_21 :
            Jvm.runJvm deserHooks (remFuel + 11) DeserializationResultKt_reduceToSuccessful_prog
              ⟨52, [.i32 0], locs9, h, ()⟩ =
            Jvm.runJvm deserHooks (remFuel + 2) DeserializationResultKt_reduceToSuccessful_prog
              ⟨21, [], Jvm.setLocal locs9 4 (.heapRef cur.1), h, ()⟩ := by
          rw [dr_step_ifeq_zero rfl]
          have hl5' : locs9 5 = .heapRef cur.1 := by simp [locs9, locs8, locs6, Jvm.setLocal, hl5]
          rw [dr_step_one rfl rfl (dr_step_aload hl5')]
          rw [dr_step_one rfl rfl (dr_step_checkcast hcur rfl)]
          have h58 : Jvm.runJvm deserHooks (remFuel + 8) DeserializationResultKt_reduceToSuccessful_prog
              ⟨58, [.heapRef cur.1], locs9, h, ()⟩ =
            Jvm.runJvm deserHooks (remFuel + 7) DeserializationResultKt_reduceToSuccessful_prog
              ⟨69, [.heapRef cur.1], locs9, h, ()⟩ := rfl
          rw [h58, dr_step_one rfl rfl (dr_step_checkcast hcur rfl)]
          rfl
        exact ⟨_, 28, by simp [locs9, locs8, locs6, Jvm.setLocal],
          by simp [Jvm.setLocal, reduceToSuccessfulAddrStep, reduceToSuccessfulPicksFirst, ha, hc],
          by omega, h31.trans (h36_46.trans (h46_52.trans h52_21))⟩
      · have h52_21 :
            Jvm.runJvm deserHooks (remFuel + 11) DeserializationResultKt_reduceToSuccessful_prog
              ⟨52, [.i32 1], locs9, h, ()⟩ =
            Jvm.runJvm deserHooks (remFuel + 2) DeserializationResultKt_reduceToSuccessful_prog
              ⟨21, [], Jvm.setLocal locs9 4 (.heapRef acc.1), h, ()⟩ := by
          rw [dr_step_ifeq_one rfl]
          have h53 : Jvm.runJvm deserHooks (remFuel + 10) DeserializationResultKt_reduceToSuccessful_prog
              ⟨53, [], locs9, h, ()⟩ =
            Jvm.runJvm deserHooks (remFuel + 9) DeserializationResultKt_reduceToSuccessful_prog
              ⟨54, [.heapRef acc.1], locs9, h, ()⟩ := rfl
          rw [h53, dr_step_one rfl rfl (dr_step_checkcast hacc rfl)]
          have h55 : Jvm.runJvm deserHooks (remFuel + 8) DeserializationResultKt_reduceToSuccessful_prog
              ⟨55, [.heapRef acc.1], locs9, h, ()⟩ =
            Jvm.runJvm deserHooks (remFuel + 7) DeserializationResultKt_reduceToSuccessful_prog
              ⟨69, [.heapRef acc.1], locs9, h, ()⟩ := rfl
          rw [h55, dr_step_one rfl rfl (dr_step_checkcast hacc rfl)]
          rfl
        exact ⟨_, 28, by simp [locs9, locs8, locs6, Jvm.setLocal],
          by simp [Jvm.setLocal, reduceToSuccessfulAddrStep, reduceToSuccessfulPicksFirst, ha, hc],
          by omega, h31.trans (h36_46.trans (h46_52.trans h52_21))⟩

private theorem dr_reduceLoop_equiv (listAddr itAddr : Nat) (elems : Array DrVal) :
    ∀ (rem : List (Nat × DeserResultModel)) (idx : UInt32) (extra : Nat)
      (acc : Nat × DeserResultModel) (locs : Nat → DrVal) (h : Jvm.JvmHeap Empty),
      idx.toNat + rem.length = elems.size →
      elems.size < 4294967296 →
      listAddr ≠ itAddr →
      itAddr < h.objects.size →
      h.get? listAddr = some (.objArray "java/lang/Iterable" elems) →
      h.get? itAddr = some (.instance "Iterator" [("idx", .i32 idx), ("list", .heapRef listAddr)]) →
      h.get? acc.1 = some (deserResultObj acc.2) →
      acc.1 ≠ itAddr →
      (∀ (j : Nat) (hj : j < rem.length),
        elems[idx.toNat + j]? = some (.heapRef rem[j].1) ∧
        h.get? rem[j].1 = some (deserResultObj rem[j].2) ∧
        rem[j].1 ≠ itAddr) →
      locs 3 = .heapRef itAddr →
      locs 4 = .heapRef acc.1 →
      Jvm.runJvm deserHooks (45 * rem.length + 10 + extra) DeserializationResultKt_reduceToSuccessful_prog
        ⟨21, [], locs, h, ()⟩ =
      some (.heapRef (rem.foldl reduceToSuccessfulAddrStep acc).1) := by
  intro rem
  induction rem with
  | nil =>
    intro idx extra acc locs h hlen _ _ _ hlist hit hacc _ _ hl3 hl4
    have hge : ¬ (idx.toNat < elems.size) := by simp at hlen; omega
    have hf : 45 * ([] : List (Nat × DeserResultModel)).length + 10 + extra = (extra + 5) + 5 := by simp; omega
    rw [hf]
    rw [dr_step_one rfl rfl (dr_step_aload hl3)]
    rw [dr_step_one rfl rfl (dr_step_hasNext hit hlist)]
    simp only [hge, ↓reduceIte]
    rw [dr_step_ifeq_zero rfl]
    rw [dr_step_one rfl rfl (dr_step_aload hl4)]
    have hcast : Jvm.stepInstr deserHooks (.checkcast deserCls) ⟨79, [.heapRef acc.1], locs, h, ()⟩ =
        .inl (some ⟨80, [.heapRef acc.1], locs, h, ()⟩) := by
      cases ha : acc.2 <;> rw [ha] at hacc
      · exact dr_step_checkcast hacc rfl
      · exact dr_step_checkcast hacc rfl
    rw [dr_step_one rfl rfl hcast]
    rfl
  | cons cur tail ih =>
    intro idx extra acc locs h hlen hsz hne hitLt hlist hit hacc haccNe hall hl3 hl4
    have hlt : idx.toNat < elems.size := by simp at hlen; omega
    obtain ⟨hcurElem, hcurObj, hcurNe⟩ := hall 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hcurElem hcurObj hcurNe
    let itObj' : Jvm.HeapObj Empty := .instance "Iterator" [("idx", .i32 (idx + 1)), ("list", .heapRef listAddr)]
    let h' := h.set itAddr itObj'
    have hlist' : h'.get? listAddr = some (.objArray "java/lang/Iterable" elems) := by
      rw [dr_get_set_ne h itObj' hne]; exact hlist
    have hit' : h'.get? itAddr = some itObj' := dr_get_set_eq h itObj' hitLt
    have hacc' : h'.get? acc.1 = some (deserResultObj acc.2) := by
      rw [dr_get_set_ne h itObj' haccNe]; exact hacc
    have hcur' : h'.get? cur.1 = some (deserResultObj cur.2) := by
      rw [dr_get_set_ne h itObj' hcurNe]; exact hcurObj
    have hf : 45 * (cur :: tail).length + 10 + extra = ((45 * tail.length + 10 + extra + 5) + 30) + 10 := by
      simp; omega
    rw [hf]
    rw [dr_step_one rfl rfl (dr_step_aload hl3)]
    rw [dr_step_one rfl rfl (dr_step_hasNext hit hlist)]
    simp only [hlt, ↓reduceIte]
    rw [dr_step_ifeq_one rfl]
    rw [dr_step_one rfl rfl (dr_step_aload hl4)]
    rw [dr_step_one rfl rfl (dr_step_aload hl3)]
    rw [dr_step_one rfl rfl (dr_step_next hit hlist hcurElem)]
    have hcastCur : Jvm.stepInstr deserHooks (.checkcast deserCls)
        ⟨27, [.heapRef cur.1, .heapRef acc.1], locs, h', ()⟩ =
        .inl (some ⟨28, [.heapRef cur.1, .heapRef acc.1], locs, h', ()⟩) := by
      cases hc : cur.2 <;> rw [hc] at hcur'
      · exact dr_step_checkcast hcur' rfl
      · exact dr_step_checkcast hcur' rfl
    rw [dr_step_one rfl rfl hcastCur]
    have h28 : Jvm.runJvm deserHooks (((45 * tail.length + 10 + extra + 5) + 30) + 3)
        DeserializationResultKt_reduceToSuccessful_prog ⟨28, [.heapRef cur.1, .heapRef acc.1], locs, h', ()⟩ =
      Jvm.runJvm deserHooks (((45 * tail.length + 10 + extra + 5) + 30) + 2)
        DeserializationResultKt_reduceToSuccessful_prog ⟨29, [.heapRef acc.1], Jvm.setLocal locs 5 (.heapRef cur.1), h', ()⟩ := rfl
    rw [h28]
    have hcastAcc : Jvm.stepInstr deserHooks (.checkcast deserCls)
        ⟨29, [.heapRef acc.1], Jvm.setLocal locs 5 (.heapRef cur.1), h', ()⟩ =
        .inl (some ⟨30, [.heapRef acc.1], Jvm.setLocal locs 5 (.heapRef cur.1), h', ()⟩) := by
      cases ha : acc.2 <;> rw [ha] at hacc'
      · exact dr_step_checkcast hacc' rfl
      · exact dr_step_checkcast hacc' rfl
    rw [dr_step_one rfl rfl hcastAcc]
    have h30 : Jvm.runJvm deserHooks (((45 * tail.length + 10 + extra + 5) + 30) + 1)
        DeserializationResultKt_reduceToSuccessful_prog ⟨30, [.heapRef acc.1], Jvm.setLocal locs 5 (.heapRef cur.1), h', ()⟩ =
      Jvm.runJvm deserHooks ((45 * tail.length + 10 + extra + 5) + 30)
        DeserializationResultKt_reduceToSuccessful_prog
        ⟨31, [], Jvm.setLocal (Jvm.setLocal locs 5 (.heapRef cur.1)) 6 (.heapRef acc.1), h', ()⟩ := rfl
    rw [h30]
    obtain ⟨locs', k, hl3', hl4', hk, hbody⟩ :=
      dr_reduceLoop_step_body (45 * tail.length + 10 + extra + 5) acc cur (Jvm.setLocal locs 5 (.heapRef cur.1)) h'
        hacc' hcur' rfl
    rw [hbody]
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
    have haccNext : h'.get? (reduceToSuccessfulAddrStep acc cur).1 =
        some (deserResultObj (reduceToSuccessfulAddrStep acc cur).2) := by
      unfold reduceToSuccessfulAddrStep
      cases reduceToSuccessfulPicksFirst acc.2 cur.2 <;> assumption
    have haccNextNe : (reduceToSuccessfulAddrStep acc cur).1 ≠ itAddr := by
      unfold reduceToSuccessfulAddrStep
      cases reduceToSuccessfulPicksFirst acc.2 cur.2 <;> assumption
    have hfuel2 : 45 * tail.length + 10 + extra + 5 + (30 - k) = 45 * tail.length + 10 + (extra + 5 + (30 - k)) := by omega
    rw [hfuel2]
    have hl3'' : locs' 3 = .heapRef itAddr := by rw [hl3']; simp [Jvm.setLocal, hl3]
    exact ih (idx + 1) (extra + 5 + (30 - k)) (reduceToSuccessfulAddrStep acc cur) locs' h'
      (by simp at hlen; omega) hsz hne (by rw [dr_set_size]; exact hitLt) hlist' hit' haccNext haccNextNe
      (fun j hj => by
        obtain ⟨he, ho, hne_j⟩ := hall (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at he ho hne_j
        refine ⟨by rw [hidx1, Nat.add_right_comm]; exact he, ?_, hne_j⟩
        rw [dr_get_set_ne h itObj' hne_j]; exact ho)
      hl3'' hl4'

/-- Universal JVM equivalence for `Iterable<DeserializationResult>.reduceToSuccessful()` over any non-empty list. -/
theorem deserializationResult_reduceToSuccessful_equiv (x : DeserResultModel) (xs : List DeserResultModel)
    (hsz : xs.length + 1 < 4294967296) :
    let (ps, h0) := allocDeserResults {} (x :: xs)
    let (listAddr, h1) := h0.alloc (.objArray "java/lang/Iterable" (Array.mk (ps.map (fun p => .heapRef p.1))))
    match ps with
    | p0 :: prest =>
      let res := prest.foldl reduceToSuccessfulAddrStep p0
      res.2 = xs.foldl reduceToSuccessfulStep x ∧
      Jvm.runJvm deserHooks (45 * xs.length + 30) DeserializationResultKt_reduceToSuccessful_prog
        (initDrState [(0, .heapRef listAddr)] h1) = some (.heapRef res.1)
    | [] => False := by
  have hinv := dr_allocDeserResults_inv {} (x :: xs)
  rcases hps : allocDeserResults {} (x :: xs) with ⟨ps, h0⟩
  rw [hps] at hinv
  obtain ⟨hmap, _, hall, _⟩ := hinv
  cases ps with
  | nil => simp at hmap
  | cons p0 prest =>
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨hp0, hprest⟩ := hmap
    let elems : Array DrVal := Array.mk ((p0 :: prest).map (fun p => .heapRef p.1))
    let allocList := h0.alloc (.objArray "java/lang/Iterable" elems)
    let listAddr := allocList.1
    let h1 := allocList.2
    have hlen_prest : prest.length = xs.length := by
      have := congrArg List.length hprest; simpa using this
    have h_elems_sz : elems.size = xs.length + 1 := by
      simp [elems, hlen_prest]
    have hlist_get : h1.get? listAddr = some (.objArray "java/lang/Iterable" elems) :=
      dr_get_alloc_self h0 (.objArray "java/lang/Iterable" elems)
    have hp_get : ∀ p ∈ p0 :: prest, p.1 < h0.objects.size ∧ h1.get? p.1 = some (deserResultObj p.2) := by
      intro p hp
      obtain ⟨hlt, hget⟩ := hall p hp
      exact ⟨hlt, (dr_get_alloc_lt h0 _ hlt).trans hget⟩
    have h0_sz_eq : listAddr = h0.objects.size := rfl
    have h1_sz : h1.objects.size = h0.objects.size + 1 := by
      change (h0.objects.push _).size = h0.objects.size + 1; simp
    let itAddr := h1.objects.size
    let itObj0 : Jvm.HeapObj Empty := .instance "Iterator" [("idx", .i32 0), ("list", .heapRef listAddr)]
    let itObj1 : Jvm.HeapObj Empty := .instance "Iterator" [("idx", .i32 1), ("list", .heapRef listAddr)]
    let h2 := (h1.alloc itObj0).2
    let h3 := h2.set itAddr itObj1
    have hitLt : itAddr < h2.objects.size := by
      change h1.objects.size < (h1.objects.push itObj0).size; simp
    have hne_list_it : listAddr ≠ itAddr := by omega
    have hlist2 : h2.get? listAddr = some (.objArray "java/lang/Iterable" elems) :=
      (dr_get_alloc_lt h1 itObj0 (by omega)).trans hlist_get
    have hit2 : h2.get? itAddr = some itObj0 := dr_get_alloc_self h1 itObj0
    have hlist3 : h3.get? listAddr = some (.objArray "java/lang/Iterable" elems) := by
      rw [dr_get_set_ne h2 itObj1 hne_list_it]; exact hlist2
    have hit3 : h3.get? itAddr = some itObj1 := dr_get_set_eq h2 itObj1 hitLt
    have h0_lt : (0 : Nat) < elems.size := by omega
    have helem0 : elems[0]? = some (.heapRef p0.1) := by simp [elems]
    refine ⟨?_, ?_⟩
    · rw [reduceToSuccessfulAddrStep_snd, hp0, hprest]
    · let st0 := initDrState [(0, .heapRef listAddr)] h1
      let locs2 := Jvm.setLocal (Jvm.setLocal st0.locals 1 (.heapRef listAddr)) 2 (.i32 0)
      let locs3 := Jvm.setLocal locs2 3 (.heapRef itAddr)
      let locs4 := Jvm.setLocal locs3 4 (.heapRef p0.1)
      have hf : 45 * xs.length + 30 = (45 * prest.length + 10 + 5) + 15 := by omega
      show Jvm.runJvm deserHooks (45 * xs.length + 30) DeserializationResultKt_reduceToSuccessful_prog st0 = _
      rw [hf]
      have hpre : Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 15)
          DeserializationResultKt_reduceToSuccessful_prog st0 =
        Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 7)
          DeserializationResultKt_reduceToSuccessful_prog ⟨8, [.heapRef listAddr], locs2, h1, ()⟩ := rfl
      rw [hpre]
      rw [dr_step_one rfl rfl (dr_step_iterator hlist_get)]
      change Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 6)
          DeserializationResultKt_reduceToSuccessful_prog ⟨9, [.heapRef itAddr], locs2, h2, ()⟩ = _
      have h9 : Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 6)
          DeserializationResultKt_reduceToSuccessful_prog ⟨9, [.heapRef itAddr], locs2, h2, ()⟩ =
        Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 4)
          DeserializationResultKt_reduceToSuccessful_prog ⟨11, [.heapRef itAddr], locs3, h2, ()⟩ := rfl
      rw [h9]
      rw [dr_step_one rfl rfl (dr_step_hasNext hit2 hlist2)]
      simp only [UInt32.toNat_zero, h0_lt, ↓reduceIte]
      rw [dr_step_ifne_one rfl]
      have h18 : Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 2)
          DeserializationResultKt_reduceToSuccessful_prog ⟨18, [], locs3, h2, ()⟩ =
        Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 1)
          DeserializationResultKt_reduceToSuccessful_prog ⟨19, [.heapRef itAddr], locs3, h2, ()⟩ := rfl
      rw [h18]
      rw [dr_step_one rfl rfl (dr_step_next hit2 hlist2 helem0)]
      change Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 0)
          DeserializationResultKt_reduceToSuccessful_prog ⟨20, [.heapRef p0.1], locs3, h3, ()⟩ = _
      have h20 : Jvm.runJvm deserHooks ((45 * prest.length + 10 + 5) + 0)
          DeserializationResultKt_reduceToSuccessful_prog ⟨20, [.heapRef p0.1], locs3, h3, ()⟩ =
        Jvm.runJvm deserHooks (45 * prest.length + 10 + 4)
          DeserializationResultKt_reduceToSuccessful_prog ⟨21, [], locs4, h3, ()⟩ := rfl
      rw [h20]
      obtain ⟨hp0Lt, hp0Get⟩ := hp_get p0 (by simp)
      have hp0Ne : p0.1 ≠ itAddr := by omega
      have hp0Get3 : h3.get? p0.1 = some (deserResultObj p0.2) := by
        rw [dr_get_set_ne h2 itObj1 hp0Ne, dr_get_alloc_lt h1 itObj0 (by omega)]; exact hp0Get
      exact dr_reduceLoop_equiv listAddr itAddr elems prest 1 4 p0 locs4 h3
        (by simp [elems]; omega) (by omega) hne_list_it (by rw [dr_set_size]; exact hitLt)
        hlist3 hit3 hp0Get3 hp0Ne
        (fun j hj => by
          have hmem : prest[j] ∈ p0 :: prest := List.mem_cons_of_mem _ (List.getElem_mem hj)
          obtain ⟨hjLt, hjGet⟩ := hp_get prest[j] hmem
          have hjNe : prest[j].1 ≠ itAddr := by omega
          refine ⟨?_, ?_, hjNe⟩
          · rw [Nat.add_comm]; simp [elems, hj]
          · rw [dr_get_set_ne h2 itObj1 hjNe, dr_get_alloc_lt h1 itObj0 (by omega)]; exact hjGet)
        (by simp [locs4, locs3, Jvm.setLocal]) rfl

/-! ### CellStateFormatKt.fromFileExtension (universal over all strings, including hash collisions) -/

theorem cellStateFormat_fromFileExtension_null_equiv :
    Jvm.runJvm deserHooks 40 CellStateFormatKt_fromFileExtension_prog
      (initDrState [(0, .allocRef "Companion"), (1, .null)]) = some (formatVal .unknown) := rfl

private theorem hash_cells : javaStringHashCode "cells" = 94544721 := by decide
private theorem hash_mc : javaStringHashCode "mc" = 3478 := by decide
private theorem hash_lif : javaStringHashCode "lif" = 107145 := by decide
private theorem hash_rle : javaStringHashCode "rle" = 113003 := by decide
private theorem hash_life : javaStringHashCode "life" = 3321596 := by decide

private theorem fromFileExtensionModel_unknown {s : String}
    (h1 : s ≠ "cells") (h2 : s ≠ "lif") (h3 : s ≠ "life") (h4 : s ≠ "rle") (h5 : s ≠ "mc") :
    fromFileExtensionModel (some s) = .unknown := by
  unfold fromFileExtensionModel
  split <;> simp_all

theorem cellStateFormat_fromFileExtension_equiv (s : String) :
    Jvm.runJvm deserHooks 40 CellStateFormatKt_fromFileExtension_prog
      (initDrState [(0, .allocRef "Companion"), (1, .str s)]) =
      some (formatVal (fromFileExtensionModel (some s))) := by
  let st0 := initDrState [(0, .allocRef "Companion"), (1, .str s)]
  let locs2 := Jvm.setLocal st0.locals 2 (.str s)
  have h0 : Jvm.runJvm deserHooks 40 CellStateFormatKt_fromFileExtension_prog st0 =
      Jvm.runJvm deserHooks 31 CellStateFormatKt_fromFileExtension_prog
        ⟨9, [.i32 (javaStringHashCode s)], locs2, {}, ()⟩ := rfl
  show Jvm.runJvm deserHooks 40 CellStateFormatKt_fromFileExtension_prog st0 = _
  rw [h0]
  by_cases h1 : javaStringHashCode s = 3478
  · have ht : Jvm.lookupswitchTarget (javaStringHashCode s)
        [(3478, 15), (107145, 20), (113003, 25), (3321596, 30), (94544721, 10)] 47 = 15 := by
      rw [h1]; decide
    have hsw : Jvm.runJvm deserHooks 31 CellStateFormatKt_fromFileExtension_prog
        ⟨9, [.i32 (javaStringHashCode s)], locs2, {}, ()⟩ =
      Jvm.runJvm deserHooks 27 CellStateFormatKt_fromFileExtension_prog
        ⟨18, [.i32 (if s == "mc" then 1 else 0)], locs2, {}, ()⟩ := by
      rw [Jvm.runJvm]; simp only [CellStateFormatKt_fromFileExtension_prog, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Jvm.JvmVal.asI32?, ht]; rfl
    rw [hsw]
    by_cases hs : s = "mc"
    · subst hs; rfl
    · have hbe : (s == "mc") = false := beq_false_of_ne hs
      have hne_cells : s ≠ "cells" := fun h => by subst h; rw [hash_cells] at h1; exact absurd h1 (by decide)
      have hne_lif : s ≠ "lif" := fun h => by subst h; rw [hash_lif] at h1; exact absurd h1 (by decide)
      have hne_life : s ≠ "life" := fun h => by subst h; rw [hash_life] at h1; exact absurd h1 (by decide)
      have hne_rle : s ≠ "rle" := fun h => by subst h; rw [hash_rle] at h1; exact absurd h1 (by decide)
      rw [hbe, fromFileExtensionModel_unknown hne_cells hne_lif hne_life hne_rle hs]; rfl
  · by_cases h2 : javaStringHashCode s = 107145
    · have ht : Jvm.lookupswitchTarget (javaStringHashCode s)
          [(3478, 15), (107145, 20), (113003, 25), (3321596, 30), (94544721, 10)] 47 = 20 := by
        rw [h2]; decide
      have hsw : Jvm.runJvm deserHooks 31 CellStateFormatKt_fromFileExtension_prog
          ⟨9, [.i32 (javaStringHashCode s)], locs2, {}, ()⟩ =
        Jvm.runJvm deserHooks 27 CellStateFormatKt_fromFileExtension_prog
          ⟨23, [.i32 (if s == "lif" then 1 else 0)], locs2, {}, ()⟩ := by
        rw [Jvm.runJvm]; simp only [CellStateFormatKt_fromFileExtension_prog, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Jvm.JvmVal.asI32?, ht]; rfl
      rw [hsw]
      by_cases hs : s = "lif"
      · subst hs; rfl
      · have hbe : (s == "lif") = false := beq_false_of_ne hs
        have hne_cells : s ≠ "cells" := fun h => by subst h; rw [hash_cells] at h2; exact absurd h2 (by decide)
        have hne_mc : s ≠ "mc" := fun h => by subst h; rw [hash_mc] at h2; exact absurd h2 (by decide)
        have hne_life : s ≠ "life" := fun h => by subst h; rw [hash_life] at h2; exact absurd h2 (by decide)
        have hne_rle : s ≠ "rle" := fun h => by subst h; rw [hash_rle] at h2; exact absurd h2 (by decide)
        rw [hbe, fromFileExtensionModel_unknown hne_cells hs hne_life hne_rle hne_mc]; rfl
    · by_cases h3 : javaStringHashCode s = 113003
      · have ht : Jvm.lookupswitchTarget (javaStringHashCode s)
            [(3478, 15), (107145, 20), (113003, 25), (3321596, 30), (94544721, 10)] 47 = 25 := by
          rw [h3]; decide
        have hsw : Jvm.runJvm deserHooks 31 CellStateFormatKt_fromFileExtension_prog
            ⟨9, [.i32 (javaStringHashCode s)], locs2, {}, ()⟩ =
          Jvm.runJvm deserHooks 27 CellStateFormatKt_fromFileExtension_prog
            ⟨28, [.i32 (if s == "rle" then 1 else 0)], locs2, {}, ()⟩ := by
          rw [Jvm.runJvm]; simp only [CellStateFormatKt_fromFileExtension_prog, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Jvm.JvmVal.asI32?, ht]; rfl
        rw [hsw]
        by_cases hs : s = "rle"
        · subst hs; rfl
        · have hbe : (s == "rle") = false := beq_false_of_ne hs
          have hne_cells : s ≠ "cells" := fun h => by subst h; rw [hash_cells] at h3; exact absurd h3 (by decide)
          have hne_mc : s ≠ "mc" := fun h => by subst h; rw [hash_mc] at h3; exact absurd h3 (by decide)
          have hne_lif : s ≠ "lif" := fun h => by subst h; rw [hash_lif] at h3; exact absurd h3 (by decide)
          have hne_life : s ≠ "life" := fun h => by subst h; rw [hash_life] at h3; exact absurd h3 (by decide)
          rw [hbe, fromFileExtensionModel_unknown hne_cells hne_lif hne_life hs hne_mc]; rfl
      · by_cases h4 : javaStringHashCode s = 3321596
        · have ht : Jvm.lookupswitchTarget (javaStringHashCode s)
              [(3478, 15), (107145, 20), (113003, 25), (3321596, 30), (94544721, 10)] 47 = 30 := by
            rw [h4]; decide
          have hsw : Jvm.runJvm deserHooks 31 CellStateFormatKt_fromFileExtension_prog
              ⟨9, [.i32 (javaStringHashCode s)], locs2, {}, ()⟩ =
            Jvm.runJvm deserHooks 27 CellStateFormatKt_fromFileExtension_prog
              ⟨33, [.i32 (if s == "life" then 1 else 0)], locs2, {}, ()⟩ := by
            rw [Jvm.runJvm]; simp only [CellStateFormatKt_fromFileExtension_prog, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Jvm.JvmVal.asI32?, ht]; rfl
          rw [hsw]
          by_cases hs : s = "life"
          · subst hs; rfl
          · have hbe : (s == "life") = false := beq_false_of_ne hs
            have hne_cells : s ≠ "cells" := fun h => by subst h; rw [hash_cells] at h4; exact absurd h4 (by decide)
            have hne_mc : s ≠ "mc" := fun h => by subst h; rw [hash_mc] at h4; exact absurd h4 (by decide)
            have hne_lif : s ≠ "lif" := fun h => by subst h; rw [hash_lif] at h4; exact absurd h4 (by decide)
            have hne_rle : s ≠ "rle" := fun h => by subst h; rw [hash_rle] at h4; exact absurd h4 (by decide)
            rw [hbe, fromFileExtensionModel_unknown hne_cells hne_lif hs hne_rle hne_mc]; rfl
        · by_cases h5 : javaStringHashCode s = 94544721
          · have ht : Jvm.lookupswitchTarget (javaStringHashCode s)
                [(3478, 15), (107145, 20), (113003, 25), (3321596, 30), (94544721, 10)] 47 = 10 := by
              rw [h5]; decide
            have hsw : Jvm.runJvm deserHooks 31 CellStateFormatKt_fromFileExtension_prog
                ⟨9, [.i32 (javaStringHashCode s)], locs2, {}, ()⟩ =
              Jvm.runJvm deserHooks 27 CellStateFormatKt_fromFileExtension_prog
                ⟨13, [.i32 (if s == "cells" then 1 else 0)], locs2, {}, ()⟩ := by
              rw [Jvm.runJvm]; simp only [CellStateFormatKt_fromFileExtension_prog, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Jvm.JvmVal.asI32?, ht]; rfl
            rw [hsw]
            by_cases hs : s = "cells"
            · subst hs; rfl
            · have hbe : (s == "cells") = false := beq_false_of_ne hs
              have hne_mc : s ≠ "mc" := fun h => by subst h; rw [hash_mc] at h5; exact absurd h5 (by decide)
              have hne_lif : s ≠ "lif" := fun h => by subst h; rw [hash_lif] at h5; exact absurd h5 (by decide)
              have hne_life : s ≠ "life" := fun h => by subst h; rw [hash_life] at h5; exact absurd h5 (by decide)
              have hne_rle : s ≠ "rle" := fun h => by subst h; rw [hash_rle] at h5; exact absurd h5 (by decide)
              rw [hbe, fromFileExtensionModel_unknown hs hne_lif hne_life hne_rle hne_mc]; rfl
          · have ht : Jvm.lookupswitchTarget (javaStringHashCode s)
                [(3478, 15), (107145, 20), (113003, 25), (3321596, 30), (94544721, 10)] 47 = 47 := by
              unfold Jvm.lookupswitchTarget
              have hb1 : ((3478 : Int32).toUInt32 == javaStringHashCode s) = false := beq_false_of_ne (Ne.symm h1)
              have hb2 : ((107145 : Int32).toUInt32 == javaStringHashCode s) = false := beq_false_of_ne (Ne.symm h2)
              have hb3 : ((113003 : Int32).toUInt32 == javaStringHashCode s) = false := beq_false_of_ne (Ne.symm h3)
              have hb4 : ((3321596 : Int32).toUInt32 == javaStringHashCode s) = false := beq_false_of_ne (Ne.symm h4)
              have hb5 : ((94544721 : Int32).toUInt32 == javaStringHashCode s) = false := beq_false_of_ne (Ne.symm h5)
              simp [List.find?, hb1, hb2, hb3, hb4, hb5]
            have hne_cells : s ≠ "cells" := fun h => by subst h; rw [hash_cells] at h5; exact h5 rfl
            have hne_mc : s ≠ "mc" := fun h => by subst h; rw [hash_mc] at h1; exact h1 rfl
            have hne_lif : s ≠ "lif" := fun h => by subst h; rw [hash_lif] at h2; exact h2 rfl
            have hne_life : s ≠ "life" := fun h => by subst h; rw [hash_life] at h4; exact h4 rfl
            have hne_rle : s ≠ "rle" := fun h => by subst h; rw [hash_rle] at h3; exact h3 rfl
            rw [fromFileExtensionModel_unknown hne_cells hne_lif hne_life hne_rle hne_mc]
            rw [Jvm.runJvm]
            simp only [CellStateFormatKt_fromFileExtension_prog, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Jvm.JvmVal.asI32?, ht]
            rfl

theorem javaStringHashCode_surrogatePair_equiv :
    javaStringHashCode "a" = 0x61 ∧
    javaStringHashCode "😀" = (0xD83D : UInt32) * 31 + 0xDE00 := by
  decide

end Algorithm.KotlinJvmVerification
