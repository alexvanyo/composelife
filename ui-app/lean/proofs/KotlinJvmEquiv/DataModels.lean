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
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Domain Model & Hooks for `:data` Models (`CellStateMetadata`, `SaveableCellState`) -/

/-- Domain extension modeling boxed `@JvmInline value class` IDs (`CellStateId`,
    `PatternCollectionId`), external `CellState` references, and arbitrary unrelated objects. -/
inductive DmodExt where
  | cellStateId (value : UInt64)
  | patternCollectionId (value : UInt64)
  | cellState (id : Nat) (label : String) (hash : UInt32)
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev DmodVal := Jvm.JvmVal DmodExt
abbrev DmodState := Jvm.JvmState DmodExt Unit

private def dmodCellStateMetadataCls : String :=
  "com/alexvanyo/composelife/data/model/CellStateMetadata"

private def dmodSaveableCellStateCls : String :=
  "com/alexvanyo/composelife/data/model/SaveableCellState"

/-- Java `String.hashCode()` (`s[0]*31^(n-1) + ... + s[n-1]` mod 2^32). -/
def dmodStringHashCode (s : String) : UInt32 :=
  s.toList.foldl (fun h c => h * 31 + UInt32.ofNat c.toNat) 0

/-- Java `Long.hashCode(v)` (`(int)(v ^ (v >>> 32))`). -/
def dmodLongHashCode (v : UInt64) : UInt32 :=
  (v ^^^ (v >>> 32)).toUInt32

/-- Java `Boolean.hashCode(b)` (`b ? 1231 : 1237`). -/
def dmodBoolHashCode (b : Bool) : UInt32 :=
  if b then 1231 else 1237

/-- Nullable `CellStateId` encoded as a JVM value. -/
def dmodOptCellStateIdVal : Option UInt64 → DmodVal
  | none => .null
  | some v => .ext (.cellStateId v)

/-- Nullable `PatternCollectionId` encoded as a JVM value. -/
def dmodOptPatternCollectionIdVal : Option UInt64 → DmodVal
  | none => .null
  | some v => .ext (.patternCollectionId v)

/-- Nullable `String` encoded as a JVM value. -/
def dmodOptStringVal : Option String → DmodVal
  | none => .null
  | some s => .str s

/-- JVM `Z` boolean encoded as an `i32` (`0` or `1`). -/
def dmodBoolVal (b : Bool) : DmodVal :=
  .i32 (if b then 1 else 0)

/-- Pure Lean mathematical model for `com.alexvanyo.composelife.data.model.CellStateMetadata`. -/
structure DmodMetadata where
  id : Option UInt64
  name : Option String
  description : Option String
  generation : UInt64
  wasAutosaved : Bool
  patternCollectionId : Option UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Instance field list matching the exact `putfield` write order of `CellStateMetadata.<init>`. -/
def dmodMetadataFields (m : DmodMetadata) : List (String × DmodVal) :=
  [ ("patternCollectionId", dmodOptPatternCollectionIdVal m.patternCollectionId),
    ("wasAutosaved", dmodBoolVal m.wasAutosaved),
    ("generation", .i64 m.generation),
    ("description", dmodOptStringVal m.description),
    ("name", dmodOptStringVal m.name),
    ("id", dmodOptCellStateIdVal m.id) ]

/-- Heap object representing a `CellStateMetadata` instance. -/
def dmodMetadataObj (m : DmodMetadata) : Jvm.HeapObj DmodExt :=
  .instance dmodCellStateMetadataCls (dmodMetadataFields m)

/-- Heap object representing a `SaveableCellState` instance. -/
def dmodSaveableObj (cs metaV : DmodVal) : Jvm.HeapObj DmodExt :=
  .instance dmodSaveableCellStateCls [("cellStateMetadata", metaV), ("cellState", cs)]

/-- Exact Kotlin data-class `CellStateMetadata.hashCode()` specification. -/
def dmodMetadataHashCode (m : DmodMetadata) : UInt32 :=
  let h0 : UInt32 := match m.id with | none => 0 | some v => dmodLongHashCode v
  let h1 : UInt32 := h0 * 31 + match m.name with | none => 0 | some s => dmodStringHashCode s
  let h2 : UInt32 := h1 * 31 + match m.description with | none => 0 | some s => dmodStringHashCode s
  let h3 : UInt32 := h2 * 31 + dmodLongHashCode m.generation
  let h4 : UInt32 := h3 * 31 + dmodBoolHashCode m.wasAutosaved
  h4 * 31 + match m.patternCollectionId with | none => 0 | some v => dmodLongHashCode v

/-- Exact Kotlin data-class `CellStateMetadata.toString()` specification. -/
def dmodMetadataToString (m : DmodMetadata) : String :=
  let idStr := match m.id with
    | none => "null"
    | some v => "CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")"
  let nameStr := match m.name with | none => "null" | some s => s
  let descStr := match m.description with | none => "null" | some s => s
  let genStr := Jvm.i64ToDecimalString m.generation
  let autoStr := if m.wasAutosaved then "true" else "false"
  let patStr := match m.patternCollectionId with
    | none => "null"
    | some v => "PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")"
  "CellStateMetadata(id=" ++ idStr ++
    ", name=" ++ nameStr ++
    ", description=" ++ descStr ++
    ", generation=" ++ genStr ++
    ", wasAutosaved=" ++ autoStr ++
    ", patternCollectionId=" ++ patStr ++ ")"

private def dmodParseId? : DmodVal → Option (Option UInt64)
  | .null => some none
  | .ext (.cellStateId v) => some (some v)
  | _ => none

private def dmodParseStr? : DmodVal → Option (Option String)
  | .null => some none
  | .str s => some (some s)
  | _ => none

private def dmodParseBool? (v : DmodVal) : Option Bool :=
  v.asI32?.map (· != 0)

private def dmodParsePat? : DmodVal → Option (Option UInt64)
  | .null => some none
  | .ext (.patternCollectionId v) => some (some v)
  | _ => none

private def dmodReadMetadata? (jh : Jvm.JvmHeap DmodExt) (addr : Nat) : Option DmodMetadata :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == dmodCellStateMetadataCls then
      let f (k : String) := (fields.find? (fun (fk, _) => fk == k)).map Prod.snd
      match f "id", f "name", f "description", f "generation", f "wasAutosaved", f "patternCollectionId" with
      | some idV, some nameV, some descV, some (.i64 gen), some autoV, some patV =>
        match dmodParseId? idV, dmodParseStr? nameV, dmodParseStr? descV,
              dmodParseBool? autoV, dmodParsePat? patV with
        | some id, some name, some desc, some auto, some pat =>
          some { id := id, name := name, description := desc,
                 generation := gen, wasAutosaved := auto, patternCollectionId := pat }
        | _, _, _, _, _ => none
      | _, _, _, _, _, _ => none
    else none
  | _ => none

private def dmodMakeMetaFields (id name desc gen wasAutosaved patId : DmodVal) :
    List (String × DmodVal) :=
  [ ("patternCollectionId", patId),
    ("wasAutosaved", Jvm.narrowForFieldDesc "Z" wasAutosaved),
    ("generation", gen),
    ("description", desc),
    ("name", name),
    ("id", id) ]

private def dmodStepNewClass : DmodState → String → Option DmodState ⊕ Option DmodVal
  | ⟨pc, stack, locals, jh, hp⟩, cls =>
    let (addr, jh') := jh.alloc (.instance cls [])
    .inl (some ⟨pc + 1, .heapRef addr :: stack, locals, jh', hp⟩)

private def dmodStepInvokeSpecial :
    DmodState → String → String → String → Option DmodState ⊕ Option DmodVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match cls, method, desc, stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
    | "com/alexvanyo/composelife/data/model/CellStateMetadata", "<init>",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)V",
        patId :: wasAutosaved :: gen :: descV :: nameV :: idV :: .heapRef addr :: rest =>
      let jh' := jh.set addr (.instance dmodCellStateMetadataCls
        (dmodMakeMetaFields idV nameV descV gen wasAutosaved patId))
      .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
    | "com/alexvanyo/composelife/data/model/CellStateMetadata", "<init>",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: patId :: wasAutosaved :: gen :: descV :: nameV :: idV :: .heapRef addr :: rest =>
      let jh' := jh.set addr (.instance dmodCellStateMetadataCls
        (dmodMakeMetaFields idV nameV descV gen wasAutosaved patId))
      .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
    | "com/alexvanyo/composelife/data/model/SaveableCellState", "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)V",
        metaV :: csV :: .heapRef addr :: rest =>
      if csV.isNull || metaV.isNull then .inr none
      else
        let jh' := jh.set addr (dmodSaveableObj csV metaV)
        .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
    | _, _, _, _ => .inr none

private def dmodStepInvokeVirtual :
    DmodState → String → String → String → Option DmodState ⊕ Option DmodVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match cls, method, desc, stack with
    | "com/alexvanyo/composelife/data/model/CellStateMetadata", "copy-3GY58TQ",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Lcom/alexvanyo/composelife/data/model/CellStateMetadata;",
        patId :: wasAutosaved :: gen :: descV :: nameV :: idV :: .heapRef _this :: rest =>
      let (addr, jh') := jh.alloc (.instance dmodCellStateMetadataCls
        (dmodMakeMetaFields idV nameV descV gen wasAutosaved patId))
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', hp⟩)
    | "com/alexvanyo/composelife/database/CellStateId", "unbox-impl", "()J",
        .ext (.cellStateId v) :: rest =>
      .inl (some ⟨pc + 1, .i64 v :: rest, locals, jh, hp⟩)
    | "com/alexvanyo/composelife/database/PatternCollectionId", "unbox-impl", "()J",
        .ext (.patternCollectionId v) :: rest =>
      .inl (some ⟨pc + 1, .i64 v :: rest, locals, jh, hp⟩)
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some ⟨pc + 1, .i32 (dmodStringHashCode s) :: rest, locals, jh, hp⟩)
    | "com/alexvanyo/composelife/data/model/SaveableCellState", "copy",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)Lcom/alexvanyo/composelife/data/model/SaveableCellState;",
        metaV :: csV :: .heapRef _this :: rest =>
      if csV.isNull || metaV.isNull then .inr none
      else
        let (addr, jh') := jh.alloc (dmodSaveableObj csV metaV)
        .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', hp⟩)
    | "com/alexvanyo/composelife/model/CellState", "hashCode", "()I",
        .ext (.cellState _ _ h) :: rest =>
      .inl (some ⟨pc + 1, .i32 h :: rest, locals, jh, hp⟩)
    | "com/alexvanyo/composelife/data/model/CellStateMetadata", "hashCode", "()I",
        .heapRef addr :: rest =>
      match dmodReadMetadata? jh addr with
      | some m => .inl (some ⟨pc + 1, .i32 (dmodMetadataHashCode m) :: rest, locals, jh, hp⟩)
      | none => .inr none
    | _, _, _, _ => .inr none

private def dmodStepInvokeStatic :
    DmodState → String → String → String → Option DmodState ⊕ Option DmodVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match cls, method, desc, stack with
    | "com/alexvanyo/composelife/database/CellStateId", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some x => .inl (some ⟨pc + 1, .i32 (dmodLongHashCode x) :: rest, locals, jh, hp⟩)
      | none => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionId", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some x => .inl (some ⟨pc + 1, .i32 (dmodLongHashCode x) :: rest, locals, jh, hp⟩)
      | none => .inr none
    | "java/lang/Boolean", "hashCode", "(Z)I", v :: rest =>
      match v.asI32? with
      | some x => .inl (some ⟨pc + 1, .i32 (dmodBoolHashCode (x != 0)) :: rest, locals, jh, hp⟩)
      | none => .inr none
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        b :: a :: rest =>
      match a, b with
      | .heapRef addr1, .heapRef addr2 =>
        match dmodReadMetadata? jh addr1, dmodReadMetadata? jh addr2 with
        | some m1, some m2 =>
          .inl (some ⟨pc + 1, .bool (m1 == m2) :: rest, locals, jh, hp⟩)
        | _, _ => .inr none
      | .heapRef addr1, .null =>
        match dmodReadMetadata? jh addr1 with
        | some _ => .inl (some ⟨pc + 1, .bool false :: rest, locals, jh, hp⟩)
        | none => .inr none
      | .null, .heapRef addr2 =>
        match dmodReadMetadata? jh addr2 with
        | some _ => .inl (some ⟨pc + 1, .bool false :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _ => .inr none
    | _, _, _, _ => .inr none

private def dmodFormatConcatArg (jh : Jvm.JvmHeap DmodExt) (_hp : Unit) : DmodVal → Option String
  | .ext (.cellStateId v) => some ("CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")")
  | .ext (.patternCollectionId v) => some ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")")
  | .ext (.cellState _ label _) => some label
  | .heapRef addr => (dmodReadMetadata? jh addr).map dmodMetadataToString
  | _ => none

/-- JVM execution hooks for `:data` models (`CellStateMetadata` and `SaveableCellState`). -/
def dmodHooks : Jvm.JvmHooks DmodExt Unit where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  stepNewClass := dmodStepNewClass
  stepInvokeSpecial := dmodStepInvokeSpecial
  stepInvokeVirtual := dmodStepInvokeVirtual
  stepInvokeStatic := dmodStepInvokeStatic
  formatConcatArgExt := dmodFormatConcatArg

private instance : Jvm.HasDefaultIsZero dmodHooks := ⟨rfl⟩

def dmodInitSt (slots : List (Nat × DmodVal)) (jh : Jvm.JvmHeap DmodExt := {}) : DmodState :=
  Jvm.initJvmState slots .uninit () jh

/-! ### Private Algebraic, Single-Opcode & Decoding Helper Lemmas -/

private theorem dmodNarrowBoolVal (b : Bool) :
    Jvm.narrowForFieldDesc "Z" (dmodBoolVal b) = dmodBoolVal b := by
  cases b <;> rfl

private theorem dmodMakeMetaFields_eq (m : DmodMetadata) :
    dmodMakeMetaFields
      (dmodOptCellStateIdVal m.id) (dmodOptStringVal m.name) (dmodOptStringVal m.description)
      (.i64 m.generation) (dmodBoolVal m.wasAutosaved)
      (dmodOptPatternCollectionIdVal m.patternCollectionId) =
    dmodMetadataFields m := by
  unfold dmodMakeMetaFields dmodMetadataFields
  rw [dmodNarrowBoolVal]

private theorem dmodParseId?_val (x : Option UInt64) :
    dmodParseId? (dmodOptCellStateIdVal x) = some x := by
  cases x <;> rfl

private theorem dmodParseStr?_val (x : Option String) :
    dmodParseStr? (dmodOptStringVal x) = some x := by
  cases x <;> rfl

private theorem dmodParseBool?_val (b : Bool) :
    dmodParseBool? (dmodBoolVal b) = some b := by
  cases b <;> rfl

private theorem dmodParsePat?_val (x : Option UInt64) :
    dmodParsePat? (dmodOptPatternCollectionIdVal x) = some x := by
  cases x <;> rfl

private theorem dmodReadMetadata?_obj (jh : Jvm.JvmHeap DmodExt) (addr : Nat) (m : DmodMetadata)
    (h : jh.get? addr = some (dmodMetadataObj m)) :
    dmodReadMetadata? jh addr = some m := by
  rcases m with ⟨id, name, desc, gen, auto, pat⟩
  unfold dmodReadMetadata?
  rw [h]
  refine Eq.trans (b :=
      match dmodParseId? (dmodOptCellStateIdVal id), dmodParseStr? (dmodOptStringVal name),
            dmodParseStr? (dmodOptStringVal desc), dmodParseBool? (dmodBoolVal auto),
            dmodParsePat? (dmodOptPatternCollectionIdVal pat) with
      | some id', some name', some desc', some auto', some pat' =>
        some ({ id := id', name := name', description := desc',
                generation := gen, wasAutosaved := auto', patternCollectionId := pat' } : DmodMetadata)
      | _, _, _, _, _ => none) rfl ?_
  rw [dmodParseId?_val, dmodParseStr?_val, dmodParseStr?_val, dmodParseBool?_val, dmodParsePat?_val]

private theorem dmodBoolVal_beq (a b : Bool) :
    ((if a then (1 : UInt32) else 0) == (if b then 1 else 0)) = (a == b) := by
  cases a <;> cases b <;> rfl

private theorem dmodLcmp_beq_zero (a b : UInt64) :
    ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) == 0) =
      (a == b) := by
  by_cases h : (a == b) = true
  · simp [h]
  · have hf : (a == b) = false := Bool.eq_false_iff.mpr h
    cases a.toBitVec.slt b.toBitVec <;> simp [hf]

private theorem dmodOptId_equalsModeled (jh : Jvm.JvmHeap DmodExt) (x : Option UInt64) :
    (dmodOptCellStateIdVal x).equalsModeled jh (fun e => dmodHooks.beqExt e e) = true := by
  cases x <;> simp [dmodOptCellStateIdVal, Jvm.JvmVal.equalsModeled, dmodHooks]

private theorem dmodOptStr_equalsModeled (jh : Jvm.JvmHeap DmodExt) (x : Option String) :
    (dmodOptStringVal x).equalsModeled jh (fun e => dmodHooks.beqExt e e) = true := by
  cases x <;> simp [dmodOptStringVal, Jvm.JvmVal.equalsModeled]

private theorem dmodOptPat_equalsModeled (jh : Jvm.JvmHeap DmodExt) (x : Option UInt64) :
    (dmodOptPatternCollectionIdVal x).equalsModeled jh (fun e => dmodHooks.beqExt e e) = true := by
  cases x <;> simp [dmodOptPatternCollectionIdVal, Jvm.JvmVal.equalsModeled, dmodHooks]

private theorem dmodExt_equalsModeled (jh : Jvm.JvmHeap DmodExt) (e : DmodExt) :
    (Jvm.JvmVal.ext e).equalsModeled jh (fun e => dmodHooks.beqExt e e) = true := by
  simp [Jvm.JvmVal.equalsModeled, dmodHooks]

private theorem dmodOptId_beqVal (a b : Option UInt64) :
    Jvm.JvmVal.beqVal dmodHooks.beqExt (dmodOptCellStateIdVal a) (dmodOptCellStateIdVal b) = (a == b) := by
  cases a with
  | none => cases b <;> rfl
  | some va =>
    cases b with
    | none => rfl
    | some vb =>
      by_cases h : va = vb
      · subst h; simp [dmodOptCellStateIdVal, Jvm.JvmVal.beqVal, dmodHooks]
      · have hne : DmodExt.cellStateId va ≠ DmodExt.cellStateId vb := by
          intro heq; exact h (DmodExt.cellStateId.inj heq)
        simp [dmodOptCellStateIdVal, Jvm.JvmVal.beqVal, dmodHooks,
          beq_false_of_ne h, beq_false_of_ne hne]

private theorem dmodOptStr_beqVal (a b : Option String) :
    Jvm.JvmVal.beqVal dmodHooks.beqExt (dmodOptStringVal a) (dmodOptStringVal b) = (a == b) := by
  cases a <;> cases b <;> simp [dmodOptStringVal, Jvm.JvmVal.beqVal]

private theorem dmodOptPat_beqVal (a b : Option UInt64) :
    Jvm.JvmVal.beqVal dmodHooks.beqExt (dmodOptPatternCollectionIdVal a) (dmodOptPatternCollectionIdVal b) =
      (a == b) := by
  cases a with
  | none => cases b <;> rfl
  | some va =>
    cases b with
    | none => rfl
    | some vb =>
      by_cases h : va = vb
      · subst h; simp [dmodOptPatternCollectionIdVal, Jvm.JvmVal.beqVal, dmodHooks]
      · have hne : DmodExt.patternCollectionId va ≠ DmodExt.patternCollectionId vb := by
          intro heq; exact h (DmodExt.patternCollectionId.inj heq)
        simp [dmodOptPatternCollectionIdVal, Jvm.JvmVal.beqVal, dmodHooks,
          beq_false_of_ne h, beq_false_of_ne hne]

private theorem dmodExt_beqVal (a b : DmodExt) :
    Jvm.JvmVal.beqVal dmodHooks.beqExt (.ext a) (.ext b) = (a == b) := rfl

private theorem dmodSetLocal_self (locs : Nat → DmodVal) (idx : Nat) :
    Jvm.setLocal locs idx (locs idx) = locs := by
  funext i
  by_cases h : i = idx
  · subst h; simp [Jvm.setLocal]
  · simp [Jvm.setLocal, h]

private def dmodRightAppend : List Char → String → String
  | [], acc => acc
  | c :: cs, acc => String.singleton c ++ dmodRightAppend cs acc

private theorem dmodRightAppend_eq (cs : List Char) (acc : String) :
    dmodRightAppend cs acc = String.ofList cs ++ acc := by
  induction cs with
  | nil => simp [dmodRightAppend]
  | cons c cs ih =>
    rw [dmodRightAppend, ih, ← String.append_assoc]
    have h1 : String.singleton c = String.ofList [c] :=
      String.toList_inj.mp (by simp)
    rw [h1, ← String.ofList_append]
    rfl

private theorem dmodEvalConcatMeta_raw (jh : Jvm.JvmHeap DmodExt) (m : DmodMetadata) :
    let idStr := match m.id with
      | none => "null"
      | some v => "CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")"
    let nameStr := match m.name with | none => "null" | some s => s
    let descStr := match m.description with | none => "null" | some s => s
    let genStr := Jvm.i64ToDecimalString m.generation
    let autoStr := if m.wasAutosaved then "true" else "false"
    let patStr := match m.patternCollectionId with
      | none => "null"
      | some v => "PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")"
    Jvm.evalMakeConcatWithConstants
      "CellStateMetadata(id=\x01, name=\x01, description=\x01, generation=\x01, wasAutosaved=\x01, patternCollectionId=\x01)"
      "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Ljava/lang/String;"
      [dmodOptPatternCollectionIdVal m.patternCollectionId, dmodBoolVal m.wasAutosaved,
       .i64 m.generation, dmodOptStringVal m.description, dmodOptStringVal m.name,
       dmodOptCellStateIdVal m.id]
      (dmodFormatConcatArg jh ()) =
    some (
      dmodRightAppend "CellStateMetadata(id=".toList (idStr ++
      dmodRightAppend ", name=".toList (nameStr ++
      dmodRightAppend ", description=".toList (descStr ++
      dmodRightAppend ", generation=".toList (genStr ++
      dmodRightAppend ", wasAutosaved=".toList (autoStr ++
      dmodRightAppend ", patternCollectionId=".toList (patStr ++
      dmodRightAppend ")".toList ""))))))
    , []) := by
  dsimp only
  rcases m with ⟨id, name, desc, gen, auto, pat⟩
  cases id <;> cases name <;> cases desc <;> cases auto <;> cases pat <;> jvm_rfl

private theorem dmodEvalConcatMeta (jh : Jvm.JvmHeap DmodExt) (m : DmodMetadata) :
    Jvm.evalMakeConcatWithConstants
      "CellStateMetadata(id=\x01, name=\x01, description=\x01, generation=\x01, wasAutosaved=\x01, patternCollectionId=\x01)"
      "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Ljava/lang/String;"
      [dmodOptPatternCollectionIdVal m.patternCollectionId, dmodBoolVal m.wasAutosaved,
       .i64 m.generation, dmodOptStringVal m.description, dmodOptStringVal m.name,
       dmodOptCellStateIdVal m.id]
      (dmodFormatConcatArg jh ()) =
    some (dmodMetadataToString m, []) := by
  rw [dmodEvalConcatMeta_raw]
  simp only [dmodRightAppend_eq, dmodMetadataToString, String.append_empty, String.append_assoc]
  rfl

private theorem dmodEvalConcatSaveable (jh : Jvm.JvmHeap DmodExt)
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata)
    (hmeta : jh.get? 1 = some (dmodMetadataObj m)) :
    Jvm.evalMakeConcatWithConstants
      "SaveableCellState(cellState=\x01, cellStateMetadata=\x01)"
      "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)Ljava/lang/String;"
      [.heapRef 1, .ext (.cellState csId csLabel csH)]
      (dmodFormatConcatArg jh ()) =
    some ("SaveableCellState(cellState=" ++ csLabel ++
      ", cellStateMetadata=" ++ dmodMetadataToString m ++ ")", []) := by
  have hf : dmodFormatConcatArg jh () = fun (v : DmodVal) =>
      match v with
      | .ext (.cellState _ label _) => some label
      | .heapRef 1 => some (dmodMetadataToString m)
      | other => dmodFormatConcatArg jh () other := by
    funext v
    cases v with
    | ext e => cases e <;> rfl
    | heapRef a =>
      cases a with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => simp [dmodFormatConcatArg, dmodReadMetadata?_obj jh 1 m hmeta]
        | succ _ => rfl
    | _ => rfl
  rw [hf]
  have hraw : Jvm.evalMakeConcatWithConstants
      "SaveableCellState(cellState=\x01, cellStateMetadata=\x01)"
      "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)Ljava/lang/String;"
      [.heapRef 1, .ext (.cellState csId csLabel csH)]
      (fun (v : DmodVal) => match v with
        | .ext (.cellState _ label _) => some label
        | .heapRef 1 => some (dmodMetadataToString m)
        | other => dmodFormatConcatArg jh () other) =
      some (
        dmodRightAppend "SaveableCellState(cellState=".toList (csLabel ++
        dmodRightAppend ", cellStateMetadata=".toList (dmodMetadataToString m ++
        dmodRightAppend ")".toList ""))
      , []) := by
    jvm_rfl
  rw [hraw]
  simp only [dmodRightAppend_eq, String.append_empty, String.append_assoc]
  rfl

/-- Generic single-step helper for `Jvm.runJvmResFast` on a non-branch, non-`i2l` instruction. -/
private theorem dmod_step {f pc : Nat} {prog rest : List Jvm.JvmInstr} {instr : Jvm.JvmInstr}
    {stk stk' : List DmodVal} {locs locs' : Nat → DmodVal} {jh jh' : Jvm.JvmHeap DmodExt}
    (hnb : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr dmodHooks instr ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, stk', locs', jh', ()⟩))
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') := by simp) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr dmodHooks hnb hno hstep rfl

private theorem dmod_step_aload {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} {v : DmodVal}
    (hv : locs idx = v) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.aload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  dmod_step rfl (by unfold Jvm.stepInstr; dsimp only; rw [hv])

private theorem dmod_step_iload {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} {v : DmodVal}
    (hv : locs idx = v) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.iload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  dmod_step rfl (by unfold Jvm.stepInstr; dsimp only; rw [hv])

private theorem dmod_step_lload {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} {v : DmodVal}
    (hv : locs idx = v) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.lload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  dmod_step rfl (by unfold Jvm.stepInstr; dsimp only; rw [hv])

private theorem dmod_step_astore {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {v : DmodVal} {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.astore idx :: rest) ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, stk, Jvm.setLocal locs idx v, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_istore {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {v : DmodVal} {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.istore idx :: rest) ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, stk, Jvm.setLocal locs idx v, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_iconst {f pc : Nat} {c : UInt32} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.iconst c :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, .i32 c :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_iand {f pc : Nat} {a b : UInt32} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.iand :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a &&& b) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_imul {f pc : Nat} {a b : UInt32} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.imul :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a * b) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_iadd {f pc : Nat} {a b : UInt32} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.iadd :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_getfield {f pc addr : Nat} {cls objCls fname fdesc : String}
    {prog rest : List Jvm.JvmInstr} {stk : List DmodVal} {locs : Nat → DmodVal}
    {jh : Jvm.JvmHeap DmodExt} {fields : List (String × DmodVal)} {v : DmodVal}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hf : (fields.find? (fun (k, _) => k == fname)).map Prod.snd = some v)
    (hcls : objCls = cls := by rfl) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.getfield cls fname fdesc :: rest)
        ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ := by
  subst hcls
  apply dmod_step rfl
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hf]

private theorem dmod_ifne_bool_true {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.ifne target :: rest)
      ⟨pc, .bool true :: stk, locs, jh, ()⟩ =
    Jvm.runJvmResFast dmodHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons dmodHooks (hbr := rfl)]
  rfl

private theorem dmod_ifne_bool_false {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.ifne target :: rest)
      ⟨pc, .bool false :: stk, locs, jh, ()⟩ =
    Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons dmodHooks (hbr := rfl)]
  rfl

private theorem dmod_step_long_hashCode {f pc : Nat} {v : UInt64} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokestatic "java/lang/Long" "hashCode" "(J)I" :: rest)
        ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (dmodLongHashCode v) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_bool_hashCode {f pc : Nat} {b : Bool} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokestatic "java/lang/Boolean" "hashCode" "(Z)I" :: rest)
        ⟨pc, dmodBoolVal b :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (dmodBoolHashCode b) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl (by cases b <;> rfl)

private theorem dmod_step_cellStateId_unbox {f pc : Nat} {v : UInt64} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokevirtual "com/alexvanyo/composelife/database/CellStateId" "unbox-impl" "()J" :: rest)
        ⟨pc, .ext (.cellStateId v) :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 v :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_cellStateId_hashCode {f pc : Nat} {v : UInt64} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokestatic "com/alexvanyo/composelife/database/CellStateId" "hashCode-impl" "(J)I" :: rest)
        ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (dmodLongHashCode v) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_patternCollectionId_unbox {f pc : Nat} {v : UInt64} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokevirtual "com/alexvanyo/composelife/database/PatternCollectionId" "unbox-impl" "()J" :: rest)
        ⟨pc, .ext (.patternCollectionId v) :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 v :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_patternCollectionId_hashCode {f pc : Nat} {v : UInt64} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokestatic "com/alexvanyo/composelife/database/PatternCollectionId" "hashCode-impl" "(J)I" :: rest)
        ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (dmodLongHashCode v) :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_cellState_hashCode {f pc id : Nat} {lbl : String} {h : UInt32}
    {prog rest : List Jvm.JvmInstr} {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc
        (.invokevirtual "com/alexvanyo/composelife/model/CellState" "hashCode" "()I" :: rest)
        ⟨pc, .ext (.cellState id lbl h) :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 h :: stk, locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_lcmp {f pc : Nat} {a b : UInt64} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.lcmp :: rest)
        ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk,
         locs, jh, ()⟩ :=
  dmod_step rfl rfl

private theorem dmod_step_ireturn {f pc : Nat} {v : UInt32} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.ireturn :: rest)
        ⟨pc, .i32 v :: stk, locs, jh, ()⟩ =
      some (.i32 v, ⟨pc, .i32 v :: stk, locs, jh, ()⟩) := rfl

private theorem dmod_step_if_acmpne_heapRef {f pc target a1 a2 : Nat}
    {prog rest : List Jvm.JvmInstr} {stk : List DmodVal} {locs : Nat → DmodVal}
    {jh : Jvm.JvmHeap DmodExt} (hne : a1 ≠ a2) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc, .heapRef a2 :: .heapRef a1 :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons dmodHooks (hbr := rfl)]
  have hbeq : (a1 == a2) = false := beq_false_of_ne hne
  simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch,
    Jvm.JvmVal.refEq?, hbeq, Bool.false_eq_true, ↓reduceIte]

private theorem dmod_step_instanceof_exact {f pc addr : Nat} {cls objCls : String}
    {fields : List (String × DmodVal)} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hcls : objCls = cls := by rfl) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.instanceof cls :: rest)
        ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, .i32 1 :: stk, locs, jh, ()⟩ := by
  subst hcls
  apply dmod_step rfl
  unfold Jvm.stepInstr
  simp only [Jvm.evalInstanceOf?, hget, Option.map, Jvm.HeapObj.matchesType,
    beq_self_eq_true, Bool.true_or, ↓reduceIte]

private theorem dmod_step_checkcast_exact {f pc addr : Nat} {cls objCls : String}
    {fields : List (String × DmodVal)} {prog rest : List Jvm.JvmInstr}
    {stk : List DmodVal} {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hcls : objCls = cls := by rfl) :
    Jvm.runJvmResFast dmodHooks (f + 1) prog pc (.checkcast cls :: rest)
        ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast dmodHooks f prog (pc + 1) rest ⟨pc + 1, .heapRef addr :: stk, locs, jh, ()⟩ := by
  subst hcls
  apply dmod_step rfl
  unfold Jvm.stepInstr
  simp only [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf,
    hget, Jvm.HeapObj.matchesType, beq_self_eq_true, Bool.true_or, ↓reduceIte]

/-- Generic 7-instruction default-argument mask block (`iload maskSlot; iconst bit; iand; ifeq target;
    aload 0; getfield cls fname fdesc; storeInstr`) handling both mask-bit-0 and mask-bit-1 in one step. -/
private theorem dmod_step_default_field
    {f pc target maskSlot dstSlot : Nat} {prog rest : List Jvm.JvmInstr}
    {mask bit : UInt32} {cls fname fdesc : String} {storeInstr : Jvm.JvmInstr}
    {locs : Nat → DmodVal} {jh : Jvm.JvmHeap DmodExt} {fields : List (String × DmodVal)}
    {fieldVal : DmodVal} {res : DmodVal × DmodState}
    (hfuel : f ≥ 7)
    (hmask : locs maskSlot = .i32 mask)
    (h0 : locs 0 = .heapRef 0)
    (hget : jh.get? 0 = some (.instance cls fields))
    (hfield : (fields.find? (fun (k, _) => k == fname)).map Prod.snd = some fieldVal)
    (hstoreNb : Jvm.isBranchInstr storeInstr = false)
    (hstoreNo : ¬(storeInstr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstore : Jvm.stepInstr dmodHooks storeInstr ⟨pc + 6, [fieldVal], locs, jh, ()⟩ =
      .inl (some ⟨pc + 6 + 1, [], Jvm.setLocal locs dstSlot fieldVal, jh, ()⟩))
    (htarget : pc + 7 = target)
    (hdrop : prog.drop target = rest)
    (hcont : ∀ f' : Nat, f' ≥ f - 7 →
      Jvm.runJvmResFast dmodHooks f' prog target rest
        ⟨target, [], Jvm.setLocal locs dstSlot (if (mask &&& bit) != 0 then fieldVal else locs dstSlot), jh, ()⟩ =
      some res) :
    Jvm.runJvmResFast dmodHooks f prog pc
      (.iload maskSlot :: .iconst bit :: .iand :: .ifeq target ::
       .aload 0 :: .getfield cls fname fdesc :: storeInstr :: rest)
      ⟨pc, [], locs, jh, ()⟩ = some res := by
  obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 7 := ⟨f - 7, by omega⟩
  rw [show f0 + 7 = (f0 + 4) + 1 + 1 + 1 by omega]
  rw [dmod_step_iload hmask, dmod_step_iconst, dmod_step_iand]
  by_cases hb : (mask &&& bit == 0) = true
  · have hzero : mask &&& bit = 0 := eq_of_beq hb
    have hne : ((mask &&& bit) != 0) = false := by simp [bne, hb]
    rw [show f0 + 4 = (f0 + 3) + 1 by omega]
    rw [Jvm.runJvmResFast_ifeq_branch dmodHooks hzero, hdrop]
    have hc := hcont (f0 + 3) (by omega)
    simpa only [hne, Bool.false_eq_true, ↓reduceIte, dmodSetLocal_self] using hc
  · have hbf : (mask &&& bit == 0) = false := Bool.eq_false_iff.mpr hb
    have hne : ((mask &&& bit) != 0) = true := by simp [bne, hbf]
    rw [show f0 + 4 = (f0 + 1 + 1 + 1) + 1 by omega]
    rw [Jvm.runJvmResFast_ifeq_fallthrough dmodHooks hbf]
    rw [dmod_step_aload h0, dmod_step_getfield hget hfield]
    have hpc6 : pc + 1 + 1 + 1 + 1 + 1 + 1 = pc + 6 := by omega
    rw [hpc6]
    rw [dmod_step hstoreNb hstore hstoreNo]
    have hpc7 : pc + 6 + 1 = target := by omega
    rw [hpc7]
    have hc := hcont f0 (by omega)
    simpa only [hne, ↓reduceIte] using hc

/-! ### Part 1: `CellStateMetadata` (20 Programs) -/

theorem cellStateMetadata_init_equiv (m : DmodMetadata) :
    let jh0 : Jvm.JvmHeap DmodExt := { objects := #[.instance dmodCellStateMetadataCls []] }
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 25 CellStateMetadata_init_prog
        (dmodInitSt
          [ (0, .heapRef 0),
            (1, dmodOptCellStateIdVal m.id),
            (2, dmodOptStringVal m.name),
            (3, dmodOptStringVal m.description),
            (4, .i64 m.generation),
            (6, dmodBoolVal m.wasAutosaved),
            (7, dmodOptPatternCollectionIdVal m.patternCollectionId) ]
          jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (dmodMetadataObj m) := by
  dsimp only
  rcases m with ⟨id, name, desc, gen, auto, pat⟩
  cases auto <;> jvm_prove

theorem cellStateMetadata_getId_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_getId_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptCellStateIdVal m.id, endSt) := by
  jvm_prove

theorem cellStateMetadata_getName_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_getName_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptStringVal m.name, endSt) := by
  jvm_prove

theorem cellStateMetadata_getDescription_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_getDescription_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptStringVal m.description, endSt) := by
  jvm_prove

theorem cellStateMetadata_getGeneration_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_getGeneration_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (.i64 m.generation, endSt) := by
  jvm_prove

theorem cellStateMetadata_getWasAutosaved_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_getWasAutosaved_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodBoolVal m.wasAutosaved, endSt) := by
  jvm_prove

theorem cellStateMetadata_getPatternCollectionId_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_getPatternCollectionId_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptPatternCollectionIdVal m.patternCollectionId, endSt) := by
  jvm_prove

theorem cellStateMetadata_component1_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_component1_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptCellStateIdVal m.id, endSt) := by
  jvm_prove

theorem cellStateMetadata_component2_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_component2_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptStringVal m.name, endSt) := by
  jvm_prove

theorem cellStateMetadata_component3_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_component3_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptStringVal m.description, endSt) := by
  jvm_prove

theorem cellStateMetadata_component4_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_component4_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (.i64 m.generation, endSt) := by
  jvm_prove

theorem cellStateMetadata_component5_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_component5_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodBoolVal m.wasAutosaved, endSt) := by
  jvm_prove

theorem cellStateMetadata_component6_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 CellStateMetadata_component6_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (dmodOptPatternCollectionIdVal m.patternCollectionId, endSt) := by
  jvm_prove

theorem cellStateMetadata_copy_equiv (m1 m2 : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 CellStateMetadata_copy_prog
        (dmodInitSt
          [ (0, .heapRef 0),
            (1, dmodOptCellStateIdVal m2.id),
            (2, dmodOptStringVal m2.name),
            (3, dmodOptStringVal m2.description),
            (4, .i64 m2.generation),
            (6, dmodBoolVal m2.wasAutosaved),
            (7, dmodOptPatternCollectionIdVal m2.patternCollectionId) ]
          { objects := #[dmodMetadataObj m1] }) =
      some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 0 = some (dmodMetadataObj m1) ∧
      endSt.jvmHeap.get? 1 = some (dmodMetadataObj m2) := by
  rcases m2 with ⟨id2, name2, desc2, gen2, auto2, pat2⟩
  cases auto2 <;> jvm_prove

/-- Pure Lean spec for `CellStateMetadata.copy$default` with arbitrary 6-bit bitmask. -/
def dmodMetadataCopyDefault (m1 m2 : DmodMetadata) (mask : UInt32) : DmodMetadata :=
  { id := if (mask &&& 1) != 0 then m1.id else m2.id,
    name := if (mask &&& 2) != 0 then m1.name else m2.name,
    description := if (mask &&& 4) != 0 then m1.description else m2.description,
    generation := if (mask &&& 8) != 0 then m1.generation else m2.generation,
    wasAutosaved := if (mask &&& 16) != 0 then m1.wasAutosaved else m2.wasAutosaved,
    patternCollectionId := if (mask &&& 32) != 0 then m1.patternCollectionId else m2.patternCollectionId }

private theorem dmodOptId_ite (c : Bool) (a b : Option UInt64) :
    (if c then dmodOptCellStateIdVal a else dmodOptCellStateIdVal b) =
      dmodOptCellStateIdVal (if c then a else b) := by
  cases c <;> rfl

private theorem dmodOptStr_ite (c : Bool) (a b : Option String) :
    (if c then dmodOptStringVal a else dmodOptStringVal b) =
      dmodOptStringVal (if c then a else b) := by
  cases c <;> rfl

private theorem dmodI64_ite (c : Bool) (a b : UInt64) :
    (if c then (Jvm.JvmVal.i64 a : DmodVal) else .i64 b) = .i64 (if c then a else b) := by
  cases c <;> rfl

private theorem dmodBool_ite (c : Bool) (a b : Bool) :
    (if c then dmodBoolVal a else dmodBoolVal b) = dmodBoolVal (if c then a else b) := by
  cases c <;> rfl

private theorem dmodOptPat_ite (c : Bool) (a b : Option UInt64) :
    (if c then dmodOptPatternCollectionIdVal a else dmodOptPatternCollectionIdVal b) =
      dmodOptPatternCollectionIdVal (if c then a else b) := by
  cases c <;> rfl

private theorem dmodCopyDefault_tail
    {f : Nat} {m1 expected : DmodMetadata} {locs : Nat → DmodVal}
    (hf : f ≥ 9)
    (h0 : locs 0 = .heapRef 0)
    (h1 : locs 1 = dmodOptCellStateIdVal expected.id)
    (h2 : locs 2 = dmodOptStringVal expected.name)
    (h3 : locs 3 = dmodOptStringVal expected.description)
    (h4 : locs 4 = .i64 expected.generation)
    (h6 : locs 6 = dmodBoolVal expected.wasAutosaved)
    (h7 : locs 7 = dmodOptPatternCollectionIdVal expected.patternCollectionId) :
    Jvm.runJvmResFast dmodHooks f CellStateMetadata_copy_3GY58TQ_default_prog 42
      [.aload 0, .aload 1, .aload 2, .aload 3, .lload 4, .iload 6, .aload 7,
       .invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "copy-3GY58TQ"
         "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Lcom/alexvanyo/composelife/data/model/CellStateMetadata;",
       .areturn]
      ⟨42, [], locs, { objects := #[dmodMetadataObj m1] }, ()⟩ =
    some (.heapRef 1, ⟨50, [.heapRef 1], locs,
      { objects := #[dmodMetadataObj m1, dmodMetadataObj expected] }, ()⟩) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 9 := ⟨f - 9, by omega⟩
  let jh0 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m1] }
  let jh1 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m1, dmodMetadataObj expected] }
  rw [show f0 + 9 = (f0 + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [dmod_step_aload h0, dmod_step_aload h1, dmod_step_aload h2, dmod_step_aload h3,
      dmod_step_lload h4, dmod_step_iload h6, dmod_step_aload h7]
  have hinv : Jvm.stepInstr dmodHooks
      (.invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "copy-3GY58TQ"
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Lcom/alexvanyo/composelife/data/model/CellStateMetadata;")
      ⟨42 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
       [dmodOptPatternCollectionIdVal expected.patternCollectionId, dmodBoolVal expected.wasAutosaved,
        .i64 expected.generation, dmodOptStringVal expected.description, dmodOptStringVal expected.name,
        dmodOptCellStateIdVal expected.id, .heapRef 0],
       locs, jh0, ()⟩ =
      .inl (some ⟨50, [.heapRef 1], locs, jh1, ()⟩) := by
    refine Eq.trans (b := .inl (some ⟨50, [.heapRef 1], locs,
      (jh0.alloc (.instance dmodCellStateMetadataCls
        (dmodMakeMetaFields (dmodOptCellStateIdVal expected.id) (dmodOptStringVal expected.name)
          (dmodOptStringVal expected.description) (.i64 expected.generation)
          (dmodBoolVal expected.wasAutosaved)
          (dmodOptPatternCollectionIdVal expected.patternCollectionId)))).2, ()⟩)) rfl ?_
    rw [dmodMakeMetaFields_eq]
    rfl
  rw [dmod_step rfl hinv]
  rfl

theorem cellStateMetadata_copy_default_equiv (m1 m2 : DmodMetadata) (mask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 60 CellStateMetadata_copy_3GY58TQ_default_prog
        (dmodInitSt
          [ (0, .heapRef 0),
            (1, dmodOptCellStateIdVal m2.id),
            (2, dmodOptStringVal m2.name),
            (3, dmodOptStringVal m2.description),
            (4, .i64 m2.generation),
            (6, dmodBoolVal m2.wasAutosaved),
            (7, dmodOptPatternCollectionIdVal m2.patternCollectionId),
            (8, .i32 mask),
            (9, .null) ]
          { objects := #[dmodMetadataObj m1] }) =
      some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (dmodMetadataObj (dmodMetadataCopyDefault m1 m2 mask)) := by
  let st0 := dmodInitSt
    [ (0, .heapRef 0),
      (1, dmodOptCellStateIdVal m2.id),
      (2, dmodOptStringVal m2.name),
      (3, dmodOptStringVal m2.description),
      (4, .i64 m2.generation),
      (6, dmodBoolVal m2.wasAutosaved),
      (7, dmodOptPatternCollectionIdVal m2.patternCollectionId),
      (8, .i32 mask),
      (9, .null) ]
    { objects := #[dmodMetadataObj m1] }
  let expected := dmodMetadataCopyDefault m1 m2 mask
  let locs0 := st0.locals
  let locs1 := Jvm.setLocal locs0 1 (dmodOptCellStateIdVal expected.id)
  let locs2 := Jvm.setLocal locs1 2 (dmodOptStringVal expected.name)
  let locs3 := Jvm.setLocal locs2 3 (dmodOptStringVal expected.description)
  let locs4 := Jvm.setLocal locs3 4 (.i64 expected.generation)
  let locs5 := Jvm.setLocal locs4 6 (dmodBoolVal expected.wasAutosaved)
  let locs6 := Jvm.setLocal locs5 7 (dmodOptPatternCollectionIdVal expected.patternCollectionId)
  let endSt : DmodState :=
    ⟨50, [.heapRef 1], locs6, { objects := #[dmodMetadataObj m1, dmodMetadataObj expected] }, ()⟩
  refine ⟨endSt, ?_, rfl⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 60 CellStateMetadata_copy_3GY58TQ_default_prog
    st0 (.heapRef 1, endSt) rfl
  have hst0 : st0 = ⟨0, [], locs0, { objects := #[dmodMetadataObj m1] }, ()⟩ := rfl
  rw [hst0]
  have hl0_0 : locs0 0 = .heapRef 0 := rfl
  have hl0_1 : locs0 1 = dmodOptCellStateIdVal m2.id := rfl
  have hl0_2 : locs0 2 = dmodOptStringVal m2.name := rfl
  have hl0_3 : locs0 3 = dmodOptStringVal m2.description := rfl
  have hl0_4 : locs0 4 = .i64 m2.generation := rfl
  have hl0_6 : locs0 6 = dmodBoolVal m2.wasAutosaved := rfl
  have hl0_7 : locs0 7 = dmodOptPatternCollectionIdVal m2.patternCollectionId := rfl
  have hl0_8 : locs0 8 = .i32 mask := rfl
  conv =>
    lhs
    arg 5
    delta CellStateMetadata_copy_3GY58TQ_default_prog
  -- Bit 1 (id -> slot 1)
  apply dmod_step_default_field (by omega) hl0_8 hl0_0 rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f1 hf1
  rw [hl0_1, dmodOptId_ite]
  change Jvm.runJvmResFast dmodHooks f1 CellStateMetadata_copy_3GY58TQ_default_prog 7 _
    ⟨7, [], locs1, _, ()⟩ = _
  -- Bit 2 (name -> slot 2)
  apply dmod_step_default_field (mask := mask) (by omega) (by simp [locs1, Jvm.setLocal, hl0_8])
    (by simp [locs1, Jvm.setLocal, hl0_0]) rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f2 hf2
  rw [show locs1 2 = dmodOptStringVal m2.name by simp [locs1, Jvm.setLocal, hl0_2], dmodOptStr_ite]
  change Jvm.runJvmResFast dmodHooks f2 CellStateMetadata_copy_3GY58TQ_default_prog 14 _
    ⟨14, [], locs2, _, ()⟩ = _
  -- Bit 4 (description -> slot 3)
  apply dmod_step_default_field (mask := mask) (by omega) (by simp [locs2, locs1, Jvm.setLocal, hl0_8])
    (by simp [locs2, locs1, Jvm.setLocal, hl0_0]) rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f3 hf3
  rw [show locs2 3 = dmodOptStringVal m2.description by simp [locs2, locs1, Jvm.setLocal, hl0_3],
      dmodOptStr_ite]
  change Jvm.runJvmResFast dmodHooks f3 CellStateMetadata_copy_3GY58TQ_default_prog 21 _
    ⟨21, [], locs3, _, ()⟩ = _
  -- Bit 8 (generation -> slot 4)
  apply dmod_step_default_field (mask := mask) (by omega) (by simp [locs3, locs2, locs1, Jvm.setLocal, hl0_8])
    (by simp [locs3, locs2, locs1, Jvm.setLocal, hl0_0]) rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f4 hf4
  rw [show locs3 4 = .i64 m2.generation by simp [locs3, locs2, locs1, Jvm.setLocal, hl0_4],
      dmodI64_ite]
  change Jvm.runJvmResFast dmodHooks f4 CellStateMetadata_copy_3GY58TQ_default_prog 28 _
    ⟨28, [], locs4, _, ()⟩ = _
  -- Bit 16 (wasAutosaved -> slot 6)
  apply dmod_step_default_field (mask := mask) (by omega) (by simp [locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_8])
    (by simp [locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_0]) rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f5 hf5
  rw [show locs4 6 = dmodBoolVal m2.wasAutosaved by simp [locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_6],
      dmodBool_ite]
  change Jvm.runJvmResFast dmodHooks f5 CellStateMetadata_copy_3GY58TQ_default_prog 35 _
    ⟨35, [], locs5, _, ()⟩ = _
  -- Bit 32 (patternCollectionId -> slot 7)
  apply dmod_step_default_field (mask := mask) (by omega) (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_8])
    (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_0]) rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f6 hf6
  rw [show locs5 7 = dmodOptPatternCollectionIdVal m2.patternCollectionId
        by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_7],
      dmodOptPat_ite]
  change Jvm.runJvmResFast dmodHooks f6 CellStateMetadata_copy_3GY58TQ_default_prog 42 _
    ⟨42, [], locs6, _, ()⟩ = _
  exact dmodCopyDefault_tail (by omega)
    (by simp [locs6, locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, hl0_0])
    (by simp [locs6, locs5, locs4, locs3, locs2, locs1, Jvm.setLocal])
    (by simp [locs6, locs5, locs4, locs3, locs2, Jvm.setLocal])
    (by simp [locs6, locs5, locs4, locs3, Jvm.setLocal])
    (by simp [locs6, locs5, locs4, Jvm.setLocal])
    (by simp [locs6, locs5, Jvm.setLocal])
    (by simp [locs6, Jvm.setLocal])

theorem cellStateMetadata_toString_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 CellStateMetadata_toString_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (.str (dmodMetadataToString m), endSt) := by
  let st0 := dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }
  let jh0 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m] }
  let endSt : DmodState := ⟨13, [.str (dmodMetadataToString m)], st0.locals, jh0, ()⟩
  refine ⟨endSt, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 20 CellStateMetadata_toString_prog
    st0 (.str (dmodMetadataToString m), endSt) rfl
  have hst0 : st0 = ⟨0, [], st0.locals, jh0, ()⟩ := rfl
  have h0 : st0.locals 0 = .heapRef 0 := rfl
  have hg : jh0.get? 0 = some (dmodMetadataObj m) := rfl
  rw [hst0]
  conv =>
    lhs
    arg 5
    delta CellStateMetadata_toString_prog
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  have hcat : Jvm.stepInstr dmodHooks
      (.invokedynamic "makeConcatWithConstants"
        "CellStateMetadata(id=\x01, name=\x01, description=\x01, generation=\x01, wasAutosaved=\x01, patternCollectionId=\x01)"
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Ljava/lang/String;")
      ⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
       [dmodOptPatternCollectionIdVal m.patternCollectionId, dmodBoolVal m.wasAutosaved,
        .i64 m.generation, dmodOptStringVal m.description, dmodOptStringVal m.name,
        dmodOptCellStateIdVal m.id],
       st0.locals, jh0, ()⟩ =
      .inl (some ⟨13, [.str (dmodMetadataToString m)], st0.locals, jh0, ()⟩) := by
    unfold Jvm.stepInstr
    dsimp only [dmodHooks]
    rw [dmodEvalConcatMeta]
    rfl
  rw [dmod_step rfl hcat]
  rfl

private def dmodOptStrHash (optS : Option String) : UInt32 :=
  match optS with
  | none => 0
  | some s => dmodStringHashCode s

private theorem dmod_hash_opt_str_block
    {f pc target_nn target_add : Nat} {prog rest : List Jvm.JvmInstr}
    {fname : String} {m : DmodMetadata} {optS : Option String}
    {acc : UInt32} {locs : Nat → DmodVal} {res : DmodVal × DmodState}
    (hf : f ≥ 11)
    (h0 : locs 0 = .heapRef 0)
    (hfield : ((dmodMetadataFields m).find? (fun (k, _) => k == fname)).map Prod.snd =
      some (dmodOptStringVal optS))
    (hnn : prog.drop target_nn =
      .aload 0 :: .getfield dmodCellStateMetadataCls fname "Ljava/lang/String;" ::
      .invokevirtual "java/lang/String" "hashCode" "()I" :: .iadd :: rest)
    (hadd : prog.drop target_add = .iadd :: rest)
    (hpc_nn : target_nn + 4 = target_add + 1)
    (hcont : ∀ f' : Nat, f' ≥ f - 11 →
      Jvm.runJvmResFast dmodHooks f' prog (target_add + 1) rest
        ⟨target_add + 1, [.i32 (acc * 31 + dmodOptStrHash optS)],
         Jvm.setLocal locs 1 (.i32 acc), { objects := #[dmodMetadataObj m] }, ()⟩ = some res) :
    Jvm.runJvmResFast dmodHooks f prog pc
      (.istore 1 :: .iload 1 :: .iconst 31 :: .imul ::
       .aload 0 :: .getfield dmodCellStateMetadataCls fname "Ljava/lang/String;" ::
       .ifnonnull target_nn :: .iconst 0 :: .goto target_add ::
       .aload 0 :: .getfield dmodCellStateMetadataCls fname "Ljava/lang/String;" ::
       .invokevirtual "java/lang/String" "hashCode" "()I" :: .iadd :: rest)
      ⟨pc, [.i32 acc], locs, { objects := #[dmodMetadataObj m] }, ()⟩ = some res := by
  obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 11 := ⟨f - 11, by omega⟩
  let jh0 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m] }
  let locs1 := Jvm.setLocal locs 1 (.i32 acc)
  have h0_1 : locs1 0 = .heapRef 0 := by simp [locs1, Jvm.setLocal, h0]
  have h1_1 : locs1 1 = .i32 acc := by simp [locs1, Jvm.setLocal]
  have hg : jh0.get? 0 = some (dmodMetadataObj m) := rfl
  rw [show f0 + 11 = (f0 + 5) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [dmod_step_istore, dmod_step_iload h1_1, dmod_step_iconst, dmod_step_imul,
      dmod_step_aload h0_1, dmod_step_getfield hg hfield]
  cases optS with
  | none =>
    dsimp only [dmodOptStringVal]
    rw [show f0 + 5 = (f0 + 1 + 1 + 1 + 1) + 1 by omega]
    rw [Jvm.runJvmResFast_ifnonnull_fallthrough dmodHooks]
    rw [dmod_step_iconst]
    rw [Jvm.runJvmResFast_goto dmodHooks, hadd]
    rw [dmod_step_iadd]
    exact hcont (f0 + 1) (by omega)
  | some s =>
    dsimp only [dmodOptStringVal]
    rw [show f0 + 5 = (f0 + 1 + 1 + 1 + 1) + 1 by omega]
    rw [Jvm.runJvmResFast_ifnonnull_branch dmodHooks rfl, hnn]
    rw [dmod_step_aload h0_1, dmod_step_getfield hg hfield]
    rw [dmod_step rfl rfl]
    rw [dmod_step_iadd]
    have hpc : target_nn + 1 + 1 + 1 + 1 = target_add + 1 := by omega
    rw [hpc]
    exact hcont f0 (by omega)

theorem cellStateMetadata_hashCode_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 80 CellStateMetadata_hashCode_prog
        (dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (.i32 (dmodMetadataHashCode m), endSt) := by
  let st0 := dmodInitSt [(0, .heapRef 0)] { objects := #[dmodMetadataObj m] }
  let jh0 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m] }
  let h0 : UInt32 := match m.id with | none => 0 | some v => dmodLongHashCode v
  let h1 : UInt32 := h0 * 31 + match m.name with | none => 0 | some s => dmodStringHashCode s
  let h2 : UInt32 := h1 * 31 + match m.description with | none => 0 | some s => dmodStringHashCode s
  let h3 : UInt32 := h2 * 31 + dmodLongHashCode m.generation
  let h4 : UInt32 := h3 * 31 + dmodBoolHashCode m.wasAutosaved
  let h5 : UInt32 := h4 * 31 + match m.patternCollectionId with | none => 0 | some v => dmodLongHashCode v
  let l1 := Jvm.setLocal st0.locals 1 (.i32 h0)
  let l2 := Jvm.setLocal l1 1 (.i32 h1)
  let l3 := Jvm.setLocal l2 1 (.i32 h2)
  let l4 := Jvm.setLocal l3 1 (.i32 h3)
  let l5 := Jvm.setLocal l4 1 (.i32 h4)
  let l6 := Jvm.setLocal l5 1 (.i32 h5)
  let endSt : DmodState := ⟨67, [.i32 h5], l6, jh0, ()⟩
  refine ⟨endSt, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 80 CellStateMetadata_hashCode_prog
    st0 (.i32 (dmodMetadataHashCode m), endSt) rfl
  have hst0 : st0 = ⟨0, [], st0.locals, jh0, ()⟩ := rfl
  have hl0 : st0.locals 0 = .heapRef 0 := rfl
  have hg : jh0.get? 0 = some (dmodMetadataObj m) := rfl
  have h5_eq : dmodMetadataHashCode m = h5 := rfl
  rw [h5_eq, hst0]
  have hfrom9 : ∀ f9 : Nat, f9 ≥ 73 →
      Jvm.runJvmResFast dmodHooks f9 CellStateMetadata_hashCode_prog 9
        (CellStateMetadata_hashCode_prog.drop 9)
        ⟨9, [.i32 h0], st0.locals, jh0, ()⟩ = some (.i32 h5, endSt) := by
    intro f9 hf9
    conv =>
      lhs
      arg 5
      dsimp only [CellStateMetadata_hashCode_prog, List.drop]
    -- Field 2: name (pc 9 -> pc 22)
    apply dmod_hash_opt_str_block (by omega) hl0 (by rfl) rfl rfl rfl
    intro f22 hf22
    -- Field 3: description (pc 22 -> pc 35)
    apply dmod_hash_opt_str_block (by omega) (by simp [Jvm.setLocal, hl0]) (by rfl) rfl rfl rfl
    intro f35 hf35
    change Jvm.runJvmResFast dmodHooks f35 CellStateMetadata_hashCode_prog 35 _
      ⟨35, [.i32 h2], l2, jh0, ()⟩ = _
    -- Field 4: generation (pc 35 -> pc 43) & Field 5: wasAutosaved (pc 43 -> pc 55)
    obtain ⟨f55, rfl⟩ : ∃ f55, f35 = f55 + 20 := ⟨f35 - 20, by omega⟩
    have hl1_0 : l1 0 = .heapRef 0 := by simp [l1, Jvm.setLocal, hl0]
    have hl2_0 : l2 0 = .heapRef 0 := by simp [l2, Jvm.setLocal, hl1_0]
    have hl3_0 : l3 0 = .heapRef 0 := by simp [l3, Jvm.setLocal, hl2_0]
    have hl3_1 : l3 1 = .i32 h2 := by simp [l3, Jvm.setLocal]
    have hl4_0 : l4 0 = .heapRef 0 := by simp [l4, Jvm.setLocal, hl3_0]
    have hl4_1 : l4 1 = .i32 h3 := by simp [l4, Jvm.setLocal]
    have hl5_0 : l5 0 = .heapRef 0 := by simp [l5, Jvm.setLocal, hl4_0]
    have hl5_1 : l5 1 = .i32 h4 := by simp [l5, Jvm.setLocal]
    rw [show f55 + 20 = (f55 + 12) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [dmod_step_istore, dmod_step_iload hl3_1, dmod_step_iconst, dmod_step_imul,
        dmod_step_aload hl3_0, dmod_step_getfield hg (v := .i64 m.generation) rfl,
        dmod_step_long_hashCode, dmod_step_iadd]
    rw [show f55 + 12 = (f55 + 4) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [dmod_step_istore, dmod_step_iload hl4_1, dmod_step_iconst, dmod_step_imul,
        dmod_step_aload hl4_0, dmod_step_getfield hg (v := dmodBoolVal m.wasAutosaved) rfl,
        dmod_step_bool_hashCode, dmod_step_iadd]
    rw [show f55 + 4 = f55 + 1 + 1 + 1 + 1 by omega]
    rw [dmod_step_istore, dmod_step_iload hl5_1, dmod_step_iconst, dmod_step_imul]
    -- Field 6: patternCollectionId (pc 55 -> pc 67 .ireturn)
    obtain ⟨fend, rfl⟩ : ∃ fend, f55 = fend + 12 := ⟨f55 - 12, by omega⟩
    rw [show fend + 12 = (fend + 10) + 1 + 1 by omega]
    rw [dmod_step_aload hl5_0,
        dmod_step_getfield hg (v := dmodOptPatternCollectionIdVal m.patternCollectionId) rfl]
    cases hp : m.patternCollectionId with
    | none =>
      dsimp only [dmodOptPatternCollectionIdVal]
      rw [show fend + 10 = (fend + 4) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      rw [Jvm.runJvmResFast_ifnonnull_fallthrough dmodHooks]
      rw [dmod_step_iconst]
      rw [Jvm.runJvmResFast_goto dmodHooks]
      conv =>
        lhs
        arg 5
        dsimp only [CellStateMetadata_hashCode_prog, List.drop]
      rw [dmod_step_iadd, dmod_step_istore]
      rw [dmod_step_iload (v := .i32 (h4 * 31 + 0)) (by simp [Jvm.setLocal])]
      rw [dmod_step_ireturn]
      simp only [h5, hp, l6, endSt]
    | some pv =>
      dsimp only [dmodOptPatternCollectionIdVal]
      rw [show fend + 10 = (fend + 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      rw [Jvm.runJvmResFast_ifnonnull_branch dmodHooks rfl]
      conv =>
        lhs
        arg 5
        dsimp only [CellStateMetadata_hashCode_prog, List.drop]
      rw [dmod_step_aload hl5_0,
          dmod_step_getfield hg (v := .ext (.patternCollectionId pv))
            (by simp [dmodMetadataFields, hp, dmodOptPatternCollectionIdVal])]
      rw [dmod_step_patternCollectionId_unbox, dmod_step_patternCollectionId_hashCode,
          dmod_step_iadd, dmod_step_istore]
      rw [dmod_step_iload (v := .i32 (h4 * 31 + dmodLongHashCode pv)) (by simp [Jvm.setLocal])]
      rw [dmod_step_ireturn]
      simp only [h5, hp, l6, endSt]
  -- Field 1: id (pc 0 -> pc 9)
  conv =>
    lhs
    arg 5
    delta CellStateMetadata_hashCode_prog
  rw [dmod_step_aload hl0, dmod_step_getfield hg (v := dmodOptCellStateIdVal m.id) rfl]
  cases hid : m.id with
  | none =>
    dsimp only [dmodOptCellStateIdVal]
    rw [Jvm.runJvmResFast_ifnonnull_fallthrough dmodHooks]
    rw [dmod_step_iconst]
    rw [Jvm.runJvmResFast_goto dmodHooks]
    have hres := hfrom9 75 (by omega)
    simpa only [h0, hid] using hres
  | some iv =>
    dsimp only [dmodOptCellStateIdVal]
    rw [Jvm.runJvmResFast_ifnonnull_branch dmodHooks rfl]
    conv =>
      lhs
      arg 5
      dsimp only [CellStateMetadata_hashCode_prog, List.drop]
    rw [dmod_step_aload hl0,
        dmod_step_getfield hg (v := .ext (.cellStateId iv))
          (by simp [dmodMetadataFields, hid, dmodOptCellStateIdVal])]
    rw [dmod_step_cellStateId_unbox, dmod_step_cellStateId_hashCode]
    have hres := hfrom9 73 (by omega)
    conv at hres =>
      lhs
      arg 5
      dsimp only [CellStateMetadata_hashCode_prog, List.drop]
    simpa only [h0, hid] using hres

theorem cellStateMetadata_equals_self_equiv (m : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 CellStateMetadata_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .heapRef 0)] { objects := #[dmodMetadataObj m] }) =
      some (.i32 1, endSt) := by
  jvm_prove

theorem cellStateMetadata_equals_nonInstance_equiv (m : DmodMetadata) (tag : Nat) :
    let jh0 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m] }
    (∃ endSt, Jvm.runJvmRes dmodHooks 20 CellStateMetadata_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dmodHooks 20 CellStateMetadata_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .ext (.otherObj tag))] jh0) = some (.i32 0, endSt)) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> jvm_prove

theorem cellStateMetadata_equals_equiv (m1 m2 : DmodMetadata) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 70 CellStateMetadata_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[dmodMetadataObj m1, dmodMetadataObj m2] }) =
      some (.i32 (if m1 == m2 then 1 else 0), endSt) := by
  have hm_eq : (m1 == m2) =
      (m1.id == m2.id && m1.name == m2.name && m1.description == m2.description &&
       m1.generation == m2.generation && m1.wasAutosaved == m2.wasAutosaved &&
       m1.patternCollectionId == m2.patternCollectionId) := by
    apply Bool.eq_iff_iff.mpr
    rcases m1 with ⟨id1, n1, d1, g1, a1, p1⟩
    rcases m2 with ⟨id2, n2, d2, g2, a2, p2⟩
    simp [and_assoc]
  rw [hm_eq]
  let jh0 : Jvm.JvmHeap DmodExt := { objects := #[dmodMetadataObj m1, dmodMetadataObj m2] }
  let st0 := dmodInitSt [(0, .heapRef 0), (1, .heapRef 1)] jh0
  let locs2 := Jvm.setLocal st0.locals 2 (.heapRef 1)
  have hst0 : st0 = ⟨0, [], st0.locals, jh0, ()⟩ := rfl
  have hl0_0 : st0.locals 0 = .heapRef 0 := rfl
  have hl0_1 : st0.locals 1 = .heapRef 1 := rfl
  have hl2_0 : locs2 0 = .heapRef 0 := by simp [locs2, Jvm.setLocal, hl0_0]
  have hl2_2 : locs2 2 = .heapRef 1 := by simp [locs2, Jvm.setLocal]
  have hg0 : jh0.get? 0 = some (dmodMetadataObj m1) := rfl
  have hg1 : jh0.get? 1 = some (dmodMetadataObj m2) := rfl
  let endSt : DmodState :=
    if !(m1.id == m2.id) then ⟨20, [.i32 0], locs2, jh0, ()⟩
    else if !(m1.name == m2.name) then ⟨28, [.i32 0], locs2, jh0, ()⟩
    else if !(m1.description == m2.description) then ⟨36, [.i32 0], locs2, jh0, ()⟩
    else if !(m1.generation == m2.generation) then ⟨44, [.i32 0], locs2, jh0, ()⟩
    else if !(m1.wasAutosaved == m2.wasAutosaved) then ⟨51, [.i32 0], locs2, jh0, ()⟩
    else if !(m1.patternCollectionId == m2.patternCollectionId) then ⟨59, [.i32 0], locs2, jh0, ()⟩
    else ⟨61, [.i32 1], locs2, jh0, ()⟩
  refine ⟨endSt, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 70 CellStateMetadata_equals_prog st0 _ rfl
  have hpre :
      Jvm.runJvmResFast dmodHooks 70 CellStateMetadata_equals_prog 0
        CellStateMetadata_equals_prog st0 =
      Jvm.runJvmResFast dmodHooks 61 CellStateMetadata_equals_prog 13
        (CellStateMetadata_equals_prog.drop 13) ⟨13, [], locs2, jh0, ()⟩ := by
    rw [hst0]
    conv =>
      lhs
      arg 5
      delta CellStateMetadata_equals_prog
    rw [dmod_step_aload hl0_0, dmod_step_aload hl0_1, dmod_step_if_acmpne_heapRef (by omega)]
    conv =>
      lhs
      arg 5
      dsimp only [CellStateMetadata_equals_prog, List.drop]
    rw [dmod_step_aload hl0_1, dmod_step_instanceof_exact hg1]
    rw [Jvm.runJvmResFast_ifne_branch dmodHooks rfl]
    conv =>
      lhs
      arg 5
      dsimp only [CellStateMetadata_equals_prog, List.drop]
    rw [dmod_step_aload hl0_1, dmod_step_checkcast_exact hg1, dmod_step_astore]
    rfl
  rw [hpre]
  conv =>
    lhs
    arg 5
    dsimp only [CellStateMetadata_equals_prog, List.drop]
  -- Field 1: id (pc 13..21)
  rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := dmodOptCellStateIdVal m1.id) rfl,
      dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := dmodOptCellStateIdVal m2.id) rfl]
  rw [dmod_step rfl (Jvm.stepInstr_areEqual dmodHooks (dmodOptId_equalsModeled _ _) (dmodOptId_equalsModeled _ _))]
  rw [dmodOptId_beqVal]
  cases hid : (m1.id == m2.id)
  · simp only [endSt, hid, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [dmod_ifne_bool_false, dmod_step_iconst, dmod_step_ireturn]
  · simp only [endSt, hid, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [dmod_ifne_bool_true]
    conv =>
      lhs
      arg 5
      dsimp only [CellStateMetadata_equals_prog, List.drop]
    -- Field 2: name (pc 21..29)
    rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := dmodOptStringVal m1.name) rfl,
        dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := dmodOptStringVal m2.name) rfl]
    rw [dmod_step rfl (Jvm.stepInstr_areEqual dmodHooks (dmodOptStr_equalsModeled _ _) (dmodOptStr_equalsModeled _ _))]
    rw [dmodOptStr_beqVal]
    cases hname : (m1.name == m2.name)
    · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [dmod_ifne_bool_false, dmod_step_iconst, dmod_step_ireturn]
    · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [dmod_ifne_bool_true]
      conv =>
        lhs
        arg 5
        dsimp only [CellStateMetadata_equals_prog, List.drop]
      -- Field 3: description (pc 29..37)
      rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := dmodOptStringVal m1.description) rfl,
          dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := dmodOptStringVal m2.description) rfl]
      rw [dmod_step rfl (Jvm.stepInstr_areEqual dmodHooks (dmodOptStr_equalsModeled _ _) (dmodOptStr_equalsModeled _ _))]
      rw [dmodOptStr_beqVal]
      cases hdesc : (m1.description == m2.description)
      · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [dmod_ifne_bool_false, dmod_step_iconst, dmod_step_ireturn]
      · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [dmod_ifne_bool_true]
        conv =>
          lhs
          arg 5
          dsimp only [CellStateMetadata_equals_prog, List.drop]
        -- Field 4: generation (pc 37..45: lcmp + ifeq 45)
        rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := .i64 m1.generation) rfl,
            dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := .i64 m2.generation) rfl, dmod_step_lcmp]
        cases hgen : (m1.generation == m2.generation)
        · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hnz : ((if m1.generation.toBitVec.slt m2.generation.toBitVec then (4294967295 : UInt32) else 1) == 0) = false := by
            split <;> rfl
          rw [Jvm.runJvmResFast_ifeq_fallthrough dmodHooks hnz, dmod_step_iconst, dmod_step_ireturn]
        · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [Jvm.runJvmResFast_ifeq_branch dmodHooks rfl]
          conv =>
            lhs
            arg 5
            dsimp only [CellStateMetadata_equals_prog, List.drop]
          -- Field 5: wasAutosaved (pc 45..52: if_icmpeq 52)
          rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := dmodBoolVal m1.wasAutosaved) rfl,
              dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := dmodBoolVal m2.wasAutosaved) rfl]
          dsimp only [dmodBoolVal]
          cases hauto : (m1.wasAutosaved == m2.wasAutosaved)
          · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hne : (if m1.wasAutosaved then (1 : UInt32) else 0) ≠
                (if m2.wasAutosaved then 1 else 0) := by
              cases ha : m1.wasAutosaved <;> cases hb : m2.wasAutosaved <;>
                rw [ha, hb] at hauto <;> simp at hauto ⊢
            rw [Jvm.runJvmResFast_if_icmpeq_fallthrough dmodHooks hne, dmod_step_iconst, dmod_step_ireturn]
          · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            have heq : (if m1.wasAutosaved then (1 : UInt32) else 0) =
                (if m2.wasAutosaved then 1 else 0) :=
              eq_of_beq (by rw [dmodBoolVal_beq, hauto])
            rw [Jvm.runJvmResFast_if_icmpeq_branch dmodHooks heq]
            conv =>
              lhs
              arg 5
              dsimp only [CellStateMetadata_equals_prog, List.drop]
            -- Field 6: patternCollectionId (pc 52..62)
            rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := dmodOptPatternCollectionIdVal m1.patternCollectionId) rfl,
                dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := dmodOptPatternCollectionIdVal m2.patternCollectionId) rfl]
            rw [dmod_step rfl (Jvm.stepInstr_areEqual dmodHooks
                (dmodOptPat_equalsModeled _ _) (dmodOptPat_equalsModeled _ _))]
            rw [dmodOptPat_beqVal]
            cases hpat : (m1.patternCollectionId == m2.patternCollectionId)
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              rw [dmod_ifne_bool_false, dmod_step_iconst, dmod_step_ireturn]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [dmod_ifne_bool_true]
              conv =>
                lhs
                arg 5
                dsimp only [CellStateMetadata_equals_prog, List.drop]
              rw [dmod_step_iconst, dmod_step_ireturn]

theorem cellStateMetadata_init_synthetic_equiv (m : DmodMetadata) :
    let jh0 : Jvm.JvmHeap DmodExt := { objects := #[.instance dmodCellStateMetadataCls []] }
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 15 CellStateMetadata_init_1_prog
        (dmodInitSt
          [ (0, .heapRef 0),
            (1, dmodOptCellStateIdVal m.id),
            (2, dmodOptStringVal m.name),
            (3, dmodOptStringVal m.description),
            (4, .i64 m.generation),
            (6, dmodBoolVal m.wasAutosaved),
            (7, dmodOptPatternCollectionIdVal m.patternCollectionId),
            (8, .null) ]
          jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (dmodMetadataObj m) := by
  dsimp only
  rcases m with ⟨id, name, desc, gen, auto, pat⟩
  cases auto <;> jvm_prove

theorem cellStateMetadata_clinit_equiv (jh0 : Jvm.JvmHeap DmodExt) :
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 5 CellStateMetadata_clinit_prog (dmodInitSt [] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap = jh0 := by
  jvm_prove

/-! ### Part 2: `SaveableCellState` (11 Programs) -/

theorem saveableCellState_init_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    let jh0 : Jvm.JvmHeap DmodExt :=
      { objects := #[.instance dmodSaveableCellStateCls [], dmodMetadataObj m] }
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 SaveableCellState_init_prog
        (dmodInitSt [(0, .heapRef 0), (1, cs), (2, .heapRef 1)] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (dmodSaveableObj cs (.heapRef 1)) ∧
      endSt.jvmHeap.get? 1 = some (dmodMetadataObj m) := by
  dsimp only
  jvm_prove

theorem saveableCellState_init_null_rejects (csId : Nat) (csLabel : String) (csH : UInt32) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    let jh0 : Jvm.JvmHeap DmodExt := { objects := #[.instance dmodSaveableCellStateCls []] }
    Jvm.runJvmRes dmodHooks 20 SaveableCellState_init_prog
      (dmodInitSt [(0, .heapRef 0), (1, .null), (2, .heapRef 1)] jh0) = none ∧
    Jvm.runJvmRes dmodHooks 20 SaveableCellState_init_prog
      (dmodInitSt [(0, .heapRef 0), (1, cs), (2, .null)] jh0) = none := by
  refine ⟨?_, ?_⟩ <;> rfl

theorem saveableCellState_getCellState_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 SaveableCellState_getCellState_prog
        (dmodInitSt [(0, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (cs, endSt) := by
  dsimp only
  jvm_prove

theorem saveableCellState_getCellStateMetadata_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 SaveableCellState_getCellStateMetadata_prog
        (dmodInitSt [(0, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (.heapRef 1, endSt) := by
  dsimp only
  jvm_prove

theorem saveableCellState_component1_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 SaveableCellState_component1_prog
        (dmodInitSt [(0, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (cs, endSt) := by
  dsimp only
  jvm_prove

theorem saveableCellState_component2_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 SaveableCellState_component2_prog
        (dmodInitSt [(0, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (.heapRef 1, endSt) := by
  dsimp only
  jvm_prove

theorem saveableCellState_copy_equiv
    (csId1 csId2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) (m1 m2 : DmodMetadata) :
    let cs1 : DmodVal := .ext (.cellState csId1 l1 h1)
    let cs2 : DmodVal := .ext (.cellState csId2 l2 h2)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 SaveableCellState_copy_prog
        (dmodInitSt [(0, .heapRef 0), (1, cs2), (2, .heapRef 2)]
          { objects := #[dmodSaveableObj cs1 (.heapRef 1), dmodMetadataObj m1, dmodMetadataObj m2] }) =
      some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (dmodSaveableObj cs2 (.heapRef 2)) := by
  dsimp only
  jvm_prove

theorem saveableCellState_copy_default_equiv
    (csId1 csId2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) (m1 m2 : DmodMetadata) (mask : UInt32) :
    let cs1 : DmodVal := .ext (.cellState csId1 l1 h1)
    let cs2 : DmodVal := .ext (.cellState csId2 l2 h2)
    let expCs : DmodVal := if (mask &&& 1) != 0 then cs1 else cs2
    let expMeta : DmodVal := if (mask &&& 2) != 0 then .heapRef 1 else .heapRef 2
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 30 SaveableCellState_copy_default_prog
        (dmodInitSt [(0, .heapRef 0), (1, cs2), (2, .heapRef 2), (3, .i32 mask), (4, .null)]
          { objects := #[dmodSaveableObj cs1 (.heapRef 1), dmodMetadataObj m1, dmodMetadataObj m2] }) =
      some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (dmodSaveableObj expCs expMeta) := by
  dsimp only
  let cs1 : DmodVal := .ext (.cellState csId1 l1 h1)
  let cs2 : DmodVal := .ext (.cellState csId2 l2 h2)
  let expCs : DmodVal := if (mask &&& 1) != 0 then cs1 else cs2
  let expMeta : DmodVal := if (mask &&& 2) != 0 then .heapRef 1 else .heapRef 2
  let jh0 : Jvm.JvmHeap DmodExt :=
    { objects := #[dmodSaveableObj cs1 (.heapRef 1), dmodMetadataObj m1, dmodMetadataObj m2] }
  let st0 := dmodInitSt [(0, .heapRef 0), (1, cs2), (2, .heapRef 2), (3, .i32 mask), (4, .null)] jh0
  let locs0 := st0.locals
  let locs1 := Jvm.setLocal locs0 1 expCs
  let locs2 := Jvm.setLocal locs1 2 expMeta
  let jh1 : Jvm.JvmHeap DmodExt :=
    { objects := #[dmodSaveableObj cs1 (.heapRef 1), dmodMetadataObj m1, dmodMetadataObj m2,
                   dmodSaveableObj expCs expMeta] }
  let endSt : DmodState := ⟨18, [.heapRef 3], locs2, jh1, ()⟩
  refine ⟨endSt, ?_, rfl⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 30 SaveableCellState_copy_default_prog
    st0 (.heapRef 3, endSt) rfl
  have hst0 : st0 = ⟨0, [], locs0, jh0, ()⟩ := rfl
  have hl0_0 : locs0 0 = .heapRef 0 := rfl
  have hl0_1 : locs0 1 = cs2 := rfl
  have hl0_2 : locs0 2 = .heapRef 2 := rfl
  have hl0_3 : locs0 3 = .i32 mask := rfl
  rw [hst0]
  conv =>
    lhs
    arg 5
    delta SaveableCellState_copy_default_prog
  apply dmod_step_default_field (by omega) hl0_3 hl0_0 rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f1 hf1
  rw [hl0_1]
  change Jvm.runJvmResFast dmodHooks f1 SaveableCellState_copy_default_prog 7 _
    ⟨7, [], locs1, jh0, ()⟩ = _
  apply dmod_step_default_field (mask := mask) (by omega) (by simp [locs1, Jvm.setLocal, hl0_3])
    (by simp [locs1, Jvm.setLocal, hl0_0]) rfl (by rfl) rfl (by simp) rfl rfl rfl
  intro f2 hf2
  rw [show locs1 2 = .heapRef 2 by simp [locs1, Jvm.setLocal, hl0_2]]
  change Jvm.runJvmResFast dmodHooks f2 SaveableCellState_copy_default_prog 14 _
    ⟨14, [], locs2, jh0, ()⟩ = _
  conv =>
    lhs
    arg 5
    dsimp only [SaveableCellState_copy_default_prog, List.drop]
  obtain ⟨fend, rfl⟩ : ∃ fend, f2 = fend + 5 := ⟨f2 - 5, by omega⟩
  rw [show fend + 5 = (fend + 1) + 1 + 1 + 1 + 1 by omega]
  rw [dmod_step_aload (v := .heapRef 0) (by simp [locs2, locs1, Jvm.setLocal, hl0_0])]
  rw [dmod_step_aload (v := expCs) (by simp [locs2, locs1, Jvm.setLocal])]
  rw [dmod_step_aload (v := expMeta) (by simp [locs2, Jvm.setLocal])]
  have hnnCs : expCs.isNull = false := by
    dsimp only [expCs, cs1, cs2]
    split <;> rfl
  have hnnMeta : expMeta.isNull = false := by
    dsimp only [expMeta]
    split <;> rfl
  have hinv : Jvm.stepInstr dmodHooks
      (.invokevirtual "com/alexvanyo/composelife/data/model/SaveableCellState" "copy"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)Lcom/alexvanyo/composelife/data/model/SaveableCellState;")
      ⟨14 + 1 + 1 + 1, [expMeta, expCs, .heapRef 0], locs2, jh0, ()⟩ =
      .inl (some ⟨18, [.heapRef 3], locs2, jh1, ()⟩) := by
    refine Eq.trans (b :=
      if expCs.isNull || expMeta.isNull then .inr none
      else
        let (addr, jh') := jh0.alloc (dmodSaveableObj expCs expMeta)
        .inl (some ⟨18, [.heapRef addr], locs2, jh', ()⟩)) rfl ?_
    rw [hnnCs, hnnMeta]
    rfl
  rw [dmod_step rfl hinv]
  rfl

theorem saveableCellState_toString_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    let expected : String :=
      "SaveableCellState(cellState=" ++ csLabel ++
        ", cellStateMetadata=" ++ dmodMetadataToString m ++ ")"
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 15 SaveableCellState_toString_prog
        (dmodInitSt [(0, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (.str expected, endSt) := by
  dsimp only
  let cs : DmodVal := .ext (.cellState csId csLabel csH)
  let expected : String :=
    "SaveableCellState(cellState=" ++ csLabel ++
      ", cellStateMetadata=" ++ dmodMetadataToString m ++ ")"
  let jh0 : Jvm.JvmHeap DmodExt :=
    { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }
  let st0 := dmodInitSt [(0, .heapRef 0)] jh0
  let endSt : DmodState := ⟨5, [.str expected], st0.locals, jh0, ()⟩
  refine ⟨endSt, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 15 SaveableCellState_toString_prog
    st0 (.str expected, endSt) rfl
  have hst0 : st0 = ⟨0, [], st0.locals, jh0, ()⟩ := rfl
  have h0 : st0.locals 0 = .heapRef 0 := rfl
  have hg : jh0.get? 0 = some (dmodSaveableObj cs (.heapRef 1)) := rfl
  have hmeta : jh0.get? 1 = some (dmodMetadataObj m) := rfl
  rw [hst0]
  conv =>
    lhs
    arg 5
    delta SaveableCellState_toString_prog
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  rw [dmod_step_aload h0, dmod_step_getfield hg (by rfl)]
  have hcat : Jvm.stepInstr dmodHooks
      (.invokedynamic "makeConcatWithConstants"
        "SaveableCellState(cellState=\x01, cellStateMetadata=\x01)"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)Ljava/lang/String;")
      ⟨0 + 1 + 1 + 1 + 1, [.heapRef 1, cs], st0.locals, jh0, ()⟩ =
      .inl (some ⟨5, [.str expected], st0.locals, jh0, ()⟩) := by
    unfold Jvm.stepInstr
    dsimp only [dmodHooks, cs, expected]
    rw [dmodEvalConcatSaveable jh0 csId csLabel csH m hmeta]
    rfl
  rw [dmod_step rfl hcat]
  rfl

theorem saveableCellState_hashCode_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 SaveableCellState_hashCode_prog
        (dmodInitSt [(0, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (.i32 (csH * 31 + dmodMetadataHashCode m), endSt) := by
  dsimp only
  let cs : DmodVal := .ext (.cellState csId csLabel csH)
  let jh0 : Jvm.JvmHeap DmodExt :=
    { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }
  let st0 := dmodInitSt [(0, .heapRef 0)] jh0
  let l1 := Jvm.setLocal st0.locals 1 (.i32 csH)
  let l2 := Jvm.setLocal l1 1 (.i32 (csH * 31 + dmodMetadataHashCode m))
  let endSt : DmodState := ⟨13, [.i32 (csH * 31 + dmodMetadataHashCode m)], l2, jh0, ()⟩
  refine ⟨endSt, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 20 SaveableCellState_hashCode_prog
    st0 (.i32 (csH * 31 + dmodMetadataHashCode m), endSt) rfl
  have hst0 : st0 = ⟨0, [], st0.locals, jh0, ()⟩ := rfl
  have h0 : st0.locals 0 = .heapRef 0 := rfl
  have hl1_0 : l1 0 = .heapRef 0 := by simp [l1, Jvm.setLocal, h0]
  have hl1_1 : l1 1 = .i32 csH := by simp [l1, Jvm.setLocal]
  have hl2_1 : l2 1 = .i32 (csH * 31 + dmodMetadataHashCode m) := by simp [l2, Jvm.setLocal]
  have hg : jh0.get? 0 = some (dmodSaveableObj cs (.heapRef 1)) := rfl
  have hmeta : jh0.get? 1 = some (dmodMetadataObj m) := rfl
  rw [hst0]
  conv =>
    lhs
    arg 5
    delta SaveableCellState_hashCode_prog
  rw [dmod_step_aload h0, dmod_step_getfield hg (v := cs) rfl, dmod_step_cellState_hashCode,
      dmod_step_istore, dmod_step_iload hl1_1, dmod_step_iconst, dmod_step_imul,
      dmod_step_aload hl1_0, dmod_step_getfield hg (v := .heapRef 1) rfl]
  have hmhash : Jvm.stepInstr dmodHooks
      (.invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "hashCode" "()I")
      ⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, [.heapRef 1, .i32 (csH * 31)], l1, jh0, ()⟩ =
      .inl (some ⟨10, [.i32 (dmodMetadataHashCode m), .i32 (csH * 31)], l1, jh0, ()⟩) := by
    refine Eq.trans (b :=
      match dmodReadMetadata? jh0 1 with
      | some m' => .inl (some ⟨10, [.i32 (dmodMetadataHashCode m'), .i32 (csH * 31)], l1, jh0, ()⟩)
      | none => .inr none) rfl ?_
    rw [dmodReadMetadata?_obj jh0 1 m hmeta]
  rw [dmod_step rfl hmhash, dmod_step_iadd, dmod_step_istore,
      dmod_step_iload hl2_1, dmod_step_ireturn]

theorem saveableCellState_equals_self_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 20 SaveableCellState_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .heapRef 0)]
          { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }) =
      some (.i32 1, endSt) := by
  dsimp only
  jvm_prove

theorem saveableCellState_equals_nonInstance_equiv
    (csId : Nat) (csLabel : String) (csH : UInt32) (m : DmodMetadata) (tag : Nat) :
    let cs : DmodVal := .ext (.cellState csId csLabel csH)
    let jh0 : Jvm.JvmHeap DmodExt :=
      { objects := #[dmodSaveableObj cs (.heapRef 1), dmodMetadataObj m] }
    (∃ endSt, Jvm.runJvmRes dmodHooks 20 SaveableCellState_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dmodHooks 20 SaveableCellState_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes dmodHooks 20 SaveableCellState_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .ext (.otherObj tag))] jh0) = some (.i32 0, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

private theorem dmodStep_areEqual_meta (jh : Jvm.JvmHeap DmodExt) (m1 m2 : DmodMetadata)
    (hm1 : jh.get? 2 = some (dmodMetadataObj m1))
    (hm2 : jh.get? 3 = some (dmodMetadataObj m2))
    (pc : Nat) (rest : List DmodVal) (locs : Nat → DmodVal) :
    Jvm.stepInstr dmodHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .heapRef 3 :: .heapRef 2 :: rest, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, .bool (m1 == m2) :: rest, locs, jh, ()⟩) := by
  have heqMod : (Jvm.JvmVal.heapRef 2 : DmodVal).equalsModeled jh (fun e => dmodHooks.beqExt e e) = false := by
    simp [Jvm.JvmVal.equalsModeled, hm1, dmodMetadataObj]
  refine Eq.trans (b :=
      if (Jvm.JvmVal.heapRef 2 : DmodVal).equalsModeled jh (fun e => dmodHooks.beqExt e e) &&
          (Jvm.JvmVal.heapRef 3 : DmodVal).equalsModeled jh (fun e => dmodHooks.beqExt e e) then
        .inl (some ⟨pc + 1, .bool (Jvm.JvmVal.beqVal dmodHooks.beqExt (.heapRef 2) (.heapRef 3)) :: rest, locs, jh, ()⟩)
      else
        dmodStepInvokeStatic ⟨pc, .heapRef 3 :: .heapRef 2 :: rest, locs, jh, ()⟩
          "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl ?_
  rw [heqMod]
  refine Eq.trans (b :=
      match dmodReadMetadata? jh 2, dmodReadMetadata? jh 3 with
      | some m1', some m2' => .inl (some ⟨pc + 1, .bool (m1' == m2') :: rest, locs, jh, ()⟩)
      | _, _ => .inr none) rfl ?_
  rw [dmodReadMetadata?_obj jh 2 m1 hm1, dmodReadMetadata?_obj jh 3 m2 hm2]

theorem saveableCellState_equals_equiv
    (csId1 csId2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) (m1 m2 : DmodMetadata) :
    let cs1 := DmodExt.cellState csId1 l1 h1
    let cs2 := DmodExt.cellState csId2 l2 h2
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 40 SaveableCellState_equals_prog
        (dmodInitSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[dmodSaveableObj (.ext cs1) (.heapRef 2),
                         dmodSaveableObj (.ext cs2) (.heapRef 3),
                         dmodMetadataObj m1,
                         dmodMetadataObj m2] }) =
      some (.i32 (if (cs1 == cs2) && (m1 == m2) then 1 else 0), endSt) := by
  dsimp only
  let cs1 := DmodExt.cellState csId1 l1 h1
  let cs2 := DmodExt.cellState csId2 l2 h2
  let jh0 : Jvm.JvmHeap DmodExt :=
    { objects := #[dmodSaveableObj (.ext cs1) (.heapRef 2),
                   dmodSaveableObj (.ext cs2) (.heapRef 3),
                   dmodMetadataObj m1,
                   dmodMetadataObj m2] }
  let st0 := dmodInitSt [(0, .heapRef 0), (1, .heapRef 1)] jh0
  let locs2 := Jvm.setLocal st0.locals 2 (.heapRef 1)
  have hst0 : st0 = ⟨0, [], st0.locals, jh0, ()⟩ := rfl
  have hl0_0 : st0.locals 0 = .heapRef 0 := rfl
  have hl0_1 : st0.locals 1 = .heapRef 1 := rfl
  have hl2_0 : locs2 0 = .heapRef 0 := by simp [locs2, Jvm.setLocal, hl0_0]
  have hl2_2 : locs2 2 = .heapRef 1 := by simp [locs2, Jvm.setLocal]
  have hg0 : jh0.get? 0 = some (dmodSaveableObj (.ext cs1) (.heapRef 2)) := rfl
  have hg1 : jh0.get? 1 = some (dmodSaveableObj (.ext cs2) (.heapRef 3)) := rfl
  have hm1 : jh0.get? 2 = some (dmodMetadataObj m1) := rfl
  have hm2 : jh0.get? 3 = some (dmodMetadataObj m2) := rfl
  let endSt : DmodState :=
    if !(cs1 == cs2) then ⟨20, [.i32 0], locs2, jh0, ()⟩
    else if !(m1 == m2) then ⟨28, [.i32 0], locs2, jh0, ()⟩
    else ⟨30, [.i32 1], locs2, jh0, ()⟩
  refine ⟨endSt, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dmodHooks 40 SaveableCellState_equals_prog st0 _ rfl
  have hpre :
      Jvm.runJvmResFast dmodHooks 40 SaveableCellState_equals_prog 0
        SaveableCellState_equals_prog st0 =
      Jvm.runJvmResFast dmodHooks 31 SaveableCellState_equals_prog 13
        (SaveableCellState_equals_prog.drop 13) ⟨13, [], locs2, jh0, ()⟩ := by
    rw [hst0]
    conv =>
      lhs
      arg 5
      delta SaveableCellState_equals_prog
    rw [dmod_step_aload hl0_0, dmod_step_aload hl0_1, dmod_step_if_acmpne_heapRef (by omega)]
    conv =>
      lhs
      arg 5
      dsimp only [SaveableCellState_equals_prog, List.drop]
    rw [dmod_step_aload hl0_1, dmod_step_instanceof_exact hg1]
    rw [Jvm.runJvmResFast_ifne_branch dmodHooks rfl]
    conv =>
      lhs
      arg 5
      dsimp only [SaveableCellState_equals_prog, List.drop]
    rw [dmod_step_aload hl0_1, dmod_step_checkcast_exact hg1, dmod_step_astore]
    rfl
  rw [hpre]
  conv =>
    lhs
    arg 5
    dsimp only [SaveableCellState_equals_prog, List.drop]
  -- Field 1: cellState (pc 13..21)
  rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := .ext cs1) rfl,
      dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := .ext cs2) rfl]
  rw [dmod_step rfl (Jvm.stepInstr_areEqual dmodHooks (dmodExt_equalsModeled _ _) (dmodExt_equalsModeled _ _))]
  rw [dmodExt_beqVal]
  cases hcs : (cs1 == cs2)
  · simp only [endSt, hcs, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [dmod_ifne_bool_false, dmod_step_iconst, dmod_step_ireturn]
  · simp only [endSt, hcs, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [dmod_ifne_bool_true]
    conv =>
      lhs
      arg 5
      dsimp only [SaveableCellState_equals_prog, List.drop]
    -- Field 2: cellStateMetadata (pc 21..31)
    rw [dmod_step_aload hl2_0, dmod_step_getfield hg0 (v := .heapRef 2) rfl,
        dmod_step_aload hl2_2, dmod_step_getfield hg1 (v := .heapRef 3) rfl]
    rw [dmod_step rfl (dmodStep_areEqual_meta jh0 m1 m2 hm1 hm2 _ _ _)]
    cases hm : (m1 == m2)
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [dmod_ifne_bool_false, dmod_step_iconst, dmod_step_ireturn]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [dmod_ifne_bool_true]
      conv =>
        lhs
        arg 5
        dsimp only [SaveableCellState_equals_prog, List.drop]
      rw [dmod_step_iconst, dmod_step_ireturn]

theorem saveableCellState_clinit_equiv (stable : UInt32) :
    let jh0 : Jvm.JvmHeap DmodExt :=
      { statics := [(dmodCellStateMetadataCls, "$stable", .i32 stable)] }
    ∃ endSt,
      Jvm.runJvmRes dmodHooks 10 SaveableCellState_clinit_prog (dmodInitSt [] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? dmodSaveableCellStateCls "$stable" = some (.i32 stable) := by
  dsimp only
  jvm_prove

end UiApp.KotlinJvmVerification
