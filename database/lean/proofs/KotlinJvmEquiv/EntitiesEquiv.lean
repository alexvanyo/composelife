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
import JvmSemantics
import ComposeLife.Database.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.IdsAndAdapters

/-!
# JVM Bytecode Equivalence Proofs for `:database` SQLDelight Entities

Formally verifies all 44 methods of the compiled SQLDelight entity classes:
- `com.alexvanyo.composelife.database.CellState` (26 methods: `<init>`, synthetic `<init>`,
  `<clinit>`, 9 getters, 9 `componentN`, `copy-xcc4QpY`, `copy-xcc4QpY$default`, `toString`,
  `hashCode`, `equals`)
- `com.alexvanyo.composelife.database.PatternCollection` (18 methods: `<init>`, synthetic `<init>`,
  `<clinit>`, 5 getters, 5 `componentN`, `copy-m5ZYQgA`, `copy-m5ZYQgA$default`, `toString`,
  `hashCode`, `equals`)
and discharges `ComposeLife.Database.Contract.CellStateEntityContract` and
`ComposeLife.Database.Contract.PatternCollectionEntityContract`.
-/

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode
open Database.Model
open ComposeLife.Database.Contract

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero dbBaseHooks := ⟨rfl⟩

/-- Encoding of `Option String` as a JVM value (`.null` or `.str s`). -/
def optStrToDbVal : Option String → DbVal
  | none => .null
  | some s => .str s

/-- Encoding of `Option String` (ISO-8601 instant) as a JVM value. -/
def optInstantToDbVal : Option String → DbVal
  | none => .null
  | some iso => .ext (.instant iso)

/-- Predicate stating that a JVM value represents `Option PatternCollectionIdModel` on `jh`. -/
def optPcIdMatchesHeap (jh : Jvm.JvmHeap DbExt) (v : DbVal) : Option PatternCollectionIdModel → Prop
  | none => v = .null
  | some pcId =>
    ∃ addr, v = .heapRef addr ∧
      jh.get? addr = some (.instance clsPatternCollectionId [("value", .i64 pcId.value)])

/-- Allocates an optional boxed `PatternCollectionId` on the JVM heap. -/
def allocOptPcId (o : Option PatternCollectionIdModel) (jh : Jvm.JvmHeap DbExt) :
    DbVal × Jvm.JvmHeap DbExt :=
  match o with
  | none => (.null, jh)
  | some pcId =>
    let (addr, jh') := jh.alloc (.instance clsPatternCollectionId [("value", .i64 pcId.value)])
    (.heapRef addr, jh')

/-- Allocates a `CellState` heap instance matching `row : CellStateRow`. -/
def mkCellStateHeap (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) :
    Nat × Jvm.JvmHeap DbExt :=
  let (pcVal, jh1) := allocOptPcId row.patternCollectionId jh
  jh1.alloc (.instance clsCellState
    [("patternCollectionId", pcVal),
     ("wasAutosaved", .i32 (if row.wasAutosaved then 1 else 0)),
     ("generation", .i64 row.generation),
     ("serializedCellStateFile", optStrToDbVal row.serializedCellStateFile),
     ("serializedCellState", optStrToDbVal row.serializedCellState),
     ("formatExtension", optStrToDbVal row.formatExtension),
     ("description", optStrToDbVal row.description),
     ("name", optStrToDbVal row.name),
     ("id", .i64 row.id.value)])

/-- Allocates a `PatternCollection` heap instance matching `row : PatternCollectionRow`. -/
def mkPatternCollectionHeap (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) :
    Nat × Jvm.JvmHeap DbExt :=
  jh.alloc (.instance clsPatternCollection
    [("synchronizationFailureMessage", optStrToDbVal row.syncFailureMessage),
     ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal row.lastUnsuccessfulSync),
     ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal row.lastSuccessfulSync),
     ("sourceUrl", .str row.sourceUrl),
     ("id", .i64 row.id.value)])

/-- Layer-1 `invokespecial` dispatcher delegating primary entity `<init>` calls to lifted bytecode. -/
def entityLayer1StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellState" =>
    match method, desc, st.stack with
    | "<init>",
        "(JLjava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)V",
        pcId :: auto :: gen :: serFile :: ser :: ext :: descStr :: name :: idVal :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 45 CellState_init_prog
          (initDbJvmState
            [(0, self), (1, idVal), (3, name), (4, descStr), (5, ext),
             (6, ser), (7, serFile), (8, gen), (10, auto), (11, pcId)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollection" =>
    match method, desc, st.stack with
    | "<init>",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)V",
        msg :: errTs :: okTs :: url :: idVal :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 35 PatternCollection_init_prog
          (initDbJvmState
            [(0, self), (1, idVal), (3, url), (4, okTs), (5, errTs), (6, msg)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => dbBaseHooks.stepInvokeSpecial st cls method desc

def entityLayer1Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { dbBaseHooks with stepInvokeSpecial := entityLayer1StepInvokeSpecial }

/-- Layer-2 `invokespecial` dispatcher delegating synthetic `(..., DefaultConstructorMarker)V`
constructors to their lifted bytecode. -/
def entityLayer2StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellState" =>
    match method, desc, st.stack with
    | "<init>",
        "(JLjava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: pcId :: auto :: gen :: serFile :: ser :: ext :: descStr :: name :: idVal :: self :: rest =>
      match Jvm.runJvmRes entityLayer1Hooks 25 CellState_init_1_prog
          (initDbJvmState
            [(0, self), (1, idVal), (3, name), (4, descStr), (5, ext),
             (6, ser), (7, serFile), (8, gen), (10, auto), (11, pcId), (12, marker)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => entityLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollection" =>
    match method, desc, st.stack with
    | "<init>",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: msg :: errTs :: okTs :: url :: idVal :: self :: rest =>
      match Jvm.runJvmRes entityLayer1Hooks 20 PatternCollection_init_1_prog
          (initDbJvmState
            [(0, self), (1, idVal), (3, url), (4, okTs), (5, errTs), (6, msg), (7, marker)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => entityLayer1StepInvokeSpecial st cls method desc
  | _ => entityLayer1StepInvokeSpecial st cls method desc

def entityLayer2Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { entityLayer1Hooks with stepInvokeSpecial := entityLayer2StepInvokeSpecial }

/-- Layer-3 `invokevirtual` dispatcher delegating `copy` calls from `copy$default` to lifted bytecode. -/
def entityLayer3StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellState" =>
    match method, desc, st.stack with
    | "copy-xcc4QpY",
        "(JLjava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Lcom/alexvanyo/composelife/database/CellState;",
        pcId :: auto :: gen :: serFile :: ser :: ext :: descStr :: name :: idVal :: self :: rest =>
      match Jvm.runJvmRes entityLayer2Hooks 25 CellState_copy_prog
          (initDbJvmState
            [(0, self), (1, idVal), (3, name), (4, descStr), (5, ext),
             (6, ser), (7, serFile), (8, gen), (10, auto), (11, pcId)]
            st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dbBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollection" =>
    match method, desc, st.stack with
    | "copy-m5ZYQgA",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)Lcom/alexvanyo/composelife/database/PatternCollection;",
        msg :: errTs :: okTs :: url :: idVal :: self :: rest =>
      match Jvm.runJvmRes entityLayer2Hooks 25 PatternCollection_copy_prog
          (initDbJvmState
            [(0, self), (1, idVal), (3, url), (4, okTs), (5, errTs), (6, msg)]
            st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dbBaseHooks.stepInvokeVirtual st cls method desc
  | _ => dbBaseHooks.stepInvokeVirtual st cls method desc

def entityLayer3Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { entityLayer2Hooks with stepInvokeVirtual := entityLayer3StepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero entityLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero entityLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero entityLayer3Hooks := ⟨rfl⟩

-- ============================================================================
-- Small Stepper & Heap Helpers
-- ============================================================================

private theorem runJvmRes_step_nb {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : DbState} {instr : JvmInstr}
    (hf : prog[st.pc]? = some instr)
    (hnb : Jvm.isBranchInstr instr = false)
    (hs : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hf hnb, hs]

private theorem runJvmRes_ret_nb {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : DbState} {instr : JvmInstr} {v : DbVal}
    (hf : prog[st.pc]? = some instr)
    (hnb : Jvm.isBranchInstr instr = false)
    (hs : Jvm.stepInstr hooks instr st = .inr (some v)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = some (v, st) := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hf hnb, hs]

local macro "step_nb" : tactic =>
  `(tactic| (rw [runJvmRes_step_nb (by rfl) rfl (by rfl)]; dsimp only))

private theorem step_aload {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel pc idx : Nat} {prog : List JvmInstr}
    {stack : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap} {v : DbVal}
    (hf : prog[pc]? = some (.aload idx)) (hv : locs idx = v) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stack, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨pc + 1, v :: stack, locs, jh, hp⟩ :=
  runJvmRes_step_nb hf rfl (by unfold Jvm.stepInstr; dsimp only; rw [hv])

private theorem step_lload {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel pc idx : Nat} {prog : List JvmInstr}
    {stack : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap} {v : DbVal}
    (hf : prog[pc]? = some (.lload idx)) (hv : locs idx = v) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stack, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨pc + 1, v :: stack, locs, jh, hp⟩ :=
  runJvmRes_step_nb hf rfl (by unfold Jvm.stepInstr; dsimp only; rw [hv])

private theorem step_iload {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel pc idx : Nat} {prog : List JvmInstr}
    {stack : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap} {v : DbVal}
    (hf : prog[pc]? = some (.iload idx)) (hv : locs idx = v) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stack, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨pc + 1, v :: stack, locs, jh, hp⟩ :=
  runJvmRes_step_nb hf rfl (by unfold Jvm.stepInstr; dsimp only; rw [hv])

private def foldCharsAppend (cs : List Char) (tail : String) : String :=
  match cs with
  | [] => tail
  | c :: rest => String.singleton c ++ foldCharsAppend rest tail

private def foldCharsOpt (cs : List Char) (tail : Option String) : Option String :=
  match cs with
  | [] => tail
  | c :: rest =>
    match foldCharsOpt rest tail with
    | some s => some (String.singleton c ++ s)
    | none => none

private theorem foldCharsAppend_eq (cs : List Char) (tail : String) :
    foldCharsAppend cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [foldCharsAppend]
  | cons c cs ih =>
    simp only [foldCharsAppend, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [String.toList_append]

private theorem foldCharsOpt_some (cs : List Char) (tail : String) :
    foldCharsOpt cs (some tail) = some (foldCharsAppend cs tail) := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [foldCharsOpt, foldCharsAppend, ih]

private theorem runJvmRes_ifeq {hooks : Jvm.JvmHooks DbExt DbHeap} [Jvm.HasDefaultIsZero hooks]
    {fuel target : Nat} {prog : List JvmInstr} {pc : Nat} {x : UInt32} {rest : List DbVal}
    {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hf : prog[pc]? = some (.ifeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 x :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog
        ⟨if x == 0 then target else pc + 1, rest, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  dsimp only
  have hz : hooks.isZero? (.i32 x) = some (x == 0) := by
    rw [Jvm.HasDefaultIsZero.isZero?_eq]; rfl
  rw [hz]
  cases x == 0 <;> rfl

private theorem runJvmRes_ifne_i32 {hooks : Jvm.JvmHooks DbExt DbHeap} [Jvm.HasDefaultIsZero hooks]
    {fuel target : Nat} {prog : List JvmInstr} {pc : Nat} {x : UInt32} {rest : List DbVal}
    {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hf : prog[pc]? = some (.ifne target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 x :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog
        ⟨if x == 0 then pc + 1 else target, rest, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  dsimp only
  have hz : hooks.isZero? (.i32 x) = some (x == 0) := by
    rw [Jvm.HasDefaultIsZero.isZero?_eq]; rfl
  rw [hz]
  cases x == 0 <;> rfl

private theorem runJvmRes_ifne_bool {hooks : Jvm.JvmHooks DbExt DbHeap} [Jvm.HasDefaultIsZero hooks]
    {fuel target : Nat} {prog : List JvmInstr} {pc : Nat} {b : Bool} {rest : List DbVal}
    {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hf : prog[pc]? = some (.ifne target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .bool b :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog
        ⟨if b then target else pc + 1, rest, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  dsimp only
  have hz : hooks.isZero? (.bool b) = some (!b) := by
    rw [Jvm.HasDefaultIsZero.isZero?_eq]; cases b <;> rfl
  rw [hz]
  cases b <;> rfl

private theorem runJvmRes_ifnonnull {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel target : Nat} {prog : List JvmInstr} {pc : Nat} {v : DbVal} {rest : List DbVal}
    {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hf : prog[pc]? = some (.ifnonnull target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog
        ⟨if v.isNull then pc + 1 else target, rest, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  dsimp only
  cases v.isNull <;> rfl

private theorem runJvmRes_goto {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel target : Nat} {prog : List JvmInstr} {st : DbState}
    (hf : prog[st.pc]? = some (.goto target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
      Jvm.runJvmRes hooks fuel prog { st with pc := target } := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  rfl

private theorem runJvmRes_if_acmpne_heapRef {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel target : Nat} {prog : List JvmInstr} {pc a b : Nat} {rest : List DbVal}
    {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hf : prog[pc]? = some (.if_acmpne target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .heapRef b :: .heapRef a :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog
        ⟨if a == b then pc + 1 else target, rest, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  dsimp only [Jvm.JvmVal.refEq?]
  cases a == b <;> rfl

private theorem runJvmRes_if_icmpeq {hooks : Jvm.JvmHooks DbExt DbHeap}
    {fuel target : Nat} {prog : List JvmInstr} {pc : Nat} {a b : UInt32} {rest : List DbVal}
    {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hf : prog[pc]? = some (.if_icmpeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 b :: .i32 a :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog
        ⟨if a == b then target else pc + 1, rest, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  dsimp only
  rw [hf]
  dsimp only [Jvm.JvmVal.asI32?]
  cases a == b <;> rfl

private theorem jh_get_alloc_self {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext) :
    (jh.alloc obj).2.get? (jh.alloc obj).1 = some obj := by
  simp [Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]

private theorem jh_get_alloc_ne {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext)
    {addr : Nat} (h : addr < jh.objects.size) :
    (jh.alloc obj).2.get? addr = jh.get? addr := by
  simp [Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, Array.getElem?_push, h, Nat.ne_of_lt h]

private theorem allocOptPcId_size_le (o : Option PatternCollectionIdModel) (jh : Jvm.JvmHeap DbExt) :
    jh.objects.size ≤ (allocOptPcId o jh).2.objects.size := by
  cases o with
  | none => exact Nat.le_refl _
  | some pcId => simp [allocOptPcId, Jvm.JvmHeap.alloc]

private theorem allocOptPcId_preserve {o : Option PatternCollectionIdModel} {jh : Jvm.JvmHeap DbExt}
    {addr : Nat} (h : addr < jh.objects.size) :
    (allocOptPcId o jh).2.get? addr = jh.get? addr := by
  cases o with
  | none => rfl
  | some pcId => exact jh_get_alloc_ne jh _ h

private theorem mkCellStateHeap_get (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) :
    (mkCellStateHeap row jh).2.get? (mkCellStateHeap row jh).1 =
      some (.instance clsCellState
        [("patternCollectionId", (allocOptPcId row.patternCollectionId jh).1),
         ("wasAutosaved", .i32 (if row.wasAutosaved then 1 else 0)),
         ("generation", .i64 row.generation),
         ("serializedCellStateFile", optStrToDbVal row.serializedCellStateFile),
         ("serializedCellState", optStrToDbVal row.serializedCellState),
         ("formatExtension", optStrToDbVal row.formatExtension),
         ("description", optStrToDbVal row.description),
         ("name", optStrToDbVal row.name),
         ("id", .i64 row.id.value)]) := by
  simp only [mkCellStateHeap, jh_get_alloc_self]

private theorem mkCellStateHeap_pcId_preserved (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) :
    optPcIdMatchesHeap (mkCellStateHeap row jh).2 (allocOptPcId row.patternCollectionId jh).1 row.patternCollectionId := by
  cases h : row.patternCollectionId with
  | none =>
    simp [allocOptPcId, optPcIdMatchesHeap]
  | some pcId =>
    simp only [allocOptPcId, mkCellStateHeap, h, optPcIdMatchesHeap]
    refine ⟨jh.objects.size, rfl, ?_⟩
    rw [jh_get_alloc_ne _ _ (by simp [Jvm.JvmHeap.alloc])]
    exact jh_get_alloc_self jh _

private theorem mkCellStateHeap_dbValToOptPcId (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) :
    dbValToOptPcId? (mkCellStateHeap row jh).2 (allocOptPcId row.patternCollectionId jh).1 =
      some (row.patternCollectionId.map (·.value)) := by
  cases h : row.patternCollectionId with
  | none => rfl
  | some pcId =>
    have hmatch := mkCellStateHeap_pcId_preserved row jh
    rw [h] at hmatch
    obtain ⟨addr, hEq, hGet⟩ := hmatch
    simp only [allocOptPcId] at hEq ⊢
    cases hEq
    simp only [dbValToOptPcId?, Jvm.JvmHeap.alloc] at hGet ⊢
    rw [hGet]
    rfl

private theorem mkCellStateHeap_addr_lt (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) :
    (mkCellStateHeap row jh).1 < (mkCellStateHeap row jh).2.objects.size := by
  simp [mkCellStateHeap, Jvm.JvmHeap.alloc]

private theorem mkCellStateHeap_preserve {row : CellStateRow} {jh : Jvm.JvmHeap DbExt}
    {addr : Nat} (h : addr < jh.objects.size) :
    (mkCellStateHeap row jh).2.get? addr = jh.get? addr := by
  simp only [mkCellStateHeap]
  rw [jh_get_alloc_ne _ _ (Nat.lt_of_lt_of_le h (allocOptPcId_size_le _ _))]
  exact allocOptPcId_preserve h

private theorem mkPatternCollectionHeap_get (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) :
    (mkPatternCollectionHeap row jh).2.get? (mkPatternCollectionHeap row jh).1 =
      some (.instance clsPatternCollection
        [("synchronizationFailureMessage", optStrToDbVal row.syncFailureMessage),
         ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal row.lastUnsuccessfulSync),
         ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal row.lastSuccessfulSync),
         ("sourceUrl", .str row.sourceUrl),
         ("id", .i64 row.id.value)]) := by
  simp only [mkPatternCollectionHeap, jh_get_alloc_self]

private theorem mkPatternCollectionHeap_addr_lt (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) :
    (mkPatternCollectionHeap row jh).1 < (mkPatternCollectionHeap row jh).2.objects.size := by
  simp [mkPatternCollectionHeap, Jvm.JvmHeap.alloc]

private theorem mkPatternCollectionHeap_preserve {row : PatternCollectionRow} {jh : Jvm.JvmHeap DbExt}
    {addr : Nat} (h : addr < jh.objects.size) :
    (mkPatternCollectionHeap row jh).2.get? addr = jh.get? addr := by
  exact jh_get_alloc_ne jh _ h

private theorem formatConcatArg_optStr (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) (o : Option String) :
    Jvm.formatConcatArg (dbBaseHooks.formatConcatArgExt jh hp) 'L' (optStrToDbVal o) =
      some (match o with | none => "null" | some s => s) := by
  cases o <;> rfl

private theorem formatConcatArg_optInstant (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) (o : Option String) :
    Jvm.formatConcatArg (dbBaseHooks.formatConcatArgExt jh hp) 'L' (optInstantToDbVal o) =
      some (match o with | none => "null" | some iso => hp.formatInstant iso) := by
  cases o <;> rfl

private theorem equalsModeled_of_dbValToOptPcId_some {jh : Jvm.JvmHeap DbExt} {v : DbVal} {x : UInt64}
    (h : dbValToOptPcId? jh v = some (some x)) :
    v.equalsModeled jh (fun e => dbBaseHooks.beqExt e e) = false := by
  cases v with
  | heapRef addr =>
    simp only [dbValToOptPcId?] at h
    cases hget : jh.get? addr with
    | none => simp [hget] at h
    | some obj =>
      cases obj with
      | «instance» cls fields => simp [Jvm.JvmVal.equalsModeled, hget]
      | _ => simp [hget] at h
  | _ => simp [dbValToOptPcId?] at h

private theorem formatConcatArg_optPcId (jh : Jvm.JvmHeap DbExt) (hp : DbHeap)
    (v : DbVal) (o : Option PatternCollectionIdModel) :
    optPcIdMatchesHeap jh v o →
    Jvm.formatConcatArg (dbBaseHooks.formatConcatArgExt jh hp) 'L' v =
      some (match o with
        | none => "null"
        | some pcId => "PatternCollectionId(value=" ++ Jvm.i64ToDecimalString pcId.value ++ ")") := by
  intro hm
  cases o with
  | none =>
    subst hm
    rfl
  | some pcId =>
    obtain ⟨addr, rfl, hGet⟩ := hm
    unfold Jvm.formatConcatArg
    dsimp only [dbBaseHooks, dbFormatConcatArgExt]
    rw [hGet]
    rfl

private theorem updateInstanceField_append_last
    (xs : List (Jvm.HeapObj DbExt)) (obj : Jvm.HeapObj DbExt) (cls field desc : String) (v : DbVal) :
    Jvm.updateInstanceFieldInList dbBaseHooks.isSubtypeOf cls field
      (Jvm.narrowForFieldDesc desc v) (xs ++ [obj]) xs.length =
    match obj with
    | .instance objCls fields =>
      if objCls == cls || dbBaseHooks.isSubtypeOf objCls cls then
        .updated (xs ++ [.instance objCls ((field, Jvm.narrowForFieldDesc desc v) ::
          fields.filter (fun (f, _) => f != field))])
      else .wrongOwner
    | _ => .fallback := by
  induction xs with
  | nil => cases obj <;> rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons, Jvm.updateInstanceFieldInList, ih]
    cases obj with
    | «instance» objCls fields =>
      by_cases hc : (objCls == cls || dbBaseHooks.isSubtypeOf objCls cls) = true
      · simp [hc]
      · simp [hc]
    | _ => rfl

private theorem step_putfield_last
    {pc : Nat} {xs : List (Jvm.HeapObj DbExt)} {statics : List (String × String × DbVal)}
    {cls field desc : String} {fields : List (String × DbVal)} {v : DbVal}
    {rest : List DbVal} {locs : Nat → DbVal} {hp : DbHeap} :
    Jvm.stepInstr dbBaseHooks (.putfield cls field desc)
      ⟨pc, v :: .heapRef xs.length :: rest, locs, ⟨⟨xs ++ [.instance cls fields]⟩, statics⟩, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        ⟨⟨xs ++ [.instance cls ((field, Jvm.narrowForFieldDesc desc v) ::
          fields.filter (fun (f, _) => f != field))]⟩, statics⟩, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [updateInstanceField_append_last]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]

-- ============================================================================
-- 1. CellState (26 methods)
-- ============================================================================

theorem cellState_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 CellState_clinit_prog (initDbJvmState [] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem cellState_init_equiv
    (idVal gen : UInt64) (name desc ext ser serFile : Option String)
    (wasAutosaved : Bool) (pcVal : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let (addr, jh0) := jh.alloc (.instance clsCellState [])
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 45 CellState_init_prog
        (initDbJvmState
          [(0, .heapRef addr), (1, .i64 idVal),
           (3, optStrToDbVal name), (4, optStrToDbVal desc),
           (5, optStrToDbVal ext), (6, optStrToDbVal ser),
           (7, optStrToDbVal serFile), (8, .i64 gen),
           (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? addr = some (.instance clsCellState
        [("patternCollectionId", pcVal),
         ("wasAutosaved", .i32 (if wasAutosaved then 1 else 0)),
         ("generation", .i64 gen),
         ("serializedCellStateFile", optStrToDbVal serFile),
         ("serializedCellState", optStrToDbVal ser),
         ("formatExtension", optStrToDbVal ext),
         ("description", optStrToDbVal desc),
         ("name", optStrToDbVal name),
         ("id", .i64 idVal)]) := by
  rcases jh with ⟨⟨xs⟩, statics⟩
  have hsize : ({ toList := xs } : Array (Jvm.HeapObj DbExt)).size = xs.length := rfl
  have hpush : ({ toList := xs } : Array (Jvm.HeapObj DbExt)).push (.instance clsCellState []) =
      { toList := xs ++ [.instance clsCellState []] } := by simp
  dsimp only [Jvm.JvmHeap.alloc]
  rw [hsize, hpush]
  have hget0 : (⟨⟨xs ++ [.instance clsCellState []]⟩, statics⟩ : Jvm.JvmHeap DbExt).get? xs.length =
      some (.instance clsCellState []) := by
    simp [Jvm.JvmHeap.get?]
  have hnarrowZ : Jvm.narrowForFieldDesc (Ext := DbExt) "Z" (.i32 (if wasAutosaved then 1 else 0)) =
      .i32 (if wasAutosaved then 1 else 0) := by
    cases wasAutosaved <;> rfl
  let locs0 := (initDbJvmState
    [(0, .heapRef xs.length), (1, .i64 idVal),
     (3, optStrToDbVal name), (4, optStrToDbVal desc),
     (5, optStrToDbVal ext), (6, optStrToDbVal ser),
     (7, optStrToDbVal serFile), (8, .i64 gen),
     (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal)]
    hp ⟨⟨xs ++ [.instance clsCellState []]⟩, statics⟩).locals
  -- Step through aload 0; invokespecial Object.<init>; 9x (aload 0; load arg; putfield); vreturn
  refine ⟨⟨29, [], locs0,
    ⟨⟨xs ++ [.instance clsCellState
      [("patternCollectionId", pcVal),
       ("wasAutosaved", .i32 (if wasAutosaved then 1 else 0)),
       ("generation", .i64 gen),
       ("serializedCellStateFile", optStrToDbVal serFile),
       ("serializedCellState", optStrToDbVal ser),
       ("formatExtension", optStrToDbVal ext),
       ("description", optStrToDbVal desc),
       ("name", optStrToDbVal name),
       ("id", .i64 idVal)]]⟩, statics⟩, hp⟩, ?_, by simp [Jvm.JvmHeap.get?]⟩
  have hl0 : locs0 0 = .heapRef xs.length := rfl
  have hl1 : locs0 1 = .i64 idVal := rfl
  have hl3 : locs0 3 = optStrToDbVal name := rfl
  have hl4 : locs0 4 = optStrToDbVal desc := rfl
  have hl5 : locs0 5 = optStrToDbVal ext := rfl
  have hl6 : locs0 6 = optStrToDbVal ser := rfl
  have hl7 : locs0 7 = optStrToDbVal serFile := rfl
  have hl8 : locs0 8 = .i64 gen := rfl
  have hl10 : locs0 10 = .i32 (if wasAutosaved then 1 else 0) := rfl
  have hl11 : locs0 11 = pcVal := rfl
  change Jvm.runJvmRes dbBaseHooks 45 CellState_init_prog
    ⟨0, [], locs0, ⟨⟨xs ++ [.instance clsCellState []]⟩, statics⟩, hp⟩ = _
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_object_init (fun _ => rfl) hget0)]
  -- 9 putfield groups
  rw [step_aload (by rfl) hl0, step_lload (by rfl) hl1, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl3, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl4, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl5, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl6, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl7, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_lload (by rfl) hl8, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_iload (by rfl) hl10, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl11, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
  rw [hnarrowZ]
  rfl

theorem cellState_init_1_equiv
    (idVal gen : UInt64) (name desc ext ser serFile : Option String)
    (wasAutosaved : Bool) (pcVal : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let (addr, jh0) := jh.alloc (.instance clsCellState [])
    ∃ endSt,
      Jvm.runJvmRes entityLayer1Hooks 25 CellState_init_1_prog
        (initDbJvmState
          [(0, .heapRef addr), (1, .i64 idVal),
           (3, optStrToDbVal name), (4, optStrToDbVal desc),
           (5, optStrToDbVal ext), (6, optStrToDbVal ser),
           (7, optStrToDbVal serFile), (8, .i64 gen),
           (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal), (12, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? addr = some (.instance clsCellState
        [("patternCollectionId", pcVal),
         ("wasAutosaved", .i32 (if wasAutosaved then 1 else 0)),
         ("generation", .i64 gen),
         ("serializedCellStateFile", optStrToDbVal serFile),
         ("serializedCellState", optStrToDbVal ser),
         ("formatExtension", optStrToDbVal ext),
         ("description", optStrToDbVal desc),
         ("name", optStrToDbVal name),
         ("id", .i64 idVal)]) := by
  dsimp only
  obtain ⟨endSt0, hrun0, hget0⟩ :=
    cellState_init_equiv idVal gen name desc ext ser serFile wasAutosaved pcVal hp jh
  let addr := (jh.alloc (.instance clsCellState [])).1
  let jh0 := (jh.alloc (.instance clsCellState [])).2
  let locs0 := (initDbJvmState
    [(0, .heapRef addr), (1, .i64 idVal),
     (3, optStrToDbVal name), (4, optStrToDbVal desc),
     (5, optStrToDbVal ext), (6, optStrToDbVal ser),
     (7, optStrToDbVal serFile), (8, .i64 gen),
     (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal), (12, .null)] hp jh0).locals
  refine ⟨⟨11, [], locs0, endSt0.jvmHeap, endSt0.heap⟩, ?_, hget0⟩
  have hl0 : locs0 0 = .heapRef addr := rfl
  have hl1 : locs0 1 = .i64 idVal := rfl
  have hl3 : locs0 3 = optStrToDbVal name := rfl
  have hl4 : locs0 4 = optStrToDbVal desc := rfl
  have hl5 : locs0 5 = optStrToDbVal ext := rfl
  have hl6 : locs0 6 = optStrToDbVal ser := rfl
  have hl7 : locs0 7 = optStrToDbVal serFile := rfl
  have hl8 : locs0 8 = .i64 gen := rfl
  have hl10 : locs0 10 = .i32 (if wasAutosaved then 1 else 0) := rfl
  have hl11 : locs0 11 = pcVal := rfl
  change Jvm.runJvmRes entityLayer1Hooks 25 CellState_init_1_prog ⟨0, [], locs0, jh0, hp⟩ = _
  rw [step_aload (by rfl) hl0, step_lload (by rfl) hl1, step_aload (by rfl) hl3,
      step_aload (by rfl) hl4, step_aload (by rfl) hl5, step_aload (by rfl) hl6,
      step_aload (by rfl) hl7, step_lload (by rfl) hl8, step_iload (by rfl) hl10,
      step_aload (by rfl) hl11]
  have hcall : Jvm.stepInstr entityLayer1Hooks
      (.invokespecial clsCellState "<init>"
        "(JLjava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)V")
      ⟨10, [pcVal, .i32 (if wasAutosaved then 1 else 0), .i64 gen, optStrToDbVal serFile,
            optStrToDbVal ser, optStrToDbVal ext, optStrToDbVal desc, optStrToDbVal name,
            .i64 idVal, .heapRef addr], locs0, jh0, hp⟩ =
      .inl (some ⟨11, [], locs0, endSt0.jvmHeap, endSt0.heap⟩) := by
    change (match Jvm.runJvmRes dbBaseHooks 45 CellState_init_prog
        (initDbJvmState
          [(0, .heapRef addr), (1, .i64 idVal),
           (3, optStrToDbVal name), (4, optStrToDbVal desc),
           (5, optStrToDbVal ext), (6, optStrToDbVal ser),
           (7, optStrToDbVal serFile), (8, .i64 gen),
           (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal)] hp jh0) with
      | some (.unit, endSt) => Sum.inl (some (Jvm.JvmState.mk 11 [] locs0 endSt.jvmHeap endSt.heap))
      | _ => Sum.inr none) = _
    dsimp only [addr, jh0, Jvm.JvmHeap.alloc]
    rw [hrun0]
  rw [runJvmRes_step_nb (by rfl) rfl hcall]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

private theorem step_cellState_getter (prog : List JvmInstr) (field desc : String) (retInstr : JvmInstr)
    (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) (expected : DbVal)
    (hprog : prog = [.aload 0, .getfield clsCellState field desc, retInstr])
    (hret : ∀ st, st.stack = [expected] → Jvm.stepInstr dbBaseHooks retInstr st = .inr (some expected))
    (hnbRet : Jvm.isBranchInstr retInstr = false)
    (hfind : ([("patternCollectionId", (allocOptPcId row.patternCollectionId jh).1),
       ("wasAutosaved", .i32 (if row.wasAutosaved then 1 else 0)),
       ("generation", .i64 row.generation),
       ("serializedCellStateFile", optStrToDbVal row.serializedCellStateFile),
       ("serializedCellState", optStrToDbVal row.serializedCellState),
       ("formatExtension", optStrToDbVal row.formatExtension),
       ("description", optStrToDbVal row.description),
       ("name", optStrToDbVal row.name),
       ("id", .i64 row.id.value)].find? (fun (f, _) => f == field)).map Prod.snd = some expected) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 prog
        (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
        some (expected, endSt) := by
  subst hprog
  let st0 := initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2
  have hl0 : st0.locals 0 = .heapRef (mkCellStateHeap row jh).1 := rfl
  refine ⟨⟨2, [expected], st0.locals, (mkCellStateHeap row jh).2, hp⟩, ?_⟩
  change Jvm.runJvmRes dbBaseHooks 10 _ ⟨0, [], st0.locals, (mkCellStateHeap row jh).2, hp⟩ = _
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks (mkCellStateHeap_get row jh) hfind)]
  rw [runJvmRes_ret_nb (by rfl) hnbRet (hret _ rfl)]

-- All 9 CellState getters + 9 componentN methods
theorem cellState_getId_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getId_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (.i64 row.id.value, endSt) :=
  step_cellState_getter _ "id" "J" .lreturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getName_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getName_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.name, endSt) :=
  step_cellState_getter _ "name" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getDescription_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getDescription_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.description, endSt) :=
  step_cellState_getter _ "description" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getFormatExtension_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getFormatExtension_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.formatExtension, endSt) :=
  step_cellState_getter _ "formatExtension" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getSerializedCellState_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getSerializedCellState_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.serializedCellState, endSt) :=
  step_cellState_getter _ "serializedCellState" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getSerializedCellStateFile_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getSerializedCellStateFile_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.serializedCellStateFile, endSt) :=
  step_cellState_getter _ "serializedCellStateFile" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getGeneration_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getGeneration_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (.i64 row.generation, endSt) :=
  step_cellState_getter _ "generation" "J" .lreturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_getWasAutosaved_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getWasAutosaved_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (.i32 (if row.wasAutosaved then 1 else 0), endSt) :=
  step_cellState_getter _ "wasAutosaved" "Z" .ireturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]; rfl) rfl rfl

theorem cellState_getPatternCollectionId_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_getPatternCollectionId_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some ((allocOptPcId row.patternCollectionId jh).1, endSt) :=
  step_cellState_getter _ "patternCollectionId"
    "Lcom/alexvanyo/composelife/database/PatternCollectionId;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component1_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component1_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (.i64 row.id.value, endSt) :=
  step_cellState_getter _ "id" "J" .lreturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component2_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component2_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.name, endSt) :=
  step_cellState_getter _ "name" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component3_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component3_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.description, endSt) :=
  step_cellState_getter _ "description" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component4_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component4_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.formatExtension, endSt) :=
  step_cellState_getter _ "formatExtension" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component5_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component5_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.serializedCellState, endSt) :=
  step_cellState_getter _ "serializedCellState" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component6_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component6_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (optStrToDbVal row.serializedCellStateFile, endSt) :=
  step_cellState_getter _ "serializedCellStateFile" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component7_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component7_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (.i64 row.generation, endSt) :=
  step_cellState_getter _ "generation" "J" .lreturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem cellState_component8_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component8_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some (.i32 (if row.wasAutosaved then 1 else 0), endSt) :=
  step_cellState_getter _ "wasAutosaved" "Z" .ireturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]; rfl) rfl rfl

theorem cellState_component9_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellState_component9_prog
      (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
      some ((allocOptPcId row.patternCollectionId jh).1, endSt) :=
  step_cellState_getter _ "patternCollectionId"
    "Lcom/alexvanyo/composelife/database/PatternCollectionId;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

-- CellState.copy-xcc4QpY
theorem cellState_copy_equiv
    (selfVal : DbVal) (idVal gen : UInt64) (name desc ext ser serFile : Option String)
    (wasAutosaved : Bool) (pcVal : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ newAddr endSt,
      Jvm.runJvmRes entityLayer2Hooks 25 CellState_copy_prog
        (initDbJvmState
          [(0, selfVal), (1, .i64 idVal),
           (3, optStrToDbVal name), (4, optStrToDbVal desc),
           (5, optStrToDbVal ext), (6, optStrToDbVal ser),
           (7, optStrToDbVal serFile), (8, .i64 gen),
           (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsCellState
        [("patternCollectionId", pcVal),
         ("wasAutosaved", .i32 (if wasAutosaved then 1 else 0)),
         ("generation", .i64 gen),
         ("serializedCellStateFile", optStrToDbVal serFile),
         ("serializedCellState", optStrToDbVal ser),
         ("formatExtension", optStrToDbVal ext),
         ("description", optStrToDbVal desc),
         ("name", optStrToDbVal name),
         ("id", .i64 idVal)]) := by
  obtain ⟨endSt1, hrun1, hget1⟩ :=
    cellState_init_1_equiv idVal gen name desc ext ser serFile wasAutosaved pcVal hp jh
  let newAddr := (jh.alloc (.instance clsCellState [])).1
  let jh0 := (jh.alloc (.instance clsCellState [])).2
  let locs0 := (initDbJvmState
    [(0, selfVal), (1, .i64 idVal),
     (3, optStrToDbVal name), (4, optStrToDbVal desc),
     (5, optStrToDbVal ext), (6, optStrToDbVal ser),
     (7, optStrToDbVal serFile), (8, .i64 gen),
     (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal)] hp jh).locals
  refine ⟨newAddr, ⟨13, [.heapRef newAddr], locs0, endSt1.jvmHeap, endSt1.heap⟩, ?_, hget1⟩
  have hl1 : locs0 1 = .i64 idVal := rfl
  have hl3 : locs0 3 = optStrToDbVal name := rfl
  have hl4 : locs0 4 = optStrToDbVal desc := rfl
  have hl5 : locs0 5 = optStrToDbVal ext := rfl
  have hl6 : locs0 6 = optStrToDbVal ser := rfl
  have hl7 : locs0 7 = optStrToDbVal serFile := rfl
  have hl8 : locs0 8 = .i64 gen := rfl
  have hl10 : locs0 10 = .i32 (if wasAutosaved then 1 else 0) := rfl
  have hl11 : locs0 11 = pcVal := rfl
  change Jvm.runJvmRes entityLayer2Hooks 25 CellState_copy_prog ⟨0, [], locs0, jh, hp⟩ = _
  step_nb
  step_nb
  rw [step_lload (by rfl) hl1, step_aload (by rfl) hl3, step_aload (by rfl) hl4,
      step_aload (by rfl) hl5, step_aload (by rfl) hl6, step_aload (by rfl) hl7,
      step_lload (by rfl) hl8, step_iload (by rfl) hl10, step_aload (by rfl) hl11]
  step_nb
  have hcall : Jvm.stepInstr entityLayer2Hooks
      (.invokespecial clsCellState "<init>"
        "(JLjava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
      ⟨12, [.null, pcVal, .i32 (if wasAutosaved then 1 else 0), .i64 gen, optStrToDbVal serFile,
            optStrToDbVal ser, optStrToDbVal ext, optStrToDbVal desc, optStrToDbVal name,
            .i64 idVal, .heapRef newAddr, .heapRef newAddr], locs0, jh0, hp⟩ =
      .inl (some ⟨13, [.heapRef newAddr], locs0, endSt1.jvmHeap, endSt1.heap⟩) := by
    change (match Jvm.runJvmRes entityLayer1Hooks 25 CellState_init_1_prog
        (initDbJvmState
          [(0, .heapRef newAddr), (1, .i64 idVal),
           (3, optStrToDbVal name), (4, optStrToDbVal desc),
           (5, optStrToDbVal ext), (6, optStrToDbVal ser),
           (7, optStrToDbVal serFile), (8, .i64 gen),
           (10, .i32 (if wasAutosaved then 1 else 0)), (11, pcVal), (12, .null)] hp jh0) with
      | some (.unit, endSt) => Sum.inl (some (Jvm.JvmState.mk 13 [.heapRef newAddr] locs0 endSt.jvmHeap endSt.heap))
      | _ => Sum.inr none) = _
    dsimp only [newAddr, jh0, Jvm.JvmHeap.alloc]
    rw [hrun1]
  change Jvm.runJvmRes entityLayer2Hooks 13 CellState_copy_prog
    ⟨12, [.null, pcVal, .i32 (if wasAutosaved then 1 else 0), .i64 gen, optStrToDbVal serFile,
          optStrToDbVal ser, optStrToDbVal ext, optStrToDbVal desc, optStrToDbVal name,
          .i64 idVal, .heapRef newAddr, .heapRef newAddr], locs0, jh0, hp⟩ = _
  rw [runJvmRes_step_nb (by rfl) rfl hcall]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

/-- Exact `copy$default` theorem for `CellState.copy-xcc4QpY$default` covering ALL 512 bitmask values. -/
theorem cellState_copy_default_equiv
    (orig : CellStateRow) (newId newGen : UInt64)
    (newName newDesc newExt newSer newSerFile : Option String)
    (newAuto : Bool) (newPcVal : DbVal) (mask : UInt32)
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let (selfAddr, jh0) := mkCellStateHeap orig jh
    let origPcVal := (allocOptPcId orig.patternCollectionId jh).1
    let effId := if (mask &&& 1) != 0 then orig.id.value else newId
    let effName := if (mask &&& 2) != 0 then orig.name else newName
    let effDesc := if (mask &&& 4) != 0 then orig.description else newDesc
    let effExt := if (mask &&& 8) != 0 then orig.formatExtension else newExt
    let effSer := if (mask &&& 16) != 0 then orig.serializedCellState else newSer
    let effSerFile := if (mask &&& 32) != 0 then orig.serializedCellStateFile else newSerFile
    let effGen := if (mask &&& 64) != 0 then orig.generation else newGen
    let effAuto := if (mask &&& 128) != 0 then orig.wasAutosaved else newAuto
    let effPcVal := if (mask &&& 256) != 0 then origPcVal else newPcVal
    ∃ newAddr endSt,
      Jvm.runJvmRes entityLayer3Hooks 100 CellState_copy_xcc4QpY_default_prog
        (initDbJvmState
          [(0, .heapRef selfAddr), (1, .i64 newId),
           (3, optStrToDbVal newName), (4, optStrToDbVal newDesc),
           (5, optStrToDbVal newExt), (6, optStrToDbVal newSer),
           (7, optStrToDbVal newSerFile), (8, .i64 newGen),
           (10, .i32 (if newAuto then 1 else 0)), (11, newPcVal),
           (12, .i32 mask), (13, .null)] hp jh0) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsCellState
        [("patternCollectionId", effPcVal),
         ("wasAutosaved", .i32 (if effAuto then 1 else 0)),
         ("generation", .i64 effGen),
         ("serializedCellStateFile", optStrToDbVal effSerFile),
         ("serializedCellState", optStrToDbVal effSer),
         ("formatExtension", optStrToDbVal effExt),
         ("description", optStrToDbVal effDesc),
         ("name", optStrToDbVal effName),
         ("id", .i64 effId)]) := by
  dsimp only
  let selfAddr := (mkCellStateHeap orig jh).1
  let jh0 := (mkCellStateHeap orig jh).2
  let origPcVal := (allocOptPcId orig.patternCollectionId jh).1
  let effId := if (mask &&& 1) != 0 then orig.id.value else newId
  let effName := if (mask &&& 2) != 0 then orig.name else newName
  let effDesc := if (mask &&& 4) != 0 then orig.description else newDesc
  let effExt := if (mask &&& 8) != 0 then orig.formatExtension else newExt
  let effSer := if (mask &&& 16) != 0 then orig.serializedCellState else newSer
  let effSerFile := if (mask &&& 32) != 0 then orig.serializedCellStateFile else newSerFile
  let effGen := if (mask &&& 64) != 0 then orig.generation else newGen
  let effAuto := if (mask &&& 128) != 0 then orig.wasAutosaved else newAuto
  let effPcVal := if (mask &&& 256) != 0 then origPcVal else newPcVal
  have hgetSelf := mkCellStateHeap_get orig jh
  have stepMaskBlock : ∀ (fuel pc slot : Nat) (bit : UInt32) (field desc : String) (storeInstr : JvmInstr)
      (locs : Nat → DbVal) (origVal : DbVal),
      CellState_copy_xcc4QpY_default_prog[pc]? = some (.iload 12) →
      CellState_copy_xcc4QpY_default_prog[pc + 1]? = some (.iconst bit) →
      CellState_copy_xcc4QpY_default_prog[pc + 2]? = some .iand →
      CellState_copy_xcc4QpY_default_prog[pc + 3]? = some (.ifeq (pc + 7)) →
      CellState_copy_xcc4QpY_default_prog[pc + 4]? = some (.aload 0) →
      CellState_copy_xcc4QpY_default_prog[pc + 5]? = some (.getfield clsCellState field desc) →
      CellState_copy_xcc4QpY_default_prog[pc + 6]? = some storeInstr →
      Jvm.isBranchInstr storeInstr = false →
      locs 0 = .heapRef selfAddr →
      locs 12 = .i32 mask →
      (∀ v, Jvm.stepInstr entityLayer3Hooks storeInstr ⟨pc + 6, [v], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 7, [], setLocal locs slot v, jh0, hp⟩)) →
      Jvm.stepInstr entityLayer3Hooks (.getfield clsCellState field desc)
        ⟨pc + 5, [.heapRef selfAddr], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 6, [origVal], locs, jh0, hp⟩) →
      Jvm.runJvmRes entityLayer3Hooks (fuel + 7) CellState_copy_xcc4QpY_default_prog
        ⟨pc, [], locs, jh0, hp⟩ =
      Jvm.runJvmRes entityLayer3Hooks (if (mask &&& bit) == 0 then fuel + 3 else fuel)
        CellState_copy_xcc4QpY_default_prog
        ⟨pc + 7, [], if (mask &&& bit) == 0 then locs else setLocal locs slot origVal, jh0, hp⟩ := by
    intro fuel pc slot bit field desc storeInstr locs origVal
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hnbS hl0 hl12 hst hgf
    rw [step_iload hp0 hl12]
    rw [runJvmRes_step_nb hp1 rfl rfl]
    rw [runJvmRes_step_nb hp2 rfl rfl]
    rw [runJvmRes_ifeq hp3]
    by_cases hb : (mask &&& bit) == 0
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [step_aload hp4 hl0]
      rw [runJvmRes_step_nb hp5 rfl hgf]
      rw [runJvmRes_step_nb hp6 hnbS (hst origVal)]
  have runTail : ∀ (fuel : Nat) (locs : Nat → DbVal),
      locs 0 = .heapRef selfAddr →
      locs 1 = .i64 effId →
      locs 3 = optStrToDbVal effName →
      locs 4 = optStrToDbVal effDesc →
      locs 5 = optStrToDbVal effExt →
      locs 6 = optStrToDbVal effSer →
      locs 7 = optStrToDbVal effSerFile →
      locs 8 = .i64 effGen →
      locs 10 = .i32 (if effAuto then 1 else 0) →
      locs 11 = effPcVal →
      ∃ newAddr endSt,
        Jvm.runJvmRes entityLayer3Hooks (fuel + 12) CellState_copy_xcc4QpY_default_prog
          ⟨63, [], locs, jh0, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsCellState
          [("patternCollectionId", effPcVal),
           ("wasAutosaved", .i32 (if effAuto then 1 else 0)),
           ("generation", .i64 effGen),
           ("serializedCellStateFile", optStrToDbVal effSerFile),
           ("serializedCellState", optStrToDbVal effSer),
           ("formatExtension", optStrToDbVal effExt),
           ("description", optStrToDbVal effDesc),
           ("name", optStrToDbVal effName),
           ("id", .i64 effId)]) := by
    intro fuel locs hl0 hl1 hl3 hl4 hl5 hl6 hl7 hl8 hl10 hl11
    obtain ⟨newAddr, endSt, hcopy, hgetNew⟩ :=
      cellState_copy_equiv (.heapRef selfAddr) effId effGen effName effDesc effExt effSer effSerFile
        effAuto effPcVal hp jh0
    refine ⟨newAddr, ⟨74, [.heapRef newAddr], locs, endSt.jvmHeap, endSt.heap⟩, ?_, hgetNew⟩
    rw [step_aload (by rfl) hl0, step_lload (by rfl) hl1, step_aload (by rfl) hl3,
        step_aload (by rfl) hl4, step_aload (by rfl) hl5, step_aload (by rfl) hl6,
        step_aload (by rfl) hl7, step_lload (by rfl) hl8, step_iload (by rfl) hl10,
        step_aload (by rfl) hl11]
    have hcall : Jvm.stepInstr entityLayer3Hooks
        (.invokevirtual clsCellState "copy-xcc4QpY"
          "(JLjava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Lcom/alexvanyo/composelife/database/CellState;")
        ⟨73, [effPcVal, .i32 (if effAuto then 1 else 0), .i64 effGen, optStrToDbVal effSerFile,
              optStrToDbVal effSer, optStrToDbVal effExt, optStrToDbVal effDesc,
              optStrToDbVal effName, .i64 effId, .heapRef selfAddr], locs, jh0, hp⟩ =
        .inl (some ⟨74, [.heapRef newAddr], locs, endSt.jvmHeap, endSt.heap⟩) := by
      change (match Jvm.runJvmRes entityLayer2Hooks 25 CellState_copy_prog
          (initDbJvmState
            [(0, .heapRef selfAddr), (1, .i64 effId),
             (3, optStrToDbVal effName), (4, optStrToDbVal effDesc),
             (5, optStrToDbVal effExt), (6, optStrToDbVal effSer),
             (7, optStrToDbVal effSerFile), (8, .i64 effGen),
             (10, .i32 (if effAuto then 1 else 0)), (11, effPcVal)] hp jh0) with
        | some (retVal, endSt) => Sum.inl (some (Jvm.JvmState.mk 74 [retVal] locs endSt.jvmHeap endSt.heap))
        | none => Sum.inr none) = _
      rw [hcopy]
    rw [runJvmRes_step_nb (by rfl) rfl hcall]
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
  let locs0 := (initDbJvmState
    [(0, .heapRef selfAddr), (1, .i64 newId),
     (3, optStrToDbVal newName), (4, optStrToDbVal newDesc),
     (5, optStrToDbVal newExt), (6, optStrToDbVal newSer),
     (7, optStrToDbVal newSerFile), (8, .i64 newGen),
     (10, .i32 (if newAuto then 1 else 0)), (11, newPcVal),
     (12, .i32 mask), (13, .null)] hp jh0).locals
  change ∃ newAddr endSt,
    Jvm.runJvmRes entityLayer3Hooks 100 CellState_copy_xcc4QpY_default_prog
      ⟨0, [], locs0, jh0, hp⟩ = some (.heapRef newAddr, endSt) ∧ _
  rw [stepMaskBlock 93 0 1 1 "id" "J" (.lstore 1) locs0 (.i64 orig.id.value)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f1 := if (mask &&& 1) == 0 then 96 else 93
  let locs1 := if (mask &&& 1) == 0 then locs0 else setLocal locs0 1 (.i64 orig.id.value)
  have hf1 : f1 ≥ 93 := by dsimp only [f1]; split <;> omega
  have h1_0 : locs1 0 = .heapRef selfAddr := by dsimp only [locs1]; split <;> rfl
  have hl0_1 : locs0 1 = .i64 newId := rfl
  have h1_1 : locs1 1 = .i64 effId := by dsimp only [locs1, effId]; by_cases h : (mask &&& 1) == 0 <;> simp [bne, h, setLocal, hl0_1]
  have h1_3 : locs1 3 = optStrToDbVal newName := by dsimp only [locs1]; split <;> rfl
  have h1_4 : locs1 4 = optStrToDbVal newDesc := by dsimp only [locs1]; split <;> rfl
  have h1_5 : locs1 5 = optStrToDbVal newExt := by dsimp only [locs1]; split <;> rfl
  have h1_6 : locs1 6 = optStrToDbVal newSer := by dsimp only [locs1]; split <;> rfl
  have h1_7 : locs1 7 = optStrToDbVal newSerFile := by dsimp only [locs1]; split <;> rfl
  have h1_8 : locs1 8 = .i64 newGen := by dsimp only [locs1]; split <;> rfl
  have h1_10 : locs1 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs1]; split <;> rfl
  have h1_11 : locs1 11 = newPcVal := by dsimp only [locs1]; split <;> rfl
  have h1_12 : locs1 12 = .i32 mask := by dsimp only [locs1]; split <;> rfl
  obtain ⟨k1, hk1⟩ : ∃ k, f1 = k + 7 := ⟨f1 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f1 _ ⟨7, [], locs1, jh0, hp⟩ = _ ∧ _
  rw [hk1, stepMaskBlock k1 7 3 2 "name" "Ljava/lang/String;" (.astore 3) locs1 (optStrToDbVal orig.name)
    rfl rfl rfl rfl rfl rfl rfl rfl h1_0 h1_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f2 := if (mask &&& 2) == 0 then k1 + 3 else k1
  let locs2 := if (mask &&& 2) == 0 then locs1 else setLocal locs1 3 (optStrToDbVal orig.name)
  have hf2 : f2 ≥ 86 := by dsimp only [f2]; split <;> omega
  have h2_0 : locs2 0 = .heapRef selfAddr := by dsimp only [locs2]; split <;> simp [setLocal, h1_0]
  have h2_1 : locs2 1 = .i64 effId := by dsimp only [locs2]; split <;> simp [setLocal, h1_1]
  have h2_3 : locs2 3 = optStrToDbVal effName := by dsimp only [locs2, effName]; by_cases h : (mask &&& 2) == 0 <;> simp [bne, h, setLocal, h1_3]
  have h2_4 : locs2 4 = optStrToDbVal newDesc := by dsimp only [locs2]; split <;> simp [setLocal, h1_4]
  have h2_5 : locs2 5 = optStrToDbVal newExt := by dsimp only [locs2]; split <;> simp [setLocal, h1_5]
  have h2_6 : locs2 6 = optStrToDbVal newSer := by dsimp only [locs2]; split <;> simp [setLocal, h1_6]
  have h2_7 : locs2 7 = optStrToDbVal newSerFile := by dsimp only [locs2]; split <;> simp [setLocal, h1_7]
  have h2_8 : locs2 8 = .i64 newGen := by dsimp only [locs2]; split <;> simp [setLocal, h1_8]
  have h2_10 : locs2 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs2]; split <;> simp [setLocal, h1_10]
  have h2_11 : locs2 11 = newPcVal := by dsimp only [locs2]; split <;> simp [setLocal, h1_11]
  have h2_12 : locs2 12 = .i32 mask := by dsimp only [locs2]; split <;> simp [setLocal, h1_12]
  obtain ⟨k2, hk2⟩ : ∃ k, f2 = k + 7 := ⟨f2 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f2 _ ⟨14, [], locs2, jh0, hp⟩ = _ ∧ _
  rw [hk2, stepMaskBlock k2 14 4 4 "description" "Ljava/lang/String;" (.astore 4) locs2 (optStrToDbVal orig.description)
    rfl rfl rfl rfl rfl rfl rfl rfl h2_0 h2_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f3 := if (mask &&& 4) == 0 then k2 + 3 else k2
  let locs3 := if (mask &&& 4) == 0 then locs2 else setLocal locs2 4 (optStrToDbVal orig.description)
  have hf3 : f3 ≥ 79 := by dsimp only [f3]; split <;> omega
  have h3_0 : locs3 0 = .heapRef selfAddr := by dsimp only [locs3]; split <;> simp [setLocal, h2_0]
  have h3_1 : locs3 1 = .i64 effId := by dsimp only [locs3]; split <;> simp [setLocal, h2_1]
  have h3_3 : locs3 3 = optStrToDbVal effName := by dsimp only [locs3]; split <;> simp [setLocal, h2_3]
  have h3_4 : locs3 4 = optStrToDbVal effDesc := by dsimp only [locs3, effDesc]; by_cases h : (mask &&& 4) == 0 <;> simp [bne, h, setLocal, h2_4]
  have h3_5 : locs3 5 = optStrToDbVal newExt := by dsimp only [locs3]; split <;> simp [setLocal, h2_5]
  have h3_6 : locs3 6 = optStrToDbVal newSer := by dsimp only [locs3]; split <;> simp [setLocal, h2_6]
  have h3_7 : locs3 7 = optStrToDbVal newSerFile := by dsimp only [locs3]; split <;> simp [setLocal, h2_7]
  have h3_8 : locs3 8 = .i64 newGen := by dsimp only [locs3]; split <;> simp [setLocal, h2_8]
  have h3_10 : locs3 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs3]; split <;> simp [setLocal, h2_10]
  have h3_11 : locs3 11 = newPcVal := by dsimp only [locs3]; split <;> simp [setLocal, h2_11]
  have h3_12 : locs3 12 = .i32 mask := by dsimp only [locs3]; split <;> simp [setLocal, h2_12]
  obtain ⟨k3, hk3⟩ : ∃ k, f3 = k + 7 := ⟨f3 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f3 _ ⟨21, [], locs3, jh0, hp⟩ = _ ∧ _
  rw [hk3, stepMaskBlock k3 21 5 8 "formatExtension" "Ljava/lang/String;" (.astore 5) locs3 (optStrToDbVal orig.formatExtension)
    rfl rfl rfl rfl rfl rfl rfl rfl h3_0 h3_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f4 := if (mask &&& 8) == 0 then k3 + 3 else k3
  let locs4 := if (mask &&& 8) == 0 then locs3 else setLocal locs3 5 (optStrToDbVal orig.formatExtension)
  have hf4 : f4 ≥ 72 := by dsimp only [f4]; split <;> omega
  have h4_0 : locs4 0 = .heapRef selfAddr := by dsimp only [locs4]; split <;> simp [setLocal, h3_0]
  have h4_1 : locs4 1 = .i64 effId := by dsimp only [locs4]; split <;> simp [setLocal, h3_1]
  have h4_3 : locs4 3 = optStrToDbVal effName := by dsimp only [locs4]; split <;> simp [setLocal, h3_3]
  have h4_4 : locs4 4 = optStrToDbVal effDesc := by dsimp only [locs4]; split <;> simp [setLocal, h3_4]
  have h4_5 : locs4 5 = optStrToDbVal effExt := by dsimp only [locs4, effExt]; by_cases h : (mask &&& 8) == 0 <;> simp [bne, h, setLocal, h3_5]
  have h4_6 : locs4 6 = optStrToDbVal newSer := by dsimp only [locs4]; split <;> simp [setLocal, h3_6]
  have h4_7 : locs4 7 = optStrToDbVal newSerFile := by dsimp only [locs4]; split <;> simp [setLocal, h3_7]
  have h4_8 : locs4 8 = .i64 newGen := by dsimp only [locs4]; split <;> simp [setLocal, h3_8]
  have h4_10 : locs4 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs4]; split <;> simp [setLocal, h3_10]
  have h4_11 : locs4 11 = newPcVal := by dsimp only [locs4]; split <;> simp [setLocal, h3_11]
  have h4_12 : locs4 12 = .i32 mask := by dsimp only [locs4]; split <;> simp [setLocal, h3_12]
  obtain ⟨k4, hk4⟩ : ∃ k, f4 = k + 7 := ⟨f4 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f4 _ ⟨28, [], locs4, jh0, hp⟩ = _ ∧ _
  rw [hk4, stepMaskBlock k4 28 6 16 "serializedCellState" "Ljava/lang/String;" (.astore 6) locs4 (optStrToDbVal orig.serializedCellState)
    rfl rfl rfl rfl rfl rfl rfl rfl h4_0 h4_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f5 := if (mask &&& 16) == 0 then k4 + 3 else k4
  let locs5 := if (mask &&& 16) == 0 then locs4 else setLocal locs4 6 (optStrToDbVal orig.serializedCellState)
  have hf5 : f5 ≥ 65 := by dsimp only [f5]; split <;> omega
  have h5_0 : locs5 0 = .heapRef selfAddr := by dsimp only [locs5]; split <;> simp [setLocal, h4_0]
  have h5_1 : locs5 1 = .i64 effId := by dsimp only [locs5]; split <;> simp [setLocal, h4_1]
  have h5_3 : locs5 3 = optStrToDbVal effName := by dsimp only [locs5]; split <;> simp [setLocal, h4_3]
  have h5_4 : locs5 4 = optStrToDbVal effDesc := by dsimp only [locs5]; split <;> simp [setLocal, h4_4]
  have h5_5 : locs5 5 = optStrToDbVal effExt := by dsimp only [locs5]; split <;> simp [setLocal, h4_5]
  have h5_6 : locs5 6 = optStrToDbVal effSer := by dsimp only [locs5, effSer]; by_cases h : (mask &&& 16) == 0 <;> simp [bne, h, setLocal, h4_6]
  have h5_7 : locs5 7 = optStrToDbVal newSerFile := by dsimp only [locs5]; split <;> simp [setLocal, h4_7]
  have h5_8 : locs5 8 = .i64 newGen := by dsimp only [locs5]; split <;> simp [setLocal, h4_8]
  have h5_10 : locs5 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs5]; split <;> simp [setLocal, h4_10]
  have h5_11 : locs5 11 = newPcVal := by dsimp only [locs5]; split <;> simp [setLocal, h4_11]
  have h5_12 : locs5 12 = .i32 mask := by dsimp only [locs5]; split <;> simp [setLocal, h4_12]
  obtain ⟨k5, hk5⟩ : ∃ k, f5 = k + 7 := ⟨f5 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f5 _ ⟨35, [], locs5, jh0, hp⟩ = _ ∧ _
  rw [hk5, stepMaskBlock k5 35 7 32 "serializedCellStateFile" "Ljava/lang/String;" (.astore 7) locs5 (optStrToDbVal orig.serializedCellStateFile)
    rfl rfl rfl rfl rfl rfl rfl rfl h5_0 h5_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f6 := if (mask &&& 32) == 0 then k5 + 3 else k5
  let locs6 := if (mask &&& 32) == 0 then locs5 else setLocal locs5 7 (optStrToDbVal orig.serializedCellStateFile)
  have hf6 : f6 ≥ 58 := by dsimp only [f6]; split <;> omega
  have h6_0 : locs6 0 = .heapRef selfAddr := by dsimp only [locs6]; split <;> simp [setLocal, h5_0]
  have h6_1 : locs6 1 = .i64 effId := by dsimp only [locs6]; split <;> simp [setLocal, h5_1]
  have h6_3 : locs6 3 = optStrToDbVal effName := by dsimp only [locs6]; split <;> simp [setLocal, h5_3]
  have h6_4 : locs6 4 = optStrToDbVal effDesc := by dsimp only [locs6]; split <;> simp [setLocal, h5_4]
  have h6_5 : locs6 5 = optStrToDbVal effExt := by dsimp only [locs6]; split <;> simp [setLocal, h5_5]
  have h6_6 : locs6 6 = optStrToDbVal effSer := by dsimp only [locs6]; split <;> simp [setLocal, h5_6]
  have h6_7 : locs6 7 = optStrToDbVal effSerFile := by dsimp only [locs6, effSerFile]; by_cases h : (mask &&& 32) == 0 <;> simp [bne, h, setLocal, h5_7]
  have h6_8 : locs6 8 = .i64 newGen := by dsimp only [locs6]; split <;> simp [setLocal, h5_8]
  have h6_10 : locs6 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs6]; split <;> simp [setLocal, h5_10]
  have h6_11 : locs6 11 = newPcVal := by dsimp only [locs6]; split <;> simp [setLocal, h5_11]
  have h6_12 : locs6 12 = .i32 mask := by dsimp only [locs6]; split <;> simp [setLocal, h5_12]
  obtain ⟨k6, hk6⟩ : ∃ k, f6 = k + 7 := ⟨f6 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f6 _ ⟨42, [], locs6, jh0, hp⟩ = _ ∧ _
  rw [hk6, stepMaskBlock k6 42 8 64 "generation" "J" (.lstore 8) locs6 (.i64 orig.generation)
    rfl rfl rfl rfl rfl rfl rfl rfl h6_0 h6_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f7 := if (mask &&& 64) == 0 then k6 + 3 else k6
  let locs7 := if (mask &&& 64) == 0 then locs6 else setLocal locs6 8 (.i64 orig.generation)
  have hf7 : f7 ≥ 51 := by dsimp only [f7]; split <;> omega
  have h7_0 : locs7 0 = .heapRef selfAddr := by dsimp only [locs7]; split <;> simp [setLocal, h6_0]
  have h7_1 : locs7 1 = .i64 effId := by dsimp only [locs7]; split <;> simp [setLocal, h6_1]
  have h7_3 : locs7 3 = optStrToDbVal effName := by dsimp only [locs7]; split <;> simp [setLocal, h6_3]
  have h7_4 : locs7 4 = optStrToDbVal effDesc := by dsimp only [locs7]; split <;> simp [setLocal, h6_4]
  have h7_5 : locs7 5 = optStrToDbVal effExt := by dsimp only [locs7]; split <;> simp [setLocal, h6_5]
  have h7_6 : locs7 6 = optStrToDbVal effSer := by dsimp only [locs7]; split <;> simp [setLocal, h6_6]
  have h7_7 : locs7 7 = optStrToDbVal effSerFile := by dsimp only [locs7]; split <;> simp [setLocal, h6_7]
  have h7_8 : locs7 8 = .i64 effGen := by dsimp only [locs7, effGen]; by_cases h : (mask &&& 64) == 0 <;> simp [bne, h, setLocal, h6_8]
  have h7_10 : locs7 10 = .i32 (if newAuto then 1 else 0) := by dsimp only [locs7]; split <;> simp [setLocal, h6_10]
  have h7_11 : locs7 11 = newPcVal := by dsimp only [locs7]; split <;> simp [setLocal, h6_11]
  have h7_12 : locs7 12 = .i32 mask := by dsimp only [locs7]; split <;> simp [setLocal, h6_12]
  obtain ⟨k7, hk7⟩ : ∃ k, f7 = k + 7 := ⟨f7 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f7 _ ⟨49, [], locs7, jh0, hp⟩ = _ ∧ _
  rw [hk7, stepMaskBlock k7 49 10 128 "wasAutosaved" "Z" (.istore 10) locs7
    (.i32 (if orig.wasAutosaved then 1 else 0))
    rfl rfl rfl rfl rfl rfl rfl rfl h7_0 h7_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f8 := if (mask &&& 128) == 0 then k7 + 3 else k7
  let locs8 := if (mask &&& 128) == 0 then locs7 else setLocal locs7 10 (.i32 (if orig.wasAutosaved then 1 else 0))
  have hf8 : f8 ≥ 44 := by dsimp only [f8]; split <;> omega
  have h8_0 : locs8 0 = .heapRef selfAddr := by dsimp only [locs8]; split <;> simp [setLocal, h7_0]
  have h8_1 : locs8 1 = .i64 effId := by dsimp only [locs8]; split <;> simp [setLocal, h7_1]
  have h8_3 : locs8 3 = optStrToDbVal effName := by dsimp only [locs8]; split <;> simp [setLocal, h7_3]
  have h8_4 : locs8 4 = optStrToDbVal effDesc := by dsimp only [locs8]; split <;> simp [setLocal, h7_4]
  have h8_5 : locs8 5 = optStrToDbVal effExt := by dsimp only [locs8]; split <;> simp [setLocal, h7_5]
  have h8_6 : locs8 6 = optStrToDbVal effSer := by dsimp only [locs8]; split <;> simp [setLocal, h7_6]
  have h8_7 : locs8 7 = optStrToDbVal effSerFile := by dsimp only [locs8]; split <;> simp [setLocal, h7_7]
  have h8_8 : locs8 8 = .i64 effGen := by dsimp only [locs8]; split <;> simp [setLocal, h7_8]
  have h8_10 : locs8 10 = .i32 (if effAuto then 1 else 0) := by dsimp only [locs8, effAuto]; by_cases h : (mask &&& 128) == 0 <;> simp [bne, h, setLocal, h7_10]
  have h8_11 : locs8 11 = newPcVal := by dsimp only [locs8]; split <;> simp [setLocal, h7_11]
  have h8_12 : locs8 12 = .i32 mask := by dsimp only [locs8]; split <;> simp [setLocal, h7_12]
  obtain ⟨k8, hk8⟩ : ∃ k, f8 = k + 7 := ⟨f8 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f8 _ ⟨56, [], locs8, jh0, hp⟩ = _ ∧ _
  rw [hk8, stepMaskBlock k8 56 11 256 "patternCollectionId"
    "Lcom/alexvanyo/composelife/database/PatternCollectionId;" (.astore 11) locs8 origPcVal
    rfl rfl rfl rfl rfl rfl rfl rfl h8_0 h8_12 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f9 := if (mask &&& 256) == 0 then k8 + 3 else k8
  let locs9 := if (mask &&& 256) == 0 then locs8 else setLocal locs8 11 origPcVal
  have hf9 : f9 ≥ 37 := by dsimp only [f9]; split <;> omega
  have h9_0 : locs9 0 = .heapRef selfAddr := by dsimp only [locs9]; split <;> simp [setLocal, h8_0]
  have h9_1 : locs9 1 = .i64 effId := by dsimp only [locs9]; split <;> simp [setLocal, h8_1]
  have h9_3 : locs9 3 = optStrToDbVal effName := by dsimp only [locs9]; split <;> simp [setLocal, h8_3]
  have h9_4 : locs9 4 = optStrToDbVal effDesc := by dsimp only [locs9]; split <;> simp [setLocal, h8_4]
  have h9_5 : locs9 5 = optStrToDbVal effExt := by dsimp only [locs9]; split <;> simp [setLocal, h8_5]
  have h9_6 : locs9 6 = optStrToDbVal effSer := by dsimp only [locs9]; split <;> simp [setLocal, h8_6]
  have h9_7 : locs9 7 = optStrToDbVal effSerFile := by dsimp only [locs9]; split <;> simp [setLocal, h8_7]
  have h9_8 : locs9 8 = .i64 effGen := by dsimp only [locs9]; split <;> simp [setLocal, h8_8]
  have h9_10 : locs9 10 = .i32 (if effAuto then 1 else 0) := by dsimp only [locs9]; split <;> simp [setLocal, h8_10]
  have h9_11 : locs9 11 = effPcVal := by dsimp only [locs9, effPcVal]; by_cases h : (mask &&& 256) == 0 <;> simp [bne, h, setLocal, h8_11]
  obtain ⟨kTail, hkTail⟩ : ∃ k, f9 = k + 12 := ⟨f9 - 12, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f9 _ ⟨63, [], locs9, jh0, hp⟩ = _ ∧ _
  rw [hkTail]
  exact runTail kTail locs9 h9_0 h9_1 h9_3 h9_4 h9_5 h9_6 h9_7 h9_8 h9_10 h9_11

-- CellState.toString
private theorem cellState_evalConcat (f : DbVal → Option String)
    (v1 v2 v3 v4 v5 v6 v7 v8 v9 : DbVal)
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 : String)
    (h1 : Jvm.formatConcatArg f 'L' v1 = some s1)
    (h2 : Jvm.formatConcatArg f 'L' v2 = some s2)
    (h3 : Jvm.formatConcatArg f 'L' v3 = some s3)
    (h4 : Jvm.formatConcatArg f 'L' v4 = some s4)
    (h5 : Jvm.formatConcatArg f 'L' v5 = some s5)
    (h6 : Jvm.formatConcatArg f 'L' v6 = some s6)
    (h7 : Jvm.formatConcatArg f 'J' v7 = some s7)
    (h8 : Jvm.formatConcatArg f 'Z' v8 = some s8)
    (h9 : Jvm.formatConcatArg f 'L' v9 = some s9) :
    Jvm.evalMakeConcatWithConstants
      "CellState(id=\x01, name=\x01, description=\x01, formatExtension=\x01, serializedCellState=\x01, serializedCellStateFile=\x01, generation=\x01, wasAutosaved=\x01, patternCollectionId=\x01)"
      "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Ljava/lang/String;"
      [v9, v8, v7, v6, v5, v4, v3, v2, v1] f =
      some ("CellState(id=" ++ s1 ++ ", name=" ++ s2 ++ ", description=" ++ s3 ++
        ", formatExtension=" ++ s4 ++ ", serializedCellState=" ++ s5 ++
        ", serializedCellStateFile=" ++ s6 ++ ", generation=" ++ s7 ++
        ", wasAutosaved=" ++ s8 ++ ", patternCollectionId=" ++ s9 ++ ")", []) := by
  have hraw : Jvm.evalMakeConcatWithConstants
      "CellState(id=\x01, name=\x01, description=\x01, formatExtension=\x01, serializedCellState=\x01, serializedCellStateFile=\x01, generation=\x01, wasAutosaved=\x01, patternCollectionId=\x01)"
      "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Ljava/lang/String;"
      [v9, v8, v7, v6, v5, v4, v3, v2, v1] f =
      (match foldCharsOpt "CellState(id=".toList
        (match Jvm.formatConcatArg f 'L' v1, foldCharsOpt ", name=".toList
          (match Jvm.formatConcatArg f 'L' v2, foldCharsOpt ", description=".toList
            (match Jvm.formatConcatArg f 'L' v3, foldCharsOpt ", formatExtension=".toList
              (match Jvm.formatConcatArg f 'L' v4, foldCharsOpt ", serializedCellState=".toList
                (match Jvm.formatConcatArg f 'L' v5, foldCharsOpt ", serializedCellStateFile=".toList
                  (match Jvm.formatConcatArg f 'L' v6, foldCharsOpt ", generation=".toList
                    (match Jvm.formatConcatArg f 'J' v7, foldCharsOpt ", wasAutosaved=".toList
                      (match Jvm.formatConcatArg f 'Z' v8, foldCharsOpt ", patternCollectionId=".toList
                        (match Jvm.formatConcatArg f 'L' v9, some (foldCharsAppend ")".toList "") with
                          | some x, some y => some (x ++ y)
                          | _, _ => none) with
                        | some x, some y => some (x ++ y)
                        | _, _ => none) with
                      | some x, some y => some (x ++ y)
                      | _, _ => none) with
                    | some x, some y => some (x ++ y)
                    | _, _ => none) with
                  | some x, some y => some (x ++ y)
                  | _, _ => none) with
                | some x, some y => some (x ++ y)
                | _, _ => none) with
              | some x, some y => some (x ++ y)
              | _, _ => none) with
            | some x, some y => some (x ++ y)
            | _, _ => none) with
          | some x, some y => some (x ++ y)
          | _, _ => none) with
      | some s => some (s, [])
      | none => none) := rfl
  rw [hraw, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  dsimp only
  simp only [foldCharsOpt_some, foldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc]

theorem cellState_toString_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 CellState_toString_prog
        (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
        some (.str (cellStateToStringModel row), endSt) := by
  let selfAddr := (mkCellStateHeap row jh).1
  let jh0 := (mkCellStateHeap row jh).2
  let pcVal := (allocOptPcId row.patternCollectionId jh).1
  have hgetSelf := mkCellStateHeap_get row jh
  have hpcMatch := mkCellStateHeap_pcId_preserved row jh
  have hauto : Jvm.formatConcatArg (dbBaseHooks.formatConcatArgExt jh0 hp) 'Z'
      (.i32 (if row.wasAutosaved then 1 else 0)) =
      some (if row.wasAutosaved then "true" else "false") := by
    cases row.wasAutosaved <;> rfl
  have hcat := cellState_evalConcat (dbBaseHooks.formatConcatArgExt jh0 hp)
    (.str ("CellStateId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")"))
    (optStrToDbVal row.name) (optStrToDbVal row.description) (optStrToDbVal row.formatExtension)
    (optStrToDbVal row.serializedCellState) (optStrToDbVal row.serializedCellStateFile)
    (.i64 row.generation) (.i32 (if row.wasAutosaved then 1 else 0)) pcVal
    ("CellStateId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")")
    (match row.name with | none => "null" | some s => s)
    (match row.description with | none => "null" | some s => s)
    (match row.formatExtension with | none => "null" | some s => s)
    (match row.serializedCellState with | none => "null" | some s => s)
    (match row.serializedCellStateFile with | none => "null" | some s => s)
    (Jvm.i64ToDecimalString row.generation)
    (if row.wasAutosaved then "true" else "false")
    (match row.patternCollectionId with
     | none => "null"
     | some pcId => "PatternCollectionId(value=" ++ Jvm.i64ToDecimalString pcId.value ++ ")")
    rfl (formatConcatArg_optStr jh0 hp row.name) (formatConcatArg_optStr jh0 hp row.description)
    (formatConcatArg_optStr jh0 hp row.formatExtension) (formatConcatArg_optStr jh0 hp row.serializedCellState)
    (formatConcatArg_optStr jh0 hp row.serializedCellStateFile) rfl hauto
    (formatConcatArg_optPcId jh0 hp pcVal row.patternCollectionId hpcMatch)
  let st0 := initDbJvmState [(0, .heapRef selfAddr)] hp jh0
  have hl0 : st0.locals 0 = .heapRef selfAddr := rfl
  refine ⟨⟨20, [.str (cellStateToStringModel row)], st0.locals, jh0, hp⟩, ?_⟩
  change Jvm.runJvmRes dbBaseHooks 30 CellState_toString_prog ⟨0, [], st0.locals, jh0, hp⟩ = _
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  step_nb
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  have hstepCat : Jvm.stepInstr dbBaseHooks
      (.invokedynamic "makeConcatWithConstants"
        "CellState(id=\x01, name=\x01, description=\x01, formatExtension=\x01, serializedCellState=\x01, serializedCellStateFile=\x01, generation=\x01, wasAutosaved=\x01, patternCollectionId=\x01)"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Ljava/lang/String;")
      ⟨19,
        [pcVal, .i32 (if row.wasAutosaved then 1 else 0), .i64 row.generation,
         optStrToDbVal row.serializedCellStateFile, optStrToDbVal row.serializedCellState,
         optStrToDbVal row.formatExtension, optStrToDbVal row.description, optStrToDbVal row.name,
         .str ("CellStateId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")")],
        st0.locals, jh0, hp⟩ =
      .inl (some ⟨20, [.str (cellStateToStringModel row)], st0.locals, jh0, hp⟩) := by
    have hstrEq :
        ("CellState(id=" ++ ("CellStateId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")") ++
         ", name=" ++ (match row.name with | none => "null" | some s => s) ++
         ", description=" ++ (match row.description with | none => "null" | some s => s) ++
         ", formatExtension=" ++ (match row.formatExtension with | none => "null" | some s => s) ++
         ", serializedCellState=" ++ (match row.serializedCellState with | none => "null" | some s => s) ++
         ", serializedCellStateFile=" ++ (match row.serializedCellStateFile with | none => "null" | some s => s) ++
         ", generation=" ++ Jvm.i64ToDecimalString row.generation ++
         ", wasAutosaved=" ++ (if row.wasAutosaved then "true" else "false") ++
         ", patternCollectionId=" ++
           (match row.patternCollectionId with
            | none => "null"
            | some pcId => "PatternCollectionId(value=" ++ Jvm.i64ToDecimalString pcId.value ++ ")") ++ ")") =
        cellStateToStringModel row := by
      dsimp only [cellStateToStringModel]
      rw [show "CellState(id=CellStateId(value=" = "CellState(id=" ++ "CellStateId(value=" from rfl]
      simp only [String.append_assoc]
      rfl
    rw [← hstrEq]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hcat]
  rw [runJvmRes_step_nb (by rfl) rfl hstepCat]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

-- CellState.hashCode
theorem cellState_hashCode_equiv (row : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 120 CellState_hashCode_prog
        (initDbJvmState [(0, .heapRef (mkCellStateHeap row jh).1)] hp (mkCellStateHeap row jh).2) =
        some (.i32 (cellStateHashCodeModel row), endSt) := by
  let selfAddr := (mkCellStateHeap row jh).1
  let jh0 := (mkCellStateHeap row jh).2
  let pcVal := (allocOptPcId row.patternCollectionId jh).1
  have hgetSelf := mkCellStateHeap_get row jh
  have hpcMatch := mkCellStateHeap_pcId_preserved row jh
  have stepOptStrHash : ∀ (fuel pc : Nat) (field : String) (o : Option String) (acc : UInt32)
      (locs : Nat → DbVal),
      CellState_hashCode_prog[pc]? = some (.iload 1) →
      CellState_hashCode_prog[pc + 1]? = some (.iconst 31) →
      CellState_hashCode_prog[pc + 2]? = some .imul →
      CellState_hashCode_prog[pc + 3]? = some (.aload 0) →
      CellState_hashCode_prog[pc + 4]? = some (.getfield clsCellState field "Ljava/lang/String;") →
      CellState_hashCode_prog[pc + 5]? = some (.ifnonnull (pc + 8)) →
      CellState_hashCode_prog[pc + 6]? = some (.iconst 0) →
      CellState_hashCode_prog[pc + 7]? = some (.goto (pc + 11)) →
      CellState_hashCode_prog[pc + 8]? = some (.aload 0) →
      CellState_hashCode_prog[pc + 9]? = some (.getfield clsCellState field "Ljava/lang/String;") →
      CellState_hashCode_prog[pc + 10]? = some (.invokevirtual "java/lang/String" "hashCode" "()I") →
      CellState_hashCode_prog[pc + 11]? = some .iadd →
      CellState_hashCode_prog[pc + 12]? = some (.istore 1) →
      locs 0 = .heapRef selfAddr →
      locs 1 = .i32 acc →
      Jvm.stepInstr dbBaseHooks (.getfield clsCellState field "Ljava/lang/String;")
        ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 5, [optStrToDbVal o, .i32 (acc * 31)], locs, jh0, hp⟩) →
      Jvm.stepInstr dbBaseHooks (.getfield clsCellState field "Ljava/lang/String;")
        ⟨pc + 9, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 10, [optStrToDbVal o, .i32 (acc * 31)], locs, jh0, hp⟩) →
      Jvm.runJvmRes dbBaseHooks (fuel + 11) CellState_hashCode_prog ⟨pc, [], locs, jh0, hp⟩ =
      Jvm.runJvmRes dbBaseHooks (match o with | none => fuel + 1 | some _ => fuel)
        CellState_hashCode_prog
        ⟨pc + 13, [], setLocal locs 1 (.i32 (acc * 31 + match o with | none => 0 | some s => Jvm.javaStringHashCode s)), jh0, hp⟩ := by
    intro fuel pc field o acc locs hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hl0 hl1 hgf1 hgf2
    rw [step_iload hp0 hl1]
    rw [runJvmRes_step_nb hp1 rfl rfl]
    rw [runJvmRes_step_nb hp2 rfl rfl]
    rw [step_aload hp3 hl0]
    rw [runJvmRes_step_nb hp4 rfl hgf1]
    rw [runJvmRes_ifnonnull hp5]
    cases o with
    | none =>
      dsimp only [optStrToDbVal, Jvm.JvmVal.isNull, ↓reduceIte]
      rw [runJvmRes_step_nb hp6 rfl rfl]
      rw [runJvmRes_goto hp7]
      rw [runJvmRes_step_nb hp11 rfl rfl]
      rw [runJvmRes_step_nb hp12 rfl rfl]
    | some s =>
      simp only [optStrToDbVal, Jvm.JvmVal.isNull, Bool.false_eq_true, ↓reduceIte]
      rw [step_aload hp8 hl0]
      rw [runJvmRes_step_nb hp9 rfl hgf2]
      rw [runJvmRes_step_nb hp10 rfl rfl]
      rw [runJvmRes_step_nb hp11 rfl rfl]
      rw [runJvmRes_step_nb hp12 rfl rfl]
  let st0 := initDbJvmState [(0, .heapRef selfAddr)] hp jh0
  have hl0 : st0.locals 0 = .heapRef selfAddr := rfl
  let h0 : UInt32 := longHashCodeModel row.id.value
  let locs0 := setLocal st0.locals 1 (.i32 h0)
  have step0 : Jvm.runJvmRes dbBaseHooks 120 CellState_hashCode_prog st0 =
      Jvm.runJvmRes dbBaseHooks 116 CellState_hashCode_prog ⟨4, [], locs0, jh0, hp⟩ := by
    change Jvm.runJvmRes dbBaseHooks 120 CellState_hashCode_prog ⟨0, [], st0.locals, jh0, hp⟩ = _
    rw [step_aload (by rfl) hl0]
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
    step_nb
    step_nb
    rfl
  rw [step0]
  -- Block 1 (pc 4..16): name
  rw [stepOptStrHash 105 4 "name" row.name h0 locs0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f1 := match row.name with | none => 106 | some _ => 105
  let h1 : UInt32 := h0 * 31 + match row.name with | none => 0 | some s => Jvm.javaStringHashCode s
  let locs1 := setLocal locs0 1 (.i32 h1)
  have hf1 : f1 ≥ 105 := by cases h : row.name <;> simp only [f1, h] <;> omega
  obtain ⟨k1, hk1⟩ : ∃ k, f1 = k + 11 := ⟨f1 - 11, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f1 _ ⟨17, [], locs1, jh0, hp⟩ = _
  rw [hk1, stepOptStrHash k1 17 "description" row.description h1 locs1
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f2 := match row.description with | none => k1 + 1 | some _ => k1
  let h2 : UInt32 := h1 * 31 + match row.description with | none => 0 | some s => Jvm.javaStringHashCode s
  let locs2 := setLocal locs1 1 (.i32 h2)
  have hf2 : f2 ≥ 94 := by cases h : row.description <;> simp only [f2, h] <;> omega
  obtain ⟨k2, hk2⟩ : ∃ k, f2 = k + 11 := ⟨f2 - 11, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f2 _ ⟨30, [], locs2, jh0, hp⟩ = _
  rw [hk2, stepOptStrHash k2 30 "formatExtension" row.formatExtension h2 locs2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f3 := match row.formatExtension with | none => k2 + 1 | some _ => k2
  let h3 : UInt32 := h2 * 31 + match row.formatExtension with | none => 0 | some s => Jvm.javaStringHashCode s
  let locs3 := setLocal locs2 1 (.i32 h3)
  have hf3 : f3 ≥ 83 := by cases h : row.formatExtension <;> simp only [f3, h] <;> omega
  obtain ⟨k3, hk3⟩ : ∃ k, f3 = k + 11 := ⟨f3 - 11, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f3 _ ⟨43, [], locs3, jh0, hp⟩ = _
  rw [hk3, stepOptStrHash k3 43 "serializedCellState" row.serializedCellState h3 locs3
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f4 := match row.serializedCellState with | none => k3 + 1 | some _ => k3
  let h4 : UInt32 := h3 * 31 + match row.serializedCellState with | none => 0 | some s => Jvm.javaStringHashCode s
  let locs4 := setLocal locs3 1 (.i32 h4)
  have hf4 : f4 ≥ 72 := by cases h : row.serializedCellState <;> simp only [f4, h] <;> omega
  obtain ⟨k4, hk4⟩ : ∃ k, f4 = k + 11 := ⟨f4 - 11, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f4 _ ⟨56, [], locs4, jh0, hp⟩ = _
  rw [hk4, stepOptStrHash k4 56 "serializedCellStateFile" row.serializedCellStateFile h4 locs4
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f5 := match row.serializedCellStateFile with | none => k4 + 1 | some _ => k4
  let h5 : UInt32 := h4 * 31 + match row.serializedCellStateFile with | none => 0 | some s => Jvm.javaStringHashCode s
  let locs5 := setLocal locs4 1 (.i32 h5)
  have hf5 : f5 ≥ 61 := by cases h : row.serializedCellStateFile <;> simp only [f5, h] <;> omega
  obtain ⟨k5, hk5⟩ : ∃ k, f5 = k + 35 := ⟨f5 - 35, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f5 _ ⟨69, [], locs5, jh0, hp⟩ = _
  rw [hk5]
  -- pc 69..76: generation
  have h5_0 : locs5 0 = .heapRef selfAddr := rfl
  have h5_1 : locs5 1 = .i32 h5 := rfl
  rw [step_iload (by rfl) h5_1]
  step_nb
  step_nb
  rw [step_aload (by rfl) h5_0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  step_nb
  step_nb
  step_nb
  -- pc 77..84: wasAutosaved
  let h6 : UInt32 := h5 * 31 + longHashCodeModel row.generation
  let locs6 := setLocal locs5 1 (.i32 h6)
  have h6_0 : locs6 0 = .heapRef selfAddr := rfl
  have h6_1 : locs6 1 = .i32 h6 := rfl
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks (k5 + 27) _ ⟨77, [], locs6, jh0, hp⟩ = _
  rw [step_iload (by rfl) h6_1]
  step_nb
  step_nb
  rw [step_aload (by rfl) h6_0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  have hbh : Jvm.stepInstr dbBaseHooks (.invokestatic "java/lang/Boolean" "hashCode" "(Z)I")
      ⟨82, [.i32 (if row.wasAutosaved then 1 else 0), .i32 (h6 * 31)], locs6, jh0, hp⟩ =
      .inl (some ⟨83, [.i32 (if row.wasAutosaved then 1231 else 1237), .i32 (h6 * 31)], locs6, jh0, hp⟩) := by
    cases row.wasAutosaved <;> rfl
  rw [runJvmRes_step_nb (by rfl) rfl hbh]
  step_nb
  step_nb
  -- pc 85..100: patternCollectionId
  let h7 : UInt32 := h6 * 31 + (if row.wasAutosaved then 1231 else 1237)
  let locs7 := setLocal locs6 1 (.i32 h7)
  have h7_0 : locs7 0 = .heapRef selfAddr := rfl
  have h7_1 : locs7 1 = .i32 h7 := rfl
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks (k5 + 19) _ ⟨85, [], locs7, jh0, hp⟩ = _
  rw [step_iload (by rfl) h7_1]
  step_nb
  step_nb
  rw [step_aload (by rfl) h7_0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [runJvmRes_ifnonnull (by rfl)]
  cases hpc : row.patternCollectionId with
  | none =>
    simp only [allocOptPcId, Jvm.JvmVal.isNull, ↓reduceIte]
    step_nb
    rw [runJvmRes_goto (by rfl)]
    step_nb
    step_nb
    have h8_1 : (setLocal locs7 1 (.i32 (h7 * 31 + 0))) 1 = .i32 (h7 * 31 + 0) := rfl
    rw [step_iload (by rfl) h8_1]
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
    exact ⟨_, by dsimp only [dbBaseHooks]; simp [cellStateHashCodeModel, h0, h1, h2, h3, h4, h5, h6, h7, longHashCodeModel, hpc]; exact ⟨rfl, rfl⟩⟩
  | some pcId =>
    rw [hpc] at hpcMatch
    obtain ⟨pcAddr, hpcEq, hpcGet⟩ := hpcMatch
    have hpcEq' : pcVal = .heapRef pcAddr := by dsimp only [pcVal]; rw [hpc]; exact hpcEq
    simp only [allocOptPcId, Jvm.JvmVal.isNull, Bool.false_eq_true, ↓reduceIte]
    rw [step_aload (by rfl) h7_0]
    have hgfPc := step_db_getfield dbBaseHooks hgetSelf (pc := 94) (rest := [.i32 (h7 * 31)])
      (locs := locs7) (hp := hp) (field := "patternCollectionId")
      (desc := "Lcom/alexvanyo/composelife/database/PatternCollectionId;") (v := pcVal) rfl
    rw [hpcEq'] at hgfPc
    rw [runJvmRes_step_nb (by rfl) rfl hgfPc]
    have hunbox : Jvm.stepInstr dbBaseHooks
        (.invokevirtual "com/alexvanyo/composelife/database/PatternCollectionId" "unbox-impl" "()J")
        ⟨95, [.heapRef pcAddr, .i32 (h7 * 31)], locs7, jh0, hp⟩ =
        .inl (some ⟨96, [.i64 pcId.value, .i32 (h7 * 31)], locs7, jh0, hp⟩) := by
      change (match jh0.get? pcAddr with
        | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
          match (fields.find? (fun (p : String × DbVal) => p.1 == "value")).map Prod.snd with
          | some (.i64 v) => Sum.inl (some (Jvm.JvmState.mk 96 (.i64 v :: [.i32 (h7 * 31)]) locs7 jh0 hp))
          | _ => Sum.inr none
        | _ => Sum.inr none) = _
      rw [hpcGet]; rfl
    rw [runJvmRes_step_nb (by rfl) rfl hunbox]
    step_nb
    step_nb
    step_nb
    have h8_1 : (setLocal locs7 1 (.i32 (h7 * (31 : UInt32) + (pcId.value ^^^ (pcId.value >>> 32)).toUInt32))) 1 =
        .i32 (h7 * (31 : UInt32) + (pcId.value ^^^ (pcId.value >>> 32)).toUInt32) := rfl
    rw [step_iload (by rfl) h8_1]
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
    exact ⟨_, by dsimp only [dbBaseHooks]; simp [cellStateHashCodeModel, h0, h1, h2, h3, h4, h5, h6, h7, longHashCodeModel, hpc]; exact ⟨rfl, rfl⟩⟩

-- CellState.equals: same-reference, non-CellState, and full structural equality
theorem cellState_equals_same_ref (addr : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellState_equals_prog
        (initDbJvmState [(0, .heapRef addr), (1, .heapRef addr)] hp jh) = some (.i32 1, endSt) := by
  let st0 := initDbJvmState [(0, .heapRef addr), (1, .heapRef addr)] hp jh
  have hl0 : st0.locals 0 = .heapRef addr := rfl
  have hl1 : st0.locals 1 = .heapRef addr := rfl
  refine ⟨⟨4, [.i32 1], st0.locals, jh, hp⟩, ?_⟩
  change Jvm.runJvmRes dbBaseHooks 15 CellState_equals_prog ⟨0, [], st0.locals, jh, hp⟩ = _
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl1]
  rw [runJvmRes_if_acmpne_heapRef (by rfl)]
  simp only [beq_self_eq_true, ↓reduceIte]
  step_nb
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
  rfl

theorem cellState_equals_null (addr : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 20 CellState_equals_prog
        (initDbJvmState [(0, .heapRef addr), (1, .null)] hp jh) = some (.i32 0, endSt) := by
  jvm_prove

theorem cellState_equals_equiv (row1 row2 : CellStateRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 100 CellState_equals_prog
        (initDbJvmState
          [(0, .heapRef (mkCellStateHeap row1 jh).1),
           (1, .heapRef (mkCellStateHeap row2 (mkCellStateHeap row1 jh).2).1)]
          hp (mkCellStateHeap row2 (mkCellStateHeap row1 jh).2).2) =
        some (.i32 (if row1 == row2 then 1 else 0), endSt) := by
  let addr1 := (mkCellStateHeap row1 jh).1
  let jh1 := (mkCellStateHeap row1 jh).2
  let addr2 := (mkCellStateHeap row2 jh1).1
  let jh2 := (mkCellStateHeap row2 jh1).2
  have hlt1 : addr1 < jh1.objects.size := mkCellStateHeap_addr_lt row1 jh
  have hne : addr1 ≠ addr2 := by
    have hle : jh1.objects.size ≤ addr2 := allocOptPcId_size_le row2.patternCollectionId jh1
    omega
  have hinst1 : jh2.get? addr1 = some (.instance clsCellState
      [("patternCollectionId", (allocOptPcId row1.patternCollectionId jh).1),
       ("wasAutosaved", .i32 (if row1.wasAutosaved then 1 else 0)),
       ("generation", .i64 row1.generation),
       ("serializedCellStateFile", optStrToDbVal row1.serializedCellStateFile),
       ("serializedCellState", optStrToDbVal row1.serializedCellState),
       ("formatExtension", optStrToDbVal row1.formatExtension),
       ("description", optStrToDbVal row1.description),
       ("name", optStrToDbVal row1.name),
       ("id", .i64 row1.id.value)]) := by
    rw [mkCellStateHeap_preserve hlt1]; exact mkCellStateHeap_get row1 jh
  have hinst2 : jh2.get? addr2 = some (.instance clsCellState
      [("patternCollectionId", (allocOptPcId row2.patternCollectionId jh1).1),
       ("wasAutosaved", .i32 (if row2.wasAutosaved then 1 else 0)),
       ("generation", .i64 row2.generation),
       ("serializedCellStateFile", optStrToDbVal row2.serializedCellStateFile),
       ("serializedCellState", optStrToDbVal row2.serializedCellState),
       ("formatExtension", optStrToDbVal row2.formatExtension),
       ("description", optStrToDbVal row2.description),
       ("name", optStrToDbVal row2.name),
       ("id", .i64 row2.id.value)]) := mkCellStateHeap_get row2 jh1
  have hpc1 : dbValToOptPcId? jh2 (allocOptPcId row1.patternCollectionId jh).1 =
      some (row1.patternCollectionId.map (·.value)) := by
    have hm := mkCellStateHeap_pcId_preserved row1 jh
    cases h : row1.patternCollectionId with
    | none => rfl
    | some pcId =>
      rw [h] at hm
      obtain ⟨pa, hpaEq, hpaGet⟩ := hm
      have hpaVal : pa = jh.objects.size := by
        simp only [allocOptPcId, Jvm.JvmHeap.alloc, Jvm.JvmVal.heapRef.injEq] at hpaEq
        exact hpaEq.symm
      have hpaLt : pa < jh1.objects.size := by
        rw [hpaVal]
        simp [jh1, mkCellStateHeap, allocOptPcId, h, Jvm.JvmHeap.alloc]; omega
      rw [hpaEq]
      simp only [dbValToOptPcId?]
      rw [mkCellStateHeap_preserve hpaLt, hpaGet]
      rfl
  have hpc2 := mkCellStateHeap_dbValToOptPcId row2 jh1
  have hareOptStr : ∀ (a b : Option String) (pc : Nat) (locs : Nat → DbVal),
      Jvm.stepInstr dbBaseHooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, [optStrToDbVal b, optStrToDbVal a], locs, jh2, hp⟩ =
        .inl (some ⟨pc + 1, [.bool (a == b)], locs, jh2, hp⟩) := by
    intro a b pc locs
    cases a <;> cases b <;> rfl
  let st0 := initDbJvmState [(0, .heapRef addr1), (1, .heapRef addr2)] hp jh2
  have hl0 : st0.locals 0 = .heapRef addr1 := rfl
  have hl1 : st0.locals 1 = .heapRef addr2 := rfl
  have hl0' : (setLocal st0.locals 2 (.heapRef addr2)) 0 = .heapRef addr1 := rfl
  have hl2' : (setLocal st0.locals 2 (.heapRef addr2)) 2 = .heapRef addr2 := rfl
  have hneBool : (addr1 == addr2) = false := beq_eq_false_iff_ne.mpr hne
  -- pc 0..11: if_acmpne, instanceof, checkcast, astore 2
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks 100 CellState_equals_prog ⟨0, [], st0.locals, jh2, hp⟩ = _
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl1]
  rw [runJvmRes_if_acmpne_heapRef (by rfl)]
  simp only [hneBool, Bool.false_eq_true, ↓reduceIte]
  rw [step_aload (by rfl) hl1]
  rw [runJvmRes_step_nb (by rfl) rfl
    (by unfold Jvm.stepInstr; dsimp only; simp [Jvm.evalInstanceOf?, hinst2, Jvm.HeapObj.matchesType, clsCellState]; rfl)]
  rw [runJvmRes_ifne_i32 (by rfl)]
  rw [step_aload (by rfl) hl1]
  rw [runJvmRes_step_nb (by rfl) rfl
    (by unfold Jvm.stepInstr; dsimp only; simp [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, hinst2, Jvm.HeapObj.matchesType, clsCellState]; rfl)]
  step_nb
  -- Field 1: id
  rw [step_aload (by rfl) hl0']
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
  rw [step_aload (by rfl) hl2']
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
  step_nb
  rw [runJvmRes_ifne_i32 (by rfl)]
  by_cases h_id : row1.id.value == row2.id.value
  · have h_id_eq : row1.id = row2.id := by
      rcases h1 : row1.id with ⟨v1⟩; rcases h2 : row2.id with ⟨v2⟩
      rw [h1, h2] at h_id; simp only [beq_iff_eq] at h_id; rw [h_id]
    have h1ne0 : ((1 : UInt32) == 0) = false := rfl
    simp only [h_id, ↓reduceIte, h1ne0, Bool.false_eq_true]
    -- Field 2: name
    rw [step_aload (by rfl) hl0']
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
    rw [step_aload (by rfl) hl2']
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
    rw [runJvmRes_step_nb (by rfl) rfl (hareOptStr row1.name row2.name _ _)]
    rw [runJvmRes_ifne_bool (by rfl)]
    by_cases h_name : row1.name == row2.name
    · simp only [h_name, ↓reduceIte]
      -- Field 3: description
      rw [step_aload (by rfl) hl0']
      rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
      rw [step_aload (by rfl) hl2']
      rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
      rw [runJvmRes_step_nb (by rfl) rfl (hareOptStr row1.description row2.description _ _)]
      rw [runJvmRes_ifne_bool (by rfl)]
      by_cases h_desc : row1.description == row2.description
      · simp only [h_desc, ↓reduceIte]
        -- Field 4: formatExtension
        rw [step_aload (by rfl) hl0']
        rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
        rw [step_aload (by rfl) hl2']
        rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
        rw [runJvmRes_step_nb (by rfl) rfl (hareOptStr row1.formatExtension row2.formatExtension _ _)]
        rw [runJvmRes_ifne_bool (by rfl)]
        by_cases h_ext : row1.formatExtension == row2.formatExtension
        · simp only [h_ext, ↓reduceIte]
          -- Field 5: serializedCellState
          rw [step_aload (by rfl) hl0']
          rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
          rw [step_aload (by rfl) hl2']
          rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
          rw [runJvmRes_step_nb (by rfl) rfl (hareOptStr row1.serializedCellState row2.serializedCellState _ _)]
          rw [runJvmRes_ifne_bool (by rfl)]
          by_cases h_ser : row1.serializedCellState == row2.serializedCellState
          · simp only [h_ser, ↓reduceIte]
            -- Field 6: serializedCellStateFile
            rw [step_aload (by rfl) hl0']
            rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
            rw [step_aload (by rfl) hl2']
            rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
            rw [runJvmRes_step_nb (by rfl) rfl (hareOptStr row1.serializedCellStateFile row2.serializedCellStateFile _ _)]
            rw [runJvmRes_ifne_bool (by rfl)]
            by_cases h_serF : row1.serializedCellStateFile == row2.serializedCellStateFile
            · simp only [h_serF, ↓reduceIte]
              -- Field 7: generation
              rw [step_aload (by rfl) hl0']
              rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
              rw [step_aload (by rfl) hl2']
              rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
              step_nb
              rw [runJvmRes_ifeq (by rfl)]
              by_cases h_gen : row1.generation == row2.generation
              · have h_gen_eq : row1.generation = row2.generation := by simpa using h_gen
                have hlcmp : ((if row1.generation == row2.generation then (0 : UInt32)
                    else if row1.generation.toBitVec.slt row2.generation.toBitVec then 4294967295 else 1) == 0) = true := by
                  simp [h_gen]
                simp only [hlcmp, ↓reduceIte]
                -- Field 8: wasAutosaved
                rw [step_aload (by rfl) hl0']
                rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
                rw [step_aload (by rfl) hl2']
                rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
                by_cases h_auto : row1.wasAutosaved = row2.wasAutosaved
                · rw [runJvmRes_if_icmpeq (by rfl)]
                  simp only [h_auto, beq_self_eq_true, ↓reduceIte]
                  -- Field 9: patternCollectionId
                  rw [step_aload (by rfl) hl0']
                  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
                  rw [step_aload (by rfl) hl2']
                  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
                  have harePc : ∀ (v1 v2 : DbVal) (o1 o2 : Option UInt64),
                      (v1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e) &&
                        v2.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e)) = false →
                      dbValToOptPcId? jh2 v1 = some o1 →
                      dbValToOptPcId? jh2 v2 = some o2 →
                      Jvm.stepInstr dbBaseHooks
                        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
                        ⟨80, [v2, v1], setLocal st0.locals 2 (.heapRef addr2), jh2, hp⟩ =
                        .inl (some ⟨81, [.i32 (if o1 == o2 then 1 else 0)], setLocal st0.locals 2 (.heapRef addr2), jh2, hp⟩) := by
                    intro v1 v2 o1 o2 hnm h1 h2
                    change (if (v1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e) &&
                          v2.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e)) = true then
                        Sum.inl (some (Jvm.JvmState.mk 81 (.bool (Jvm.JvmVal.beqVal dbBaseHooks.beqExt v1 v2) :: [])
                          (setLocal st0.locals 2 (.heapRef addr2)) jh2 hp))
                      else match dbValToOptPcId? jh2 v1, dbValToOptPcId? jh2 v2 with
                        | some a, some b => Sum.inl (some (Jvm.JvmState.mk 81 (.i32 (if a == b then 1 else 0) :: [])
                          (setLocal st0.locals 2 (.heapRef addr2)) jh2 hp))
                        | _, _ => Sum.inr none) = _
                    rw [hnm, h1, h2]; rfl
                  cases h1p : row1.patternCollectionId <;> cases h2p : row2.patternCollectionId
                  · have hrowEq : (row1 == row2) = true := by
                      cases row1; cases row2
                      simp only [beq_iff_eq, CellStateRow.mk.injEq] at *
                      refine ⟨h_id_eq, ?_, ?_, ?_, ?_, ?_, h_gen_eq, h_auto, ?_⟩
                      all_goals simp_all
                    rw [hrowEq]; dsimp only [allocOptPcId, h1p, h2p]
                    step_nb
                    rw [runJvmRes_ifne_bool (by rfl)]
                    step_nb
                    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                    exact ⟨_, rfl⟩
                  · rename_i p2
                    have hrowNe : (row1 == row2) = false := by
                      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1p; rw [h1p] at h2p; cases h2p
                    rw [hrowNe]
                    simp only [h1p, h2p, Option.map] at hpc1 hpc2
                    have hnm : ((allocOptPcId none jh).1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e) &&
                        (allocOptPcId (some p2) jh1).1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e)) = false := by
                      rw [equalsModeled_of_dbValToOptPcId_some hpc2]; simp
                    rw [runJvmRes_step_nb (by rfl) rfl (harePc _ _ _ _ hnm hpc1 hpc2)]
                    rw [runJvmRes_ifne_i32 (by rfl)]
                    step_nb
                    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                    exact ⟨_, rfl⟩
                  · rename_i p1
                    have hrowNe : (row1 == row2) = false := by
                      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1p; rw [h1p] at h2p; cases h2p
                    rw [hrowNe]
                    simp only [h1p, h2p, Option.map] at hpc1 hpc2
                    have hnm : ((allocOptPcId (some p1) jh).1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e) &&
                        (allocOptPcId none jh1).1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e)) = false := by
                      rw [equalsModeled_of_dbValToOptPcId_some hpc1]; simp
                    rw [runJvmRes_step_nb (by rfl) rfl (harePc _ _ _ _ hnm hpc1 hpc2)]
                    rw [runJvmRes_ifne_i32 (by rfl)]
                    step_nb
                    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                    exact ⟨_, rfl⟩
                  · rename_i p1 p2
                    simp only [h1p, h2p, Option.map] at hpc1 hpc2
                    have hnm : ((allocOptPcId (some p1) jh).1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e) &&
                        (allocOptPcId (some p2) jh1).1.equalsModeled jh2 (fun e => dbBaseHooks.beqExt e e)) = false := by
                      rw [equalsModeled_of_dbValToOptPcId_some hpc1]; simp
                    rw [runJvmRes_step_nb (by rfl) rfl (harePc _ _ _ _ hnm hpc1 hpc2)]
                    rw [runJvmRes_ifne_i32 (by rfl)]
                    by_cases hpv : p1.value == p2.value
                    · have hpEq : p1 = p2 := by cases p1; cases p2; simpa using hpv
                      have hrowEq : (row1 == row2) = true := by
                        cases row1; cases row2
                        simp only [beq_iff_eq, CellStateRow.mk.injEq] at *
                        refine ⟨h_id_eq, ?_, ?_, ?_, ?_, ?_, h_gen_eq, h_auto, ?_⟩
                        all_goals simp_all
                      rw [hrowEq]
                      have hoptEq : ((some p1.value : Option UInt64) == some p2.value) = true := by simpa using hpv
                      simp only [hoptEq, ↓reduceIte, h1ne0, Bool.false_eq_true]
                      step_nb
                      rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                      exact ⟨_, rfl⟩
                    · have hpNe : p1 ≠ p2 := by intro h; subst h; simp at hpv
                      have hrowNe : (row1 == row2) = false := by
                        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1p; rw [h1p] at h2p
                        exact hpNe (Option.some.inj h2p)
                      rw [hrowNe]
                      have hoptNe : ((some p1.value : Option UInt64) == some p2.value) = false := by
                        simp [hpv]
                      simp only [hoptNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      step_nb
                      rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                      exact ⟨_, rfl⟩
                · have hautoNe : ((if row1.wasAutosaved then (1 : UInt32) else 0) ==
                      (if row2.wasAutosaved then 1 else 0)) = false := by
                    cases h1a : row1.wasAutosaved <;> cases h2a : row2.wasAutosaved <;> simp_all
                  have hrowNe : (row1 == row2) = false := by
                    rw [beq_eq_false_iff_ne]; intro heq; exact h_auto (congrArg CellStateRow.wasAutosaved heq)
                  rw [hrowNe]
                  rw [runJvmRes_if_icmpeq (by rfl)]
                  simp only [hautoNe, Bool.false_eq_true, ↓reduceIte]
                  step_nb
                  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                  exact ⟨_, rfl⟩
              · have hrowNe : (row1 == row2) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_gen; simp at h_gen
                rw [hrowNe]
                have hlcmpNe : ((if row1.generation == row2.generation then (0 : UInt32)
                    else if row1.generation.toBitVec.slt row2.generation.toBitVec then 4294967295 else 1) == 0) = false := by
                  simp only [h_gen, Bool.false_eq_true, ↓reduceIte]; split <;> decide
                simp only [hlcmpNe, Bool.false_eq_true, ↓reduceIte]
                step_nb
                rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
                exact ⟨_, rfl⟩
            · have hrowNe : (row1 == row2) = false := by
                rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_serF; simp at h_serF
              rw [hrowNe]; simp only [h_serF, Bool.false_eq_true, ↓reduceIte]
              step_nb
              rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
          · have hrowNe : (row1 == row2) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_ser; simp at h_ser
            rw [hrowNe]; simp only [h_ser, Bool.false_eq_true, ↓reduceIte]
            step_nb
            rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
        · have hrowNe : (row1 == row2) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_ext; simp at h_ext
          rw [hrowNe]; simp only [h_ext, Bool.false_eq_true, ↓reduceIte]
          step_nb
          rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
      · have hrowNe : (row1 == row2) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_desc; simp at h_desc
        rw [hrowNe]; simp only [h_desc, Bool.false_eq_true, ↓reduceIte]
        step_nb
        rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
    · have hrowNe : (row1 == row2) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_name; simp at h_name
      rw [hrowNe]; simp only [h_name, Bool.false_eq_true, ↓reduceIte]
      step_nb
      rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
  · have hrowNe : (row1 == row2) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_id; simp at h_id
    rw [hrowNe]; simp only [h_id, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    step_nb
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩

/-- Discharge of `ComposeLife.Database.Contract.CellStateEntityContract` against compiled
    `CellState.class` JVM bytecode. -/
theorem cellState_entity_contract :
    CellStateEntityContract
      (Ext := DbExt) (Heap := DbHeap)
      mkCellStateHeap optStrToDbVal optPcIdMatchesHeap
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getId_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getName_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getDescription_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getFormatExtension_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getSerializedCellState_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getSerializedCellStateFile_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getGeneration_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getWasAutosaved_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 CellState_getPatternCollectionId_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 120 CellState_hashCode_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 30 CellState_toString_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun a1 a2 jh hp => (Jvm.runJvmRes dbBaseHooks 100 CellState_equals_prog (initDbJvmState [(0, .heapRef a1), (1, .heapRef a2)] hp jh)).map Prod.fst) where
  getId := fun row jh hp => by dsimp only; rcases cellState_getId_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getName := fun row jh hp => by dsimp only; rcases cellState_getName_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getDescription := fun row jh hp => by dsimp only; rcases cellState_getDescription_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getFormatExtension := fun row jh hp => by dsimp only; rcases cellState_getFormatExtension_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getSerializedCellState := fun row jh hp => by dsimp only; rcases cellState_getSerializedCellState_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getSerializedCellStateFile := fun row jh hp => by dsimp only; rcases cellState_getSerializedCellStateFile_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getGeneration := fun row jh hp => by dsimp only; rcases cellState_getGeneration_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getWasAutosaved := fun row jh hp => by dsimp only; rcases cellState_getWasAutosaved_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getPatternCollectionId := fun row jh hp => by
    dsimp only
    rcases cellState_getPatternCollectionId_equiv row jh hp with ⟨_, h⟩
    exact ⟨(allocOptPcId row.patternCollectionId jh).1, by rw [h]; rfl, mkCellStateHeap_pcId_preserved row jh⟩
  hashCode := fun row jh hp => by dsimp only; rcases cellState_hashCode_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  toString := fun row jh hp => by dsimp only; rcases cellState_toString_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  equals := fun row1 row2 jh hp => by dsimp only; rcases cellState_equals_equiv row1 row2 jh hp with ⟨_, h⟩; rw [h]; rfl

-- ============================================================================
-- 2. PatternCollection (18 methods)
-- ============================================================================

theorem patternCollection_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollection_clinit_prog (initDbJvmState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPatternCollection "$stable" = some (.i32 8) := by
  jvm_prove

theorem patternCollection_init_equiv
    (idVal : UInt64) (url : String) (okTs errTs msg : Option String)
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let (addr, jh0) := jh.alloc (.instance clsPatternCollection [])
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 35 PatternCollection_init_prog
        (initDbJvmState
          [(0, .heapRef addr), (1, .i64 idVal), (3, .str url),
           (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
           (6, optStrToDbVal msg)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? addr = some (.instance clsPatternCollection
        [("synchronizationFailureMessage", optStrToDbVal msg),
         ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal errTs),
         ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal okTs),
         ("sourceUrl", .str url),
         ("id", .i64 idVal)]) := by
  rcases jh with ⟨⟨xs⟩, statics⟩
  have hsize : ({ toList := xs } : Array (Jvm.HeapObj DbExt)).size = xs.length := rfl
  have hpush : ({ toList := xs } : Array (Jvm.HeapObj DbExt)).push (.instance clsPatternCollection []) =
      { toList := xs ++ [.instance clsPatternCollection []] } := by simp
  dsimp only [Jvm.JvmHeap.alloc]
  rw [hsize, hpush]
  have hget0 : (⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩ : Jvm.JvmHeap DbExt).get? xs.length =
      some (.instance clsPatternCollection []) := by
    simp [Jvm.JvmHeap.get?]
  let locs0 := (initDbJvmState
    [(0, .heapRef xs.length), (1, .i64 idVal), (3, .str url),
     (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
     (6, optStrToDbVal msg)]
    hp ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩).locals
  refine ⟨⟨20, [], locs0,
    ⟨⟨xs ++ [.instance clsPatternCollection
      [("synchronizationFailureMessage", optStrToDbVal msg),
       ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal errTs),
       ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal okTs),
       ("sourceUrl", .str url),
       ("id", .i64 idVal)]]⟩, statics⟩, hp⟩, ?_, by simp [Jvm.JvmHeap.get?]⟩
  have hl0 : locs0 0 = .heapRef xs.length := rfl
  have hl1 : locs0 1 = .i64 idVal := rfl
  have hl3 : locs0 3 = .str url := rfl
  have hl4 : locs0 4 = optInstantToDbVal okTs := rfl
  have hl5 : locs0 5 = optInstantToDbVal errTs := rfl
  have hl6 : locs0 6 = optStrToDbVal msg := rfl
  rw [show initDbJvmState
      [(0, .heapRef xs.length), (1, .i64 idVal), (3, .str url),
       (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
       (6, optStrToDbVal msg)]
      hp ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩ =
      ⟨0, [], locs0, ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩, hp⟩ from rfl]
  -- checkNotNullParameter(sourceUrl)
  rw [step_aload (by rfl) hl3]
  have hldc : Jvm.stepInstr dbBaseHooks (.ldcStr "sourceUrl")
      ⟨1, [.str url], locs0, ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩, hp⟩ =
      .inl (some ⟨2, [.str "sourceUrl", .str url], locs0, ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩, hp⟩) := rfl
  rw [runJvmRes_step_nb (by rfl) rfl hldc]
  have hchk : Jvm.stepInstr dbBaseHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨2, [.str "sourceUrl", .str url], locs0, ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩, hp⟩ =
      .inl (some ⟨3, [], locs0, ⟨⟨xs ++ [.instance clsPatternCollection []]⟩, statics⟩, hp⟩) := rfl
  rw [runJvmRes_step_nb (by rfl) rfl hchk]
  -- Object.<init>
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_object_init (fun _ => rfl) hget0)]
  -- 5 putfield groups
  rw [step_aload (by rfl) hl0, step_lload (by rfl) hl1, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl3, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl4, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl5, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl6, runJvmRes_step_nb (by rfl) rfl step_putfield_last]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
  rfl

theorem patternCollection_init_1_equiv
    (idVal : UInt64) (url : String) (okTs errTs msg : Option String)
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let (addr, jh0) := jh.alloc (.instance clsPatternCollection [])
    ∃ endSt,
      Jvm.runJvmRes entityLayer1Hooks 20 PatternCollection_init_1_prog
        (initDbJvmState
          [(0, .heapRef addr), (1, .i64 idVal), (3, .str url),
           (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
           (6, optStrToDbVal msg), (7, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? addr = some (.instance clsPatternCollection
        [("synchronizationFailureMessage", optStrToDbVal msg),
         ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal errTs),
         ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal okTs),
         ("sourceUrl", .str url),
         ("id", .i64 idVal)]) := by
  dsimp only
  obtain ⟨endSt0, hrun0, hget0⟩ :=
    patternCollection_init_equiv idVal url okTs errTs msg hp jh
  let addr := (jh.alloc (.instance clsPatternCollection [])).1
  let jh0 := (jh.alloc (.instance clsPatternCollection [])).2
  let locs0 := (initDbJvmState
    [(0, .heapRef addr), (1, .i64 idVal), (3, .str url),
     (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
     (6, optStrToDbVal msg), (7, .null)] hp jh0).locals
  refine ⟨⟨7, [], locs0, endSt0.jvmHeap, endSt0.heap⟩, ?_, hget0⟩
  have hl0 : locs0 0 = .heapRef addr := rfl
  have hl1 : locs0 1 = .i64 idVal := rfl
  have hl3 : locs0 3 = .str url := rfl
  have hl4 : locs0 4 = optInstantToDbVal okTs := rfl
  have hl5 : locs0 5 = optInstantToDbVal errTs := rfl
  have hl6 : locs0 6 = optStrToDbVal msg := rfl
  change Jvm.runJvmRes entityLayer1Hooks 20 PatternCollection_init_1_prog ⟨0, [], locs0, jh0, hp⟩ = _
  rw [step_aload (by rfl) hl0, step_lload (by rfl) hl1, step_aload (by rfl) hl3,
      step_aload (by rfl) hl4, step_aload (by rfl) hl5, step_aload (by rfl) hl6]
  have hcall : Jvm.stepInstr entityLayer1Hooks
      (.invokespecial clsPatternCollection "<init>"
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)V")
      ⟨6, [optStrToDbVal msg, optInstantToDbVal errTs, optInstantToDbVal okTs, .str url,
           .i64 idVal, .heapRef addr], locs0, jh0, hp⟩ =
      .inl (some ⟨7, [], locs0, endSt0.jvmHeap, endSt0.heap⟩) := by
    change (match Jvm.runJvmRes dbBaseHooks 35 PatternCollection_init_prog
        (initDbJvmState
          [(0, .heapRef addr), (1, .i64 idVal), (3, .str url),
           (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
           (6, optStrToDbVal msg)] hp jh0) with
      | some (.unit, endSt) => Sum.inl (some (Jvm.JvmState.mk 7 [] locs0 endSt.jvmHeap endSt.heap))
      | _ => Sum.inr none) = _
    dsimp only [addr, jh0, Jvm.JvmHeap.alloc]
    rw [hrun0]
  rw [runJvmRes_step_nb (by rfl) rfl hcall]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

private theorem step_patternCollection_getter (prog : List JvmInstr) (field desc : String) (retInstr : JvmInstr)
    (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) (expected : DbVal)
    (hprog : prog = [.aload 0, .getfield clsPatternCollection field desc, retInstr])
    (hret : ∀ st, st.stack = [expected] → Jvm.stepInstr dbBaseHooks retInstr st = .inr (some expected))
    (hnbRet : Jvm.isBranchInstr retInstr = false)
    (hfind : ([("synchronizationFailureMessage", optStrToDbVal row.syncFailureMessage),
       ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal row.lastUnsuccessfulSync),
       ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal row.lastSuccessfulSync),
       ("sourceUrl", .str row.sourceUrl),
       ("id", .i64 row.id.value)].find? (fun (f, _) => f == field)).map Prod.snd = some expected) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 prog
        (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
        some (expected, endSt) := by
  subst hprog
  let st0 := initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2
  have hl0 : st0.locals 0 = .heapRef (mkPatternCollectionHeap row jh).1 := rfl
  refine ⟨⟨2, [expected], st0.locals, (mkPatternCollectionHeap row jh).2, hp⟩, ?_⟩
  change Jvm.runJvmRes dbBaseHooks 10 _ ⟨0, [], st0.locals, (mkPatternCollectionHeap row jh).2, hp⟩ = _
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks (mkPatternCollectionHeap_get row jh) hfind)]
  rw [runJvmRes_ret_nb (by rfl) hnbRet (hret _ rfl)]

-- All 5 PatternCollection getters + 5 componentN methods
theorem patternCollection_getId_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getId_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (.i64 row.id.value, endSt) :=
  step_patternCollection_getter _ "id" "J" .lreturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_getSourceUrl_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getSourceUrl_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (.str row.sourceUrl, endSt) :=
  step_patternCollection_getter _ "sourceUrl" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_getLastSuccessfulSync_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getLastSuccessfulSynchronizationTimestamp_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (optInstantToDbVal row.lastSuccessfulSync, endSt) :=
  step_patternCollection_getter _ "lastSuccessfulSynchronizationTimestamp" "Lkotlin/time/Instant;" .areturn
    row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_getLastUnsuccessfulSync_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getLastUnsuccessfulSynchronizationTimestamp_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (optInstantToDbVal row.lastUnsuccessfulSync, endSt) :=
  step_patternCollection_getter _ "lastUnsuccessfulSynchronizationTimestamp" "Lkotlin/time/Instant;" .areturn
    row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_getSyncFailureMessage_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getSynchronizationFailureMessage_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (optStrToDbVal row.syncFailureMessage, endSt) :=
  step_patternCollection_getter _ "synchronizationFailureMessage" "Ljava/lang/String;" .areturn
    row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_component1_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_component1_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (.i64 row.id.value, endSt) :=
  step_patternCollection_getter _ "id" "J" .lreturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_component2_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_component2_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (.str row.sourceUrl, endSt) :=
  step_patternCollection_getter _ "sourceUrl" "Ljava/lang/String;" .areturn row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_component3_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_component3_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (optInstantToDbVal row.lastSuccessfulSync, endSt) :=
  step_patternCollection_getter _ "lastSuccessfulSynchronizationTimestamp" "Lkotlin/time/Instant;" .areturn
    row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_component4_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_component4_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (optInstantToDbVal row.lastUnsuccessfulSync, endSt) :=
  step_patternCollection_getter _ "lastUnsuccessfulSynchronizationTimestamp" "Lkotlin/time/Instant;" .areturn
    row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

theorem patternCollection_component5_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollection_component5_prog
      (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
      some (optStrToDbVal row.syncFailureMessage, endSt) :=
  step_patternCollection_getter _ "synchronizationFailureMessage" "Ljava/lang/String;" .areturn
    row jh hp _ rfl (fun _ h => by unfold Jvm.stepInstr; rw [h]) rfl rfl

-- PatternCollection.copy-m5ZYQgA
theorem patternCollection_copy_equiv
    (selfVal : DbVal) (idVal : UInt64) (url : String) (okTs errTs msg : Option String)
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ newAddr endSt,
      Jvm.runJvmRes entityLayer2Hooks 25 PatternCollection_copy_prog
        (initDbJvmState
          [(0, selfVal), (1, .i64 idVal), (3, .str url),
           (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
           (6, optStrToDbVal msg)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsPatternCollection
        [("synchronizationFailureMessage", optStrToDbVal msg),
         ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal errTs),
         ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal okTs),
         ("sourceUrl", .str url),
         ("id", .i64 idVal)]) := by
  obtain ⟨endSt1, hrun1, hget1⟩ :=
    patternCollection_init_1_equiv idVal url okTs errTs msg hp jh
  let newAddr := (jh.alloc (.instance clsPatternCollection [])).1
  let jh0 := (jh.alloc (.instance clsPatternCollection [])).2
  let locs0 := (initDbJvmState
    [(0, selfVal), (1, .i64 idVal), (3, .str url),
     (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
     (6, optStrToDbVal msg)] hp jh).locals
  refine ⟨newAddr, ⟨12, [.heapRef newAddr], locs0, endSt1.jvmHeap, endSt1.heap⟩, ?_, hget1⟩
  have hl1 : locs0 1 = .i64 idVal := rfl
  have hl3 : locs0 3 = .str url := rfl
  have hl4 : locs0 4 = optInstantToDbVal okTs := rfl
  have hl5 : locs0 5 = optInstantToDbVal errTs := rfl
  have hl6 : locs0 6 = optStrToDbVal msg := rfl
  change Jvm.runJvmRes entityLayer2Hooks 25 PatternCollection_copy_prog ⟨0, [], locs0, jh, hp⟩ = _
  rw [step_aload (by rfl) hl3]
  step_nb
  step_nb
  step_nb
  step_nb
  rw [step_lload (by rfl) hl1, step_aload (by rfl) hl3, step_aload (by rfl) hl4,
      step_aload (by rfl) hl5, step_aload (by rfl) hl6]
  step_nb
  have hcall : Jvm.stepInstr entityLayer2Hooks
      (.invokespecial clsPatternCollection "<init>"
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
      ⟨11, [.null, optStrToDbVal msg, optInstantToDbVal errTs, optInstantToDbVal okTs,
            .str url, .i64 idVal, .heapRef newAddr, .heapRef newAddr], locs0, jh0, hp⟩ =
      .inl (some ⟨12, [.heapRef newAddr], locs0, endSt1.jvmHeap, endSt1.heap⟩) := by
    change (match Jvm.runJvmRes entityLayer1Hooks 20 PatternCollection_init_1_prog
        (initDbJvmState
          [(0, .heapRef newAddr), (1, .i64 idVal), (3, .str url),
           (4, optInstantToDbVal okTs), (5, optInstantToDbVal errTs),
           (6, optStrToDbVal msg), (7, .null)] hp jh0) with
      | some (.unit, endSt) => Sum.inl (some (Jvm.JvmState.mk 12 [.heapRef newAddr] locs0 endSt.jvmHeap endSt.heap))
      | _ => Sum.inr none) = _
    dsimp only [newAddr, jh0, Jvm.JvmHeap.alloc]
    rw [hrun1]
  change Jvm.runJvmRes entityLayer2Hooks 14 PatternCollection_copy_prog
    ⟨11, [.null, optStrToDbVal msg, optInstantToDbVal errTs, optInstantToDbVal okTs,
          .str url, .i64 idVal, .heapRef newAddr, .heapRef newAddr], locs0, jh0, hp⟩ = _
  rw [runJvmRes_step_nb (by rfl) rfl hcall]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

/-- Exact `copy$default` theorem for `PatternCollection.copy-m5ZYQgA$default` covering ALL 32 bitmask values. -/
theorem patternCollection_copy_default_equiv
    (orig : PatternCollectionRow) (newId : UInt64) (newUrl : String)
    (newOkTs newErrTs newMsg : Option String) (mask : UInt32)
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let (selfAddr, jh0) := mkPatternCollectionHeap orig jh
    let effId := if (mask &&& 1) != 0 then orig.id.value else newId
    let effUrl := if (mask &&& 2) != 0 then orig.sourceUrl else newUrl
    let effOk := if (mask &&& 4) != 0 then orig.lastSuccessfulSync else newOkTs
    let effErr := if (mask &&& 8) != 0 then orig.lastUnsuccessfulSync else newErrTs
    let effMsg := if (mask &&& 16) != 0 then orig.syncFailureMessage else newMsg
    ∃ newAddr endSt,
      Jvm.runJvmRes entityLayer3Hooks 70 PatternCollection_copy_m5ZYQgA_default_prog
        (initDbJvmState
          [(0, .heapRef selfAddr), (1, .i64 newId), (3, .str newUrl),
           (4, optInstantToDbVal newOkTs), (5, optInstantToDbVal newErrTs),
           (6, optStrToDbVal newMsg), (7, .i32 mask), (8, .null)] hp jh0) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsPatternCollection
        [("synchronizationFailureMessage", optStrToDbVal effMsg),
         ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal effErr),
         ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal effOk),
         ("sourceUrl", .str effUrl),
         ("id", .i64 effId)]) := by
  dsimp only
  let selfAddr := (mkPatternCollectionHeap orig jh).1
  let jh0 := (mkPatternCollectionHeap orig jh).2
  let effId := if (mask &&& 1) != 0 then orig.id.value else newId
  let effUrl := if (mask &&& 2) != 0 then orig.sourceUrl else newUrl
  let effOk := if (mask &&& 4) != 0 then orig.lastSuccessfulSync else newOkTs
  let effErr := if (mask &&& 8) != 0 then orig.lastUnsuccessfulSync else newErrTs
  let effMsg := if (mask &&& 16) != 0 then orig.syncFailureMessage else newMsg
  have hgetSelf := mkPatternCollectionHeap_get orig jh
  have stepMaskBlock : ∀ (fuel pc slot : Nat) (bit : UInt32) (field desc : String) (storeInstr : JvmInstr)
      (locs : Nat → DbVal) (origVal : DbVal),
      PatternCollection_copy_m5ZYQgA_default_prog[pc]? = some (.iload 7) →
      PatternCollection_copy_m5ZYQgA_default_prog[pc + 1]? = some (.iconst bit) →
      PatternCollection_copy_m5ZYQgA_default_prog[pc + 2]? = some .iand →
      PatternCollection_copy_m5ZYQgA_default_prog[pc + 3]? = some (.ifeq (pc + 7)) →
      PatternCollection_copy_m5ZYQgA_default_prog[pc + 4]? = some (.aload 0) →
      PatternCollection_copy_m5ZYQgA_default_prog[pc + 5]? = some (.getfield clsPatternCollection field desc) →
      PatternCollection_copy_m5ZYQgA_default_prog[pc + 6]? = some storeInstr →
      Jvm.isBranchInstr storeInstr = false →
      locs 0 = .heapRef selfAddr →
      locs 7 = .i32 mask →
      (∀ v, Jvm.stepInstr entityLayer3Hooks storeInstr ⟨pc + 6, [v], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 7, [], setLocal locs slot v, jh0, hp⟩)) →
      Jvm.stepInstr entityLayer3Hooks (.getfield clsPatternCollection field desc)
        ⟨pc + 5, [.heapRef selfAddr], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 6, [origVal], locs, jh0, hp⟩) →
      Jvm.runJvmRes entityLayer3Hooks (fuel + 7) PatternCollection_copy_m5ZYQgA_default_prog
        ⟨pc, [], locs, jh0, hp⟩ =
      Jvm.runJvmRes entityLayer3Hooks (if (mask &&& bit) == 0 then fuel + 3 else fuel)
        PatternCollection_copy_m5ZYQgA_default_prog
        ⟨pc + 7, [], if (mask &&& bit) == 0 then locs else setLocal locs slot origVal, jh0, hp⟩ := by
    intro fuel pc slot bit field desc storeInstr locs origVal
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hnbS hl0 hl7 hst hgf
    rw [step_iload hp0 hl7]
    rw [runJvmRes_step_nb hp1 rfl rfl]
    rw [runJvmRes_step_nb hp2 rfl rfl]
    rw [runJvmRes_ifeq hp3]
    by_cases hb : (mask &&& bit) == 0
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [step_aload hp4 hl0]
      rw [runJvmRes_step_nb hp5 rfl hgf]
      rw [runJvmRes_step_nb hp6 hnbS (hst origVal)]
  let locs0 := (initDbJvmState
    [(0, .heapRef selfAddr), (1, .i64 newId), (3, .str newUrl),
     (4, optInstantToDbVal newOkTs), (5, optInstantToDbVal newErrTs),
     (6, optStrToDbVal newMsg), (7, .i32 mask), (8, .null)] hp jh0).locals
  change ∃ newAddr endSt,
    Jvm.runJvmRes entityLayer3Hooks 70 PatternCollection_copy_m5ZYQgA_default_prog
      ⟨0, [], locs0, jh0, hp⟩ = some (.heapRef newAddr, endSt) ∧ _
  rw [stepMaskBlock 63 0 1 1 "id" "J" (.lstore 1) locs0 (.i64 orig.id.value)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f1 := if (mask &&& 1) == 0 then 66 else 63
  let locs1 := if (mask &&& 1) == 0 then locs0 else setLocal locs0 1 (.i64 orig.id.value)
  have hf1 : f1 ≥ 63 := by dsimp only [f1]; split <;> omega
  have h1_0 : locs1 0 = .heapRef selfAddr := by dsimp only [locs1]; split <;> rfl
  have hl0_1 : locs0 1 = .i64 newId := rfl
  have h1_1 : locs1 1 = .i64 effId := by dsimp only [locs1, effId]; by_cases h : (mask &&& 1) == 0 <;> simp [bne, h, setLocal, hl0_1]
  have h1_3 : locs1 3 = .str newUrl := by dsimp only [locs1]; split <;> rfl
  have h1_4 : locs1 4 = optInstantToDbVal newOkTs := by dsimp only [locs1]; split <;> rfl
  have h1_5 : locs1 5 = optInstantToDbVal newErrTs := by dsimp only [locs1]; split <;> rfl
  have h1_6 : locs1 6 = optStrToDbVal newMsg := by dsimp only [locs1]; split <;> rfl
  have h1_7 : locs1 7 = .i32 mask := by dsimp only [locs1]; split <;> rfl
  obtain ⟨k1, hk1⟩ : ∃ k, f1 = k + 7 := ⟨f1 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f1 _ ⟨7, [], locs1, jh0, hp⟩ = _ ∧ _
  rw [hk1, stepMaskBlock k1 7 3 2 "sourceUrl" "Ljava/lang/String;" (.astore 3) locs1 (.str orig.sourceUrl)
    rfl rfl rfl rfl rfl rfl rfl rfl h1_0 h1_7 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f2 := if (mask &&& 2) == 0 then k1 + 3 else k1
  let locs2 := if (mask &&& 2) == 0 then locs1 else setLocal locs1 3 (.str orig.sourceUrl)
  have hf2 : f2 ≥ 56 := by dsimp only [f2]; split <;> omega
  have h2_0 : locs2 0 = .heapRef selfAddr := by dsimp only [locs2]; split <;> simp [setLocal, h1_0]
  have h2_1 : locs2 1 = .i64 effId := by dsimp only [locs2]; split <;> simp [setLocal, h1_1]
  have h2_3 : locs2 3 = .str effUrl := by dsimp only [locs2, effUrl]; by_cases h : (mask &&& 2) == 0 <;> simp [bne, h, setLocal, h1_3]
  have h2_4 : locs2 4 = optInstantToDbVal newOkTs := by dsimp only [locs2]; split <;> simp [setLocal, h1_4]
  have h2_5 : locs2 5 = optInstantToDbVal newErrTs := by dsimp only [locs2]; split <;> simp [setLocal, h1_5]
  have h2_6 : locs2 6 = optStrToDbVal newMsg := by dsimp only [locs2]; split <;> simp [setLocal, h1_6]
  have h2_7 : locs2 7 = .i32 mask := by dsimp only [locs2]; split <;> simp [setLocal, h1_7]
  obtain ⟨k2, hk2⟩ : ∃ k, f2 = k + 7 := ⟨f2 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f2 _ ⟨14, [], locs2, jh0, hp⟩ = _ ∧ _
  rw [hk2, stepMaskBlock k2 14 4 4 "lastSuccessfulSynchronizationTimestamp" "Lkotlin/time/Instant;" (.astore 4)
    locs2 (optInstantToDbVal orig.lastSuccessfulSync)
    rfl rfl rfl rfl rfl rfl rfl rfl h2_0 h2_7 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f3 := if (mask &&& 4) == 0 then k2 + 3 else k2
  let locs3 := if (mask &&& 4) == 0 then locs2 else setLocal locs2 4 (optInstantToDbVal orig.lastSuccessfulSync)
  have hf3 : f3 ≥ 49 := by dsimp only [f3]; split <;> omega
  have h3_0 : locs3 0 = .heapRef selfAddr := by dsimp only [locs3]; split <;> simp [setLocal, h2_0]
  have h3_1 : locs3 1 = .i64 effId := by dsimp only [locs3]; split <;> simp [setLocal, h2_1]
  have h3_3 : locs3 3 = .str effUrl := by dsimp only [locs3]; split <;> simp [setLocal, h2_3]
  have h3_4 : locs3 4 = optInstantToDbVal effOk := by dsimp only [locs3, effOk]; by_cases h : (mask &&& 4) == 0 <;> simp [bne, h, setLocal, h2_4]
  have h3_5 : locs3 5 = optInstantToDbVal newErrTs := by dsimp only [locs3]; split <;> simp [setLocal, h2_5]
  have h3_6 : locs3 6 = optStrToDbVal newMsg := by dsimp only [locs3]; split <;> simp [setLocal, h2_6]
  have h3_7 : locs3 7 = .i32 mask := by dsimp only [locs3]; split <;> simp [setLocal, h2_7]
  obtain ⟨k3, hk3⟩ : ∃ k, f3 = k + 7 := ⟨f3 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f3 _ ⟨21, [], locs3, jh0, hp⟩ = _ ∧ _
  rw [hk3, stepMaskBlock k3 21 5 8 "lastUnsuccessfulSynchronizationTimestamp" "Lkotlin/time/Instant;" (.astore 5)
    locs3 (optInstantToDbVal orig.lastUnsuccessfulSync)
    rfl rfl rfl rfl rfl rfl rfl rfl h3_0 h3_7 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f4 := if (mask &&& 8) == 0 then k3 + 3 else k3
  let locs4 := if (mask &&& 8) == 0 then locs3 else setLocal locs3 5 (optInstantToDbVal orig.lastUnsuccessfulSync)
  have hf4 : f4 ≥ 42 := by dsimp only [f4]; split <;> omega
  have h4_0 : locs4 0 = .heapRef selfAddr := by dsimp only [locs4]; split <;> simp [setLocal, h3_0]
  have h4_1 : locs4 1 = .i64 effId := by dsimp only [locs4]; split <;> simp [setLocal, h3_1]
  have h4_3 : locs4 3 = .str effUrl := by dsimp only [locs4]; split <;> simp [setLocal, h3_3]
  have h4_4 : locs4 4 = optInstantToDbVal effOk := by dsimp only [locs4]; split <;> simp [setLocal, h3_4]
  have h4_5 : locs4 5 = optInstantToDbVal effErr := by dsimp only [locs4, effErr]; by_cases h : (mask &&& 8) == 0 <;> simp [bne, h, setLocal, h3_5]
  have h4_6 : locs4 6 = optStrToDbVal newMsg := by dsimp only [locs4]; split <;> simp [setLocal, h3_6]
  have h4_7 : locs4 7 = .i32 mask := by dsimp only [locs4]; split <;> simp [setLocal, h3_7]
  obtain ⟨k4, hk4⟩ : ∃ k, f4 = k + 7 := ⟨f4 - 7, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f4 _ ⟨28, [], locs4, jh0, hp⟩ = _ ∧ _
  rw [hk4, stepMaskBlock k4 28 6 16 "synchronizationFailureMessage" "Ljava/lang/String;" (.astore 6)
    locs4 (optStrToDbVal orig.syncFailureMessage)
    rfl rfl rfl rfl rfl rfl rfl rfl h4_0 h4_7 (fun _ => rfl) (step_db_getfield entityLayer3Hooks hgetSelf rfl)]
  let f5 := if (mask &&& 16) == 0 then k4 + 3 else k4
  let locs5 := if (mask &&& 16) == 0 then locs4 else setLocal locs4 6 (optStrToDbVal orig.syncFailureMessage)
  have hf5 : f5 ≥ 35 := by dsimp only [f5]; split <;> omega
  have h5_0 : locs5 0 = .heapRef selfAddr := by dsimp only [locs5]; split <;> simp [setLocal, h4_0]
  have h5_1 : locs5 1 = .i64 effId := by dsimp only [locs5]; split <;> simp [setLocal, h4_1]
  have h5_3 : locs5 3 = .str effUrl := by dsimp only [locs5]; split <;> simp [setLocal, h4_3]
  have h5_4 : locs5 4 = optInstantToDbVal effOk := by dsimp only [locs5]; split <;> simp [setLocal, h4_4]
  have h5_5 : locs5 5 = optInstantToDbVal effErr := by dsimp only [locs5]; split <;> simp [setLocal, h4_5]
  have h5_6 : locs5 6 = optStrToDbVal effMsg := by dsimp only [locs5, effMsg]; by_cases h : (mask &&& 16) == 0 <;> simp [bne, h, setLocal, h4_6]
  obtain ⟨k5, hk5⟩ : ∃ k, f5 = k + 8 := ⟨f5 - 8, by omega⟩
  change ∃ newAddr endSt, Jvm.runJvmRes entityLayer3Hooks f5 _ ⟨35, [], locs5, jh0, hp⟩ = _ ∧ _
  rw [hk5]
  obtain ⟨newAddr, endSt, hcopy, hgetNew⟩ :=
    patternCollection_copy_equiv (.heapRef selfAddr) effId effUrl effOk effErr effMsg hp jh0
  refine ⟨newAddr, ⟨42, [.heapRef newAddr], locs5, endSt.jvmHeap, endSt.heap⟩, ?_, hgetNew⟩
  rw [step_aload (by rfl) h5_0, step_lload (by rfl) h5_1, step_aload (by rfl) h5_3,
      step_aload (by rfl) h5_4, step_aload (by rfl) h5_5, step_aload (by rfl) h5_6]
  have hcall : Jvm.stepInstr entityLayer3Hooks
      (.invokevirtual clsPatternCollection "copy-m5ZYQgA"
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)Lcom/alexvanyo/composelife/database/PatternCollection;")
      ⟨41, [optStrToDbVal effMsg, optInstantToDbVal effErr, optInstantToDbVal effOk,
            .str effUrl, .i64 effId, .heapRef selfAddr], locs5, jh0, hp⟩ =
      .inl (some ⟨42, [.heapRef newAddr], locs5, endSt.jvmHeap, endSt.heap⟩) := by
    change (match Jvm.runJvmRes entityLayer2Hooks 25 PatternCollection_copy_prog
        (initDbJvmState
          [(0, .heapRef selfAddr), (1, .i64 effId), (3, .str effUrl),
           (4, optInstantToDbVal effOk), (5, optInstantToDbVal effErr),
           (6, optStrToDbVal effMsg)] hp jh0) with
      | some (retVal, endSt) => Sum.inl (some (Jvm.JvmState.mk 42 [retVal] locs5 endSt.jvmHeap endSt.heap))
      | none => Sum.inr none) = _
    rw [hcopy]
  rw [runJvmRes_step_nb (by rfl) rfl hcall]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

-- PatternCollection.toString
theorem patternCollection_toString_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 25 PatternCollection_toString_prog
        (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
        some (.str (patternCollectionToStringModel hp.formatInstant row), endSt) := by
  let selfAddr := (mkPatternCollectionHeap row jh).1
  let jh0 := (mkPatternCollectionHeap row jh).2
  have hgetSelf := mkPatternCollectionHeap_get row jh
  have hcat_gen : ∀ (f : DbVal → Option String) (v1 v2 v3 v4 v5 : DbVal) (s1 s2 s3 s4 s5 : String),
      Jvm.formatConcatArg f 'L' v1 = some s1 →
      Jvm.formatConcatArg f 'L' v2 = some s2 →
      Jvm.formatConcatArg f 'L' v3 = some s3 →
      Jvm.formatConcatArg f 'L' v4 = some s4 →
      Jvm.formatConcatArg f 'L' v5 = some s5 →
      Jvm.evalMakeConcatWithConstants
        "PatternCollection(id=\x01, sourceUrl=\x01, lastSuccessfulSynchronizationTimestamp=\x01, lastUnsuccessfulSynchronizationTimestamp=\x01, synchronizationFailureMessage=\x01)"
        "(Ljava/lang/String;Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)Ljava/lang/String;"
        [v5, v4, v3, v2, v1] f =
        some ("PatternCollection(id=" ++ s1 ++ ", sourceUrl=" ++ s2 ++
          ", lastSuccessfulSynchronizationTimestamp=" ++ s3 ++
          ", lastUnsuccessfulSynchronizationTimestamp=" ++ s4 ++
          ", synchronizationFailureMessage=" ++ s5 ++ ")", []) := by
    intro f v1 v2 v3 v4 v5 s1 s2 s3 s4 s5 h1 h2 h3 h4 h5
    have hraw : Jvm.evalMakeConcatWithConstants
        "PatternCollection(id=\x01, sourceUrl=\x01, lastSuccessfulSynchronizationTimestamp=\x01, lastUnsuccessfulSynchronizationTimestamp=\x01, synchronizationFailureMessage=\x01)"
        "(Ljava/lang/String;Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)Ljava/lang/String;"
        [v5, v4, v3, v2, v1] f =
        (match foldCharsOpt "PatternCollection(id=".toList
          (match Jvm.formatConcatArg f 'L' v1, foldCharsOpt ", sourceUrl=".toList
            (match Jvm.formatConcatArg f 'L' v2, foldCharsOpt ", lastSuccessfulSynchronizationTimestamp=".toList
              (match Jvm.formatConcatArg f 'L' v3, foldCharsOpt ", lastUnsuccessfulSynchronizationTimestamp=".toList
                (match Jvm.formatConcatArg f 'L' v4, foldCharsOpt ", synchronizationFailureMessage=".toList
                  (match Jvm.formatConcatArg f 'L' v5, some (foldCharsAppend ")".toList "") with
                    | some x, some y => some (x ++ y)
                    | _, _ => none) with
                  | some x, some y => some (x ++ y)
                  | _, _ => none) with
                | some x, some y => some (x ++ y)
                | _, _ => none) with
              | some x, some y => some (x ++ y)
              | _, _ => none) with
            | some x, some y => some (x ++ y)
            | _, _ => none) with
        | some s => some (s, [])
        | none => none) := rfl
    rw [hraw, h1, h2, h3, h4, h5]
    dsimp only
    simp only [foldCharsOpt_some, foldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc]
  have hcat := hcat_gen (dbBaseHooks.formatConcatArgExt jh0 hp)
    (.str ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")"))
    (.str row.sourceUrl) (optInstantToDbVal row.lastSuccessfulSync)
    (optInstantToDbVal row.lastUnsuccessfulSync) (optStrToDbVal row.syncFailureMessage)
    _ _ _ _ _
    rfl rfl (formatConcatArg_optInstant jh0 hp row.lastSuccessfulSync)
    (formatConcatArg_optInstant jh0 hp row.lastUnsuccessfulSync)
    (formatConcatArg_optStr jh0 hp row.syncFailureMessage)
  let st0 := initDbJvmState [(0, .heapRef selfAddr)] hp jh0
  have hl0 : st0.locals 0 = .heapRef selfAddr := rfl
  refine ⟨⟨12, [.str (patternCollectionToStringModel hp.formatInstant row)], st0.locals, jh0, hp⟩, ?_⟩
  change Jvm.runJvmRes dbBaseHooks 25 PatternCollection_toString_prog ⟨0, [], st0.locals, jh0, hp⟩ = _
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  step_nb
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [step_aload (by rfl) hl0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  have hstepCat : Jvm.stepInstr dbBaseHooks
      (.invokedynamic "makeConcatWithConstants"
        "PatternCollection(id=\x01, sourceUrl=\x01, lastSuccessfulSynchronizationTimestamp=\x01, lastUnsuccessfulSynchronizationTimestamp=\x01, synchronizationFailureMessage=\x01)"
        "(Ljava/lang/String;Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;)Ljava/lang/String;")
      ⟨11,
        [optStrToDbVal row.syncFailureMessage, optInstantToDbVal row.lastUnsuccessfulSync,
         optInstantToDbVal row.lastSuccessfulSync, .str row.sourceUrl,
         .str ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")")],
        st0.locals, jh0, hp⟩ =
      .inl (some ⟨12, [.str (patternCollectionToStringModel hp.formatInstant row)], st0.locals, jh0, hp⟩) := by
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hcat]
    rfl
  rw [runJvmRes_step_nb (by rfl) rfl hstepCat]
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]

-- PatternCollection.hashCode
theorem patternCollection_hashCode_equiv (row : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 70 PatternCollection_hashCode_prog
        (initDbJvmState [(0, .heapRef (mkPatternCollectionHeap row jh).1)] hp (mkPatternCollectionHeap row jh).2) =
        some (.i32 (patternCollectionHashCodeModel hp.hashInstant row), endSt) := by
  let selfAddr := (mkPatternCollectionHeap row jh).1
  let jh0 := (mkPatternCollectionHeap row jh).2
  have hgetSelf := mkPatternCollectionHeap_get row jh
  have stepOptInstHash : ∀ (fuel pc : Nat) (field : String) (o : Option String) (acc : UInt32)
      (locs : Nat → DbVal),
      PatternCollection_hashCode_prog[pc]? = some (.iload 1) →
      PatternCollection_hashCode_prog[pc + 1]? = some (.iconst 31) →
      PatternCollection_hashCode_prog[pc + 2]? = some .imul →
      PatternCollection_hashCode_prog[pc + 3]? = some (.aload 0) →
      PatternCollection_hashCode_prog[pc + 4]? = some (.getfield clsPatternCollection field "Lkotlin/time/Instant;") →
      PatternCollection_hashCode_prog[pc + 5]? = some (.ifnonnull (pc + 8)) →
      PatternCollection_hashCode_prog[pc + 6]? = some (.iconst 0) →
      PatternCollection_hashCode_prog[pc + 7]? = some (.goto (pc + 11)) →
      PatternCollection_hashCode_prog[pc + 8]? = some (.aload 0) →
      PatternCollection_hashCode_prog[pc + 9]? = some (.getfield clsPatternCollection field "Lkotlin/time/Instant;") →
      PatternCollection_hashCode_prog[pc + 10]? = some (.invokevirtual "kotlin/time/Instant" "hashCode" "()I") →
      PatternCollection_hashCode_prog[pc + 11]? = some .iadd →
      PatternCollection_hashCode_prog[pc + 12]? = some (.istore 1) →
      locs 0 = .heapRef selfAddr →
      locs 1 = .i32 acc →
      Jvm.stepInstr dbBaseHooks (.getfield clsPatternCollection field "Lkotlin/time/Instant;")
        ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 5, [optInstantToDbVal o, .i32 (acc * 31)], locs, jh0, hp⟩) →
      Jvm.stepInstr dbBaseHooks (.getfield clsPatternCollection field "Lkotlin/time/Instant;")
        ⟨pc + 9, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh0, hp⟩ =
        .inl (some ⟨pc + 10, [optInstantToDbVal o, .i32 (acc * 31)], locs, jh0, hp⟩) →
      Jvm.runJvmRes dbBaseHooks (fuel + 11) PatternCollection_hashCode_prog ⟨pc, [], locs, jh0, hp⟩ =
      Jvm.runJvmRes dbBaseHooks (match o with | none => fuel + 1 | some _ => fuel)
        PatternCollection_hashCode_prog
        ⟨pc + 13, [], setLocal locs 1 (.i32 (acc * 31 + match o with | none => 0 | some iso => hp.hashInstant iso)), jh0, hp⟩ := by
    intro fuel pc field o acc locs hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hl0 hl1 hgf1 hgf2
    rw [step_iload hp0 hl1]
    rw [runJvmRes_step_nb hp1 rfl rfl]
    rw [runJvmRes_step_nb hp2 rfl rfl]
    rw [step_aload hp3 hl0]
    rw [runJvmRes_step_nb hp4 rfl hgf1]
    rw [runJvmRes_ifnonnull hp5]
    cases o with
    | none =>
      dsimp only [optInstantToDbVal, Jvm.JvmVal.isNull, ↓reduceIte]
      rw [runJvmRes_step_nb hp6 rfl rfl]
      rw [runJvmRes_goto hp7]
      rw [runJvmRes_step_nb hp11 rfl rfl]
      rw [runJvmRes_step_nb hp12 rfl rfl]
    | some iso =>
      simp only [optInstantToDbVal, Jvm.JvmVal.isNull, Bool.false_eq_true, ↓reduceIte]
      rw [step_aload hp8 hl0]
      rw [runJvmRes_step_nb hp9 rfl hgf2]
      rw [runJvmRes_step_nb hp10 rfl rfl]
      rw [runJvmRes_step_nb hp11 rfl rfl]
      rw [runJvmRes_step_nb hp12 rfl rfl]
  let st0 := initDbJvmState [(0, .heapRef selfAddr)] hp jh0
  have hl0 : st0.locals 0 = .heapRef selfAddr := rfl
  let h0 : UInt32 := longHashCodeModel row.id.value
  let h1 : UInt32 := h0 * 31 + Jvm.javaStringHashCode row.sourceUrl
  let locs0 := setLocal st0.locals 1 (.i32 h0)
  let locs1 := setLocal locs0 1 (.i32 h1)
  have step0 : Jvm.runJvmRes dbBaseHooks 70 PatternCollection_hashCode_prog st0 =
      Jvm.runJvmRes dbBaseHooks 58 PatternCollection_hashCode_prog ⟨12, [], locs1, jh0, hp⟩ := by
    have h0_0 : locs0 0 = .heapRef selfAddr := rfl
    have h0_1 : locs0 1 = .i32 h0 := rfl
    change Jvm.runJvmRes dbBaseHooks 70 PatternCollection_hashCode_prog ⟨0, [], st0.locals, jh0, hp⟩ = _
    rw [step_aload (by rfl) hl0]
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
    step_nb
    step_nb
    change Jvm.runJvmRes dbBaseHooks 66 _ ⟨4, [], locs0, jh0, hp⟩ = _
    rw [step_iload (by rfl) h0_1]
    step_nb
    step_nb
    rw [step_aload (by rfl) h0_0]
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
    step_nb
    step_nb
    rw [runJvmRes_step_nb (by rfl) rfl (by rfl)]
  rw [step0]
  rw [stepOptInstHash 47 12 "lastSuccessfulSynchronizationTimestamp" row.lastSuccessfulSync h1 locs1
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f1 := match row.lastSuccessfulSync with | none => 48 | some _ => 47
  let h2 : UInt32 := h1 * 31 + match row.lastSuccessfulSync with | none => 0 | some iso => hp.hashInstant iso
  let locs2 := setLocal locs1 1 (.i32 h2)
  have hf1 : f1 ≥ 47 := by cases h : row.lastSuccessfulSync <;> simp only [f1, h] <;> omega
  obtain ⟨k1, hk1⟩ : ∃ k, f1 = k + 11 := ⟨f1 - 11, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f1 _ ⟨25, [], locs2, jh0, hp⟩ = _
  rw [hk1, stepOptInstHash k1 25 "lastUnsuccessfulSynchronizationTimestamp" row.lastUnsuccessfulSync h2 locs2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (step_db_getfield dbBaseHooks hgetSelf rfl) (step_db_getfield dbBaseHooks hgetSelf rfl)]
  let f2 := match row.lastUnsuccessfulSync with | none => k1 + 1 | some _ => k1
  let h3 : UInt32 := h2 * 31 + match row.lastUnsuccessfulSync with | none => 0 | some iso => hp.hashInstant iso
  let locs3 := setLocal locs2 1 (.i32 h3)
  have hf2 : f2 ≥ 36 := by cases h : row.lastUnsuccessfulSync <;> simp only [f2, h] <;> omega
  obtain ⟨k2, hk2⟩ : ∃ k, f2 = k + 20 := ⟨f2 - 20, by omega⟩
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks f2 _ ⟨38, [], locs3, jh0, hp⟩ = _
  rw [hk2]
  have h3_0 : locs3 0 = .heapRef selfAddr := rfl
  have h3_1 : locs3 1 = .i32 h3 := rfl
  rw [step_iload (by rfl) h3_1]
  step_nb
  step_nb
  rw [step_aload (by rfl) h3_0]
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hgetSelf rfl)]
  rw [runJvmRes_ifnonnull (by rfl)]
  cases hmsg : row.syncFailureMessage with
  | none =>
    simp only [optStrToDbVal, Jvm.JvmVal.isNull, ↓reduceIte]
    step_nb
    rw [runJvmRes_goto (by rfl)]
    step_nb
    step_nb
    have h4_1 : (setLocal locs3 1 (.i32 (h3 * 31 + 0))) 1 = .i32 (h3 * 31 + 0) := rfl
    rw [step_iload (by rfl) h4_1]
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
    exact ⟨_, by dsimp only [dbBaseHooks]; simp [patternCollectionHashCodeModel, h0, h1, h2, h3, hmsg]; exact ⟨rfl, rfl⟩⟩
  | some s =>
    simp only [optStrToDbVal, Jvm.JvmVal.isNull, Bool.false_eq_true, ↓reduceIte]
    rw [step_aload (by rfl) h3_0]
    have hgfMsg := step_db_getfield dbBaseHooks hgetSelf (pc := 47) (rest := [.i32 (h3 * 31)])
      (locs := locs3) (hp := hp) (field := "synchronizationFailureMessage")
      (desc := "Ljava/lang/String;") (v := optStrToDbVal row.syncFailureMessage) rfl
    rw [hmsg] at hgfMsg
    rw [runJvmRes_step_nb (by rfl) rfl hgfMsg]
    step_nb
    step_nb
    step_nb
    have h4_1 : (setLocal locs3 1 (.i32 (h3 * 31 + Jvm.javaStringHashCode s))) 1 =
        .i32 (h3 * 31 + Jvm.javaStringHashCode s) := rfl
    rw [step_iload (by rfl) h4_1]
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
    exact ⟨_, by dsimp only [dbBaseHooks]; simp [patternCollectionHashCodeModel, h0, h1, h2, h3, hmsg]; exact ⟨rfl, rfl⟩⟩

-- PatternCollection.equals
theorem patternCollection_equals_same_ref (addr : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollection_equals_prog
        (initDbJvmState [(0, .heapRef addr), (1, .heapRef addr)] hp jh) = some (.i32 1, endSt) := by
  let st0 := initDbJvmState [(0, .heapRef addr), (1, .heapRef addr)] hp jh
  have hl0 : st0.locals 0 = .heapRef addr := rfl
  have hl1 : st0.locals 1 = .heapRef addr := rfl
  refine ⟨⟨4, [.i32 1], st0.locals, jh, hp⟩, ?_⟩
  change Jvm.runJvmRes dbBaseHooks 15 PatternCollection_equals_prog ⟨0, [], st0.locals, jh, hp⟩ = _
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl1]
  rw [runJvmRes_if_acmpne_heapRef (by rfl)]
  simp only [beq_self_eq_true, ↓reduceIte]
  step_nb
  rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]
  rfl

theorem patternCollection_equals_null (addr : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 20 PatternCollection_equals_prog
        (initDbJvmState [(0, .heapRef addr), (1, .null)] hp jh) = some (.i32 0, endSt) := by
  jvm_prove

theorem patternCollection_equals_equiv (row1 row2 : PatternCollectionRow) (jh : Jvm.JvmHeap DbExt) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 70 PatternCollection_equals_prog
        (initDbJvmState
          [(0, .heapRef (mkPatternCollectionHeap row1 jh).1),
           (1, .heapRef (mkPatternCollectionHeap row2 (mkPatternCollectionHeap row1 jh).2).1)]
          hp (mkPatternCollectionHeap row2 (mkPatternCollectionHeap row1 jh).2).2) =
        some (.i32 (if row1 == row2 then 1 else 0), endSt) := by
  let addr1 := (mkPatternCollectionHeap row1 jh).1
  let jh1 := (mkPatternCollectionHeap row1 jh).2
  let addr2 := (mkPatternCollectionHeap row2 jh1).1
  let jh2 := (mkPatternCollectionHeap row2 jh1).2
  have hlt1 : addr1 < jh1.objects.size := mkPatternCollectionHeap_addr_lt row1 jh
  have hne : addr1 ≠ addr2 := by
    have : addr2 = jh1.objects.size := rfl
    omega
  have hinst1 : jh2.get? addr1 = some (.instance clsPatternCollection
      [("synchronizationFailureMessage", optStrToDbVal row1.syncFailureMessage),
       ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal row1.lastUnsuccessfulSync),
       ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal row1.lastSuccessfulSync),
       ("sourceUrl", .str row1.sourceUrl),
       ("id", .i64 row1.id.value)]) := by
    rw [mkPatternCollectionHeap_preserve hlt1]; exact mkPatternCollectionHeap_get row1 jh
  have hinst2 : jh2.get? addr2 = some (.instance clsPatternCollection
      [("synchronizationFailureMessage", optStrToDbVal row2.syncFailureMessage),
       ("lastUnsuccessfulSynchronizationTimestamp", optInstantToDbVal row2.lastUnsuccessfulSync),
       ("lastSuccessfulSynchronizationTimestamp", optInstantToDbVal row2.lastSuccessfulSync),
       ("sourceUrl", .str row2.sourceUrl),
       ("id", .i64 row2.id.value)]) := mkPatternCollectionHeap_get row2 jh1
  have hareStr : ∀ (a b : String) (pc : Nat) (locs : Nat → DbVal),
      Jvm.stepInstr dbBaseHooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, [.str b, .str a], locs, jh2, hp⟩ =
        .inl (some ⟨pc + 1, [.bool (a == b)], locs, jh2, hp⟩) := by
    intro a b pc locs; rfl
  have hareOptInst : ∀ (a b : Option String) (pc : Nat) (locs : Nat → DbVal),
      Jvm.stepInstr dbBaseHooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, [optInstantToDbVal b, optInstantToDbVal a], locs, jh2, hp⟩ =
        .inl (some ⟨pc + 1, [.bool (a == b)], locs, jh2, hp⟩) := by
    intro a b pc locs
    cases a <;> cases b
    · rfl
    · unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
      dsimp only [dbBaseHooks, optInstantToDbVal]
      simp [Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, dbBeqExt]
    · unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
      dsimp only [dbBaseHooks, optInstantToDbVal]
      simp [Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, dbBeqExt]
    · unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
      dsimp only [dbBaseHooks, optInstantToDbVal]
      simp [Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, dbBeqExt]
  have hareOptStr : ∀ (a b : Option String) (pc : Nat) (locs : Nat → DbVal),
      Jvm.stepInstr dbBaseHooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, [optStrToDbVal b, optStrToDbVal a], locs, jh2, hp⟩ =
        .inl (some ⟨pc + 1, [.bool (a == b)], locs, jh2, hp⟩) := by
    intro a b pc locs; cases a <;> cases b <;> rfl
  let st0 := initDbJvmState [(0, .heapRef addr1), (1, .heapRef addr2)] hp jh2
  have hl0 : st0.locals 0 = .heapRef addr1 := rfl
  have hl1 : st0.locals 1 = .heapRef addr2 := rfl
  have hl0' : (setLocal st0.locals 2 (.heapRef addr2)) 0 = .heapRef addr1 := rfl
  have hl2' : (setLocal st0.locals 2 (.heapRef addr2)) 2 = .heapRef addr2 := rfl
  have hneBool : (addr1 == addr2) = false := beq_eq_false_iff_ne.mpr hne
  change ∃ endSt, Jvm.runJvmRes dbBaseHooks 70 PatternCollection_equals_prog ⟨0, [], st0.locals, jh2, hp⟩ = _
  rw [step_aload (by rfl) hl0, step_aload (by rfl) hl1]
  rw [runJvmRes_if_acmpne_heapRef (by rfl)]
  simp only [hneBool, Bool.false_eq_true, ↓reduceIte]
  rw [step_aload (by rfl) hl1]
  rw [runJvmRes_step_nb (by rfl) rfl
    (by unfold Jvm.stepInstr; dsimp only; simp [Jvm.evalInstanceOf?, hinst2, Jvm.HeapObj.matchesType, clsPatternCollection]; rfl)]
  rw [runJvmRes_ifne_i32 (by rfl)]
  rw [step_aload (by rfl) hl1]
  rw [runJvmRes_step_nb (by rfl) rfl
    (by unfold Jvm.stepInstr; dsimp only; simp [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, hinst2, Jvm.HeapObj.matchesType, clsPatternCollection]; rfl)]
  step_nb
  -- Field 1: id
  rw [step_aload (by rfl) hl0']
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
  rw [step_aload (by rfl) hl2']
  rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
  step_nb
  rw [runJvmRes_ifne_i32 (by rfl)]
  by_cases h_id : row1.id.value == row2.id.value
  · have h_id_eq : row1.id = row2.id := by
      rcases h1 : row1.id with ⟨v1⟩; rcases h2 : row2.id with ⟨v2⟩
      rw [h1, h2] at h_id; simp only [beq_iff_eq] at h_id; rw [h_id]
    have h1ne0 : ((1 : UInt32) == 0) = false := rfl
    simp only [h_id, ↓reduceIte, h1ne0, Bool.false_eq_true]
    -- Field 2: sourceUrl
    rw [step_aload (by rfl) hl0']
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
    rw [step_aload (by rfl) hl2']
    rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
    rw [runJvmRes_step_nb (by rfl) rfl (hareStr row1.sourceUrl row2.sourceUrl _ _)]
    rw [runJvmRes_ifne_bool (by rfl)]
    by_cases h_url : row1.sourceUrl == row2.sourceUrl
    · simp only [h_url, ↓reduceIte]
      -- Field 3: lastSuccessfulSync
      rw [step_aload (by rfl) hl0']
      rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
      rw [step_aload (by rfl) hl2']
      rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
      rw [runJvmRes_step_nb (by rfl) rfl (hareOptInst row1.lastSuccessfulSync row2.lastSuccessfulSync _ _)]
      rw [runJvmRes_ifne_bool (by rfl)]
      by_cases h_ok : row1.lastSuccessfulSync == row2.lastSuccessfulSync
      · simp only [h_ok, ↓reduceIte]
        -- Field 4: lastUnsuccessfulSync
        rw [step_aload (by rfl) hl0']
        rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
        rw [step_aload (by rfl) hl2']
        rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
        rw [runJvmRes_step_nb (by rfl) rfl (hareOptInst row1.lastUnsuccessfulSync row2.lastUnsuccessfulSync _ _)]
        rw [runJvmRes_ifne_bool (by rfl)]
        by_cases h_err : row1.lastUnsuccessfulSync == row2.lastUnsuccessfulSync
        · simp only [h_err, ↓reduceIte]
          -- Field 5: syncFailureMessage
          rw [step_aload (by rfl) hl0']
          rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst1 rfl)]
          rw [step_aload (by rfl) hl2']
          rw [runJvmRes_step_nb (by rfl) rfl (step_db_getfield dbBaseHooks hinst2 rfl)]
          rw [runJvmRes_step_nb (by rfl) rfl (hareOptStr row1.syncFailureMessage row2.syncFailureMessage _ _)]
          rw [runJvmRes_ifne_bool (by rfl)]
          by_cases h_msg : row1.syncFailureMessage == row2.syncFailureMessage
          · have hrowEq : (row1 == row2) = true := by
              cases row1; cases row2
              simp only [beq_iff_eq, PatternCollectionRow.mk.injEq] at *
              exact ⟨h_id_eq, h_url, h_ok, h_err, h_msg⟩
            rw [hrowEq]; simp only [h_msg, ↓reduceIte]
            step_nb
            rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
          · have hrowNe : (row1 == row2) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_msg; simp at h_msg
            rw [hrowNe]; simp only [h_msg, Bool.false_eq_true, ↓reduceIte]
            step_nb
            rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
        · have hrowNe : (row1 == row2) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_err; simp at h_err
          rw [hrowNe]; simp only [h_err, Bool.false_eq_true, ↓reduceIte]
          step_nb
          rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
      · have hrowNe : (row1 == row2) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_ok; simp at h_ok
        rw [hrowNe]; simp only [h_ok, Bool.false_eq_true, ↓reduceIte]
        step_nb
        rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
    · have hrowNe : (row1 == row2) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_url; simp at h_url
      rw [hrowNe]; simp only [h_url, Bool.false_eq_true, ↓reduceIte]
      step_nb
      rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩
  · have hrowNe : (row1 == row2) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at h_id; simp at h_id
    rw [hrowNe]; simp only [h_id, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    step_nb
    rw [runJvmRes_ret_nb (by rfl) rfl (by rfl)]; exact ⟨_, rfl⟩

/-- Discharge of `ComposeLife.Database.Contract.PatternCollectionEntityContract` against compiled
    `PatternCollection.class` JVM bytecode. -/
theorem patternCollection_entity_contract :
    PatternCollectionEntityContract
      (Ext := DbExt) (Heap := DbHeap)
      mkPatternCollectionHeap optStrToDbVal optInstantToDbVal
      DbHeap.hashInstant DbHeap.formatInstant
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getId_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getSourceUrl_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getLastSuccessfulSynchronizationTimestamp_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getLastUnsuccessfulSynchronizationTimestamp_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 10 PatternCollection_getSynchronizationFailureMessage_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 70 PatternCollection_hashCode_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun addr jh hp => (Jvm.runJvmRes dbBaseHooks 25 PatternCollection_toString_prog (initDbJvmState [(0, .heapRef addr)] hp jh)).map Prod.fst)
      (fun a1 a2 jh hp => (Jvm.runJvmRes dbBaseHooks 70 PatternCollection_equals_prog (initDbJvmState [(0, .heapRef a1), (1, .heapRef a2)] hp jh)).map Prod.fst) where
  getId := fun row jh hp => by dsimp only; rcases patternCollection_getId_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getSourceUrl := fun row jh hp => by dsimp only; rcases patternCollection_getSourceUrl_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getLastSuccessfulSync := fun row jh hp => by dsimp only; rcases patternCollection_getLastSuccessfulSync_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getLastUnsuccessfulSync := fun row jh hp => by dsimp only; rcases patternCollection_getLastUnsuccessfulSync_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  getSyncFailureMessage := fun row jh hp => by dsimp only; rcases patternCollection_getSyncFailureMessage_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  hashCode := fun row jh hp => by dsimp only; rcases patternCollection_hashCode_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  toString := fun row jh hp => by dsimp only; rcases patternCollection_toString_equiv row jh hp with ⟨_, h⟩; rw [h]; rfl
  equals := fun row1 row2 jh hp => by dsimp only; rcases patternCollection_equals_equiv row1 row2 jh hp with ⟨_, h⟩; rw [h]; rfl

end Database.KotlinJvmVerification
