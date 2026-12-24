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
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 8000

-- ============================================================================
-- Arena State, Extension Values, Heap, and Hooks for FlatHashLifeArena Ops
-- ============================================================================

/-- Slot identifying either the receiver (`dst`) or source (`src`) `FlatHashLifeArena`. -/
inductive FhaoArenaSlot where
  | dst
  | src
  deriving DecidableEq, Inhabited

/-- Identifies a `ULongArray` field on `FlatHashLifeArena`. -/
inductive FhaoU64Field where
  | l4Nw
  | l4Ne
  | l4Sw
  | l4Se
  | l4StepRes
  | cellPop
  deriving Inhabited

/-- Identifies a `UIntArray` field on `FlatHashLifeArena`. -/
inductive FhaoU32Field where
  | l4Buckets
  | l4Next
  | cellNw
  | cellNe
  | cellSw
  | cellSe
  | cellStepRes
  | cellBuckets
  | cellNext
  | remapL4
  | remapCell
  deriving Inhabited

/-- Identifies a `UByteArray` field on `FlatHashLifeArena`. -/
inductive FhaoU8Field where
  | l4HasRes
  | cellLevel
  deriving Inhabited

/-- Pure mathematical model of a `FlatHashLifeArena`'s 24 fields (with array lengths for scratch tables). -/
structure FhaoArena where
  l4Nw : UInt32 → UInt64 := fun _ => 0
  l4Ne : UInt32 → UInt64 := fun _ => 0
  l4Sw : UInt32 → UInt64 := fun _ => 0
  l4Se : UInt32 → UInt64 := fun _ => 0
  l4StepRes : UInt32 → UInt64 := fun _ => 0
  l4HasRes : UInt32 → UInt8 := fun _ => 0
  l4Buckets : UInt32 → UInt32 := fun _ => 4294967295
  l4Next : UInt32 → UInt32 := fun _ => 4294967295
  l4Count : UInt32 := 0
  l4Mask : UInt32 := 0
  cellNw : UInt32 → UInt32 := fun _ => 0
  cellNe : UInt32 → UInt32 := fun _ => 0
  cellSw : UInt32 → UInt32 := fun _ => 0
  cellSe : UInt32 → UInt32 := fun _ => 0
  cellLevel : UInt32 → UInt8 := fun _ => 0
  cellPop : UInt32 → UInt64 := fun _ => 0
  cellStepRes : UInt32 → UInt32 := fun _ => 4294967295
  cellBuckets : UInt32 → UInt32 := fun _ => 4294967295
  cellNext : UInt32 → UInt32 := fun _ => 4294967295
  cellCount : UInt32 := 0
  cellMask : UInt32 := 0
  remapL4 : UInt32 → UInt32 := fun _ => 4294967295
  remapL4Size : UInt32 := 0
  remapCell : UInt32 → UInt32 := fun _ => 4294967295
  remapCellSize : UInt32 := 0
  overflow : UInt8 := 0
  deriving Inhabited

/-- Extension values for `FlatHashLifeArena` core operation proofs. -/
inductive FhaoExt where
  | arena (slot : FhaoArenaSlot)
  | u64Arr (slot : FhaoArenaSlot) (field : FhaoU64Field)
  | u32Arr (slot : FhaoArenaSlot) (field : FhaoU32Field)
  | u8Arr (slot : FhaoArenaSlot) (field : FhaoU8Field)
  | mcLevel4 (nw ne sw se : UInt64)
  | mcCell (lvl : UInt32) (isEmpty : Bool)
  | cfNode (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32)
  | cfL4 (id : UInt32) (x0 y0 : UInt64)
  | cfLeaf (bits x0 y0 : UInt64)
  | fn3
  | fn4
  | k3Res (ox oy rootId : UInt32)
  | k4ResRef (mask x0 y0 : UInt64) (stackAddr : Nat)
  | k4ResTail (mask x0 y0 : UInt64) (tailId : Nat)
  | cursorTail (id : Nat)
  deriving Inhabited

/-- Auxiliary heap state holding the receiver/source arenas and pure helper oracles. -/
structure FhaoHeap where
  dst : FhaoArena := {}
  src : FhaoArena := {}
  initEmptyNodesLoopFn : FhaoArena → UInt32 → UInt32 → FhaoArena := fun a _ _ => a
  level4HashFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt32 := fun _ _ _ _ => 0
  probeLevel4Fn : FhaoArena → UInt32 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt32 :=
    fun _ _ _ _ _ _ _ => 4294967295
  cellNodeHashFn : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 := fun _ _ _ _ _ => 0
  probeCellNodeFn : FhaoArena → UInt32 → UInt8 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 :=
    fun _ _ _ _ _ _ _ _ => 4294967295
  computePopFn : FhaoArena → UInt8 → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 :=
    fun _ _ _ _ _ _ => 0
  internLevel4Fn : FhaoArena → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 × FhaoArena :=
    fun a _ _ _ _ => (4294967295, a)
  internCellNodeFn : FhaoArena → UInt8 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 × FhaoArena :=
    fun a _ _ _ _ _ => (4294967295, a)
  expandL4CenteredFn : FhaoArena → UInt32 → UInt32 × FhaoArena := fun a _ => (4294967295, a)
  needToExpandCellFn : FhaoArena → UInt32 → Bool := fun _ _ => false
  expandCenteredFn : FhaoArena → UInt32 → UInt32 × FhaoArena := fun a _ => (4294967295, a)
  stepCellSerialFn : FhaoArena → UInt32 → UInt32 × FhaoArena := fun a _ => (4294967295, a)
  copySubgraphIntoFn : FhaoArena → FhaoArena → UInt32 → Bool → FhaoArena := fun d _ _ _ => d
  getRemapCellFn : FhaoArena → UInt32 → UInt32 := fun _ _ => 4294967295
  copySubgraphFromFn : FhaoArena → FhaoArena → UInt32 → Bool → UInt32 × FhaoArena :=
    fun d _ _ _ => (4294967295, d)
  leafRowMaskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64 :=
    fun _ _ _ _ _ _ _ _ => 0
  deriving Inhabited

abbrev FhaoVal := Jvm.JvmVal FhaoExt
abbrev FhaoState := Jvm.JvmState FhaoExt FhaoHeap

def fhaoSetFn {α : Type} (f : UInt32 → α) (idx : UInt32) (v : α) : UInt32 → α :=
  fun i => if i == idx then v else f i

def fhaoSignExtByte (b : UInt8) : UInt32 :=
  UInt32.ofBitVec (b.toBitVec.signExtend 32)

def fhaoI2L (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.signExtend 64)

@[reducible] private def fhaoGetArena (hp : FhaoHeap) : FhaoArenaSlot → FhaoArena
  | .dst => hp.dst
  | .src => hp.src

@[reducible] private def fhaoSetArena (hp : FhaoHeap) : FhaoArenaSlot → FhaoArena → FhaoHeap
  | .dst, a => { hp with dst := a }
  | .src, a => { hp with src := a }

@[reducible] private def fhaoGetU64 (a : FhaoArena) : FhaoU64Field → UInt32 → UInt64
  | .l4Nw => a.l4Nw
  | .l4Ne => a.l4Ne
  | .l4Sw => a.l4Sw
  | .l4Se => a.l4Se
  | .l4StepRes => a.l4StepRes
  | .cellPop => a.cellPop

@[reducible] private def fhaoSetU64 (a : FhaoArena) (f : FhaoU64Field) (idx : UInt32) (v : UInt64) : FhaoArena :=
  match f with
  | .l4Nw => { a with l4Nw := fhaoSetFn a.l4Nw idx v }
  | .l4Ne => { a with l4Ne := fhaoSetFn a.l4Ne idx v }
  | .l4Sw => { a with l4Sw := fhaoSetFn a.l4Sw idx v }
  | .l4Se => { a with l4Se := fhaoSetFn a.l4Se idx v }
  | .l4StepRes => { a with l4StepRes := fhaoSetFn a.l4StepRes idx v }
  | .cellPop => { a with cellPop := fhaoSetFn a.cellPop idx v }

@[reducible] private def fhaoGetU32 (a : FhaoArena) : FhaoU32Field → UInt32 → UInt32
  | .l4Buckets => a.l4Buckets
  | .l4Next => a.l4Next
  | .cellNw => a.cellNw
  | .cellNe => a.cellNe
  | .cellSw => a.cellSw
  | .cellSe => a.cellSe
  | .cellStepRes => a.cellStepRes
  | .cellBuckets => a.cellBuckets
  | .cellNext => a.cellNext
  | .remapL4 => a.remapL4
  | .remapCell => a.remapCell

@[reducible] private def fhaoSetU32 (a : FhaoArena) (f : FhaoU32Field) (idx : UInt32) (v : UInt32) : FhaoArena :=
  match f with
  | .l4Buckets => { a with l4Buckets := fhaoSetFn a.l4Buckets idx v }
  | .l4Next => { a with l4Next := fhaoSetFn a.l4Next idx v }
  | .cellNw => { a with cellNw := fhaoSetFn a.cellNw idx v }
  | .cellNe => { a with cellNe := fhaoSetFn a.cellNe idx v }
  | .cellSw => { a with cellSw := fhaoSetFn a.cellSw idx v }
  | .cellSe => { a with cellSe := fhaoSetFn a.cellSe idx v }
  | .cellStepRes => { a with cellStepRes := fhaoSetFn a.cellStepRes idx v }
  | .cellBuckets => { a with cellBuckets := fhaoSetFn a.cellBuckets idx v }
  | .cellNext => { a with cellNext := fhaoSetFn a.cellNext idx v }
  | .remapL4 => { a with remapL4 := fhaoSetFn a.remapL4 idx v }
  | .remapCell => { a with remapCell := fhaoSetFn a.remapCell idx v }

@[reducible] private def fhaoGetU32Size (a : FhaoArena) : FhaoU32Field → Option UInt32
  | .remapL4 => some a.remapL4Size
  | .remapCell => some a.remapCellSize
  | _ => none

@[reducible] private def fhaoGetU8 (a : FhaoArena) : FhaoU8Field → UInt32 → UInt8
  | .l4HasRes => a.l4HasRes
  | .cellLevel => a.cellLevel

@[reducible] private def fhaoSetU8 (a : FhaoArena) (f : FhaoU8Field) (idx : UInt32) (v : UInt8) : FhaoArena :=
  match f with
  | .l4HasRes => { a with l4HasRes := fhaoSetFn a.l4HasRes idx v }
  | .cellLevel => { a with cellLevel := fhaoSetFn a.cellLevel idx v }

private def fhaoCheckInstanceOfExt (cls : String) (e : FhaoExt) : Bool :=
  if cls == "java/lang/Object" then true
  else
    match e with
    | .arena _ => cls == "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"
    | .mcLevel4 _ _ _ _ =>
      cls == "com/alexvanyo/composelife/model/MacroCell$Level4Node" ||
      cls == "com/alexvanyo/composelife/model/MacroCell"
    | .mcCell _ _ =>
      cls == "com/alexvanyo/composelife/model/MacroCell$CellNode" ||
      cls == "com/alexvanyo/composelife/model/MacroCell"
    | .cfNode _ _ _ _ =>
      cls == "com/alexvanyo/composelife/algorithm/CellFrame$Node" ||
      cls == "com/alexvanyo/composelife/algorithm/CellFrame"
    | .cfL4 _ _ _ =>
      cls == "com/alexvanyo/composelife/algorithm/CellFrame$L4" ||
      cls == "com/alexvanyo/composelife/algorithm/CellFrame"
    | .cfLeaf _ _ _ =>
      cls == "com/alexvanyo/composelife/algorithm/CellFrame$Leaf" ||
      cls == "com/alexvanyo/composelife/algorithm/CellFrame"
    | .fn3 => cls == "kotlin/jvm/functions/Function3"
    | .fn4 => cls == "kotlin/jvm/functions/Function4"
    | _ => false

private def fhaoCheckCastExt (cls : String) (e : FhaoExt) : Option FhaoVal :=
  if fhaoCheckInstanceOfExt cls e then some (.ext e) else none

private def fhaoStepGetField (st : FhaoState) (cls field _desc : String) :
    Option FhaoState ⊕ Option FhaoVal :=
  match cls, field, st.stack with
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Nw", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Nw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Ne", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Ne) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Sw", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Sw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Se", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Se) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4StepRes", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4StepRes) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4HasRes", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u8Arr slot .l4HasRes) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Buckets", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .l4Buckets) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Next", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .l4Next) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Count", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetArena st.heap slot).l4Count :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Mask", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetArena st.heap slot).l4Mask :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellNw", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellNw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellNe", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellNe) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellSw", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellSw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellSe", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellSe) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellLevel", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u8Arr slot .cellLevel) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellPop", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .cellPop) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellStepRes", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellStepRes) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellBuckets", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellBuckets) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellNext", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellNext) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellCount", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetArena st.heap slot).cellCount :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellMask", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetArena st.heap slot).cellMask :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "remapL4", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .remapL4) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "remapCell", .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .remapCell) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "overflow", .ext (.arena slot) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .i32 (fhaoSignExtByte (fhaoGetArena st.heap slot).overflow) :: rest })
  | _, _, _ => .inr none

private def fhaoStepPutField (st : FhaoState) (cls field _desc : String) :
    Option FhaoState ⊕ Option FhaoVal :=
  match cls, field, st.stack with
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Count", .i32 v :: .ext (.arena slot) :: rest =>
    let a := fhaoGetArena st.heap slot
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot { a with l4Count := v } })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellCount", .i32 v :: .ext (.arena slot) :: rest =>
    let a := fhaoGetArena st.heap slot
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot { a with cellCount := v } })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "overflow", .i32 v :: .ext (.arena slot) :: rest =>
    let a := fhaoGetArena st.heap slot
    .inl (some { st with
      pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot { a with overflow := v.toUInt8 } })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Nw", .ext (.u64Arr s1 .l4Nw) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Ne", .ext (.u64Arr s1 .l4Ne) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Sw", .ext (.u64Arr s1 .l4Sw) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Se", .ext (.u64Arr s1 .l4Se) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4StepRes", .ext (.u64Arr s1 .l4StepRes) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4HasRes", .ext (.u8Arr s1 .l4HasRes) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Buckets", .ext (.u32Arr s1 .l4Buckets) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "l4Next", .ext (.u32Arr s1 .l4Next) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellNw", .ext (.u32Arr s1 .cellNw) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellNe", .ext (.u32Arr s1 .cellNe) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellSw", .ext (.u32Arr s1 .cellSw) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellSe", .ext (.u32Arr s1 .cellSe) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellLevel", .ext (.u8Arr s1 .cellLevel) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellPop", .ext (.u64Arr s1 .cellPop) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellStepRes", .ext (.u32Arr s1 .cellStepRes) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellBuckets", .ext (.u32Arr s1 .cellBuckets) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellNext", .ext (.u32Arr s1 .cellNext) :: .ext (.arena s2) :: rest =>
    if s1 == s2 then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
  | _, _, _ => .inr none

private def fhaoStepInvokeStatic (st : FhaoState) (cls method desc : String) :
    Option FhaoState ⊕ Option FhaoVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Long", "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
  | "kotlin/ULongArray", "get-s-VKNKU", "([JI)J", .i32 idx :: .ext (.u64Arr slot f) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 (fhaoGetU64 (fhaoGetArena st.heap slot) f idx) :: rest })
  | "kotlin/ULongArray", "set-k8EXiF4", "([JIJ)V", .i64 v :: .i32 idx :: .ext (.u64Arr slot f) :: rest =>
    let a' := fhaoSetU64 (fhaoGetArena st.heap slot) f idx v
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot a' })
  | "kotlin/UIntArray", "get-pVg5ArA", "([II)I", .i32 idx :: .ext (.u32Arr slot f) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetU32 (fhaoGetArena st.heap slot) f idx) :: rest })
  | "kotlin/UIntArray", "set-VXSXFK8", "([III)V", .i32 v :: .i32 idx :: .ext (.u32Arr slot f) :: rest =>
    let a' := fhaoSetU32 (fhaoGetArena st.heap slot) f idx v
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot a' })
  | "kotlin/UIntArray", "getSize-impl", "([I)I", .ext (.u32Arr slot f) :: rest =>
    match fhaoGetU32Size (fhaoGetArena st.heap slot) f with
    | some sz => .inl (some { st with pc := st.pc + 1, stack := .i32 sz :: rest })
    | none => .inr none
  | "kotlin/UByteArray", "get-w2LRezQ", "([BI)B", .i32 idx :: .ext (.u8Arr slot f) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .i32 (fhaoSignExtByte (fhaoGetU8 (fhaoGetArena st.heap slot) f idx)) :: rest })
  | "kotlin/UByteArray", "set-VurrAj0", "([BIB)V", .i32 v :: .i32 idx :: .ext (.u8Arr slot f) :: rest =>
    let a' := fhaoSetU8 (fhaoGetArena st.heap slot) f idx v.toUInt8
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_initEmptyNodesLoop-BltQuoY",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;II)V",
      .i32 i :: .i32 fuel :: .ext (.arena slot) :: rest =>
    let a' := st.heap.initEmptyNodesLoopFn (fhaoGetArena st.heap slot) fuel i
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "access$f_Algorithm_level4Hash-2jIhpxI", "(JJJJ)I",
      .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.level4HashFn nw ne sw se) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_probeLevel4-kc3BFCY",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IJJJJI)I",
      .i32 fuel :: .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: .i32 head :: .ext (.arena slot) :: rest =>
    let res := st.heap.probeLevel4Fn (fhaoGetArena st.heap slot) head nw ne sw se fuel
    .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "access$f_Algorithm_cellNodeHash-bB1yPJE", "(IIIII)I",
      .i32 se :: .i32 sw :: .i32 ne :: .i32 nw :: .i32 lvl :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellNodeHashFn lvl nw ne sw se) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_probeCellNode-_1F9t44",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IBIIIII)I",
      .i32 fuel :: .i32 se :: .i32 sw :: .i32 ne :: .i32 nw :: .i32 lvl :: .i32 head :: .ext (.arena slot) :: rest =>
    let res := st.heap.probeCellNodeFn (fhaoGetArena st.heap slot) head lvl.toUInt8 nw ne sw se fuel
    .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_computePopulation-63HVlf0",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;BIIII)J",
      .i32 se :: .i32 sw :: .i32 ne :: .i32 nw :: .i32 lvl :: .ext (.arena slot) :: rest =>
    let pop := st.heap.computePopFn (fhaoGetArena st.heap slot) lvl.toUInt8 nw ne sw se
    .inl (some { st with pc := st.pc + 1, stack := .i64 pop :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_expandLevel4Centered-Qn1smSk",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
      .i32 id :: .ext (.arena slot) :: rest =>
    let (resId, a') := st.heap.expandL4CenteredFn (fhaoGetArena st.heap slot) id
    .inl (some { st with pc := st.pc + 1, stack := .i32 resId :: rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_importsAsEmpty",
      "(Lcom/alexvanyo/composelife/model/MacroCell;)Z",
      .ext (.mcCell _ isEmpty) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if isEmpty then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_importsAsEmpty",
      "(Lcom/alexvanyo/composelife/model/MacroCell;)Z",
      .ext (.mcLevel4 _ _ _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z",
      .i32 id :: .ext (.arena slot) :: rest =>
    let b := st.heap.needToExpandCellFn (fhaoGetArena st.heap slot) id
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
      .i32 id :: .ext (.arena slot) :: rest =>
    let (resId, a') := st.heap.expandCenteredFn (fhaoGetArena st.heap slot) id
    .inl (some { st with pc := st.pc + 1, stack := .i32 resId :: rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
      .i32 id :: .ext (.arena slot) :: rest =>
    let (resId, a') := st.heap.stepCellSerialFn (fhaoGetArena st.heap slot) id
    .inl (some { st with pc := st.pc + 1, stack := .i32 resId :: rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_copySubgraphInto-BzPDsQc",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IZ)V",
      .i32 copyMemos :: .i32 rootId :: .ext (.arena srcSlot) :: .ext (.arena dstSlot) :: rest =>
    let a' := st.heap.copySubgraphIntoFn
      (fhaoGetArena st.heap dstSlot) (fhaoGetArena st.heap srcSlot) rootId (copyMemos != 0)
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap dstSlot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_getRemapCell-Qn1smSk",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
      .i32 id :: .ext (.arena slot) :: rest =>
    let res := st.heap.getRemapCellFn (fhaoGetArena st.heap slot) id
    .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_setOverflow",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V",
      .ext (.arena slot) :: rest =>
    let a := fhaoGetArena st.heap slot
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot { a with overflow := 1 } })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_clearOverflow",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V",
      .ext (.arena slot) :: rest =>
    let a := fhaoGetArena st.heap slot
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := fhaoSetArena st.heap slot { a with overflow := 0 } })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_FlatHashLifeArena_compactRootFrom___closed__0",
      "()Lkotlin/Pair;",
      rest =>
    .inl (some { st with pc := st.pc + 1, stack := .pair (.boxedUInt 4294967295) (.boxedUByte 0) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
      "f_Algorithm_leafRowMask-kBM7J_4", "(JJJJJJJI)J",
      .i32 row :: .i64 maxY :: .i64 maxX :: .i64 minY :: .i64 minX ::
        .i64 y0 :: .i64 x0 :: .i64 bits :: rest =>
    let mask := st.heap.leafRowMaskFn bits x0 y0 minX minY maxX maxY row
    .inl (some { st with pc := st.pc + 1, stack := .i64 mask :: rest })
  | _, _, _, _ => .inr none

private def fhaoStepInvokeVirtual (st : FhaoState) (cls method desc : String) :
    Option FhaoState ⊕ Option FhaoVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getOverflow-w2LRezQ", "()B",
      .ext (.arena slot) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .i32 (fhaoSignExtByte (fhaoGetArena st.heap slot).overflow) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellCount-pVg5ArA", "()I",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetArena st.heap slot).cellCount :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellLevel-TcUX1vc", "()[B",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u8Arr slot .cellLevel) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellNw--hP7Qyg", "()[I",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellNw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellNe--hP7Qyg", "()[I",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellNe) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellSw--hP7Qyg", "()[I",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellSw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellSe--hP7Qyg", "()[I",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u32Arr slot .cellSe) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellPop-Y2RjT0g", "()[J",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .cellPop) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Count-pVg5ArA", "()I",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (fhaoGetArena st.heap slot).l4Count :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Nw-Y2RjT0g", "()[J",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Nw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Ne-Y2RjT0g", "()[J",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Ne) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Sw-Y2RjT0g", "()[J",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Sw) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Se-Y2RjT0g", "()[J",
      .ext (.arena slot) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.u64Arr slot .l4Se) :: rest })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "internLevel4-PT-fW9Q", "(JJJJ)I",
      .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: .ext (.arena slot) :: rest =>
    let (resId, a') := st.heap.internLevel4Fn (fhaoGetArena st.heap slot) nw ne sw se
    .inl (some { st with pc := st.pc + 1, stack := .i32 resId :: rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "internCellNode-gt5aIGQ", "(BIIII)I",
      .i32 se :: .i32 sw :: .i32 ne :: .i32 nw :: .i32 lvl :: .ext (.arena slot) :: rest =>
    let (resId, a') := st.heap.internCellNodeFn (fhaoGetArena st.heap slot) lvl.toUInt8 nw ne sw se
    .inl (some { st with pc := st.pc + 1, stack := .i32 resId :: rest, heap := fhaoSetArena st.heap slot a' })
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "copySubgraphFrom-yCv-AcE",
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IZ)I",
      .i32 copyMemos :: .i32 rootId :: .ext (.arena srcSlot) :: .ext (.arena dstSlot) :: rest =>
    let (resId, a') := st.heap.copySubgraphFromFn
      (fhaoGetArena st.heap dstSlot) (fhaoGetArena st.heap srcSlot) rootId (copyMemos != 0)
    .inl (some { st with pc := st.pc + 1, stack := .i32 resId :: rest, heap := fhaoSetArena st.heap dstSlot a' })
  | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I",
      .ext (.mcCell lvl _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 lvl :: rest })
  | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I",
      .ext (.mcLevel4 _ _ _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 4 :: rest })
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNw-s-VKNKU", "()J",
      .ext (.mcLevel4 nw _ _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 nw :: rest })
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNe-s-VKNKU", "()J",
      .ext (.mcLevel4 _ ne _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 ne :: rest })
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSw-s-VKNKU", "()J",
      .ext (.mcLevel4 _ _ sw _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 sw :: rest })
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSe-s-VKNKU", "()J",
      .ext (.mcLevel4 _ _ _ se) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 se :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getId-pVg5ArA", "()I",
      .ext (.cfNode id _ _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 id :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getX0", "()J",
      .ext (.cfNode _ x0 _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 x0 :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getY0", "()J",
      .ext (.cfNode _ _ y0 _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 y0 :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "getFuel-pVg5ArA", "()I",
      .ext (.cfNode _ _ _ fuel) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 fuel :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "getId-pVg5ArA", "()I",
      .ext (.cfL4 id _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 id :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "getX0", "()J",
      .ext (.cfL4 _ x0 _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 x0 :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "getY0", "()J",
      .ext (.cfL4 _ _ y0) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 y0 :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getBits-s-VKNKU", "()J",
      .ext (.cfLeaf bits _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getX0", "()J",
      .ext (.cfLeaf _ x0 _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 x0 :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "getY0", "()J",
      .ext (.cfLeaf _ _ y0) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 y0 :: rest })
  | _, _, _, _ => .inr none

private def fhaoStepInvokeInterface (st : FhaoState) (cls method desc : String) :
    Option FhaoState ⊕ Option FhaoVal :=
  match cls, method, desc, st.stack with
  | "kotlin/jvm/functions/Function3", "invoke",
      "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
      .boxedUInt rootId :: .boxedInt oy :: .boxedInt ox :: .ext .fn3 :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.k3Res ox oy rootId) :: rest })
  | "kotlin/jvm/functions/Function4", "invoke",
      "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
      .heapRef addr :: .boxedLong y0 :: .boxedLong x0 :: .boxedULong mask :: .ext .fn4 :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.k4ResRef mask x0 y0 addr) :: rest })
  | "kotlin/jvm/functions/Function4", "invoke",
      "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
      .ext (.cursorTail tid) :: .boxedLong y0 :: .boxedLong x0 :: .boxedULong mask :: .ext .fn4 :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.k4ResTail mask x0 y0 tid) :: rest })
  | _, _, _, _ => .inr none

private def fhaoStepInvokeSpecial (st : FhaoState) (cls method desc : String) :
    Option FhaoState ⊕ Option FhaoVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "<init>",
      "(IJJILkotlin/jvm/internal/DefaultConstructorMarker;)V",
      .null :: .i32 fuel :: .i64 y0 :: .i64 x0 :: .i32 id ::
        .allocRef "com/alexvanyo/composelife/algorithm/CellFrame$Node" ::
        .allocRef "com/alexvanyo/composelife/algorithm/CellFrame$Node" :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cfNode id x0 y0 fuel) :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "<init>",
      "(IJJLkotlin/jvm/internal/DefaultConstructorMarker;)V",
      .null :: .i64 y0 :: .i64 x0 :: .i32 id ::
        .allocRef "com/alexvanyo/composelife/algorithm/CellFrame$L4" ::
        .allocRef "com/alexvanyo/composelife/algorithm/CellFrame$L4" :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cfL4 id x0 y0) :: rest })
  | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "<init>",
      "(JJJLkotlin/jvm/internal/DefaultConstructorMarker;)V",
      .null :: .i64 y0 :: .i64 x0 :: .i64 bits ::
        .allocRef "com/alexvanyo/composelife/algorithm/CellFrame$Leaf" ::
        .allocRef "com/alexvanyo/composelife/algorithm/CellFrame$Leaf" :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cfLeaf bits x0 y0) :: rest })
  | _, _, _, _ => .inr none

def fhaoHooks : Jvm.JvmHooks FhaoExt FhaoHeap where
  isSubtypeOf := bridgeStdIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf fhaoCheckInstanceOfExt
  checkCast := Jvm.defaultCheckCast fhaoCheckCastExt
  stepGetField := fhaoStepGetField
  stepPutField := fhaoStepPutField
  stepInvokeStatic := fhaoStepInvokeStatic
  stepInvokeVirtual := fhaoStepInvokeVirtual
  stepInvokeInterface := fhaoStepInvokeInterface
  stepInvokeSpecial := fhaoStepInvokeSpecial

local instance : Jvm.HasDefaultIsZero fhaoHooks := ⟨rfl⟩

def initFhaoState (slots : List (Nat × FhaoVal)) (hp : FhaoHeap := {})
    (jh : Jvm.JvmHeap FhaoExt := {}) : FhaoState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private theorem fhao_one_bne_zero : ((1 : UInt32) != 0) = true := rfl
private theorem fhao_zero_bne_zero : ((0 : UInt32) != 0) = false := rfl

local macro "fhao_step" : tactic =>
  `(tactic| (jvm_auto_step; (try conv => lhs; arg 2; arg 6; dsimp only); (try conv => lhs; arg 2; arg 6; arg 2; simp only [Jvm.setLocal, Nat.reduceEqDiff, fhao_one_bne_zero, fhao_zero_bne_zero, fhaoGetArena, fhaoSetArena, fhaoGetU64, fhaoSetU64, fhaoGetU32, fhaoSetU32, fhaoGetU32Size, fhaoGetU8, fhaoSetU8, ↓reduceIte])))

private theorem fhao_ite_true {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by split <;> first | rfl | contradiction

private theorem fhao_ite_false {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by split <;> first | rfl | contradiction

private theorem fhao_run_ireturn {f pc : Nat} {prog instrs : List Jvm.JvmInstr}
    {v : FhaoVal} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ireturn :: instrs) ⟨pc, v :: stk, locs, jh, hp⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, hp⟩) := rfl

-- ============================================================================
-- Existential-Projection Bridges & Bit/Branch Helper Lemmas
-- ============================================================================

private theorem fhao_exists_of_map_dst {f : Nat} {prog : List Jvm.JvmInstr} {st : FhaoState}
    {v : FhaoVal} {a : FhaoArena} (hpc : st.pc = 0)
    (h : Option.map (fun p => (p.1, p.2.heap.dst))
      (Jvm.runJvmResFast fhaoHooks f prog 0 prog st) = some (v, a)) :
    ∃ endSt, Jvm.runJvmRes fhaoHooks f prog st = some (v, endSt) ∧ endSt.heap.dst = a := by
  cases hrun : Jvm.runJvmResFast fhaoHooks f prog 0 prog st with
  | none => rw [hrun] at h; simp at h
  | some p =>
    rcases p with ⟨rv, endSt⟩
    rw [hrun] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hdst⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fhaoHooks f prog st (rv, endSt) hpc hrun, hdst⟩

private theorem fhao_exists_of_map_heap {f : Nat} {prog : List Jvm.JvmInstr} {st : FhaoState}
    {v : FhaoVal} {hp : FhaoHeap} (hpc : st.pc = 0)
    (h : Option.map (fun p => (p.1, p.2.heap))
      (Jvm.runJvmResFast fhaoHooks f prog 0 prog st) = some (v, hp)) :
    ∃ endSt, Jvm.runJvmRes fhaoHooks f prog st = some (v, endSt) ∧ endSt.heap = hp := by
  cases hrun : Jvm.runJvmResFast fhaoHooks f prog 0 prog st with
  | none => rw [hrun] at h; simp at h
  | some p =>
    rcases p with ⟨rv, endSt⟩
    rw [hrun] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hhp⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fhaoHooks f prog st (rv, endSt) hpc hrun, hhp⟩

private theorem fhaoSignExtByte_eq_zero (b : UInt8) :
    (fhaoSignExtByte b == 0) = (b == 0) := by
  unfold fhaoSignExtByte
  cases b with | ofBitVec bv =>
  by_cases h : bv = 0#8
  · subst h; decide
  · have hne : bv.signExtend 32 ≠ 0#32 := by
      intro heq
      apply h
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have h1 := congrArg (fun x => x[i]'(by omega)) heq
      simp only [BitVec.getElem_signExtend, hi, ↓reduceDIte, BitVec.getElem_zero] at h1
      simpa using h1
    have h1 : (UInt32.ofBitVec (bv.signExtend 32) == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      exact hne (congrArg UInt32.toBitVec h0)
    have h2 : (UInt8.ofBitVec bv == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      exact h (congrArg UInt8.toBitVec h0)
    exact h1.trans h2.symm

private theorem fhaoSignExtByte_and_255 (b : UInt8) :
    (fhaoSignExtByte b &&& 255) = b.toUInt32 := by
  unfold fhaoSignExtByte
  cases b with | ofBitVec bv =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  by_cases hlt : i < 8
  · have hmask : (255#32 : BitVec 32)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 8 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    simp [hlt, hmask, BitVec.getElem_signExtend, BitVec.getElem_setWidth]
  · have hmask : (255#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 8 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    have hzero : bv.getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hmask, hzero]

private theorem fhaoUInt8_toUInt32_and_255 (b : UInt8) :
    (b.toUInt32 &&& 255) = b.toUInt32 := by
  rw [← fhaoSignExtByte_and_255 b]
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp [BitVec.getElem_and]

private theorem fhaoUInt8_toUInt32_toUInt8 (b : UInt8) :
    b.toUInt32.toUInt8 = b := by
  cases b with | ofBitVec bv =>
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp

private theorem fhao_i2b_toUInt8 (x : UInt32) :
    (UInt32.ofBitVec ((x.toBitVec.setWidth 8).signExtend 32)).toUInt8 = x.toUInt8 := by
  cases x with | ofBitVec bv =>
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  have h1 : (BitVec.signExtend 32 (BitVec.setWidth 8 bv)).getLsbD i =
      (BitVec.setWidth 8 bv).getLsbD i := by
    rw [BitVec.getLsbD_signExtend]
    have hlt32 : i < 32 := by omega
    simp [hlt32, hi]
  simp [h1, hi]

private theorem fhaoCmpU32_sle_zero (a b : UInt32) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.sle 0#32) =
      decide (a ≤ b) := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp
  · by_cases hlt : a < b
    · have hle : a ≤ b := UInt32.le_of_lt hlt; simp [hab, hlt, hle]
    · have hnle : ¬ (a ≤ b) := fun hle => hlt (UInt32.lt_of_le_of_ne hle (fun h => hab (beq_iff_eq.mpr h)))
      simp [hab, hlt, hnle]

private theorem fhaoCmpU32_slt_zero (a b : UInt32) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.slt 0#32) =
      decide (a < b) := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp
  · by_cases hlt : a < b <;> simp [hab, hlt]

private theorem fhaoCmpU32_zero_slt (a b : UInt32) :
    ((0#32).slt (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec) =
      decide (b < a) := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp
  · by_cases hlt : a < b
    · have hngt : ¬ (b < a) := fun hba => Nat.lt_asymm hlt hba
      simp [hab, hlt, hngt]
    · have hgt : b < a := by
        have hne : a.toNat ≠ b.toNat := fun h => hab (beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
        change b.toNat < a.toNat; change ¬ (a.toNat < b.toNat) at hlt; omega
      simp [hab, hlt, hgt]

private theorem fhaoCmpU32_zero_sle (a b : UInt32) :
    ((0#32).sle (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec) =
      decide (b ≤ a) := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp
  · by_cases hlt : a < b
    · have hnge : ¬ (b ≤ a) := by change ¬ (b.toNat ≤ a.toNat); change a.toNat < b.toNat at hlt; omega
      simp [hab, hlt, hnge]
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; change ¬ (a.toNat < b.toNat) at hlt; omega
      simp [hab, hlt, hge]

private theorem fhaoCmpS32_zero_slt_u8 (a b : UInt8) :
    ((0#32).slt (if a.toUInt32 == b.toUInt32 then (0 : UInt32)
      else if a.toUInt32.toBitVec.slt b.toUInt32.toBitVec then 4294967295 else 1).toBitVec) =
      decide (b < a) := by
  have ha : a.toUInt32.toBitVec.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt]; · rfl
    · have haLt : a.toNat < 256 := a.toBitVec.isLt
      have htn : a.toUInt32.toBitVec.toNat = a.toNat := UInt8.toNat_toUInt32 a
      omega
  have hb : b.toUInt32.toBitVec.toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt]; · rfl
    · have hbLt : b.toNat < 256 := b.toBitVec.isLt
      have htn : b.toUInt32.toBitVec.toNat = b.toNat := UInt8.toNat_toUInt32 b
      omega
  have hslt : a.toUInt32.toBitVec.slt b.toUInt32.toBitVec = decide (a.toNat < b.toNat) := by
    rw [BitVec.slt_eq_decide, ha, hb]; simp
  rw [hslt]
  by_cases hab : a.toUInt32 == b.toUInt32
  · have heq : a = b := by
      have h1 : a.toUInt32 = b.toUInt32 := eq_of_beq hab
      simpa [fhaoUInt8_toUInt32_toUInt8] using congrArg UInt32.toUInt8 h1
    subst heq; simp
  · have hne : a.toNat ≠ b.toNat := fun h =>
      hab (beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change a.toUInt32.toNat = b.toUInt32.toNat
        rw [UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]; exact h))))
    by_cases hlt : a.toNat < b.toNat
    · have hngt : ¬ (b < a) := by change ¬ (b.toNat < a.toNat); omega
      simp [hab, hlt, hngt]
    · have hgt : b < a := by change b.toNat < a.toNat; omega
      simp [hab, hlt, hgt]

private theorem fhaoLcmp_slt_zero (a b : UInt64) :
    ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1).toBitVec.slt 0#32) =
      a.toBitVec.slt b.toBitVec := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp [BitVec.slt_eq_decide]
  · cases hslt : a.toBitVec.slt b.toBitVec <;> simp [hab]

private theorem fhaoLcmp_sle_zero (a b : UInt64) :
    ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1).toBitVec.sle 0#32) =
      a.toBitVec.sle b.toBitVec := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp [BitVec.sle_eq_decide]
  · have hneInt : a.toBitVec.toInt ≠ b.toBitVec.toInt := fun h =>
      hab (beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq h)))
    cases hslt : a.toBitVec.slt b.toBitVec with
    | true =>
      have hsle : a.toBitVec.sle b.toBitVec = true := by
        rw [BitVec.slt_eq_decide] at hslt; rw [BitVec.sle_eq_decide]
        have := of_decide_eq_true hslt; exact decide_eq_true (by omega)
      simp [hab, hsle]
    | false =>
      have hsle : a.toBitVec.sle b.toBitVec = false := by
        rw [BitVec.slt_eq_decide] at hslt; rw [BitVec.sle_eq_decide]
        have := of_decide_eq_false hslt; exact decide_eq_false (by omega)
      simp [hab, hsle]

private theorem fhaoLcmp_zero_slt (a b : UInt64) :
    ((0#32).slt (if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1).toBitVec) =
      b.toBitVec.slt a.toBitVec := by
  by_cases hab : a == b
  · have heq : a = b := eq_of_beq hab; subst heq; simp [BitVec.slt_eq_decide]
  · have hneInt : a.toBitVec.toInt ≠ b.toBitVec.toInt := fun h =>
      hab (beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq h)))
    cases hslt : a.toBitVec.slt b.toBitVec with
    | true =>
      have hrev : b.toBitVec.slt a.toBitVec = false := by
        rw [BitVec.slt_eq_decide] at hslt ⊢; have := of_decide_eq_true hslt; exact decide_eq_false (by omega)
      simp [hab, hrev]
    | false =>
      have hrev : b.toBitVec.slt a.toBitVec = true := by
        rw [BitVec.slt_eq_decide] at hslt ⊢; have := of_decide_eq_false hslt; exact decide_eq_true (by omega)
      simp [hab, hrev]

private theorem fhaoLcmp_eq_zero (a b : UInt64) :
    ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) == 0) =
      (a == b) := by
  by_cases hab : a == b
  · simp [hab]
  · cases hslt : a.toBitVec.slt b.toBitVec <;> simp [hab]

-- Fast single-step branch dispatch lemmas (avoid scanning `prog` with `rw`)

private theorem fhao_run_ifle_cmpU32 {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifle target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a < b then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if a ≤ b then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoCmpU32_sle_zero]
  by_cases h : a ≤ b <;> simp [h]

private theorem fhao_run_ifgt_cmpU32 {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a < b then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if b < a then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoCmpU32_zero_slt]
  by_cases h : b < a <;> simp [h]

private theorem fhao_run_iflt_cmpU32 {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.iflt target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a < b then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if a < b then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoCmpU32_slt_zero]
  by_cases h : a < b <;> simp [h]

private theorem fhao_run_ifge_cmpU32 {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a < b then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if b ≤ a then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoCmpU32_zero_sle]
  by_cases h : b ≤ a <;> simp [h]

private theorem fhao_run_ifgt_cmpS32_u8 {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt8} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 (if a.toUInt32 == b.toUInt32 then 0
          else if a.toUInt32.toBitVec.slt b.toUInt32.toBitVec then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if b < a then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoCmpS32_zero_slt_u8]
  by_cases h : b < a <;> simp [h]

private theorem fhao_run_ifeq_signExtByte {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {b : UInt8} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 (fhaoSignExtByte b) :: stk, locs, jh, hp⟩ =
      if b = 0 then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, fhaoHooks, Jvm.JvmVal.asI32?, Option.map]
  rw [fhaoSignExtByte_eq_zero]
  by_cases h : b = 0 <;> simp [h]

private theorem fhao_run_ifne_signExtByte {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {b : UInt8} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifne target :: rest)
        ⟨pc, .i32 (fhaoSignExtByte b) :: stk, locs, jh, hp⟩ =
      if b = 0 then
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, fhaoHooks, Jvm.JvmVal.asI32?, Option.map]
  rw [fhaoSignExtByte_eq_zero]
  by_cases h : b = 0 <;> simp [h]

private theorem fhao_run_ifne_lcmp {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt64} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifne target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if a = b then
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, fhaoHooks, Jvm.JvmVal.asI32?, Option.map]
  rw [fhaoLcmp_eq_zero]
  by_cases h : a = b <;> simp [h]

private theorem fhao_run_iflt_lcmp {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt64} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.iflt target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if a.toBitVec.slt b.toBitVec then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoLcmp_slt_zero]; simp only [↓reduceIte]

private theorem fhao_run_ifle_lcmp {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt64} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifle target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if a.toBitVec.sle b.toBitVec then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoLcmp_sle_zero]; simp only [↓reduceIte]

private theorem fhao_run_ifgt_lcmp {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt64} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if b.toBitVec.slt a.toBitVec then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [fhaoLcmp_zero_slt]; simp only [↓reduceIte]

private theorem fhao_run_if_icmpeq {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.if_icmpeq target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      if a = b then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  by_cases h : a = b <;> simp [h]

private theorem fhao_run_if_icmpne {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      if a = b then
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  by_cases h : a = b <;> simp [h]

-- ============================================================================
-- 1. FlatHashLifeArena.isNearCapacity
-- ============================================================================

def fhaoIsNearCapacitySpec (a : FhaoArena) : Bool :=
  decide (((a.l4Mask + (1 : UInt32)) * (3 : UInt32)) ≤ (a.l4Count <<< (2 : UInt32))) ||
  decide (((a.cellMask + (1 : UInt32)) * (3 : UInt32)) ≤ (a.cellCount <<< (2 : UInt32)))

theorem flatHashLifeArena_isNearCapacity_equiv (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 60 FlatHashLifeArena_isNearCapacity_prog
        (initFhaoState [(0, .ext (.arena .dst))] hp jh) =
        some (.i32 (if fhaoIsNearCapacitySpec hp.dst then 1 else 0), endSt) ∧
      endSt.heap = hp := by
  apply fhao_exists_of_map_heap rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoIsNearCapacitySpec]
  have hsh2 : ((2 : UInt32) &&& 31) = 2 := rfl
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  by_cases h1 : (hp.dst.l4Mask + (1 : UInt32)) * (3 : UInt32) ≤ hp.dst.l4Count <<< (2 : UInt32)
  · have h1' : (hp.dst.l4Mask + (1 : UInt32)) * (3 : UInt32) ≤ hp.dst.l4Count <<< ((2 : UInt32) &&& 31) := by
      rwa [hsh2]
    simp only [h1, h1', decide_true, Bool.true_or, ↓reduceIte]
    jvm_auto_step
  · have h1' : ¬ ((hp.dst.l4Mask + (1 : UInt32)) * (3 : UInt32) ≤ hp.dst.l4Count <<< ((2 : UInt32) &&& 31)) := by
      rwa [hsh2]
    simp only [h1, h1', decide_false, Bool.false_or, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifgt_cmpU32]
    by_cases h2 : (hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32) ≤ hp.dst.cellCount <<< (2 : UInt32)
    · have hngt : ¬ (hp.dst.cellCount <<< ((2 : UInt32) &&& 31) < (hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)) := by
        rw [hsh2]
        change ¬ ((hp.dst.cellCount <<< (2 : UInt32)).toNat < ((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat)
        change ((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat ≤ (hp.dst.cellCount <<< (2 : UInt32)).toNat at h2
        omega
      simp only [h2, hngt, decide_true, ↓reduceIte]
      jvm_auto_step
    · have hgt : hp.dst.cellCount <<< ((2 : UInt32) &&& 31) < (hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32) := by
        rw [hsh2]
        change (hp.dst.cellCount <<< (2 : UInt32)).toNat < ((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat
        change ¬ (((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat ≤ (hp.dst.cellCount <<< (2 : UInt32)).toNat) at h2
        omega
      simp only [h2, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step

-- ============================================================================
-- 2. FlatHashLifeArena.isOver60Percent
-- ============================================================================

def fhaoIsOver60PercentSpec (a : FhaoArena) : Bool :=
  decide (((a.l4Mask + (1 : UInt32)) * (3 : UInt32)) ≤ (a.l4Count * (5 : UInt32))) ||
  decide (((a.cellMask + (1 : UInt32)) * (3 : UInt32)) ≤ (a.cellCount * (5 : UInt32)))

theorem flatHashLifeArena_isOver60Percent_equiv (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 60 FlatHashLifeArena_isOver60Percent_prog
        (initFhaoState [(0, .ext (.arena .dst))] hp jh) =
        some (.i32 (if fhaoIsOver60PercentSpec hp.dst then 1 else 0), endSt) ∧
      endSt.heap = hp := by
  apply fhao_exists_of_map_heap rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoIsOver60PercentSpec]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  by_cases h1 : (hp.dst.l4Mask + (1 : UInt32)) * (3 : UInt32) ≤ hp.dst.l4Count * (5 : UInt32)
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
    jvm_auto_step
  · simp only [h1, decide_false, Bool.false_or, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifgt_cmpU32]
    by_cases h2 : (hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32) ≤ hp.dst.cellCount * (5 : UInt32)
    · have hngt : ¬ (hp.dst.cellCount * (5 : UInt32) < (hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)) := by
        change ¬ ((hp.dst.cellCount * (5 : UInt32)).toNat < ((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat)
        change ((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat ≤ (hp.dst.cellCount * (5 : UInt32)).toNat at h2
        omega
      simp only [h2, hngt, decide_true, ↓reduceIte]
      jvm_auto_step
    · have hgt : hp.dst.cellCount * (5 : UInt32) < (hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32) := by
        change (hp.dst.cellCount * (5 : UInt32)).toNat < ((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat
        change ¬ (((hp.dst.cellMask + (1 : UInt32)) * (3 : UInt32)).toNat ≤ (hp.dst.cellCount * (5 : UInt32)).toNat) at h2
        omega
      simp only [h2, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step

-- ============================================================================
-- 3. FlatHashLifeArena.initEmptyNodes
-- ============================================================================

def fhaoInitEmptyBase (a : FhaoArena) : FhaoArena :=
  { a with
    l4Nw := fhaoSetFn a.l4Nw 0 0
    l4Ne := fhaoSetFn a.l4Ne 0 0
    l4Sw := fhaoSetFn a.l4Sw 0 0
    l4Se := fhaoSetFn a.l4Se 0 0
    l4StepRes := fhaoSetFn a.l4StepRes 0 0
    l4HasRes := fhaoSetFn a.l4HasRes 0 1
    cellNw := fhaoSetFn a.cellNw 0 0
    cellNe := fhaoSetFn a.cellNe 0 0
    cellSw := fhaoSetFn a.cellSw 0 0
    cellSe := fhaoSetFn a.cellSe 0 0
    cellLevel := fhaoSetFn a.cellLevel 0 5
    cellPop := fhaoSetFn a.cellPop 0 0
    cellStepRes := fhaoSetFn a.cellStepRes 0 0
    l4Count := 1
    cellCount := 56
    overflow := 0 }

theorem flatHashLifeArena_initEmptyNodes_equiv (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 120 FlatHashLifeArena_initEmptyNodes_prog
        (initFhaoState [(0, .ext (.arena .dst))] hp jh) = some (.unit, endSt) ∧
      endSt.heap.dst = hp.initEmptyNodesLoopFn (fhaoInitEmptyBase hp.dst) 60 1 := by
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

-- ============================================================================
-- 4. FlatHashLifeArena.internLevel4
-- ============================================================================

def fhaoInternLevel4Spec (hp : FhaoHeap) (nw ne sw se : UInt64) : UInt32 × FhaoArena :=
  let a := hp.dst
  if a.overflow != 0 then (4294967295, a)
  else if nw == 0 && ne == 0 && sw == 0 && se == 0 && decide ((0 : UInt32) < a.l4Count) then
    (0, a)
  else
    let h := hp.level4HashFn nw ne sw se
    let bucket := h &&& a.l4Mask
    let head := a.l4Buckets bucket
    let nextCount := a.l4Count + (1 : UInt32)
    let found := hp.probeLevel4Fn a head nw ne sw se nextCount
    if found != 4294967295 then (found, a)
    else if decide (a.l4Mask + (1 : UInt32) ≤ a.l4Count) then
      (4294967295, { a with overflow := 1 })
    else
      let id := a.l4Count
      (id, { a with
        l4Nw := fhaoSetFn a.l4Nw id nw
        l4Ne := fhaoSetFn a.l4Ne id ne
        l4Sw := fhaoSetFn a.l4Sw id sw
        l4Se := fhaoSetFn a.l4Se id se
        l4StepRes := fhaoSetFn a.l4StepRes id 0
        l4HasRes := fhaoSetFn a.l4HasRes id 0
        l4Buckets := fhaoSetFn a.l4Buckets bucket id
        l4Next := fhaoSetFn a.l4Next id head
        l4Count := nextCount })

private def fhaoInternL4Locs59 (hp : FhaoHeap) (nw ne sw se : UInt64) : Nat → FhaoVal :=
  (initFhaoState [
    (0, .ext (.arena .dst)), (1, .i64 nw), (3, .i64 ne), (5, .i64 sw), (7, .i64 se),
    (9, .i32 (fhaoSignExtByte hp.dst.overflow)),
    (10, .i32 hp.dst.l4Mask), (11, .i32 hp.dst.l4Count),
    (12, .ext (.u32Arr .dst .l4Next)), (13, .ext (.u32Arr .dst .l4Buckets)),
    (14, .ext (.u8Arr .dst .l4HasRes)), (15, .ext (.u64Arr .dst .l4StepRes)),
    (16, .ext (.u64Arr .dst .l4Se)), (17, .ext (.u64Arr .dst .l4Sw)),
    (18, .ext (.u64Arr .dst .l4Ne)), (19, .ext (.u64Arr .dst .l4Nw))
  ] hp {}).locals

private theorem fhao_internLevel4_probe_tail
    {f : Nat} {hp : FhaoHeap} {jh : Jvm.JvmHeap FhaoExt} {nw ne sw se : UInt64}
    {locs : Nat → FhaoVal} (hlocs : locs = fhaoInternL4Locs59 hp nw ne sw se)
    (hf : 130 ≤ f) :
    let a := hp.dst
    let bucket := hp.level4HashFn nw ne sw se &&& a.l4Mask
    let head := a.l4Buckets bucket
    let nextCount := a.l4Count + (1 : UInt32)
    let found := hp.probeLevel4Fn a head nw ne sw se nextCount
    let spec : UInt32 × FhaoArena :=
      if found != 4294967295 then (found, a)
      else if decide (a.l4Mask + (1 : UInt32) ≤ a.l4Count) then (4294967295, { a with overflow := 1 })
      else
        (a.l4Count, { a with
          l4Nw := fhaoSetFn a.l4Nw a.l4Count nw
          l4Ne := fhaoSetFn a.l4Ne a.l4Count ne
          l4Sw := fhaoSetFn a.l4Sw a.l4Count sw
          l4Se := fhaoSetFn a.l4Se a.l4Count se
          l4StepRes := fhaoSetFn a.l4StepRes a.l4Count 0
          l4HasRes := fhaoSetFn a.l4HasRes a.l4Count 0
          l4Buckets := fhaoSetFn a.l4Buckets bucket a.l4Count
          l4Next := fhaoSetFn a.l4Next a.l4Count head
          l4Count := nextCount })
    Option.map (fun p => (p.1, p.2.heap.dst))
      (Jvm.runJvmResFast fhaoHooks f FlatHashLifeArena_internLevel4_prog 59
        (FlatHashLifeArena_internLevel4_prog.drop 59) ⟨59, [], locs, jh, hp⟩) =
      some (.i32 spec.1, spec.2) := by
  subst hlocs
  dsimp only [fhaoInternL4Locs59, initFhaoState, Jvm.initJvmState, List.foldl]
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 130 := ⟨f - 130, by omega⟩
  fhao_step
  rw [fhao_run_if_icmpeq]
  by_cases hfound : hp.probeLevel4Fn hp.dst (hp.dst.l4Buckets (hp.level4HashFn nw ne sw se &&& hp.dst.l4Mask)) nw ne sw se (hp.dst.l4Count + 1) = 4294967295
  · simp only [hfound, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_cmpU32]
    by_cases hfull : hp.dst.l4Mask + (1 : UInt32) ≤ hp.dst.l4Count
    · simp only [hfull, decide_true, ↓reduceIte]
      jvm_auto_step
    · simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
  · have hbne : (hp.probeLevel4Fn hp.dst (hp.dst.l4Buckets (hp.level4HashFn nw ne sw se &&& hp.dst.l4Mask)) nw ne sw se (hp.dst.l4Count + 1) != 4294967295) = true :=
      bne_iff_ne.mpr hfound
    simp only [hfound, hbne, ↓reduceIte]
    jvm_auto_step

theorem flatHashLifeArena_internLevel4_equiv (nw ne sw se : UInt64)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 200 FlatHashLifeArena_internLevel4_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i64 nw), (3, .i64 ne), (5, .i64 sw), (7, .i64 se)] hp jh) =
        some (.i32 (fhaoInternLevel4Spec hp nw ne sw se).1, endSt) ∧
      endSt.heap.dst = (fhaoInternLevel4Spec hp nw ne sw se).2 := by
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoInternLevel4Spec]
  fhao_step
  rw [fhao_run_ifeq_signExtByte]
  by_cases hov : hp.dst.overflow = 0
  · have hovB : (hp.dst.overflow != 0) = false := by rw [hov]; rfl
    simp only [fhao_ite_true hov, hovB, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifne_lcmp]
    by_cases hnw : nw = 0
    · have hnwT : (nw == 0) = true := beq_iff_eq.mpr hnw
      simp only [fhao_ite_true hnw, hnwT, Bool.true_and]
      fhao_step
      rw [fhao_run_ifne_lcmp]
      by_cases hne : ne = 0
      · have hneT : (ne == 0) = true := beq_iff_eq.mpr hne
        simp only [fhao_ite_true hne, hneT, Bool.true_and]
        fhao_step
        rw [fhao_run_ifne_lcmp]
        by_cases hsw : sw = 0
        · have hswT : (sw == 0) = true := beq_iff_eq.mpr hsw
          simp only [fhao_ite_true hsw, hswT, Bool.true_and]
          fhao_step
          rw [fhao_run_ifne_lcmp]
          by_cases hse : se = 0
          · have hseT : (se == 0) = true := beq_iff_eq.mpr hse
            simp only [fhao_ite_true hse, hseT, Bool.true_and]
            fhao_step
            rw [fhao_run_ifge_cmpU32]
            by_cases hpos : (0 : UInt32) < hp.dst.l4Count
            · have hnle : ¬ (hp.dst.l4Count ≤ 0) := by
                change ¬ (hp.dst.l4Count.toNat ≤ 0); change 0 < hp.dst.l4Count.toNat at hpos; omega
              simp only [fhao_ite_false hnle, hpos, decide_true, ↓reduceIte]
              jvm_auto_step
            · have hle : hp.dst.l4Count ≤ 0 := by
                change hp.dst.l4Count.toNat ≤ 0; change ¬ (0 < hp.dst.l4Count.toNat) at hpos; omega
              simp only [fhao_ite_true hle, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact fhao_internLevel4_probe_tail
                (by dsimp only [fhaoInternL4Locs59, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]) (by omega)
          · have hseF : (se == 0) = false := beq_false_of_ne hse
            simp only [fhao_ite_false hse, hseF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact fhao_internLevel4_probe_tail
              (by dsimp only [fhaoInternL4Locs59, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]) (by omega)
        · have hswF : (sw == 0) = false := beq_false_of_ne hsw
          simp only [fhao_ite_false hsw, hswF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact fhao_internLevel4_probe_tail
            (by dsimp only [fhaoInternL4Locs59, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]) (by omega)
      · have hneF : (ne == 0) = false := beq_false_of_ne hne
        simp only [fhao_ite_false hne, hneF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact fhao_internLevel4_probe_tail
          (by dsimp only [fhaoInternL4Locs59, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]) (by omega)
    · have hnwF : (nw == 0) = false := beq_false_of_ne hnw
      simp only [fhao_ite_false hnw, hnwF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact fhao_internLevel4_probe_tail
        (by dsimp only [fhaoInternL4Locs59, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]) (by omega)
  · have hovT : (hp.dst.overflow != 0) = true := bne_iff_ne.mpr hov
    simp only [fhao_ite_false hov, hovT, ↓reduceIte]
    jvm_auto_step

-- ============================================================================
-- 5. FlatHashLifeArena.internCellNode
-- ============================================================================

def fhaoInternCellNodeSpec (hp : FhaoHeap) (lvl : UInt8) (nw ne sw se : UInt32) : UInt32 × FhaoArena :=
  let a := hp.dst
  if a.overflow != 0 then (4294967295, a)
  else
    let lvlU32 := lvl.toUInt32
    let emptyChild : UInt32 := if decide (lvlU32 - (1 : UInt32) ≤ 4) then 0 else (lvlU32 - (1 : UInt32)) - 5
    if decide ((5 : UInt8) ≤ lvl) && decide (lvl ≤ 60) && decide ((56 : UInt32) ≤ a.cellCount) &&
       nw == emptyChild && ne == emptyChild && sw == emptyChild && se == emptyChild then
      (if decide (lvlU32 ≤ 4) then 0 else lvlU32 - 5, a)
    else
      let h := hp.cellNodeHashFn lvlU32 nw ne sw se
      let bucket := h &&& a.cellMask
      let head := a.cellBuckets bucket
      let nextCount := a.cellCount + (1 : UInt32)
      let found := hp.probeCellNodeFn a head lvl nw ne sw se nextCount
      if found != 4294967295 then (found, a)
      else if decide (a.cellMask + (1 : UInt32) ≤ a.cellCount) then
        (4294967295, { a with overflow := 1 })
      else
        let id := a.cellCount
        let pop := hp.computePopFn a lvl nw ne sw se
        (id, { a with
          cellNw := fhaoSetFn a.cellNw id nw
          cellNe := fhaoSetFn a.cellNe id ne
          cellSw := fhaoSetFn a.cellSw id sw
          cellSe := fhaoSetFn a.cellSe id se
          cellLevel := fhaoSetFn a.cellLevel id lvl
          cellPop := fhaoSetFn a.cellPop id pop
          cellStepRes := fhaoSetFn a.cellStepRes id 4294967295
          cellBuckets := fhaoSetFn a.cellBuckets bucket id
          cellNext := fhaoSetFn a.cellNext id head
          cellCount := nextCount })

private def fhaoInternCellLocsBase (hp : FhaoHeap) (lvl : UInt8) (nw ne sw se : UInt32) : Nat → FhaoVal :=
  (initFhaoState [
    (0, .ext (.arena .dst)), (1, .i32 lvl.toUInt32), (2, .i32 nw),
    (3, .i32 ne), (4, .i32 sw), (5, .i32 se),
    (6, .i32 (fhaoSignExtByte hp.dst.overflow)),
    (7, .i32 lvl.toUInt32), (8, .i32 hp.dst.cellMask), (9, .i32 hp.dst.cellCount),
    (10, .ext (.u32Arr .dst .cellNext)), (11, .ext (.u32Arr .dst .cellBuckets)),
    (12, .ext (.u32Arr .dst .cellStepRes)), (13, .ext (.u64Arr .dst .cellPop)),
    (14, .ext (.u8Arr .dst .cellLevel)), (15, .ext (.u32Arr .dst .cellSe)),
    (16, .ext (.u32Arr .dst .cellSw)), (17, .ext (.u32Arr .dst .cellNe)),
    (18, .ext (.u32Arr .dst .cellNw)), (19, .i32 0), (20, .i32 (lvl.toUInt32 - 1))
  ] hp {}).locals

private theorem fhao_internCellNode_probe_tail
    {f : Nat} {hp : FhaoHeap} {jh : Jvm.JvmHeap FhaoExt}
    {lvl : UInt8} {nw ne sw se : UInt32} {v19 v21 : FhaoVal}
    {locs : Nat → FhaoVal}
    (hlocs : locs = Jvm.setLocal (Jvm.setLocal (fhaoInternCellLocsBase hp lvl nw ne sw se) 21 v21) 19 v19)
    (hf : 150 ≤ f) :
    let a := hp.dst
    let bucket := hp.cellNodeHashFn lvl.toUInt32 nw ne sw se &&& a.cellMask
    let head := a.cellBuckets bucket
    let nextCount := a.cellCount + (1 : UInt32)
    let found := hp.probeCellNodeFn a head lvl nw ne sw se nextCount
    let spec : UInt32 × FhaoArena :=
      if found != 4294967295 then (found, a)
      else if decide (a.cellMask + (1 : UInt32) ≤ a.cellCount) then (4294967295, { a with overflow := 1 })
      else
        let pop := hp.computePopFn a lvl nw ne sw se
        (a.cellCount, { a with
          cellNw := fhaoSetFn a.cellNw a.cellCount nw
          cellNe := fhaoSetFn a.cellNe a.cellCount ne
          cellSw := fhaoSetFn a.cellSw a.cellCount sw
          cellSe := fhaoSetFn a.cellSe a.cellCount se
          cellLevel := fhaoSetFn a.cellLevel a.cellCount lvl
          cellPop := fhaoSetFn a.cellPop a.cellCount pop
          cellStepRes := fhaoSetFn a.cellStepRes a.cellCount 4294967295
          cellBuckets := fhaoSetFn a.cellBuckets bucket a.cellCount
          cellNext := fhaoSetFn a.cellNext a.cellCount head
          cellCount := nextCount })
    Option.map (fun p => (p.1, p.2.heap.dst))
      (Jvm.runJvmResFast fhaoHooks f FlatHashLifeArena_internCellNode_prog 109
        (FlatHashLifeArena_internCellNode_prog.drop 109) ⟨109, [], locs, jh, hp⟩) =
      some (.i32 spec.1, spec.2) := by
  subst hlocs
  dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 150 := ⟨f - 150, by omega⟩
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoUInt8_toUInt32_toUInt8]
  rw [fhao_run_if_icmpeq]
  by_cases hfound : hp.probeCellNodeFn hp.dst (hp.dst.cellBuckets (hp.cellNodeHashFn lvl.toUInt32 nw ne sw se &&& hp.dst.cellMask)) lvl nw ne sw se (hp.dst.cellCount + 1) = 4294967295
  · have hfoundF : (hp.probeCellNodeFn hp.dst (hp.dst.cellBuckets (hp.cellNodeHashFn lvl.toUInt32 nw ne sw se &&& hp.dst.cellMask)) lvl nw ne sw se (hp.dst.cellCount + 1) != 4294967295) = false := by
      rw [hfound]; rfl
    simp only [fhao_ite_true hfound, hfoundF, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_cmpU32]
    by_cases hfull : hp.dst.cellMask + (1 : UInt32) ≤ hp.dst.cellCount
    · simp only [hfull, decide_true, ↓reduceIte]
      jvm_auto_step
    · simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 75
      rw [fhao_run_ireturn]
      simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, fhaoGetArena, fhaoSetArena,
        fhaoUInt8_toUInt32_toUInt8]
  · have hbne : (hp.probeCellNodeFn hp.dst (hp.dst.cellBuckets (hp.cellNodeHashFn lvl.toUInt32 nw ne sw se &&& hp.dst.cellMask)) lvl nw ne sw se (hp.dst.cellCount + 1) != 4294967295) = true :=
      bne_iff_ne.mpr hfound
    simp only [fhao_ite_false hfound, hbne, ↓reduceIte]
    jvm_step_n 1
    rw [fhao_run_ireturn]
    simp only [Option.map_some, Jvm.setLocal, ↓reduceIte, fhaoUInt8_toUInt32_toUInt8]

private theorem fhao_internCellNode_after_emptyChild
    {f : Nat} {hp : FhaoHeap} {jh : Jvm.JvmHeap FhaoExt}
    {lvl : UInt8} {nw ne sw se emptyChild : UInt32} {v21 : FhaoVal}
    {locs : Nat → FhaoVal}
    (hlocs : locs = Jvm.setLocal (Jvm.setLocal (fhaoInternCellLocsBase hp lvl nw ne sw se) 21 v21) 19 (.i32 emptyChild))
    (hf : 190 ≤ f) :
    let a := hp.dst
    let spec : UInt32 × FhaoArena :=
      if decide ((5 : UInt8) ≤ lvl) && decide (lvl ≤ 60) && decide ((56 : UInt32) ≤ a.cellCount) &&
         nw == emptyChild && ne == emptyChild && sw == emptyChild && se == emptyChild then
        (if decide (lvl.toUInt32 ≤ 4) then 0 else lvl.toUInt32 - 5, a)
      else
        let bucket := hp.cellNodeHashFn lvl.toUInt32 nw ne sw se &&& a.cellMask
        let head := a.cellBuckets bucket
        let nextCount := a.cellCount + (1 : UInt32)
        let found := hp.probeCellNodeFn a head lvl nw ne sw se nextCount
        if found != 4294967295 then (found, a)
        else if decide (a.cellMask + (1 : UInt32) ≤ a.cellCount) then (4294967295, { a with overflow := 1 })
        else
          let pop := hp.computePopFn a lvl nw ne sw se
          (a.cellCount, { a with
            cellNw := fhaoSetFn a.cellNw a.cellCount nw
            cellNe := fhaoSetFn a.cellNe a.cellCount ne
            cellSw := fhaoSetFn a.cellSw a.cellCount sw
            cellSe := fhaoSetFn a.cellSe a.cellCount se
            cellLevel := fhaoSetFn a.cellLevel a.cellCount lvl
            cellPop := fhaoSetFn a.cellPop a.cellCount pop
            cellStepRes := fhaoSetFn a.cellStepRes a.cellCount 4294967295
            cellBuckets := fhaoSetFn a.cellBuckets bucket a.cellCount
            cellNext := fhaoSetFn a.cellNext a.cellCount head
            cellCount := nextCount })
    Option.map (fun p => (p.1, p.2.heap.dst))
      (Jvm.runJvmResFast fhaoHooks f FlatHashLifeArena_internCellNode_prog 66
        (FlatHashLifeArena_internCellNode_prog.drop 66) ⟨66, [], locs, jh, hp⟩) =
      some (.i32 spec.1, spec.2) := by
  subst hlocs
  dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 190 := ⟨f - 190, by omega⟩
  fhao_step
  have h5 : ((5 : UInt32) &&& 255) = (5 : UInt8).toUInt32 := rfl
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoUInt8_toUInt32_and_255, h5]
  rw [fhao_run_ifgt_cmpS32_u8]
  by_cases hge5 : (5 : UInt8) ≤ lvl
  · have hnlt5 : ¬ (lvl < 5) := by change ¬ (lvl.toNat < 5); change 5 ≤ lvl.toNat at hge5; omega
    simp only [fhao_ite_false hnlt5, hge5, decide_true, Bool.true_and]
    fhao_step
    have h60 : ((60 : UInt32) &&& 255) = (60 : UInt8).toUInt32 := rfl
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoUInt8_toUInt32_and_255, h60]
    rw [fhao_run_ifgt_cmpS32_u8]
    by_cases hle60 : lvl ≤ 60
    · have hngt60 : ¬ ((60 : UInt8) < lvl) := by change ¬ (60 < lvl.toNat); change lvl.toNat ≤ 60 at hle60; omega
      simp only [fhao_ite_false hngt60, hle60, decide_true, Bool.true_and]
      fhao_step
      rw [fhao_run_ifgt_cmpU32]
      by_cases hcnt : (56 : UInt32) ≤ hp.dst.cellCount
      · have hnlt56 : ¬ (hp.dst.cellCount < 56) := by
          change ¬ (hp.dst.cellCount.toNat < 56); change 56 ≤ hp.dst.cellCount.toNat at hcnt; omega
        simp only [fhao_ite_false hnlt56, hcnt, decide_true, Bool.true_and]
        fhao_step
        rw [fhao_run_if_icmpne]
        by_cases hnw : nw = emptyChild
        · have hnwT : (nw == emptyChild) = true := beq_iff_eq.mpr hnw
          simp only [fhao_ite_true hnw, hnwT, Bool.true_and]
          fhao_step
          rw [fhao_run_if_icmpne]
          by_cases hne : ne = emptyChild
          · have hneT : (ne == emptyChild) = true := beq_iff_eq.mpr hne
            simp only [fhao_ite_true hne, hneT, Bool.true_and]
            fhao_step
            rw [fhao_run_if_icmpne]
            by_cases hsw : sw = emptyChild
            · have hswT : (sw == emptyChild) = true := beq_iff_eq.mpr hsw
              simp only [fhao_ite_true hsw, hswT, Bool.true_and]
              fhao_step
              rw [fhao_run_if_icmpne]
              by_cases hse : se = emptyChild
              · have hseT : (se == emptyChild) = true := beq_iff_eq.mpr hse
                simp only [fhao_ite_true hse, hseT, ↓reduceIte]
                fhao_step
                rw [fhao_run_ifle_cmpU32]
                by_cases hle4 : lvl.toUInt32 ≤ 4
                · simp only [hle4, decide_true, ↓reduceIte]
                  jvm_auto_step
                · simp only [hle4, decide_false, Bool.false_eq_true, ↓reduceIte]
                  jvm_auto_step
              · have hseF : (se == emptyChild) = false := beq_false_of_ne hse
                simp only [fhao_ite_false hse, hseF, Bool.false_eq_true, ↓reduceIte]
                exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
                  (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)
            · have hswF : (sw == emptyChild) = false := beq_false_of_ne hsw
              simp only [fhao_ite_false hsw, hswF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
                (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)
          · have hneF : (ne == emptyChild) = false := beq_false_of_ne hne
            simp only [fhao_ite_false hne, hneF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
              (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)
        · have hnwF : (nw == emptyChild) = false := beq_false_of_ne hnw
          simp only [fhao_ite_false hnw, hnwF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
            (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)
      · have hlt56 : hp.dst.cellCount < 56 := by
          change hp.dst.cellCount.toNat < 56; change ¬ (56 ≤ hp.dst.cellCount.toNat) at hcnt; omega
        simp only [fhao_ite_true hlt56, hcnt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
          (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)
    · have hgt60 : (60 : UInt8) < lvl := by
        change 60 < lvl.toNat; change ¬ (lvl.toNat ≤ 60) at hle60; omega
      simp only [fhao_ite_true hgt60, hle60, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
        (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)
  · have hlt5 : lvl < 5 := by change lvl.toNat < 5; change ¬ (5 ≤ lvl.toNat) at hge5; omega
    simp only [fhao_ite_true hlt5, hge5, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact fhao_internCellNode_probe_tail (v19 := .i32 emptyChild) (v21 := v21)
      (by dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl]) (by omega)

theorem flatHashLifeArena_internCellNode_equiv (lvl : UInt8) (nw ne sw se : UInt32)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 260 FlatHashLifeArena_internCellNode_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 lvl.toUInt32), (2, .i32 nw),
          (3, .i32 ne), (4, .i32 sw), (5, .i32 se)] hp jh) =
        some (.i32 (fhaoInternCellNodeSpec hp lvl nw ne sw se).1, endSt) ∧
      endSt.heap.dst = (fhaoInternCellNodeSpec hp lvl nw ne sw se).2 := by
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoInternCellNodeSpec]
  fhao_step
  rw [fhao_run_ifeq_signExtByte]
  by_cases hov : hp.dst.overflow = 0
  · have hovB : (hp.dst.overflow != 0) = false := by rw [hov]; rfl
    simp only [fhao_ite_true hov, hovB, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoUInt8_toUInt32_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle4 : lvl.toUInt32 - (1 : UInt32) ≤ 4
    · simp only [hle4, decide_true, ↓reduceIte]
      jvm_step_n 2
      exact fhao_internCellNode_after_emptyChild (emptyChild := 0) (v21 := .i32 0)
        (by
          funext i
          dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]
          rw [fhaoUInt8_toUInt32_and_255]
          by_cases h19 : i = 19
          · subst h19; rfl
          · by_cases h21 : i = 21
            · subst h21; rfl
            · simp only [Jvm.setLocal, h19, h21, ↓reduceIte])
        (by omega)
    · simp only [hle4, decide_false, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 8
      exact fhao_internCellNode_after_emptyChild (emptyChild := lvl.toUInt32 - 1 - 5)
        (v21 := .i32 (lvl.toUInt32 - 1 - 5))
        (by
          funext i
          dsimp only [fhaoInternCellLocsBase, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena]
          simp only [Jvm.setLocal, ↓reduceIte, fhaoUInt8_toUInt32_and_255])
        (by omega)
  · have hovT : (hp.dst.overflow != 0) = true := bne_iff_ne.mpr hov
    simp only [fhao_ite_false hov, hovT, ↓reduceIte]
    jvm_auto_step

-- ============================================================================
-- 6. FlatHashLifeArena.importLevel4Root
-- ============================================================================

def fhaoImportLevel4RootSpec (hp : FhaoHeap) (ox oy : UInt32) (nw ne sw se : UInt64) :
    (UInt32 × UInt32 × UInt32) × FhaoArena :=
  let nx := fhaoI2L ox - 24
  if nx.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then
    ((ox, oy, 4294967295), hp.dst)
  else
    let ny := fhaoI2L oy - 24
    if ny.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then
      ((ox, oy, 4294967295), hp.dst)
    else
      let (id1, a1) := hp.internLevel4Fn hp.dst nw ne sw se
      if a1.overflow != 0 then
        ((ox, oy, 4294967295), a1)
      else
        let (id2, a2) := hp.expandL4CenteredFn a1 id1
        if a2.overflow != 0 then
          ((ox, oy, 4294967295), a2)
        else
          ((nx.toUInt32, ny.toUInt32, id2), a2)

theorem flatHashLifeArena_importLevel4Root_equiv (ox oy : UInt32) (nw ne sw se : UInt64)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    let spec := fhaoImportLevel4RootSpec hp ox oy nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 120 FlatHashLifeArena_importLevel4Root_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 ox), (2, .i32 oy),
          (3, .i64 nw), (5, .i64 ne), (7, .i64 sw), (9, .i64 se)] hp jh) =
        some (.pair (.boxedInt spec.1.1) (.pair (.boxedInt spec.1.2.1) (.boxedUInt spec.1.2.2)), endSt) ∧
      endSt.heap.dst = spec.2 := by
  dsimp only
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoImportLevel4RootSpec, fhaoI2L]
  fhao_step
  rw [fhao_run_iflt_lcmp]
  by_cases hx : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) - 24).toBitVec.slt (18446744071562067968 : UInt64).toBitVec = true
  · simp only [hx, ↓reduceIte]
    jvm_rfl
  · have hxF : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) - 24).toBitVec.slt (18446744071562067968 : UInt64).toBitVec = false :=
      Bool.eq_false_iff.mpr hx
    simp only [hxF, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_iflt_lcmp]
    by_cases hy : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) - 24).toBitVec.slt (18446744071562067968 : UInt64).toBitVec = true
    · simp only [hy, ↓reduceIte]
      jvm_rfl
    · have hyF : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) - 24).toBitVec.slt (18446744071562067968 : UInt64).toBitVec = false :=
        Bool.eq_false_iff.mpr hy
      simp only [hyF, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifeq_signExtByte]
      by_cases hov1 : (hp.internLevel4Fn hp.dst nw ne sw se).2.overflow = 0
      · simp only [hov1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        fhao_step
        rw [fhao_run_ifeq_signExtByte]
        by_cases hov2 : (hp.expandL4CenteredFn (hp.internLevel4Fn hp.dst nw ne sw se).2
            (hp.internLevel4Fn hp.dst nw ne sw se).1).2.overflow = 0
        · simp only [hov2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          jvm_rfl
        · have hov2T : ((hp.expandL4CenteredFn (hp.internLevel4Fn hp.dst nw ne sw se).2
              (hp.internLevel4Fn hp.dst nw ne sw se).1).2.overflow != 0) = true := bne_iff_ne.mpr hov2
          simp only [hov2, hov2T, ↓reduceIte]
          jvm_rfl
      · have hov1T : ((hp.internLevel4Fn hp.dst nw ne sw se).2.overflow != 0) = true := bne_iff_ne.mpr hov1
        simp only [hov1, hov1T, ↓reduceIte]
        jvm_rfl

-- ============================================================================
-- 7. FlatHashLifeArena.importMacroCellNode
-- ============================================================================

def fhaoImportMacroCellLevel4Spec (hp : FhaoHeap) (nw ne sw se : UInt64) : UInt32 × FhaoArena :=
  let (id, a1) := hp.internLevel4Fn hp.dst nw ne sw se
  if a1.overflow != 0 then (4294967295, a1) else (id, a1)

theorem flatHashLifeArena_importMacroCellNode_level4_equiv
    (nw ne sw se : UInt64) (nwId neId swId seId : UInt32)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    let spec := fhaoImportMacroCellLevel4Spec hp nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 80 FlatHashLifeArena_importMacroCellNode_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .ext (.mcLevel4 nw ne sw se)),
          (2, .i32 nwId), (3, .i32 neId), (4, .i32 swId), (5, .i32 seId)] hp jh) =
        some (.i32 spec.1, endSt) ∧
      endSt.heap.dst = spec.2 := by
  dsimp only
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoImportMacroCellLevel4Spec]
  fhao_step
  rw [fhao_run_ifeq_signExtByte]
  by_cases hov : (hp.internLevel4Fn hp.dst nw ne sw se).2.overflow = 0
  · simp only [hov, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
  · have hovT : ((hp.internLevel4Fn hp.dst nw ne sw se).2.overflow != 0) = true := bne_iff_ne.mpr hov
    simp only [hov, hovT, ↓reduceIte]
    jvm_auto_step

def fhaoImportMacroCellNodeSpec (hp : FhaoHeap) (lvl : UInt32) (isEmpty : Bool)
    (nwId neId swId seId : UInt32) : UInt32 × FhaoArena :=
  if isEmpty then (lvl - 5, hp.dst)
  else if decide ((60 : UInt32) < lvl) || nwId == 4294967295 || neId == 4294967295 ||
      swId == 4294967295 || seId == 4294967295 then
    (4294967295, hp.dst)
  else
    let (id, a1) := hp.internCellNodeFn hp.dst lvl.toUInt8 nwId neId swId seId
    if a1.overflow != 0 then (4294967295, a1) else (id, a1)

theorem flatHashLifeArena_importMacroCellNode_cell_equiv
    (lvl : UInt32) (isEmpty : Bool) (nwId neId swId seId : UInt32)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    let spec := fhaoImportMacroCellNodeSpec hp lvl isEmpty nwId neId swId seId
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 100 FlatHashLifeArena_importMacroCellNode_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .ext (.mcCell lvl isEmpty)),
          (2, .i32 nwId), (3, .i32 neId), (4, .i32 swId), (5, .i32 seId)] hp jh) =
        some (.i32 spec.1, endSt) ∧
      endSt.heap.dst = spec.2 := by
  dsimp only
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoImportMacroCellNodeSpec]
  cases isEmpty with
  | true =>
    simp only [↓reduceIte]
    jvm_auto_step
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_iflt_cmpU32]
    by_cases hgt60 : (60 : UInt32) < lvl
    · simp only [hgt60, decide_true, Bool.true_or, ↓reduceIte]
      jvm_auto_step
    · simp only [hgt60, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_if_icmpeq]
      by_cases hnw : nwId = 4294967295
      · simp only [hnw, beq_self_eq_true, Bool.true_or, ↓reduceIte]
        jvm_auto_step
      · have hnwF : (nwId == 4294967295) = false := beq_false_of_ne hnw
        simp only [hnw, hnwF, Bool.false_or, ↓reduceIte]
        fhao_step
        rw [fhao_run_if_icmpeq]
        by_cases hne : neId = 4294967295
        · simp only [hne, beq_self_eq_true, Bool.true_or, ↓reduceIte]
          jvm_auto_step
        · have hneF : (neId == 4294967295) = false := beq_false_of_ne hne
          simp only [hne, hneF, Bool.false_or, ↓reduceIte]
          fhao_step
          rw [fhao_run_if_icmpeq]
          by_cases hsw : swId = 4294967295
          · simp only [hsw, beq_self_eq_true, Bool.true_or, ↓reduceIte]
            jvm_auto_step
          · have hswF : (swId == 4294967295) = false := beq_false_of_ne hsw
            simp only [hsw, hswF, Bool.false_or, ↓reduceIte]
            fhao_step
            rw [fhao_run_if_icmpeq]
            by_cases hse : seId = 4294967295
            · simp only [hse, beq_self_eq_true, ↓reduceIte]
              jvm_auto_step
            · have hseF : (seId == 4294967295) = false := beq_false_of_ne hse
              simp only [hse, hseF, Bool.false_eq_true, ↓reduceIte]
              fhao_step
              conv => lhs; arg 2; arg 6; arg 2; rw [fhao_i2b_toUInt8]
              rw [fhao_run_ifeq_signExtByte]
              by_cases hov : (hp.internCellNodeFn hp.dst lvl.toUInt8 nwId neId swId seId).2.overflow = 0
              · simp only [hov, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                jvm_step_n 1
                rw [fhao_run_ireturn]
                simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, fhao_i2b_toUInt8]
              · have hovT : ((hp.internCellNodeFn hp.dst lvl.toUInt8 nwId neId swId seId).2.overflow != 0) = true :=
                  bne_iff_ne.mpr hov
                simp only [hov, hovT, ↓reduceIte]
                jvm_step_n 1
                rw [fhao_run_ireturn]
                simp only [Option.map_some, fhao_i2b_toUInt8]

-- ============================================================================
-- 8. FlatHashLifeArena.stepOneGenerationInto (exercises `.lneg` at PC 104!)
-- ============================================================================

def fhaoStepOneGenerationSpec (hp : FhaoHeap) (ox oy rootNodeId : UInt32) :
    (UInt32 × UInt32 × UInt32) × FhaoArena :=
  let a := hp.dst
  if decide (a.cellCount ≤ rootNodeId) then ((ox, oy, 4294967295), a)
  else
    let lvl := (a.cellLevel rootNodeId).toUInt32
    let needExpand := decide (lvl ≤ 5) || hp.needToExpandCellFn a rootNodeId
    let effLvl := if needExpand then lvl + 2 else lvl
    if decide ((30 : UInt32) < effLvl) then ((ox, oy, 4294967295), a)
    else
      let shiftDelta : UInt64 :=
        if needExpand then -(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) else 0
      let delta : UInt64 := shiftDelta + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64)
      let nx := fhaoI2L ox + delta
      let ny := fhaoI2L oy + delta
      if nx.toBitVec.slt (18446744071562067968 : UInt64).toBitVec ||
         (2147483647 : UInt64).toBitVec.slt nx.toBitVec ||
         ny.toBitVec.slt (18446744071562067968 : UInt64).toBitVec ||
         (2147483647 : UInt64).toBitVec.slt ny.toBitVec then
        ((ox, oy, 4294967295), a)
      else
        let (workRoot, a1) := if needExpand then hp.expandCenteredFn a rootNodeId else (rootNodeId, a)
        if a1.overflow != 0 then ((ox, oy, 4294967295), a1)
        else
          let (resId, a2) := hp.stepCellSerialFn a1 workRoot
          if a2.overflow != 0 then ((ox, oy, 4294967295), a2)
          else ((nx.toUInt32, ny.toUInt32, resId), a2)

private def fhaoStepOneGenLocs81 (hp : FhaoHeap) (ox oy rootNodeId lvl effLvl : UInt32)
    (needExpand : Bool) (v25 v26 : FhaoVal) : Nat → FhaoVal :=
  (initFhaoState [
    (0, .ext (.arena .dst)), (1, .i32 ox), (2, .i32 oy), (3, .i32 rootNodeId), (4, .ext .fn3),
    (5, .i32 0), (6, .i32 0), (7, .i32 0), (8, .i32 0),
    (9, .i64 0), (11, .i64 0), (13, .i32 0), (14, .i32 0),
    (15, .i32 (fhaoSignExtByte hp.dst.overflow)),
    (16, .i32 0), (17, .i32 0), (18, .i64 0),
    (20, .i32 hp.dst.cellCount),
    (21, .ext (.u8Arr .dst .cellLevel)),
    (22, .i32 lvl),
    (23, .i32 (if needExpand then 1 else 0)),
    (24, .i32 effLvl),
    (25, v25), (26, v26)
  ] hp {}).locals

private theorem fhao_stepOneGen_from_81
    {f : Nat} {hp : FhaoHeap} {jh : Jvm.JvmHeap FhaoExt}
    {ox oy rootNodeId lvl effLvl : UInt32} {needExpand : Bool} {v25 v26 : FhaoVal}
    {locs : Nat → FhaoVal}
    (hlocs : locs = fhaoStepOneGenLocs81 hp ox oy rootNodeId lvl effLvl needExpand v25 v26)
    (hf : 140 ≤ f) :
    let a := hp.dst
    let spec : (UInt32 × UInt32 × UInt32) × FhaoArena :=
      if decide ((30 : UInt32) < effLvl) then ((ox, oy, 4294967295), a)
      else
        let shiftDelta : UInt64 :=
          if needExpand then -(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) else 0
        let delta : UInt64 := shiftDelta + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64)
        let nx := fhaoI2L ox + delta
        let ny := fhaoI2L oy + delta
        if nx.toBitVec.slt (18446744071562067968 : UInt64).toBitVec ||
           (2147483647 : UInt64).toBitVec.slt nx.toBitVec ||
           ny.toBitVec.slt (18446744071562067968 : UInt64).toBitVec ||
           (2147483647 : UInt64).toBitVec.slt ny.toBitVec then
          ((ox, oy, 4294967295), a)
        else
          let (workRoot, a1) := if needExpand then hp.expandCenteredFn a rootNodeId else (rootNodeId, a)
          if a1.overflow != 0 then ((ox, oy, 4294967295), a1)
          else
            let (resId, a2) := hp.stepCellSerialFn a1 workRoot
            if a2.overflow != 0 then ((ox, oy, 4294967295), a2)
            else ((nx.toUInt32, ny.toUInt32, resId), a2)
    Option.map (fun p => (p.1, p.2.heap.dst))
      (Jvm.runJvmResFast fhaoHooks f FlatHashLifeArena_stepOneGenerationInto_prog 81
        (FlatHashLifeArena_stepOneGenerationInto_prog.drop 81) ⟨81, [], locs, jh, hp⟩) =
      some (.ext (.k3Res spec.1.1 spec.1.2.1 spec.1.2.2), spec.2) := by
  subst hlocs
  dsimp only [fhaoStepOneGenLocs81, initFhaoState, Jvm.initJvmState, List.foldl]
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 140 := ⟨f - 140, by omega⟩
  fhao_step
  rw [fhao_run_iflt_cmpU32]
  by_cases hgt30 : (30 : UInt32) < effLvl
  · simp only [hgt30, decide_true, ↓reduceIte]
    jvm_rfl
  · simp only [hgt30, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases needExpand with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_iflt_lcmp]
      by_cases hnxLo : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
          ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
          (18446744071562067968 : UInt64).toBitVec = true
      · simp only [hnxLo, fhaoI2L, Bool.true_or, ↓reduceIte]; jvm_rfl
      · have hnxLoF : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
            ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
            (18446744071562067968 : UInt64).toBitVec = false := Bool.eq_false_iff.mpr hnxLo
        simp only [hnxLoF, fhaoI2L, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        fhao_step
        rw [fhao_run_iflt_lcmp]
        by_cases hnxHi : (2147483647 : UInt64).toBitVec.slt
            (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
              ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = true
        · simp only [hnxHi, Bool.true_or, ↓reduceIte]; jvm_rfl
        · have hnxHiF : (2147483647 : UInt64).toBitVec.slt
              (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
                ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = false :=
            Bool.eq_false_iff.mpr hnxHi
          simp only [hnxHiF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          fhao_step
          rw [fhao_run_iflt_lcmp]
          by_cases hnyLo : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
              ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
              (18446744071562067968 : UInt64).toBitVec = true
          · simp only [hnyLo, Bool.true_or, ↓reduceIte]; jvm_rfl
          · have hnyLoF : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
                (18446744071562067968 : UInt64).toBitVec = false := Bool.eq_false_iff.mpr hnyLo
            simp only [hnyLoF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            fhao_step
            rw [fhao_run_iflt_lcmp]
            by_cases hnyHi : (2147483647 : UInt64).toBitVec.slt
                (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                  ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = true
            · simp only [hnyHi, ↓reduceIte]; jvm_rfl
            · have hnyHiF : (2147483647 : UInt64).toBitVec.slt
                  (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                    ((0 : UInt64) + ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = false :=
                Bool.eq_false_iff.mpr hnyHi
              simp only [hnyHiF, Bool.false_eq_true, ↓reduceIte]
              fhao_step
              rw [fhao_run_ifeq_signExtByte]
              by_cases hov1 : hp.dst.overflow = 0
              · simp only [hov1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                fhao_step
                rw [fhao_run_ifeq_signExtByte]
                by_cases hov2 : (hp.stepCellSerialFn hp.dst rootNodeId).2.overflow = 0
                · simp only [hov2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
                · have hov2T : ((hp.stepCellSerialFn hp.dst rootNodeId).2.overflow != 0) = true := bne_iff_ne.mpr hov2
                  simp only [hov2, hov2T, ↓reduceIte]; jvm_rfl
              · have hov1T : (hp.dst.overflow != 0) = true := bne_iff_ne.mpr hov1
                simp only [hov1, hov1T, ↓reduceIte]; jvm_rfl
    | true =>
      -- Exercises `.lneg` at PC 104!
      simp only [↓reduceIte]
      fhao_step
      rw [fhao_run_iflt_lcmp]
      by_cases hnxLo : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
          (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
            ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
          (18446744071562067968 : UInt64).toBitVec = true
      · simp only [hnxLo, fhaoI2L, Bool.true_or, ↓reduceIte]; jvm_rfl
      · have hnxLoF : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
            (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
              ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
            (18446744071562067968 : UInt64).toBitVec = false := Bool.eq_false_iff.mpr hnxLo
        simp only [hnxLoF, fhaoI2L, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        fhao_step
        rw [fhao_run_iflt_lcmp]
        by_cases hnxHi : (2147483647 : UInt64).toBitVec.slt
            (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
              (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
                ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = true
        · simp only [hnxHi, Bool.true_or, ↓reduceIte]; jvm_rfl
        · have hnxHiF : (2147483647 : UInt64).toBitVec.slt
              (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
                (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
                  ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = false :=
            Bool.eq_false_iff.mpr hnxHi
          simp only [hnxHiF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          fhao_step
          rw [fhao_run_iflt_lcmp]
          by_cases hnyLo : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
              (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
                ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
              (18446744071562067968 : UInt64).toBitVec = true
          · simp only [hnyLo, Bool.true_or, ↓reduceIte]; jvm_rfl
          · have hnyLoF : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
                  ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec.slt
                (18446744071562067968 : UInt64).toBitVec = false := Bool.eq_false_iff.mpr hnyLo
            simp only [hnyLoF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            fhao_step
            rw [fhao_run_iflt_lcmp]
            by_cases hnyHi : (2147483647 : UInt64).toBitVec.slt
                (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                  (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
                    ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = true
            · simp only [hnyHi, ↓reduceIte]; jvm_rfl
            · have hnyHiF : (2147483647 : UInt64).toBitVec.slt
                  (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                    (-(3 * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) +
                      ((1 : UInt64) <<< ((effLvl - 2) &&& 63).toUInt64))).toBitVec = false :=
                Bool.eq_false_iff.mpr hnyHi
              simp only [hnyHiF, Bool.false_eq_true, ↓reduceIte]
              fhao_step
              rw [fhao_run_ifeq_signExtByte]
              by_cases hov1 : (hp.expandCenteredFn hp.dst rootNodeId).2.overflow = 0
              · simp only [hov1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                fhao_step
                rw [fhao_run_ifeq_signExtByte]
                by_cases hov2 : (hp.stepCellSerialFn (hp.expandCenteredFn hp.dst rootNodeId).2
                    (hp.expandCenteredFn hp.dst rootNodeId).1).2.overflow = 0
                · simp only [hov2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
                · have hov2T : ((hp.stepCellSerialFn (hp.expandCenteredFn hp.dst rootNodeId).2
                      (hp.expandCenteredFn hp.dst rootNodeId).1).2.overflow != 0) = true := bne_iff_ne.mpr hov2
                  simp only [hov2, hov2T, ↓reduceIte]; jvm_rfl
              · have hov1T : ((hp.expandCenteredFn hp.dst rootNodeId).2.overflow != 0) = true := bne_iff_ne.mpr hov1
                simp only [hov1, hov1T, ↓reduceIte]; jvm_rfl

theorem flatHashLifeArena_stepOneGenerationInto_equiv (ox oy rootNodeId : UInt32)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    let spec := fhaoStepOneGenerationSpec hp ox oy rootNodeId
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 260 FlatHashLifeArena_stepOneGenerationInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 ox), (2, .i32 oy),
          (3, .i32 rootNodeId), (4, .ext .fn3)] hp jh) =
        some (.ext (.k3Res spec.1.1 spec.1.2.1 spec.1.2.2), endSt) ∧
      endSt.heap.dst = spec.2 := by
  dsimp only
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoStepOneGenerationSpec]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  by_cases hoob : hp.dst.cellCount ≤ rootNodeId
  · simp only [hoob, decide_true, ↓reduceIte]
    jvm_rfl
  · simp only [hoob, decide_false, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle5 : (hp.dst.cellLevel rootNodeId).toUInt32 ≤ 5
    · simp only [hle5, decide_true, Bool.true_or, ↓reduceIte]
      jvm_step_n 12
      exact fhao_stepOneGen_from_81 (lvl := (hp.dst.cellLevel rootNodeId).toUInt32)
        (effLvl := (hp.dst.cellLevel rootNodeId).toUInt32 + 2) (needExpand := true)
        (v25 := .i32 1) (v26 := .i32 ((hp.dst.cellLevel rootNodeId).toUInt32 + 2))
        (by
          funext i
          dsimp only [fhaoStepOneGenLocs81, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena, fhaoGetU8]
          rw [fhaoSignExtByte_and_255]
          by_cases h24 : i = 24
          · subst h24; rfl
          · by_cases h23 : i = 23
            · subst h23; rfl
            · by_cases h26 : i = 26
              · subst h26; rfl
              · by_cases h25 : i = 25
                · subst h25; rfl
                · simp only [Jvm.setLocal, h24, h23, h26, h25, ↓reduceIte])
        (by omega)
    · simp only [hle5, decide_false, Bool.false_or, ↓reduceIte]
      cases hne : hp.needToExpandCellFn hp.dst rootNodeId with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        jvm_step_n 5
        conv => lhs; arg 2; arg 6; arg 2; simp only [Jvm.setLocal, Nat.reduceEqDiff, fhaoGetArena, hne, Bool.false_eq_true, ↓reduceIte]
        jvm_step_n 6
        exact fhao_stepOneGen_from_81 (lvl := (hp.dst.cellLevel rootNodeId).toUInt32)
          (effLvl := (hp.dst.cellLevel rootNodeId).toUInt32) (needExpand := false)
          (v25 := .i32 0) (v26 := .i32 0)
          (by
            funext i
            dsimp only [fhaoStepOneGenLocs81, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena, fhaoGetU8]
            rw [fhaoSignExtByte_and_255, hne]
            by_cases h24 : i = 24
            · subst h24; rfl
            · by_cases h23 : i = 23
              · subst h23; rfl
              · by_cases h26 : i = 26
                · subst h26; rfl
                · by_cases h25 : i = 25
                  · subst h25; rfl
                  · simp only [Jvm.setLocal, h24, h23, h26, h25, ↓reduceIte])
          (by omega)
      | true =>
        simp only [↓reduceIte]
        jvm_step_n 5
        conv => lhs; arg 2; arg 6; arg 2; simp only [Jvm.setLocal, Nat.reduceEqDiff, fhaoGetArena, hne, ↓reduceIte]
        jvm_step_n 14
        exact fhao_stepOneGen_from_81 (lvl := (hp.dst.cellLevel rootNodeId).toUInt32)
          (effLvl := (hp.dst.cellLevel rootNodeId).toUInt32 + 2) (needExpand := true)
          (v25 := .i32 1) (v26 := .i32 ((hp.dst.cellLevel rootNodeId).toUInt32 + 2))
          (by
            funext i
            dsimp only [fhaoStepOneGenLocs81, initFhaoState, Jvm.initJvmState, List.foldl, fhaoGetArena, fhaoGetU8]
            rw [fhaoSignExtByte_and_255]
            by_cases h24 : i = 24
            · subst h24; rfl
            · by_cases h23 : i = 23
              · subst h23; rfl
              · by_cases h26 : i = 26
                · subst h26; rfl
                · by_cases h25 : i = 25
                  · subst h25; rfl
                  · simp only [Jvm.setLocal, h24, h23, h26, h25, ↓reduceIte])
          (by omega)

-- ============================================================================
-- 9. FlatHashLifeArena.canCopySubgraphFrom
-- ============================================================================

def fhaoCanCopySubgraphFromSpec (dst src : FhaoArena) : Bool :=
  decide (src.l4Count ≤ dst.remapL4Size) &&
  decide ((256 : UInt32) ≤ dst.remapCellSize) &&
  decide (src.cellCount ≤ dst.remapCellSize - (256 : UInt32))

theorem flatHashLifeArena_canCopySubgraphFrom_equiv (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 60 FlatHashLifeArena_canCopySubgraphFrom_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .ext (.arena .src))] hp jh) =
        some (.i32 (if fhaoCanCopySubgraphFromSpec hp.dst hp.src then 1 else 0), endSt) ∧
      endSt.heap = hp := by
  apply fhao_exists_of_map_heap rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCanCopySubgraphFromSpec]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  by_cases h1 : hp.src.l4Count ≤ hp.dst.remapL4Size
  · simp only [h1, decide_true, Bool.true_and, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_cmpU32]
    by_cases h2 : (256 : UInt32) ≤ hp.dst.remapCellSize
    · simp only [h2, decide_true, Bool.true_and, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifgt_cmpU32]
      by_cases h3 : hp.src.cellCount ≤ hp.dst.remapCellSize - (256 : UInt32)
      · have hngt : ¬ (hp.dst.remapCellSize - (256 : UInt32) < hp.src.cellCount) := by
          change ¬ ((hp.dst.remapCellSize - (256 : UInt32)).toNat < hp.src.cellCount.toNat)
          change hp.src.cellCount.toNat ≤ (hp.dst.remapCellSize - (256 : UInt32)).toNat at h3; omega
        simp only [h3, hngt, decide_true, ↓reduceIte]
        jvm_auto_step
      · have hgt : hp.dst.remapCellSize - (256 : UInt32) < hp.src.cellCount := by
          change (hp.dst.remapCellSize - (256 : UInt32)).toNat < hp.src.cellCount.toNat
          change ¬ (hp.src.cellCount.toNat ≤ (hp.dst.remapCellSize - (256 : UInt32)).toNat) at h3; omega
        simp only [h3, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        jvm_auto_step
    · simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
  · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step

-- ============================================================================
-- 10. FlatHashLifeArena.copySubgraphFrom
-- ============================================================================

def fhaoCopySubgraphFromSpec (hp : FhaoHeap) (rootId : UInt32) (copyMemos : Bool) : UInt32 × FhaoArena :=
  let srcCount := hp.src.cellCount
  let a1 := hp.copySubgraphIntoFn hp.dst hp.src rootId copyMemos
  let mapped := if decide (srcCount ≤ rootId) then 4294967295 else hp.getRemapCellFn a1 rootId
  if a1.overflow == 0 && mapped != 4294967295 then
    (mapped, a1)
  else
    (4294967295, { a1 with overflow := 1 })

theorem flatHashLifeArena_copySubgraphFrom_equiv (rootId : UInt32) (copyMemos : Bool)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    let spec := fhaoCopySubgraphFromSpec hp rootId copyMemos
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 60 FlatHashLifeArena_copySubgraphFrom_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .ext (.arena .src)),
          (2, .i32 rootId), (3, .i32 (if copyMemos then 1 else 0))] hp jh) =
        some (.i32 spec.1, endSt) ∧
      endSt.heap.dst = spec.2 := by
  dsimp only
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCopySubgraphFromSpec]
  cases copyMemos with
  | true =>
    fhao_step
    rw [fhao_run_ifle_cmpU32]
    by_cases hoob : hp.src.cellCount ≤ rootId
    · simp only [hoob, decide_true, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifne_signExtByte]
      by_cases hov : (hp.copySubgraphIntoFn hp.dst hp.src rootId true).overflow = 0
      · simp only [fhao_ite_true hov]; jvm_auto_step
      · simp only [fhao_ite_false hov]; jvm_auto_step
    · simp only [hoob, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifne_signExtByte]
      by_cases hov : (hp.copySubgraphIntoFn hp.dst hp.src rootId true).overflow = 0
      · have hovT : ((hp.copySubgraphIntoFn hp.dst hp.src rootId true).overflow == 0) = true := beq_iff_eq.mpr hov
        simp only [fhao_ite_true hov, hovT, Bool.true_and]
        fhao_step
        rw [fhao_run_if_icmpeq]
        by_cases hmap : hp.getRemapCellFn (hp.copySubgraphIntoFn hp.dst hp.src rootId true) rootId = 4294967295
        · simp only [hmap, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step
        · have hmapT : (hp.getRemapCellFn (hp.copySubgraphIntoFn hp.dst hp.src rootId true) rootId != 4294967295) = true :=
            bne_iff_ne.mpr hmap
          simp only [hmap, hmapT, ↓reduceIte]; jvm_auto_step
      · have hovF : ((hp.copySubgraphIntoFn hp.dst hp.src rootId true).overflow == 0) = false :=
          beq_false_of_ne hov
        simp only [fhao_ite_false hov, hovF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step
  | false =>
    fhao_step
    rw [fhao_run_ifle_cmpU32]
    by_cases hoob : hp.src.cellCount ≤ rootId
    · simp only [hoob, decide_true, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifne_signExtByte]
      by_cases hov : (hp.copySubgraphIntoFn hp.dst hp.src rootId false).overflow = 0
      · simp only [fhao_ite_true hov]; jvm_auto_step
      · simp only [fhao_ite_false hov]; jvm_auto_step
    · simp only [hoob, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifne_signExtByte]
      by_cases hov : (hp.copySubgraphIntoFn hp.dst hp.src rootId false).overflow = 0
      · have hovT : ((hp.copySubgraphIntoFn hp.dst hp.src rootId false).overflow == 0) = true := beq_iff_eq.mpr hov
        simp only [fhao_ite_true hov, hovT, Bool.true_and]
        fhao_step
        rw [fhao_run_if_icmpeq]
        by_cases hmap : hp.getRemapCellFn (hp.copySubgraphIntoFn hp.dst hp.src rootId false) rootId = 4294967295
        · simp only [hmap, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step
        · have hmapT : (hp.getRemapCellFn (hp.copySubgraphIntoFn hp.dst hp.src rootId false) rootId != 4294967295) = true :=
            bne_iff_ne.mpr hmap
          simp only [hmap, hmapT, ↓reduceIte]; jvm_auto_step
      · have hovF : ((hp.copySubgraphIntoFn hp.dst hp.src rootId false).overflow == 0) = false :=
          beq_false_of_ne hov
        simp only [fhao_ite_false hov, hovF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step

-- ============================================================================
-- 11. FlatHashLifeArena.compactRootFrom
-- ============================================================================

def fhaoCompactRootFromSpec (hp : FhaoHeap) (rootId : UInt32) : (UInt32 × UInt32) × FhaoArena :=
  if decide (hp.src.cellCount ≤ rootId) || hp.src.overflow != 0 then
    ((4294967295, 0), hp.dst)
  else
    let (r1, a1) := hp.copySubgraphFromFn hp.dst hp.src rootId true
    if a1.overflow == 0 then
      ((r1, 1), a1)
    else
      let (r2, a2) := hp.copySubgraphFromFn { a1 with overflow := 0 } hp.src rootId false
      ((r2, 0), a2)

theorem flatHashLifeArena_compactRootFrom_equiv (rootId : UInt32)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    let spec := fhaoCompactRootFromSpec hp rootId
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 80 FlatHashLifeArena_compactRootFrom_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .ext (.arena .src)), (2, .i32 rootId)] hp jh) =
        some (.pair (.boxedUInt spec.1.1) (.boxedUByte spec.1.2), endSt) ∧
      endSt.heap.dst = spec.2 := by
  dsimp only
  apply fhao_exists_of_map_dst rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCompactRootFromSpec]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  by_cases hoob : hp.src.cellCount ≤ rootId
  · simp only [hoob, decide_true, Bool.true_or, ↓reduceIte]
    jvm_rfl
  · simp only [hoob, decide_false, Bool.false_or, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifne_signExtByte]
    by_cases hsrcOv : hp.src.overflow = 0
    · have hsrcOvF : (hp.src.overflow != 0) = false := by rw [hsrcOv]; rfl
      simp only [fhao_ite_true hsrcOv, hsrcOvF, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      rw [fhao_run_ifeq_signExtByte]
      by_cases hov1 : (hp.copySubgraphFromFn hp.dst hp.src rootId true).2.overflow = 0
      · have hov1T : ((hp.copySubgraphFromFn hp.dst hp.src rootId true).2.overflow == 0) = true := beq_iff_eq.mpr hov1
        simp only [fhao_ite_true hov1, hov1T, ↓reduceIte]
        jvm_rfl
      · have hov1F : ((hp.copySubgraphFromFn hp.dst hp.src rootId true).2.overflow == 0) = false :=
          beq_false_of_ne hov1
        simp only [fhao_ite_false hov1, hov1F, Bool.false_eq_true, ↓reduceIte]
        jvm_rfl
    · have hsrcOvT : (hp.src.overflow != 0) = true := bne_iff_ne.mpr hsrcOv
      simp only [fhao_ite_false hsrcOv, hsrcOvT, ↓reduceIte]
      jvm_rfl

-- ============================================================================
-- 12. FlatHashLifeArena.rootFitsInIntRange
-- ============================================================================

def fhaoRootFitsInIntRangeSpec (a : FhaoArena) (rootId ox oy : UInt32) : Bool :=
  if decide (a.cellCount ≤ rootId) then false
  else
    let lvl := (a.cellLevel rootId).toUInt32
    if decide ((31 : UInt32) < lvl) then false
    else
      let span : UInt64 := (1 : UInt64) <<< (lvl &&& 63).toUInt64
      ((fhaoI2L ox + span).toBitVec.sle (2147483648 : UInt64).toBitVec) &&
      ((fhaoI2L oy + span).toBitVec.sle (2147483648 : UInt64).toBitVec)

theorem flatHashLifeArena_rootFitsInIntRange_equiv (rootId ox oy : UInt32)
    (hp : FhaoHeap) (jh : Jvm.JvmHeap FhaoExt) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 70 FlatHashLifeArena_rootFitsInIntRange_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 rootId), (2, .i32 ox), (3, .i32 oy)] hp jh) =
        some (.i32 (if fhaoRootFitsInIntRangeSpec hp.dst rootId ox oy then 1 else 0), endSt) ∧
      endSt.heap = hp := by
  apply fhao_exists_of_map_heap rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoRootFitsInIntRangeSpec, fhaoI2L]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  by_cases hoob : hp.dst.cellCount ≤ rootId
  · simp only [hoob, decide_true, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
  · simp only [hoob, decide_false, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle31 : (hp.dst.cellLevel rootId).toUInt32 ≤ 31
    · have hngt31 : ¬ ((31 : UInt32) < (hp.dst.cellLevel rootId).toUInt32) := by
        change ¬ (31 < (hp.dst.cellLevel rootId).toUInt32.toNat)
        change (hp.dst.cellLevel rootId).toUInt32.toNat ≤ 31 at hle31; omega
      simp only [hle31, hngt31, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_step
      conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
      rw [fhao_run_ifle_lcmp]
      by_cases hx : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
          ((1 : UInt64) <<< ((hp.dst.cellLevel rootId).toUInt32 &&& 63).toUInt64)).toBitVec.sle
          (2147483648 : UInt64).toBitVec = true
      · simp only [hx, Bool.true_and, ↓reduceIte]
        fhao_step
        conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
        rw [fhao_run_ifgt_lcmp]
        by_cases hy : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
            ((1 : UInt64) <<< ((hp.dst.cellLevel rootId).toUInt32 &&& 63).toUInt64)).toBitVec.sle
            (2147483648 : UInt64).toBitVec = true
        · have hngt : (2147483648 : UInt64).toBitVec.slt
              (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                ((1 : UInt64) <<< ((hp.dst.cellLevel rootId).toUInt32 &&& 63).toUInt64)).toBitVec = false := by
            rw [BitVec.sle_eq_decide] at hy; rw [BitVec.slt_eq_decide]
            have := of_decide_eq_true hy; exact decide_eq_false (by omega)
          simp only [hy, hngt, Bool.false_eq_true, ↓reduceIte]
          jvm_auto_step
        · have hyF : (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
              ((1 : UInt64) <<< ((hp.dst.cellLevel rootId).toUInt32 &&& 63).toUInt64)).toBitVec.sle
              (2147483648 : UInt64).toBitVec = false := Bool.eq_false_iff.mpr hy
          have hgt : (2147483648 : UInt64).toBitVec.slt
              (UInt64.ofBitVec (oy.toBitVec.signExtend 64) +
                ((1 : UInt64) <<< ((hp.dst.cellLevel rootId).toUInt32 &&& 63).toUInt64)).toBitVec = true := by
            rw [BitVec.sle_eq_decide] at hyF; rw [BitVec.slt_eq_decide]
            have := of_decide_eq_false hyF; exact decide_eq_true (by omega)
          simp only [hyF, hgt, Bool.false_eq_true, ↓reduceIte]
          jvm_auto_step
      · have hxF : (UInt64.ofBitVec (ox.toBitVec.signExtend 64) +
            ((1 : UInt64) <<< ((hp.dst.cellLevel rootId).toUInt32 &&& 63).toUInt64)).toBitVec.sle
            (2147483648 : UInt64).toBitVec = false := Bool.eq_false_iff.mpr hx
        simp only [hxF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        jvm_auto_step
    · have hgt31 : (31 : UInt32) < (hp.dst.cellLevel rootId).toUInt32 := by
        change 31 < (hp.dst.cellLevel rootId).toUInt32.toNat
        change ¬ ((hp.dst.cellLevel rootId).toUInt32.toNat ≤ 31) at hle31; omega
      simp only [hle31, hgt31, decide_true, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step

-- ============================================================================
-- Cursor Helpers (for Programs 13-16)
-- ============================================================================

private theorem fhao_exists_of_map_heaps {f : Nat} {prog : List Jvm.JvmInstr} {st : FhaoState}
    {v : FhaoVal} {hp : FhaoHeap} {jh : Jvm.JvmHeap FhaoExt} (hpc : st.pc = 0)
    (h : Option.map (fun p => (p.1, p.2.heap, p.2.jvmHeap))
      (Jvm.runJvmResFast fhaoHooks f prog 0 prog st) = some (v, hp, jh)) :
    ∃ endSt, Jvm.runJvmRes fhaoHooks f prog st = some (v, endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh := by
  cases hrun : Jvm.runJvmResFast fhaoHooks f prog 0 prog st with
  | none => rw [hrun] at h; simp at h
  | some p =>
    rcases p with ⟨rv, endSt⟩
    rw [hrun] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hhp, hjh⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fhaoHooks f prog st (rv, endSt) hpc hrun, hhp, hjh⟩

private theorem fhao_run_areturn {f pc : Nat} {prog instrs : List Jvm.JvmInstr}
    {v : FhaoVal} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.areturn :: instrs) ⟨pc, v :: stk, locs, jh, hp⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, hp⟩) := rfl

private theorem fhao_run_ifeq_u32 {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a : UInt32} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 a :: stk, locs, jh, hp⟩ =
      if a = 0 then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, fhaoHooks, Jvm.JvmVal.asI32?, Option.map]
  by_cases h : a = 0 <;> simp [h]

private theorem fhao_run_ifeq_lcmp {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt64} {stk : List FhaoVal} {locs : Nat → FhaoVal}
    {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap} :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk, locs, jh, hp⟩ =
      if a = b then
        Jvm.runJvmResFast fhaoHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons fhaoHooks (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, fhaoHooks, Jvm.JvmVal.asI32?, Option.map]
  rw [fhaoLcmp_eq_zero]
  by_cases h : a = b <;> simp [h]

private theorem fhao_objs_append_get? {objs : List (Jvm.HeapObj FhaoExt)} {x : Jvm.HeapObj FhaoExt} :
    (Jvm.JvmHeap.mk (Array.mk (objs ++ [x])) []).get? objs.length = some x := by
  simp [Jvm.JvmHeap.get?]

private theorem fhao_objs_append_set {objs : List (Jvm.HeapObj FhaoExt)} {x y : Jvm.HeapObj FhaoExt} :
    (Jvm.JvmHeap.mk (Array.mk (objs ++ [x])) []).set objs.length y =
      Jvm.JvmHeap.mk (Array.mk (objs ++ [y])) [] := by
  unfold Jvm.JvmHeap.set
  have hlt : objs.length < (Array.mk (objs ++ [x])).size := by simp
  simp only [hlt, ↓reduceDIte]
  congr 1
  apply Array.ext'
  simp [List.set_append_right]

private theorem fhao_run_aastore {f pc addr : Nat} {idx : UInt32} {v : FhaoVal}
    {prog rest : List Jvm.JvmInstr} {stkRest : List FhaoVal}
    {locs : Nat → FhaoVal} {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap}
    {cls : String} {elems : Array FhaoVal}
    (hget : jh.get? addr = some (.objArray cls elems))
    (hcompat : Jvm.isArrayElemCompat fhaoHooks jh cls v = true)
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < elems.size) :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (.aastore :: rest)
        ⟨pc, v :: .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest
        ⟨pc + 1, stkRest, locs, jh.set addr (.objArray cls (elems.set idx.toNat v hlt)), hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr fhaoHooks rfl (by simp)
    (Jvm.stepInstr_aastore fhaoHooks hcompat hget hslt hlt) rfl

private theorem fhao_step_one {f pc : Nat} {instr : Jvm.JvmInstr} {prog rest : List Jvm.JvmInstr}
    {stk : List FhaoVal} {locs : Nat → FhaoVal} {jh : Jvm.JvmHeap FhaoExt} {hp : FhaoHeap}
    {st' : FhaoState}
    (hnb : Jvm.isBranchInstr instr = false)
    (hni2l : ¬ (instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr fhaoHooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast fhaoHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast fhaoHooks f prog (pc + 1) rest st' :=
  Jvm.runJvmResFast_step_of_stepInstr fhaoHooks hnb hni2l hstep hpc

private theorem fhao_run_push_cons {f pc tmp frameLoc tailLoc outLoc : Nat}
    {prog rest : List Jvm.JvmInstr} {locs : Nat → FhaoVal}
    {objs : List (Jvm.HeapObj FhaoExt)} {hp : FhaoHeap}
    {frame : FhaoExt} {tailVal : FhaoVal}
    (hFrame : locs frameLoc = .ext frame) (hTail : locs tailLoc = tailVal)
    (hTmpFrame : frameLoc ≠ tmp) (hTmpTail : tailLoc ≠ tmp)
    (hTailCompat : Jvm.isArrayElemCompat fhaoHooks
      ⟨Array.mk (objs ++ [.objArray "java/lang/Object" #[.boxedInt 1, .ext frame, .null]]), []⟩
      "java/lang/Object" tailVal = true) :
    Jvm.runJvmResFast fhaoHooks (f + 18) prog pc
      (.iconst 3 :: .anewarray "java/lang/Object" :: .astore tmp ::
       .aload tmp :: .iconst 0 :: .iconst 1 ::
         .invokestatic "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;" :: .aastore ::
       .aload tmp :: .iconst 1 :: .aload frameLoc :: .aastore ::
       .aload tmp :: .iconst 2 :: .aload tailLoc :: .aastore ::
       .aload tmp :: .astore outLoc :: rest)
      ⟨pc, [], locs, ⟨Array.mk objs, []⟩, hp⟩ =
    Jvm.runJvmResFast fhaoHooks f prog (pc + 18) rest
      ⟨pc + 18, [],
        Jvm.setLocal (Jvm.setLocal locs tmp (.heapRef objs.length)) outLoc (.heapRef objs.length),
        ⟨Array.mk (objs ++ [.objArray "java/lang/Object" #[.boxedInt 1, .ext frame, tailVal]]), []⟩,
        hp⟩ := by
  rw [fhao_step_one rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_anewarray (hslt := rfl)]
  have halloc : (Jvm.JvmHeap.mk (Array.mk objs) []).alloc
      (.objArray "java/lang/Object" (Array.replicate (3 : UInt32).toNat .null)) =
      (objs.length, Jvm.JvmHeap.mk (Array.mk (objs ++ [.objArray "java/lang/Object" #[.null, .null, .null]])) []) := by
    simp [Jvm.JvmHeap.alloc, Array.push]; rfl
  have hsz : (Jvm.JvmHeap.mk (Array.mk objs) []).objects.size = objs.length := rfl
  rw [hsz, halloc]
  dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  conv => lhs; arg 6; arg 2; simp only [Jvm.setLocal, ↓reduceIte]
  rw [fhao_run_aastore (hget := fhao_objs_append_get?) (hcompat := rfl) (hslt := rfl) (hlt := by decide)]
  rw [fhao_objs_append_set]
  have hset0 : (#[.null, .null, .null] : Array FhaoVal).set (0 : UInt32).toNat (.boxedInt 1) (by decide) =
      #[.boxedInt 1, .null, .null] := rfl
  rw [hset0]
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  conv => lhs; arg 6; arg 2; simp only [Jvm.setLocal, hTmpFrame, hFrame, ↓reduceIte]
  rw [fhao_run_aastore (hget := fhao_objs_append_get?) (hcompat := rfl) (hslt := rfl) (hlt := by decide)]
  rw [fhao_objs_append_set]
  have hset1 : (#[.boxedInt 1, .null, .null] : Array FhaoVal).set (1 : UInt32).toNat (.ext frame) (by decide) =
      #[.boxedInt 1, .ext frame, .null] := rfl
  rw [hset1]
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  conv => lhs; arg 6; arg 2; simp only [Jvm.setLocal, hTmpTail, hTail, ↓reduceIte]
  rw [fhao_run_aastore (hget := fhao_objs_append_get?) (hcompat := hTailCompat) (hslt := rfl) (hlt := by simp)]
  rw [fhao_objs_append_set]
  have hset2 : (#[.boxedInt 1, .ext frame, .null] : Array FhaoVal).set (2 : UInt32).toNat tailVal (by simp) =
      #[.boxedInt 1, .ext frame, tailVal] := rfl
  rw [hset2]
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  rw [fhao_step_one rfl (by simp) rfl rfl]; dsimp only
  conv => lhs; arg 6; arg 3; simp only [Jvm.setLocal, ↓reduceIte]

local macro "fhao_push_one_cons" : tactic =>
  `(tactic| (
    rw [fhao_run_push_cons
      (hFrame := by simp only [Jvm.setLocal, Nat.reduceEqDiff, fhaoGetArena, fhaoGetU64, fhaoGetU32, fhaoGetU8, fhaoSignExtByte_and_255, ↓reduceIte]; try rfl)
      (hTail := by simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]; try rfl)
      (hTmpFrame := by decide) (hTmpTail := by decide)
      (hTailCompat := by rfl)];
    (try conv => lhs; arg 2; arg 4; dsimp only);
    (try conv => lhs; arg 2; arg 6; arg 1; dsimp only);
    (try conv => lhs; arg 2; arg 6; arg 4; simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd])))

local macro "fhao_push4_node" : tactic =>
  `(tactic| (
    jvm_step_n 49;
    fhao_push_one_cons;
    fhao_push_one_cons;
    fhao_push_one_cons;
    fhao_push_one_cons;
    jvm_step_n 9;
    rw [fhao_run_areturn];
    simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, List.length_cons, List.length_nil,
      Nat.reduceAdd, ↓reduceIte];
    rfl))

local macro "fhao_push4_l4" : tactic =>
  `(tactic| (
    jvm_step_n 40;
    fhao_push_one_cons;
    fhao_push_one_cons;
    fhao_push_one_cons;
    fhao_push_one_cons;
    jvm_step_n 9;
    rw [fhao_run_areturn];
    simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, List.length_cons, List.length_nil,
      Nat.reduceAdd, ↓reduceIte];
    rfl))

def fhaoCursorEmptyHeap : Jvm.JvmHeap FhaoExt :=
  { objects := #[.objArray "java/lang/Object" #[.boxedInt 0]] }

def fhaoCursorConsHeap (frame : FhaoExt) (tid : Nat) : Jvm.JvmHeap FhaoExt :=
  { objects := #[.objArray "java/lang/Object" #[.boxedInt 1, .ext frame, .ext (.cursorTail tid)]] }

def fhaoCursorPush4Heap (orig : FhaoExt) (tid : Nat) (fSe fSw fNe fNw : FhaoExt) : Jvm.JvmHeap FhaoExt :=
  { objects := #[
      .objArray "java/lang/Object" #[.boxedInt 1, .ext orig, .ext (.cursorTail tid)],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext fSe, .ext (.cursorTail tid)],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext fSw, .heapRef 1],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext fNe, .heapRef 2],
      .objArray "java/lang/Object" #[.boxedInt 1, .ext fNw, .heapRef 3]
    ] }

-- ============================================================================
-- 13. FlatHashLifeArena.cellCursorStepInWindowInto
-- ============================================================================

theorem flatHashLifeArena_cellCursorStepInWindowInto_empty_equiv
    (l t r b : UInt32) (hp : FhaoHeap) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 40 FlatHashLifeArena_cellCursorStepInWindowInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 l), (2, .i32 t), (3, .i32 r), (4, .i32 b),
          (5, .heapRef 0), (6, .ext .fn4)] hp fhaoCursorEmptyHeap) =
        some (.ext (.k4ResRef 0 0 0 0), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = fhaoCursorEmptyHeap := by
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorEmptyHeap]
  jvm_step_n 27
  rw [fhao_run_areturn]
  simp only [Option.map_some]

theorem flatHashLifeArena_cellCursorStepInWindowInto_leaf_equiv
    (l t r b : UInt32) (bits x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap) :
    let jh := fhaoCursorConsHeap (.cfLeaf bits x0 y0) tid
    let mask := hp.leafRowMaskFn bits x0 y0 (fhaoI2L l) (fhaoI2L t) (fhaoI2L r) (fhaoI2L b) 0
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 110 FlatHashLifeArena_cellCursorStepInWindowInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 l), (2, .i32 t), (3, .i32 r), (4, .i32 b),
          (5, .heapRef 0), (6, .ext .fn4)] hp jh) =
        some (.ext (.k4ResTail mask x0 y0 tid), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap, fhaoI2L]
  jvm_step_n 86
  rw [fhao_run_areturn]
  simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]

theorem flatHashLifeArena_cellCursorStepInWindowInto_l4_expand_equiv
    (l t r b : UInt32) (id : UInt32) (x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap)
    (hid0 : id ≠ 0) (hidCnt : ¬ (hp.dst.l4Count ≤ id))
    (hr : (fhaoI2L r).toBitVec.sle x0.toBitVec = false)
    (hb : (fhaoI2L b).toBitVec.sle y0.toBitVec = false)
    (hl : (x0 + 16).toBitVec.sle (fhaoI2L l).toBitVec = false)
    (ht : (y0 + 16).toBitVec.sle (fhaoI2L t).toBitVec = false)
    (hse : hp.dst.l4Se id ≠ 0) (hsw : hp.dst.l4Sw id ≠ 0)
    (hne : hp.dst.l4Ne id ≠ 0) (hnw : hp.dst.l4Nw id ≠ 0) :
    let jh := fhaoCursorConsHeap (.cfL4 id x0 y0) tid
    let jh' := fhaoCursorPush4Heap (.cfL4 id x0 y0) tid
      (.cfLeaf (hp.dst.l4Se id) (x0 + 8) (y0 + 8))
      (.cfLeaf (hp.dst.l4Sw id) x0 (y0 + 8))
      (.cfLeaf (hp.dst.l4Ne id) (x0 + 8) y0)
      (.cfLeaf (hp.dst.l4Nw id) x0 y0)
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 320 FlatHashLifeArena_cellCursorStepInWindowInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 l), (2, .i32 t), (3, .i32 r), (4, .i32 b),
          (5, .heapRef 0), (6, .ext .fn4)] hp jh) =
        some (.ext (.k4ResRef 0 0 0 4), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh' := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap, fhaoCursorPush4Heap, fhaoI2L] at hr hb hl ht ⊢
  fhao_step
  rw [fhao_run_ifeq_u32]
  simp only [fhao_ite_false hid0]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  simp only [fhao_ite_false hidCnt]
  fhao_step
  rw [fhao_run_ifle_lcmp]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  fhao_step
  rw [fhao_run_ifle_lcmp]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  fhao_step
  rw [fhao_run_ifle_lcmp]
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  fhao_step
  rw [fhao_run_ifle_lcmp]
  simp only [ht, Bool.false_eq_true, ↓reduceIte]
  fhao_step
  rw [fhao_run_ifeq_lcmp]
  simp only [fhao_ite_false hse]
  jvm_step_n 8
  fhao_push_one_cons
  fhao_step
  rw [fhao_run_ifeq_lcmp]
  simp only [fhao_ite_false hsw]
  jvm_step_n 8
  fhao_push_one_cons
  fhao_step
  rw [fhao_run_ifeq_lcmp]
  simp only [fhao_ite_false hne]
  jvm_step_n 8
  fhao_push_one_cons
  fhao_step
  rw [fhao_run_ifeq_lcmp]
  simp only [fhao_ite_false hnw]
  jvm_step_n 8
  fhao_push_one_cons
  jvm_step_n 9
  rw [fhao_run_areturn]
  simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, List.length_cons, List.length_nil,
    Nat.reduceAdd, ↓reduceIte]
  rfl

theorem flatHashLifeArena_cellCursorStepInWindowInto_node_equiv
    (l t r b : UInt32) (id fuel : UInt32) (x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap)
    (hfuel : fuel ≠ 0) (hidCnt : ¬ (hp.dst.cellCount ≤ id))
    (hlvlMax : ¬ ((62 : UInt32) < (hp.dst.cellLevel id).toUInt32))
    (hpop : (hp.dst.cellLevel id).toUInt32 ≤ 31 → hp.dst.cellPop id ≠ 0)
    (hr : (fhaoI2L r).toBitVec.sle x0.toBitVec = false)
    (hb : (fhaoI2L b).toBitVec.sle y0.toBitVec = false)
    (hl : (x0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (fhaoI2L l).toBitVec = false)
    (ht : (y0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (fhaoI2L t).toBitVec = false) :
    let lvl := (hp.dst.cellLevel id).toUInt32
    let half : UInt64 := (1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64
    let jh := fhaoCursorConsHeap (.cfNode id x0 y0 fuel) tid
    let jh' :=
      if decide (lvl ≤ 5) then
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfL4 (hp.dst.cellSe id) (x0 + half) (y0 + half))
          (.cfL4 (hp.dst.cellSw id) x0 (y0 + half))
          (.cfL4 (hp.dst.cellNe id) (x0 + half) y0)
          (.cfL4 (hp.dst.cellNw id) x0 y0)
      else
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfNode (hp.dst.cellSe id) (x0 + half) (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellSw id) x0 (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellNe id) (x0 + half) y0 (fuel - 1))
          (.cfNode (hp.dst.cellNw id) x0 y0 (fuel - 1))
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 360 FlatHashLifeArena_cellCursorStepInWindowInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .i32 l), (2, .i32 t), (3, .i32 r), (4, .i32 b),
          (5, .heapRef 0), (6, .ext .fn4)] hp jh) =
        some (.ext (.k4ResRef 0 0 0 4), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh' := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap, fhaoCursorPush4Heap, fhaoI2L] at hr hb hl ht ⊢
  fhao_step
  rw [fhao_run_ifeq_u32]
  simp only [fhao_ite_false hfuel]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  simp only [fhao_ite_false hidCnt]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_iflt_cmpU32]
  simp only [fhao_ite_false hlvlMax]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_ifgt_cmpU32]
  by_cases hgt31 : (31 : UInt32) < (hp.dst.cellLevel id).toUInt32
  · simp only [fhao_ite_true hgt31]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    have hnle5 : ¬ ((hp.dst.cellLevel id).toUInt32 ≤ 5) := by
      change ¬ ((hp.dst.cellLevel id).toUInt32.toNat ≤ 5)
      change 31 < (hp.dst.cellLevel id).toUInt32.toNat at hgt31; omega
    simp only [hnle5, decide_false, Bool.false_eq_true, ↓reduceIte]
    fhao_push4_node
  · simp only [fhao_ite_false hgt31]
    have hle31 : (hp.dst.cellLevel id).toUInt32 ≤ 31 := by
      change (hp.dst.cellLevel id).toUInt32.toNat ≤ 31
      change ¬ (31 < (hp.dst.cellLevel id).toUInt32.toNat) at hgt31; omega
    have hpopNe : hp.dst.cellPop id ≠ 0 := hpop hle31
    fhao_step
    rw [fhao_run_ifne_lcmp]
    simp only [fhao_ite_false hpopNe]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle5 : (hp.dst.cellLevel id).toUInt32 ≤ 5
    · simp only [hle5, decide_true, ↓reduceIte]
      fhao_push4_l4
    · simp only [hle5, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_push4_node

-- ============================================================================
-- 14. FlatHashLifeArena.cellCursorStepAllInto
-- ============================================================================

theorem flatHashLifeArena_cellCursorStepAllInto_empty_equiv (hp : FhaoHeap) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 40 FlatHashLifeArena_cellCursorStepAllInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp fhaoCursorEmptyHeap) =
        some (.ext (.k4ResRef 0 0 0 0), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = fhaoCursorEmptyHeap := by
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorEmptyHeap]
  jvm_step_n 27
  rw [fhao_run_areturn]
  simp only [Option.map_some]

theorem flatHashLifeArena_cellCursorStepAllInto_leaf_equiv
    (bits x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap) :
    let jh := fhaoCursorConsHeap (.cfLeaf bits x0 y0) tid
    let mask := hp.leafRowMaskFn bits x0 y0
      18446744071562067968 18446744071562067968 2147483648 2147483648 0
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 100 FlatHashLifeArena_cellCursorStepAllInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp jh) =
        some (.ext (.k4ResTail mask x0 y0 tid), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap]
  jvm_step_n 74
  rw [fhao_run_areturn]
  simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]

theorem flatHashLifeArena_cellCursorStepAllInto_node_equiv
    (id fuel : UInt32) (x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap)
    (hfuel : fuel ≠ 0) (hidCnt : ¬ (hp.dst.cellCount ≤ id))
    (hlvlMax : ¬ ((62 : UInt32) < (hp.dst.cellLevel id).toUInt32))
    (hpop : (hp.dst.cellLevel id).toUInt32 ≤ 31 → hp.dst.cellPop id ≠ 0)
    (hr : (2147483648 : UInt64).toBitVec.sle x0.toBitVec = false)
    (hb : (2147483648 : UInt64).toBitVec.sle y0.toBitVec = false)
    (hl : (x0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (18446744071562067968 : UInt64).toBitVec = false)
    (ht : (y0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (18446744071562067968 : UInt64).toBitVec = false) :
    let lvl := (hp.dst.cellLevel id).toUInt32
    let half : UInt64 := (1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64
    let jh := fhaoCursorConsHeap (.cfNode id x0 y0 fuel) tid
    let jh' :=
      if decide (lvl ≤ 5) then
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfL4 (hp.dst.cellSe id) (x0 + half) (y0 + half))
          (.cfL4 (hp.dst.cellSw id) x0 (y0 + half))
          (.cfL4 (hp.dst.cellNe id) (x0 + half) y0)
          (.cfL4 (hp.dst.cellNw id) x0 y0)
      else
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfNode (hp.dst.cellSe id) (x0 + half) (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellSw id) x0 (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellNe id) (x0 + half) y0 (fuel - 1))
          (.cfNode (hp.dst.cellNw id) x0 y0 (fuel - 1))
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 360 FlatHashLifeArena_cellCursorStepAllInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp jh) =
        some (.ext (.k4ResRef 0 0 0 4), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh' := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap, fhaoCursorPush4Heap]
  fhao_step
  rw [fhao_run_ifeq_u32]
  simp only [fhao_ite_false hfuel]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  simp only [fhao_ite_false hidCnt]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_iflt_cmpU32]
  simp only [fhao_ite_false hlvlMax]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_ifgt_cmpU32]
  by_cases hgt31 : (31 : UInt32) < (hp.dst.cellLevel id).toUInt32
  · simp only [fhao_ite_true hgt31]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    have hnle5 : ¬ ((hp.dst.cellLevel id).toUInt32 ≤ 5) := by
      change ¬ ((hp.dst.cellLevel id).toUInt32.toNat ≤ 5)
      change 31 < (hp.dst.cellLevel id).toUInt32.toNat at hgt31; omega
    simp only [hnle5, decide_false, Bool.false_eq_true, ↓reduceIte]
    fhao_push4_node
  · simp only [fhao_ite_false hgt31]
    have hle31 : (hp.dst.cellLevel id).toUInt32 ≤ 31 := by
      change (hp.dst.cellLevel id).toUInt32.toNat ≤ 31
      change ¬ (31 < (hp.dst.cellLevel id).toUInt32.toNat) at hgt31; omega
    have hpopNe : hp.dst.cellPop id ≠ 0 := hpop hle31
    fhao_step
    rw [fhao_run_ifne_lcmp]
    simp only [fhao_ite_false hpopNe]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle5 : (hp.dst.cellLevel id).toUInt32 ≤ 5
    · simp only [hle5, decide_true, ↓reduceIte]
      fhao_push4_l4
    · simp only [hle5, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_push4_node

-- ============================================================================
-- 15. FlatHashLifeArena.cellCursorStepPastXInto
-- ============================================================================

theorem flatHashLifeArena_cellCursorStepPastXInto_empty_equiv (hp : FhaoHeap) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 40 FlatHashLifeArena_cellCursorStepPastXInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp fhaoCursorEmptyHeap) =
        some (.ext (.k4ResRef 0 0 0 0), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = fhaoCursorEmptyHeap := by
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorEmptyHeap]
  jvm_step_n 27
  rw [fhao_run_areturn]
  simp only [Option.map_some]

theorem flatHashLifeArena_cellCursorStepPastXInto_leaf_equiv
    (bits x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap) :
    let jh := fhaoCursorConsHeap (.cfLeaf bits x0 y0) tid
    let mask := hp.leafRowMaskFn bits x0 y0
      2147483648 9223372036854775808 9223372036854775807 9223372036854775807 0
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 100 FlatHashLifeArena_cellCursorStepPastXInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp jh) =
        some (.ext (.k4ResTail mask x0 y0 tid), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap]
  jvm_step_n 74
  rw [fhao_run_areturn]
  simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]

theorem flatHashLifeArena_cellCursorStepPastXInto_node_equiv
    (id fuel : UInt32) (x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap)
    (hfuel : fuel ≠ 0) (hidCnt : ¬ (hp.dst.cellCount ≤ id))
    (hlvlMax : ¬ ((62 : UInt32) < (hp.dst.cellLevel id).toUInt32))
    (hpop : (hp.dst.cellLevel id).toUInt32 ≤ 31 → hp.dst.cellPop id ≠ 0)
    (hr : (9223372036854775807 : UInt64).toBitVec.sle x0.toBitVec = false)
    (hb : (9223372036854775807 : UInt64).toBitVec.sle y0.toBitVec = false)
    (hl : (x0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (2147483648 : UInt64).toBitVec = false)
    (ht : (y0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (9223372036854775808 : UInt64).toBitVec = false) :
    let lvl := (hp.dst.cellLevel id).toUInt32
    let half : UInt64 := (1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64
    let jh := fhaoCursorConsHeap (.cfNode id x0 y0 fuel) tid
    let jh' :=
      if decide (lvl ≤ 5) then
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfL4 (hp.dst.cellSe id) (x0 + half) (y0 + half))
          (.cfL4 (hp.dst.cellSw id) x0 (y0 + half))
          (.cfL4 (hp.dst.cellNe id) (x0 + half) y0)
          (.cfL4 (hp.dst.cellNw id) x0 y0)
      else
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfNode (hp.dst.cellSe id) (x0 + half) (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellSw id) x0 (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellNe id) (x0 + half) y0 (fuel - 1))
          (.cfNode (hp.dst.cellNw id) x0 y0 (fuel - 1))
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 360 FlatHashLifeArena_cellCursorStepPastXInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp jh) =
        some (.ext (.k4ResRef 0 0 0 4), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh' := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap, fhaoCursorPush4Heap]
  fhao_step
  rw [fhao_run_ifeq_u32]
  simp only [fhao_ite_false hfuel]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  simp only [fhao_ite_false hidCnt]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_iflt_cmpU32]
  simp only [fhao_ite_false hlvlMax]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_ifgt_cmpU32]
  by_cases hgt31 : (31 : UInt32) < (hp.dst.cellLevel id).toUInt32
  · simp only [fhao_ite_true hgt31]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    have hnle5 : ¬ ((hp.dst.cellLevel id).toUInt32 ≤ 5) := by
      change ¬ ((hp.dst.cellLevel id).toUInt32.toNat ≤ 5)
      change 31 < (hp.dst.cellLevel id).toUInt32.toNat at hgt31; omega
    simp only [hnle5, decide_false, Bool.false_eq_true, ↓reduceIte]
    fhao_push4_node
  · simp only [fhao_ite_false hgt31]
    have hle31 : (hp.dst.cellLevel id).toUInt32 ≤ 31 := by
      change (hp.dst.cellLevel id).toUInt32.toNat ≤ 31
      change ¬ (31 < (hp.dst.cellLevel id).toUInt32.toNat) at hgt31; omega
    have hpopNe : hp.dst.cellPop id ≠ 0 := hpop hle31
    fhao_step
    rw [fhao_run_ifne_lcmp]
    simp only [fhao_ite_false hpopNe]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle5 : (hp.dst.cellLevel id).toUInt32 ≤ 5
    · simp only [hle5, decide_true, ↓reduceIte]
      fhao_push4_l4
    · simp only [hle5, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_push4_node

-- ============================================================================
-- 16. FlatHashLifeArena.cellCursorStepPastYInto
-- ============================================================================

theorem flatHashLifeArena_cellCursorStepPastYInto_empty_equiv (hp : FhaoHeap) :
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 40 FlatHashLifeArena_cellCursorStepPastYInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp fhaoCursorEmptyHeap) =
        some (.ext (.k4ResRef 0 0 0 0), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = fhaoCursorEmptyHeap := by
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorEmptyHeap]
  jvm_step_n 27
  rw [fhao_run_areturn]
  simp only [Option.map_some]

theorem flatHashLifeArena_cellCursorStepPastYInto_leaf_equiv
    (bits x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap) :
    let jh := fhaoCursorConsHeap (.cfLeaf bits x0 y0) tid
    let mask := hp.leafRowMaskFn bits x0 y0
      9223372036854775808 2147483648 9223372036854775807 9223372036854775807 0
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 100 FlatHashLifeArena_cellCursorStepPastYInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp jh) =
        some (.ext (.k4ResTail mask x0 y0 tid), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap]
  jvm_step_n 74
  rw [fhao_run_areturn]
  simp only [Option.map_some, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]

theorem flatHashLifeArena_cellCursorStepPastYInto_node_equiv
    (id fuel : UInt32) (x0 y0 : UInt64) (tid : Nat) (hp : FhaoHeap)
    (hfuel : fuel ≠ 0) (hidCnt : ¬ (hp.dst.cellCount ≤ id))
    (hlvlMax : ¬ ((62 : UInt32) < (hp.dst.cellLevel id).toUInt32))
    (hpop : (hp.dst.cellLevel id).toUInt32 ≤ 31 → hp.dst.cellPop id ≠ 0)
    (hr : (9223372036854775807 : UInt64).toBitVec.sle x0.toBitVec = false)
    (hb : (9223372036854775807 : UInt64).toBitVec.sle y0.toBitVec = false)
    (hl : (x0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (9223372036854775808 : UInt64).toBitVec = false)
    (ht : (y0 + ((1 : UInt64) <<< ((hp.dst.cellLevel id).toUInt32 &&& 63).toUInt64)).toBitVec.sle
      (2147483648 : UInt64).toBitVec = false) :
    let lvl := (hp.dst.cellLevel id).toUInt32
    let half : UInt64 := (1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64
    let jh := fhaoCursorConsHeap (.cfNode id x0 y0 fuel) tid
    let jh' :=
      if decide (lvl ≤ 5) then
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfL4 (hp.dst.cellSe id) (x0 + half) (y0 + half))
          (.cfL4 (hp.dst.cellSw id) x0 (y0 + half))
          (.cfL4 (hp.dst.cellNe id) (x0 + half) y0)
          (.cfL4 (hp.dst.cellNw id) x0 y0)
      else
        fhaoCursorPush4Heap (.cfNode id x0 y0 fuel) tid
          (.cfNode (hp.dst.cellSe id) (x0 + half) (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellSw id) x0 (y0 + half) (fuel - 1))
          (.cfNode (hp.dst.cellNe id) (x0 + half) y0 (fuel - 1))
          (.cfNode (hp.dst.cellNw id) x0 y0 (fuel - 1))
    ∃ endSt,
      Jvm.runJvmRes fhaoHooks 360 FlatHashLifeArena_cellCursorStepPastYInto_prog
        (initFhaoState [(0, .ext (.arena .dst)), (1, .heapRef 0), (2, .ext .fn4)] hp jh) =
        some (.ext (.k4ResRef 0 0 0 4), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh' := by
  dsimp only
  apply fhao_exists_of_map_heaps rfl
  dsimp only [initFhaoState, Jvm.initJvmState, List.foldl, fhaoCursorConsHeap, fhaoCursorPush4Heap]
  fhao_step
  rw [fhao_run_ifeq_u32]
  simp only [fhao_ite_false hfuel]
  fhao_step
  rw [fhao_run_ifle_cmpU32]
  simp only [fhao_ite_false hidCnt]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_iflt_cmpU32]
  simp only [fhao_ite_false hlvlMax]
  fhao_step
  conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
  rw [fhao_run_ifgt_cmpU32]
  by_cases hgt31 : (31 : UInt32) < (hp.dst.cellLevel id).toUInt32
  · simp only [fhao_ite_true hgt31]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    have hnle5 : ¬ ((hp.dst.cellLevel id).toUInt32 ≤ 5) := by
      change ¬ ((hp.dst.cellLevel id).toUInt32.toNat ≤ 5)
      change 31 < (hp.dst.cellLevel id).toUInt32.toNat at hgt31; omega
    simp only [hnle5, decide_false, Bool.false_eq_true, ↓reduceIte]
    fhao_push4_node
  · simp only [fhao_ite_false hgt31]
    have hle31 : (hp.dst.cellLevel id).toUInt32 ≤ 31 := by
      change (hp.dst.cellLevel id).toUInt32.toNat ≤ 31
      change ¬ (31 < (hp.dst.cellLevel id).toUInt32.toNat) at hgt31; omega
    have hpopNe : hp.dst.cellPop id ≠ 0 := hpop hle31
    fhao_step
    rw [fhao_run_ifne_lcmp]
    simp only [fhao_ite_false hpopNe]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    rw [fhao_run_ifle_lcmp]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_lcmp]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    fhao_step
    conv => lhs; arg 2; arg 6; arg 2; rw [fhaoSignExtByte_and_255]
    rw [fhao_run_ifle_cmpU32]
    by_cases hle5 : (hp.dst.cellLevel id).toUInt32 ≤ 5
    · simp only [hle5, decide_true, ↓reduceIte]
      fhao_push4_l4
    · simp only [hle5, decide_false, Bool.false_eq_true, ↓reduceIte]
      fhao_push4_node

end Algorithm.KotlinJvmVerification
