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
import Jvm.Tactics
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 4000

-- =========================================================================
-- Part 1: Extension Values, Auxiliary Heap, Pure Models, and JVM Hooks
-- =========================================================================

/-- Extension values for `MacroCell`, `MacroCellKt`, `CellFrame`, and HashLife step records. -/
inductive McfExt where
  | boxedIntOffset (packed : UInt64)
  | offsetSet (cells : List UInt64)
  | offsetIter (id : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap and callback environment for `MacroCellAndFrames` JVM proofs. -/
structure McfHeap where
  iters : List (Nat × List UInt64) := []
  nextIterId : Nat := 0
  centeredSubSubnodeSizeFn : Nat → UInt64 := fun _ => 0
  cellNodeEqualsFn : Nat → Nat → Bool := fun _ _ => false
  level4EqualsFn : Nat → Nat → Bool := fun _ _ => false
  leafContainsFn : UInt64 → UInt32 → UInt32 → Bool := fun _ _ _ => false
  macroCellContainsFn : Nat → UInt32 → UInt32 → Bool := fun _ _ _ => false
  macroCellWithCellFn : Nat → UInt32 → UInt32 → Bool → Nat := fun m _ _ _ => m
  withCellFn : Nat → UInt32 → UInt32 → Bool → Nat := fun m _ _ _ => m
  containsFn : Nat → UInt32 → UInt32 → Bool := fun _ _ _ => false
  createEmptyFn : UInt32 → Nat := fun _ => 0
  makeCellNodeHashFn : Nat → Nat → Nat → Nat → UInt32 := fun _ _ _ _ => 0
  makeLevel4HashFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt32 := fun _ _ _ _ => 0
  emptyLevel4Addr : Nat := 0
  emptyNodesArrAddr : Nat := 0
  deriving Inhabited

abbrev McfVal := Jvm.JvmVal McfExt
abbrev McfState := Jvm.JvmState McfExt McfHeap

/-- Construct an initial JVM state at `pc = 0` for `MacroCellAndFrames` proofs. -/
def initMcfState (slots : List (Nat × McfVal)) (hp : McfHeap := {})
    (jh : Jvm.JvmHeap McfExt := {}) : McfState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Exact SWAR 64-bit population count matching `java.lang.Long.bitCount(long)`. -/
abbrev mcfBitCount64 (x : UInt64) : UInt32 :=
  Jvm.longBitCount x

/-- Morton (Z-order) bit index for coordinates `(x, y)` in `[0, 8) × [0, 8)`. -/
def mcfCellToLeafBit (x y : UInt32) : UInt32 :=
  (x &&& (1 : UInt32)) ||| ((y &&& (1 : UInt32)) <<< (1 : UInt32)) |||
  ((x &&& (2 : UInt32)) <<< (1 : UInt32)) ||| ((y &&& (2 : UInt32)) <<< (2 : UInt32)) |||
  ((x &&& (4 : UInt32)) <<< (2 : UInt32)) ||| ((y &&& (4 : UInt32)) <<< (3 : UInt32))

/-- Compose `IntOffset(x, y)` packed 64-bit representation. -/
def mcfPackIntOffset (x y : UInt32) : UInt64 :=
  (x.toUInt64 <<< 32) ||| y.toUInt64

/-- Unpack X coordinate from a packed Compose `IntOffset`. -/
def mcfIntOffsetX (p : UInt64) : UInt32 :=
  (p >>> 32).toUInt32

/-- Unpack Y coordinate from a packed Compose `IntOffset`. -/
def mcfIntOffsetY (p : UInt64) : UInt32 :=
  p.toUInt32

/-- Inverse Morton X coordinate from bit index `b ∈ [0, 64)`. -/
def mcfBitToX (b : UInt32) : UInt32 :=
  (b &&& (1 : UInt32)) ||| ((b >>> (1 : UInt32)) &&& (2 : UInt32)) ||| ((b >>> (2 : UInt32)) &&& (4 : UInt32))

/-- Inverse Morton Y coordinate from bit index `b ∈ [0, 64)`. -/
def mcfBitToY (b : UInt32) : UInt32 :=
  ((b >>> (1 : UInt32)) &&& (1 : UInt32)) ||| ((b >>> (2 : UInt32)) &&& (2 : UInt32)) ||| ((b >>> (3 : UInt32)) &&& (4 : UInt32))

/-- Expected 64-entry `MacroCellKt.maskArray` table initialized by `MacroCellKt.<clinit>`. -/
def mcfExpectedMaskArray : Array UInt64 :=
  Array.ofFn (n := 64) fun i =>
    let x := UInt32.ofNat (i.val % 8)
    let y := UInt32.ofNat (i.val / 8)
    (1 : UInt64) <<< (mcfCellToLeafBit x y).toUInt64

/-- Expected 64-entry boxed `IntOffset` array backing `MacroCellKt.intOffsetList`. -/
def mcfExpectedIntOffsets : Array McfVal :=
  Array.ofFn (n := 64) fun i =>
    let b := UInt32.ofNat i.val
    .ext (.boxedIntOffset (mcfPackIntOffset (mcfBitToX b) (mcfBitToY b)))

/-- Leaf mask accumulation over a list of packed `IntOffset`s using `maskArr`. -/
def mcfLeafBitsOfOffsets (maskArr : Array UInt64) (acc : UInt64) : List UInt64 → UInt64
  | [] => acc
  | p :: rest =>
    let idx := (mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat
    let mask := maskArr[idx]?.getD 0
    mcfLeafBitsOfOffsets maskArr (acc ||| mask) rest

/-- Predicate asserting every packed `IntOffset` in `cells` lies in `[0, 8) × [0, 8)`. -/
def mcfAllOffsetsInLeaf (cells : List UInt64) : Prop :=
  ∀ p ∈ cells, (mcfIntOffsetX p).toNat < 8 ∧ (mcfIntOffsetY p).toNat < 8

private def mcfCellFrameCls : String := "com/alexvanyo/composelife/algorithm/CellFrame"
private def mcfCellFrameL4Cls : String := "com/alexvanyo/composelife/algorithm/CellFrame$L4"
private def mcfCellFrameLeafCls : String := "com/alexvanyo/composelife/algorithm/CellFrame$Leaf"
private def mcfCellFrameNodeCls : String := "com/alexvanyo/composelife/algorithm/CellFrame$Node"
private def mcfArenaExCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"
private def mcfStepStateCls : String := "com/alexvanyo/composelife/model/HashLifeStepState"
private def mcfPruneThresholdsCls : String := "com/alexvanyo/composelife/model/PruneThresholds"
private def mcfStepBatchResultCls : String := "com/alexvanyo/composelife/model/StepBatchResult"
private def mcfStepPreparationCls : String := "com/alexvanyo/composelife/model/StepPreparation"
private def mcfStepQuadrantsCls : String := "com/alexvanyo/composelife/model/StepQuadrants"
private def mcfMacroCellCls : String := "com/alexvanyo/composelife/model/MacroCell"
private def mcfCellNodeCls : String := "com/alexvanyo/composelife/model/MacroCell$CellNode"
private def mcfCellNodeCompCls : String := "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion"
private def mcfLevel4NodeCls : String := "com/alexvanyo/composelife/model/MacroCell$Level4Node"
private def mcfLevel4NodeCompCls : String := "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion"
private def mcfMacroCellKtCls : String := "com/alexvanyo/composelife/model/MacroCellKt"

/-- Construct a `MacroCell$Level4Node` heap instance. -/
def mcfLevel4NodeObj (hash : UInt32) (nw ne sw se sz : UInt64) : Jvm.HeapObj McfExt :=
  .instance "com/alexvanyo/composelife/model/MacroCell$Level4Node"
    [("_size", .i64 sz), ("se", .i64 se), ("sw", .i64 sw),
     ("ne", .i64 ne), ("nw", .i64 nw), ("hash", .i32 hash)]

/-- Construct a `MacroCell$CellNode` heap instance. -/
def mcfCellNodeObj (hash lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64) : Jvm.HeapObj McfExt :=
  .instance "com/alexvanyo/composelife/model/MacroCell$CellNode"
    [("_size", .i64 sz), ("_level", .i32 lvl), ("se", .heapRef se),
     ("sw", .heapRef sw), ("ne", .heapRef ne), ("nw", .heapRef nw), ("hash", .i32 hash)]

private def mcfIsSubtypeOf (sub sup : String) : Bool :=
  bridgeStdIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "com/alexvanyo/composelife/algorithm/CellFrame"
  | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "com/alexvanyo/composelife/algorithm/CellFrame"
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "com/alexvanyo/composelife/algorithm/CellFrame"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/RuntimeException"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Exception"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Throwable"
  | "com/alexvanyo/composelife/model/MacroCell$CellNode", "com/alexvanyo/composelife/model/MacroCell"
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "com/alexvanyo/composelife/model/MacroCell" => true
  | _, _ => false

private def mcfGetIter (hp : McfHeap) (id : Nat) : List UInt64 :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def mcfSetIter (hp : McfHeap) (id : Nat) (xs : List UInt64) : McfHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

private def mcfReadInstField? (jh : Jvm.JvmHeap McfExt) (addr : Nat) (fname : String) : Option McfVal :=
  jh.readField? (.heapRef addr) fname

private def mcfMacroHash? (jh : Jvm.JvmHeap McfExt) (addr : Nat) : Option UInt32 :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == mcfCellNodeCls || cls == mcfLevel4NodeCls then
      match (fields.find? (fun (f, _) => f == "hash")).map Prod.snd with
      | some (.i32 h) => some h
      | _ => none
    else none
  | _ => none

private def mcfMacroLevel? (jh : Jvm.JvmHeap McfExt) (addr : Nat) : Option UInt32 :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == mcfLevel4NodeCls then some 4
    else if cls == mcfCellNodeCls then
      match (fields.find? (fun (f, _) => f == "_level")).map Prod.snd with
      | some (.i32 l) => some l
      | _ => none
    else none
  | _ => none

private def mcfMacroSize? (jh : Jvm.JvmHeap McfExt) (addr : Nat) : Option UInt64 :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == mcfCellNodeCls || cls == mcfLevel4NodeCls then
      match (fields.find? (fun (f, _) => f == "_size")).map Prod.snd with
      | some (.i64 sz) => some sz
      | _ => none
    else none
  | _ => none

private def mcfAllocLevel4 (jh : Jvm.JvmHeap McfExt) (hp : McfHeap)
    (nw ne sw se : UInt64) : Nat × Jvm.JvmHeap McfExt :=
  let h := hp.makeLevel4HashFn nw ne sw se
  let sz := (mcfBitCount64 nw).toUInt64 + (mcfBitCount64 ne).toUInt64 +
    (mcfBitCount64 sw).toUInt64 + (mcfBitCount64 se).toUInt64
  jh.allocFast (mcfLevel4NodeObj h nw ne sw se sz)

private def mcfAllocCellNode? (jh : Jvm.JvmHeap McfExt) (hp : McfHeap)
    (nw ne sw se : Nat) : Option (Nat × Jvm.JvmHeap McfExt) :=
  match mcfMacroLevel? jh nw, mcfMacroLevel? jh ne, mcfMacroLevel? jh sw, mcfMacroLevel? jh se,
      mcfMacroSize? jh nw, mcfMacroSize? jh ne, mcfMacroSize? jh sw, mcfMacroSize? jh se with
  | some lNw, some lNe, some lSw, some lSe, some sNw, some sNe, some sSw, some sSe =>
    if lNw == lNe && lNe == lSw && lSw == lSe then
      let h := hp.makeCellNodeHashFn nw ne sw se
      let sz := sNw + sNe + sSw + sSe
      some (jh.allocFast (mcfCellNodeObj h (lNw + 1) nw ne sw se sz))
    else none
  | _, _, _, _, _, _, _, _ => none

private def mcfStepInvokeVirtual (st : McfState) (cls method desc : String) :
    Option McfState ⊕ Option McfVal :=
  match cls, method, desc, st.stack with
  | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", .ext (.boxedIntOffset p) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
  | "com/alexvanyo/composelife/model/MacroCell", "getHash-pVg5ArA", "()I", .heapRef addr :: rest =>
    match mcfMacroHash? st.jvmHeap addr with
    | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCell", "cellHashCode-pVg5ArA", "()I", .heapRef addr :: rest =>
    match mcfMacroHash? st.jvmHeap addr with
    | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I", .heapRef addr :: rest =>
    match mcfMacroLevel? st.jvmHeap addr with
    | some l => .inl (some { st with pc := st.pc + 1, stack := .i32 l :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", "()J", .heapRef addr :: rest =>
    match mcfMacroSize? st.jvmHeap addr with
    | some sz => .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getHash-pVg5ArA", "()I", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$CellNode" _) =>
      match mcfMacroHash? st.jvmHeap addr with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode", "level-pVg5ArA", "()I", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$CellNode" _) =>
      match mcfMacroLevel? st.jvmHeap addr with
      | some l => .inl (some { st with pc := st.pc + 1, stack := .i32 l :: rest })
      | none => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getHash-pVg5ArA", "()I", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$Level4Node" _) =>
      match mcfMacroHash? st.jvmHeap addr with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", "invoke-2jIhpxI",
      "(JJJJ)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
      .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: .heapRef compAddr :: rest =>
    match st.jvmHeap.get? compAddr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion" _) =>
      let (addr, jh') := mcfAllocLevel4 st.jvmHeap st.heap nw ne sw se
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | _ => .inr none
  | _, _, _, _ => .inr none

private def mcfStepInvokeInterface (st : McfState) (cls method desc : String) :
    Option McfState ⊕ Option McfVal :=
  match cls, method, desc, st.stack with
  | "java/util/Set", "iterator", "()Ljava/util/Iterator;", .ext (.offsetSet cells) :: rest =>
    let id := st.heap.nextIterId
    let hp' := { st.heap with
      iters := (id, cells) :: st.heap.iters
      nextIterId := id + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.offsetIter id) :: rest, heap := hp' })
  | "java/util/Iterator", "hasNext", "()Z", .ext (.offsetIter id) :: rest =>
    let rem := mcfGetIter st.heap id
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if rem.isEmpty then 0 else 1) :: rest })
  | "java/util/Iterator", "next", "()Ljava/lang/Object;", .ext (.offsetIter id) :: rest =>
    match mcfGetIter st.heap id with
    | x :: restXs =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset x) :: rest,
                           heap := mcfSetIter st.heap id restXs })
    | [] => .inr none
  | "java/util/List", "get", "(I)Ljava/lang/Object;", idxVal :: .heapRef listAddr :: rest =>
    match Jvm.extractListArray? st.jvmHeap listAddr, idxVal.asI32? with
    | some elems, some idx =>
      if idx.toBitVec.slt 0#32 then .inr none
      else match elems[idx.toNat]? with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
    | _, _ => .inr none
  | _, _, _, _ => .inr none

private def mcfStepInvokeSpecial (st : McfState) (cls method desc : String) :
    Option McfState ⊕ Option McfVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V", _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == "java/lang/IllegalArgumentException" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "java/lang/RuntimeException", "<init>", "(Ljava/lang/String;)V", _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == "java/lang/RuntimeException" || mcfIsSubtypeOf objCls "java/lang/RuntimeException" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/algorithm/CellFrame", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == mcfCellFrameCls || mcfIsSubtypeOf objCls mcfCellFrameCls then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/algorithm/CellFrame", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == mcfCellFrameCls || mcfIsSubtypeOf objCls mcfCellFrameCls then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/algorithm/CellFrame$L4", "<init>", "(IJJ)V",
      .i64 y0 :: .i64 x0 :: .i32 id :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/algorithm/CellFrame$L4" _) =>
      let jh' := st.jvmHeap.setFast addr
        (.instance mcfCellFrameL4Cls [("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/algorithm/CellFrame$Leaf", "<init>", "(JJJ)V",
      .i64 y0 :: .i64 x0 :: .i64 bits :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/algorithm/CellFrame$Leaf" _) =>
      let jh' := st.jvmHeap.setFast addr
        (.instance mcfCellFrameLeafCls [("y0", .i64 y0), ("x0", .i64 x0), ("bits", .i64 bits)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/algorithm/CellFrame$Node", "<init>", "(IJJI)V",
      .i32 fuel :: .i64 y0 :: .i64 x0 :: .i32 id :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/algorithm/CellFrame$Node" _) =>
      let jh' := st.jvmHeap.setFast addr
        (.instance mcfCellFrameNodeCls
          [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/model/PruneThresholds", "<init>", "(JJ)V",
      .i64 ol :: .i64 om :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/PruneThresholds" _) =>
      let jh' := st.jvmHeap.setFast addr
        (.instance mcfPruneThresholdsCls [("oldestLeafToKeep", .i64 ol), ("oldestMacroToKeep", .i64 om)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == mcfMacroCellCls || mcfIsSubtypeOf objCls mcfMacroCellCls then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == mcfMacroCellCls || mcfIsSubtypeOf objCls mcfMacroCellCls then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode", "<init>",
      "(ILcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)V",
      .heapRef se :: .heapRef sw :: .heapRef ne :: .heapRef nw :: .i32 h :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr,
        mcfMacroLevel? st.jvmHeap nw, mcfMacroLevel? st.jvmHeap ne,
        mcfMacroLevel? st.jvmHeap sw, mcfMacroLevel? st.jvmHeap se,
        mcfMacroSize? st.jvmHeap nw, mcfMacroSize? st.jvmHeap ne,
        mcfMacroSize? st.jvmHeap sw, mcfMacroSize? st.jvmHeap se with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$CellNode" _),
        some lNw, some lNe, some lSw, some lSe, some sNw, some sNe, some sSw, some sSe =>
      if lNw == lNe && lNe == lSw && lSw == lSe then
        let jh' := st.jvmHeap.setFast addr
          (mcfCellNodeObj h (lNw + 1) nw ne sw se (sNw + sNe + sSw + sSe))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      else .inr none
    | _, _, _, _, _, _, _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" _) =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" _) =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "<init>", "(IJJJJ)V",
      .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: .i32 h :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$Level4Node" _) =>
      let sz := (mcfBitCount64 nw).toUInt64 + (mcfBitCount64 ne).toUInt64 +
        (mcfBitCount64 sw).toUInt64 + (mcfBitCount64 se).toUInt64
      let jh' := st.jvmHeap.setFast addr (mcfLevel4NodeObj h nw ne sw se sz)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion" _) =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion" _) =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | _, _, _, _ => .inr none

private def mcfStepInvokeStatic (st : McfState) (cls method desc : String) :
    Option McfState ⊕ Option McfVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Long", "bitCount", "(J)I", .i64 w :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (mcfBitCount64 w) :: rest })
  | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;",
      .i64 p :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset p) :: rest })
  | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", .i64 p :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (mcfIntOffsetX p) :: rest })
  | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", .i64 p :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (mcfIntOffsetY p) :: rest })
  | "com/alexvanyo/composelife/geometry/IntOffset_jbKt", "IntOffset", "(II)J",
      .i32 y :: .i32 x :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 (mcfPackIntOffset x y) :: rest })
  | "kotlin/ULongArray", "get-s-VKNKU", "([JI)J", idxVal :: .heapRef arrAddr :: rest =>
    match st.jvmHeap.get? arrAddr, idxVal.asI32? with
    | some (.longArray elems), some idx =>
      if idx.toBitVec.slt 0#32 then .inr none
      else match elems[idx.toNat]? with
        | some v => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | none => .inr none
    | _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCellKt", "getMaskArray", "()[J", rest =>
    match st.jvmHeap.getStatic? mcfMacroCellKtCls "maskArray" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCellKt", "getIntOffsetList", "()Ljava/util/List;", rest =>
    match st.jvmHeap.getStatic? mcfMacroCellKtCls "intOffsetList" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCellKt", "withCell",
      "(Lcom/alexvanyo/composelife/model/MacroCell;IIZ)Lcom/alexvanyo/composelife/model/MacroCell;",
      aliveVal :: .i32 y :: .i32 x :: .heapRef m :: rest =>
    match aliveVal.asI32? with
    | some b => .inl (some { st with pc := st.pc + 1, stack := .heapRef (st.heap.withCellFn m x y (b != 0)) :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCellKt", "contains",
      "(Lcom/alexvanyo/composelife/model/MacroCell;II)Z",
      .i32 y :: .i32 x :: .heapRef m :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.containsFn m x y then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellKt", "createEmptyMacroCell",
      "(I)Lcom/alexvanyo/composelife/model/MacroCell;", .i32 lvl :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .heapRef (st.heap.createEmptyFn lvl) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_centeredSubSubnodeSizeFast",
      "(Lcom/alexvanyo/composelife/model/MacroCell;)J", .heapRef m :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.centeredSubSubnodeSizeFn m) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_CellNode_cellEquals",
      "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Z",
      .heapRef b :: .heapRef a :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.cellNodeEqualsFn a b then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_Level4Node_cellEquals",
      "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Z",
      .heapRef b :: .heapRef a :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.level4EqualsFn a b then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_leafContains-fMEO4hA",
      "(JII)Z", .i32 y :: .i32 x :: .i64 leaf :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.leafContainsFn leaf x y then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_macroCellContains",
      "(Lcom/alexvanyo/composelife/model/MacroCell;II)Z",
      .i32 y :: .i32 x :: .heapRef m :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.macroCellContainsFn m x y then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_macroCellWithCell",
      "(Lcom/alexvanyo/composelife/model/MacroCell;IIZ)Lcom/alexvanyo/composelife/model/MacroCell;",
      aliveVal :: .i32 y :: .i32 x :: .heapRef m :: rest =>
    match aliveVal.asI32? with
    | some b =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef (st.heap.macroCellWithCellFn m x y (b != 0)) :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_makeCellNode",
      "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell;",
      .heapRef se :: .heapRef sw :: .heapRef ne :: .heapRef nw :: rest =>
    match mcfAllocCellNode? st.jvmHeap st.heap nw ne sw se with
    | some (addr, jh') => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | none => .inr none
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_makeLevel4Node-2jIhpxI",
      "(JJJJ)Lcom/alexvanyo/composelife/model/MacroCell;",
      .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: rest =>
    let (addr, jh') := mcfAllocLevel4 st.jvmHeap st.heap nw ne sw se
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "getEMPTY_LEVEL_4",
      "()Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .heapRef st.heap.emptyLevel4Addr :: rest })
  | "com/alexvanyo/composelife/model/MacroCellLeanKt", "getEMPTY_NODES",
      "()[Lcom/alexvanyo/composelife/model/MacroCell;", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .heapRef st.heap.emptyNodesArrAddr :: rest })
  | _, _, _, _ => .inr none

/-- JVM hooks for all 103 `MacroCell`, `MacroCellKt`, `CellFrame`, and HashLife record programs. -/
def mcfHooks : Jvm.JvmHooks McfExt McfHeap where
  isSubtypeOf := mcfIsSubtypeOf
  checkInstanceOf cls v :=
    match v with
    | .ext (.boxedIntOffset _) => cls == "androidx/compose/ui/unit/IntOffset" || cls == "java/lang/Object"
    | .ext (.offsetSet _) => cls == "java/util/Set" || cls == "java/lang/Object"
    | .ext (.offsetIter _) => cls == "java/util/Iterator" || cls == "java/lang/Object"
    | .str _ => bridgeStdIsSubtypeOf "java/lang/String" cls
    | _ => false
  checkCast cls v :=
    match v with
    | .null => some .null
    | .ext (.boxedIntOffset _) =>
      if cls == "androidx/compose/ui/unit/IntOffset" || cls == "java/lang/Object" then some v else none
    | .ext (.offsetSet _) =>
      if cls == "java/util/Set" || cls == "java/lang/Object" then some v else none
    | .ext (.offsetIter _) =>
      if cls == "java/util/Iterator" || cls == "java/lang/Object" then some v else none
    | .str _ => if bridgeStdIsSubtypeOf "java/lang/String" cls then some v else none
    | _ => none
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic st cls field _ := st.jvmHeap.getStatic? cls field
  stepInvokeVirtual := mcfStepInvokeVirtual
  stepInvokeInterface := mcfStepInvokeInterface
  stepInvokeSpecial := mcfStepInvokeSpecial
  stepInvokeStatic := mcfStepInvokeStatic

-- =========================================================================
-- Part 2: Small Bitvector and Stepping Helper Lemmas
-- =========================================================================

private theorem mcf_u32_toNat_lt_256_signExtend (v : UInt32) (hlt : v.toNat < 256) :
    UInt64.ofBitVec (v.toBitVec.signExtend 64) = v.toUInt64 := by
  cases v with | ofBitVec vb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change (vb.signExtend 64)[i] = (vb.setWidth 64)[i]
  simp only [BitVec.getElem_signExtend, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [h32, ↓reduceDIte]
    rw [BitVec.msb_eq_getLsbD_last]
    have h1 : vb.getLsbD (32 - 1) = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (by have : vb.toNat < 256 := hlt; omega)
    have h2 : vb.getLsbD i = false := by
      rw [BitVec.getLsbD]
      have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (by have : vb.toNat < 256 := hlt; omega)
    rw [h1, h2]

private theorem mcfBitCount64_lt_256 (w : UInt64) : (mcfBitCount64 w).toNat < 256 := by
  unfold mcfBitCount64 Jvm.longBitCount
  dsimp only
  have hand : ∀ a : UInt64, ((a &&& (0x7F : UInt64)).toUInt32).toNat < 256 := by
    intro a
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and]
    have hle : a.toNat &&& (0x7F : UInt64).toNat ≤ (0x7F : UInt64).toNat := Nat.and_le_right
    have h7f : (0x7F : UInt64).toNat = 127 := rfl
    omega
  exact hand _

private theorem mcfBitCount64_signExtend (w : UInt64) :
    UInt64.ofBitVec ((mcfBitCount64 w).toBitVec.signExtend 64) = (mcfBitCount64 w).toUInt64 :=
  mcf_u32_toNat_lt_256_signExtend (mcfBitCount64 w) (mcfBitCount64_lt_256 w)

private theorem mcf_u32_toInt_of_lt (x : UInt32) (h : x.toNat < 2 ^ 31) :
    x.toBitVec.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · rename_i hge
    have : x.toBitVec.toNat = x.toNat := rfl
    omega

private theorem mcf_u32_slt_zero_of_lt (x : UInt32) (h : x.toNat < 2 ^ 31) :
    x.toBitVec.slt (0 : UInt32).toBitVec = false := by
  rw [BitVec.slt_eq_decide, mcf_u32_toInt_of_lt x h]
  simp

private theorem mcf_u32_slt_of_lt (a b : UInt32) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    a.toBitVec.slt b.toBitVec = decide (a.toNat < b.toNat) := by
  rw [BitVec.slt_eq_decide, mcf_u32_toInt_of_lt a ha, mcf_u32_toInt_of_lt b hb]
  simp

private theorem mcf_u32_sle_of_lt (a b : UInt32) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    a.toBitVec.sle b.toBitVec = decide (a.toNat ≤ b.toNat) := by
  rw [BitVec.sle_eq_decide, mcf_u32_toInt_of_lt a ha, mcf_u32_toInt_of_lt b hb]
  simp

private theorem mcf_u32_mul8_add_lt64 (x y : UInt32) (hx : x.toNat < 8) (hy : y.toNat < 8) :
    (y * 8 + x).toNat = y.toNat * 8 + x.toNat ∧ (y * 8 + x).toNat < 64 := by
  have hm : (y * 8).toNat = y.toNat * 8 := by
    have : (y * 8).toNat = (y.toNat * 8) % 2 ^ 32 := by simp [UInt32.toNat_mul]
    omega
  have ha : (y * 8 + x).toNat = ((y * 8).toNat + x.toNat) % 2 ^ 32 := by
    simp [UInt32.toNat_add]
  omega

private theorem mcf_coerceIn_eq (v : UInt32) (hv : v.toNat ≤ 32) :
    Jvm.coerceInI32 v 0 32 = v := by
  unfold Jvm.coerceInI32
  have h1 : v.toBitVec.slt 0#32 = false := mcf_u32_slt_zero_of_lt v (by omega)
  have h2 : (32#32).slt v.toBitVec = false := by
    change (32 : UInt32).toBitVec.slt v.toBitVec = false
    rw [mcf_u32_slt_of_lt 32 v (by decide) (by omega)]
    exact decide_eq_false (by change ¬(32 < v.toNat); omega)
  simp [h1, h2]

private theorem mcf_and31_toNat (lvl : UInt32) (hl : lvl.toNat < 31) :
    (lvl &&& 31).toNat = lvl.toNat := by
  have h1 : (lvl &&& 31).toNat = lvl.toNat &&& 31 := rfl
  rw [h1]
  have h31 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  rw [h31, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mcf_shl1_toNat (lvl : UInt32) (hl : lvl.toNat < 31) :
    ((1 : UInt32) <<< (lvl &&& 31)).toNat = 2 ^ lvl.toNat := by
  have hm : (lvl &&& 31).toNat = lvl.toNat := mcf_and31_toNat lvl hl
  have h1 : ((1 : UInt32) <<< (lvl &&& 31)).toNat = (1 <<< ((lvl &&& 31).toNat % 32)) % 2 ^ 32 := by
    simp [UInt32.toNat_shiftLeft]
  rw [h1, hm, Nat.mod_eq_of_lt (show lvl.toNat < 32 by omega), Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (show lvl.toNat < 32 by omega))

private theorem mcf_shl1_lt_2p31 (lvl : UInt32) (hl : lvl.toNat < 31) :
    ((1 : UInt32) <<< (lvl &&& 31)).toNat < 2 ^ 31 := by
  rw [mcf_shl1_toNat lvl hl]
  exact Nat.pow_lt_pow_right (by omega) hl

private theorem mcf_resFast_step_nb {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {instr : Jvm.JvmInstr} {stk stk' : List McfVal} {locs locs' : Nat → McfVal}
    {jh jh' : Jvm.JvmHeap McfExt} {hp hp' : McfHeap}
    (hnbr : Jvm.isBranchInstr instr = false)
    (hnfus : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr mcfHooks instr ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch mcfHooks f prog pc instr rest ⟨pc, stk, locs, jh, hp⟩ hnbr hnfus, hstep]
  simp only [↓reduceIte]

private theorem mcf_resFast_if_icmpgt_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hlt : b.toBitVec.slt a.toBitVec = false) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmpgt target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmpgt target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [hlt]; rfl

private theorem mcf_resFast_if_icmpge_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hsle : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmpge target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmpge target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [hsle]; rfl

private theorem mcf_resFast_if_icmpge_taken {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hsle : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmpge target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmpge target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [hsle]; rfl

private theorem mcf_resFast_if_icmplt_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hslt : a.toBitVec.slt b.toBitVec = false) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmplt target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmplt target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [hslt]; rfl

private theorem mcf_resFast_if_icmpne_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap} :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmpne target :: rest)
      ⟨pc, .i32 a :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmpne target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [beq_self_eq_true]; rfl

private theorem mcf_resFast_if_icmpne_taken {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hne : (a == b) = false) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmpne target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmpne target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [hne]; rfl

private theorem mcf_resFast_if_icmpeq_taken {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap} :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_icmpeq target :: rest)
      ⟨pc, .i32 a :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_icmpeq target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, Jvm.isBranchInstr]
  rw [beq_self_eq_true]; rfl

private theorem mcf_resFast_if_acmpne_fallthrough {f pc target a : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap} :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_acmpne target :: rest)
      ⟨pc, .heapRef a :: .heapRef a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_acmpne target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.refEq?, Jvm.isBranchInstr]
  rw [beq_self_eq_true]; rfl

private theorem mcf_resFast_if_acmpne_taken {f pc target a b : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hDiff : a ≠ b) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.if_acmpne target :: rest)
      ⟨pc, .heapRef b :: .heapRef a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.if_acmpne target) rest _ rfl]
  have hbeq : (a == b) = false := beq_false_of_ne hDiff
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.refEq?, Jvm.isBranchInstr]
  rw [hbeq]; rfl

private theorem mcf_resFast_ifne_lcmp_eq {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a : UInt64} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap} :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.ifne target :: rest)
      ⟨pc, .i32 (if a == a then 0 else if a.toBitVec.slt a.toBitVec then 4294967295 else 1) :: stk,
        locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.ifne target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, mcfHooks, Jvm.JvmVal.asI32?,
    Jvm.isBranchInstr, Option.map_some]
  rw [beq_self_eq_true]; rfl

private theorem mcf_resFast_ifne_taken {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {v : UInt32} {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap}
    (hne : (v == 0) = false) :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.ifne target :: rest)
      ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons mcfHooks f prog pc (.ifne target) rest _ rfl]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, mcfHooks, Jvm.JvmVal.asI32?,
    Jvm.isBranchInstr, Option.map_some]
  rw [hne]; rfl

private theorem mcf_resFast_ifeq_taken {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap} :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.ifeq target :: rest)
      ⟨pc, .i32 0 :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := rfl

private theorem mcf_resFast_ifeq_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List McfVal} {locs : Nat → McfVal}
    {jh : Jvm.JvmHeap McfExt} {hp : McfHeap} :
    Jvm.runJvmResFast mcfHooks (f + 1) prog pc (.ifeq target :: rest)
      ⟨pc, .i32 1 :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := rfl

-- =========================================================================
-- Part 3: CellFrame_* (3), CellFrame_L4_* (6), CellFrame_Leaf_* (6), CellFrame_Node_* (7)
-- =========================================================================

theorem cellFrame_init_res_equiv (hp : McfHeap) (statics : List (String × String × McfVal)) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_init_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameCls []], statics := statics }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfCellFrameCls []) := by
  jvm_prove

theorem cellFrame_init_1_res_equiv (hp : McfHeap) (statics : List (String × String × McfVal)) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .null)] hp
          { objects := #[.instance mcfCellFrameCls []], statics := statics }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfCellFrameCls []) := by
  jvm_prove

theorem cellFrame_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfCellFrameCls "$stable" = some (.i32 8) := by
  jvm_prove

theorem cellFrame_L4_init_res_equiv (id : UInt32) (x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 CellFrame_L4_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 id), (2, .i64 x0), (4, .i64 y0)] hp
          { objects := #[.instance mcfCellFrameL4Cls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfCellFrameL4Cls [("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]) := by
  jvm_prove

theorem cellFrame_L4_getId_res_equiv (id : UInt32) (x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_L4_getId_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameL4Cls
              [("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i32 id, endSt) := by
  jvm_prove

theorem cellFrame_L4_getX0_res_equiv (id : UInt32) (x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_L4_getX0_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameL4Cls
              [("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i64 x0, endSt) := by
  jvm_prove

theorem cellFrame_L4_getY0_res_equiv (id : UInt32) (x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_L4_getY0_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameL4Cls
              [("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i64 y0, endSt) := by
  jvm_prove

theorem cellFrame_L4_init_1_res_equiv (id : UInt32) (x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 CellFrame_L4_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 id), (2, .i64 x0), (4, .i64 y0), (6, .null)] hp
          { objects := #[.instance mcfCellFrameL4Cls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfCellFrameL4Cls [("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]) := by
  jvm_prove

theorem cellFrame_L4_clinit_res_equiv (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 5 CellFrame_L4_clinit_prog (initMcfState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_prove

theorem cellFrame_Leaf_init_res_equiv (bits x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 CellFrame_Leaf_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i64 bits), (3, .i64 x0), (5, .i64 y0)] hp
          { objects := #[.instance mcfCellFrameLeafCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfCellFrameLeafCls [("y0", .i64 y0), ("x0", .i64 x0), ("bits", .i64 bits)]) := by
  jvm_prove

theorem cellFrame_Leaf_getBits_res_equiv (bits x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Leaf_getBits_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameLeafCls
              [("y0", .i64 y0), ("x0", .i64 x0), ("bits", .i64 bits)]] }) =
        some (.i64 bits, endSt) := by
  jvm_prove

theorem cellFrame_Leaf_getX0_res_equiv (bits x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Leaf_getX0_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameLeafCls
              [("y0", .i64 y0), ("x0", .i64 x0), ("bits", .i64 bits)]] }) =
        some (.i64 x0, endSt) := by
  jvm_prove

theorem cellFrame_Leaf_getY0_res_equiv (bits x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Leaf_getY0_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameLeafCls
              [("y0", .i64 y0), ("x0", .i64 x0), ("bits", .i64 bits)]] }) =
        some (.i64 y0, endSt) := by
  jvm_prove

theorem cellFrame_Leaf_init_1_res_equiv (bits x0 y0 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 CellFrame_Leaf_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i64 bits), (3, .i64 x0), (5, .i64 y0), (7, .null)] hp
          { objects := #[.instance mcfCellFrameLeafCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfCellFrameLeafCls [("y0", .i64 y0), ("x0", .i64 x0), ("bits", .i64 bits)]) := by
  jvm_prove

theorem cellFrame_Leaf_clinit_res_equiv (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 5 CellFrame_Leaf_clinit_prog (initMcfState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_prove

theorem cellFrame_Node_init_res_equiv (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 CellFrame_Node_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 id), (2, .i64 x0), (4, .i64 y0), (6, .i32 fuel)] hp
          { objects := #[.instance mcfCellFrameNodeCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfCellFrameNodeCls
          [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]) := by
  jvm_prove

theorem cellFrame_Node_getId_res_equiv (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Node_getId_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameNodeCls
              [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i32 id, endSt) := by
  jvm_prove

theorem cellFrame_Node_getX0_res_equiv (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Node_getX0_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameNodeCls
              [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i64 x0, endSt) := by
  jvm_prove

theorem cellFrame_Node_getY0_res_equiv (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Node_getY0_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameNodeCls
              [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i64 y0, endSt) := by
  jvm_prove

theorem cellFrame_Node_getFuel_res_equiv (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 CellFrame_Node_getFuel_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfCellFrameNodeCls
              [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]] }) =
        some (.i32 fuel, endSt) := by
  jvm_prove

theorem cellFrame_Node_init_1_res_equiv (id : UInt32) (x0 y0 : UInt64) (fuel : UInt32) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 CellFrame_Node_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 id), (2, .i64 x0), (4, .i64 y0), (6, .i32 fuel), (7, .null)] hp
          { objects := #[.instance mcfCellFrameNodeCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfCellFrameNodeCls
          [("fuel", .i32 fuel), ("y0", .i64 y0), ("x0", .i64 x0), ("id", .i32 id)]) := by
  jvm_prove

theorem cellFrame_Node_clinit_res_equiv (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 5 CellFrame_Node_clinit_prog (initMcfState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_prove

-- =========================================================================
-- Part 4: FlatHashLifeArenaException_* (2)
-- =========================================================================

theorem flatHashLifeArenaException_init_res_equiv (msg : String) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 FlatHashLifeArenaException_init_prog
        (initMcfState [(0, .heapRef 0), (1, .str msg)] hp
          { objects := #[.instance mcfArenaExCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfArenaExCls []) := by
  jvm_prove

theorem flatHashLifeArenaException_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 FlatHashLifeArenaException_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfArenaExCls "$stable" = some (.i32 8) := by
  jvm_prove

-- =========================================================================
-- Part 5: HashLifeStepState_* (5), PruneThresholds_* (5),
--         StepBatchResult_* (4), StepPreparation_* (4), StepQuadrants_* (6)
-- =========================================================================

theorem hashLifeStepState_init_res_equiv (ox oy : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 HashLifeStepState_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 ox), (2, .i32 oy), (3, .heapRef mcAddr)] hp
          { objects := #[.instance mcfStepStateCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfStepStateCls
          [("macroCell", .heapRef mcAddr), ("offsetY", .i32 oy), ("offsetX", .i32 ox)]) := by
  jvm_prove

theorem hashLifeStepState_getOffsetX_res_equiv (ox oy : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 HashLifeStepState_getOffsetX_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepStateCls
              [("macroCell", .heapRef mcAddr), ("offsetY", .i32 oy), ("offsetX", .i32 ox)]] }) =
        some (.i32 ox, endSt) := by
  jvm_prove

theorem hashLifeStepState_getOffsetY_res_equiv (ox oy : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 HashLifeStepState_getOffsetY_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepStateCls
              [("macroCell", .heapRef mcAddr), ("offsetY", .i32 oy), ("offsetX", .i32 ox)]] }) =
        some (.i32 oy, endSt) := by
  jvm_prove

theorem hashLifeStepState_getMacroCell_res_equiv (ox oy : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 HashLifeStepState_getMacroCell_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepStateCls
              [("macroCell", .heapRef mcAddr), ("offsetY", .i32 oy), ("offsetX", .i32 ox)]] }) =
        some (.heapRef mcAddr, endSt) := by
  jvm_prove

theorem hashLifeStepState_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 HashLifeStepState_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfStepStateCls "$stable" = some (.i32 8) := by
  jvm_prove

theorem pruneThresholds_init_res_equiv (om ol : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 PruneThresholds_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i64 om), (3, .i64 ol)] hp
          { objects := #[.instance mcfPruneThresholdsCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfPruneThresholdsCls
          [("oldestLeafToKeep", .i64 ol), ("oldestMacroToKeep", .i64 om)]) := by
  jvm_prove

theorem pruneThresholds_getOldestMacroToKeep_res_equiv (om ol : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 PruneThresholds_getOldestMacroToKeep_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfPruneThresholdsCls
              [("oldestLeafToKeep", .i64 ol), ("oldestMacroToKeep", .i64 om)]] }) =
        some (.i64 om, endSt) := by
  jvm_prove

theorem pruneThresholds_getOldestLeafToKeep_res_equiv (om ol : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 PruneThresholds_getOldestLeafToKeep_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfPruneThresholdsCls
              [("oldestLeafToKeep", .i64 ol), ("oldestMacroToKeep", .i64 om)]] }) =
        some (.i64 ol, endSt) := by
  jvm_prove

theorem pruneThresholds_init_1_res_equiv (om ol : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 PruneThresholds_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i64 om), (3, .i64 ol), (5, .null)] hp
          { objects := #[.instance mcfPruneThresholdsCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfPruneThresholdsCls
          [("oldestLeafToKeep", .i64 ol), ("oldestMacroToKeep", .i64 om)]) := by
  jvm_prove

theorem pruneThresholds_clinit_res_equiv (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 5 PruneThresholds_clinit_prog (initMcfState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_prove

theorem stepBatchResult_init_res_equiv (fsAddr thAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 StepBatchResult_init_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef fsAddr), (2, .heapRef thAddr)] hp
          { objects := #[.instance mcfStepBatchResultCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfStepBatchResultCls
          [("thresholds", .heapRef thAddr), ("finalState", .heapRef fsAddr)]) := by
  jvm_prove

theorem stepBatchResult_getFinalState_res_equiv (fsAddr thAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepBatchResult_getFinalState_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepBatchResultCls
              [("thresholds", .heapRef thAddr), ("finalState", .heapRef fsAddr)]] }) =
        some (.heapRef fsAddr, endSt) := by
  jvm_prove

theorem stepBatchResult_getThresholds_res_equiv (fsAddr thAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepBatchResult_getThresholds_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepBatchResultCls
              [("thresholds", .heapRef thAddr), ("finalState", .heapRef fsAddr)]] }) =
        some (.heapRef thAddr, endSt) := by
  jvm_prove

theorem stepBatchResult_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepBatchResult_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfStepBatchResultCls "$stable" = some (.i32 8) := by
  jvm_prove

theorem stepPreparation_init_res_equiv (delta : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 StepPreparation_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 delta), (2, .heapRef mcAddr)] hp
          { objects := #[.instance mcfStepPreparationCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfStepPreparationCls
          [("macroCell", .heapRef mcAddr), ("offsetDelta", .i32 delta)]) := by
  jvm_prove

theorem stepPreparation_getOffsetDelta_res_equiv (delta : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepPreparation_getOffsetDelta_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepPreparationCls
              [("macroCell", .heapRef mcAddr), ("offsetDelta", .i32 delta)]] }) =
        some (.i32 delta, endSt) := by
  jvm_prove

theorem stepPreparation_getMacroCell_res_equiv (delta : UInt32) (mcAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepPreparation_getMacroCell_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepPreparationCls
              [("macroCell", .heapRef mcAddr), ("offsetDelta", .i32 delta)]] }) =
        some (.heapRef mcAddr, endSt) := by
  jvm_prove

theorem stepPreparation_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepPreparation_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfStepPreparationCls "$stable" = some (.i32 8) := by
  jvm_prove

theorem stepQuadrants_init_res_equiv (nw ne sw se : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 35 StepQuadrants_init_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef nw), (2, .heapRef ne),
            (3, .heapRef sw), (4, .heapRef se)] hp
          { objects := #[.instance mcfStepQuadrantsCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance mcfStepQuadrantsCls
          [("se", .heapRef se), ("sw", .heapRef sw), ("ne", .heapRef ne), ("nw", .heapRef nw)]) := by
  jvm_prove

theorem stepQuadrants_getNw_res_equiv (nw ne sw se : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepQuadrants_getNw_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepQuadrantsCls
              [("se", .heapRef se), ("sw", .heapRef sw), ("ne", .heapRef ne), ("nw", .heapRef nw)]] }) =
        some (.heapRef nw, endSt) := by
  jvm_prove

theorem stepQuadrants_getNe_res_equiv (nw ne sw se : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepQuadrants_getNe_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepQuadrantsCls
              [("se", .heapRef se), ("sw", .heapRef sw), ("ne", .heapRef ne), ("nw", .heapRef nw)]] }) =
        some (.heapRef ne, endSt) := by
  jvm_prove

theorem stepQuadrants_getSw_res_equiv (nw ne sw se : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepQuadrants_getSw_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepQuadrantsCls
              [("se", .heapRef se), ("sw", .heapRef sw), ("ne", .heapRef ne), ("nw", .heapRef nw)]] }) =
        some (.heapRef sw, endSt) := by
  jvm_prove

theorem stepQuadrants_getSe_res_equiv (nw ne sw se : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 StepQuadrants_getSe_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[.instance mcfStepQuadrantsCls
              [("se", .heapRef se), ("sw", .heapRef sw), ("ne", .heapRef ne), ("nw", .heapRef nw)]] }) =
        some (.heapRef se, endSt) := by
  jvm_prove

theorem stepQuadrants_clinit_res_equiv (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 5 StepQuadrants_clinit_prog (initMcfState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_prove

-- =========================================================================
-- Part 6: MacroCell_* (6)
-- =========================================================================

theorem macroCell_init_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_init_prog
        (initMcfState [(0, .heapRef 0)] hp { objects := #[.instance mcfMacroCellCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfMacroCellCls []) := by
  jvm_prove

theorem macroCell_centeredSubSubnodeSize_res_equiv (mcAddr : Nat) (hp : McfHeap)
    (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_centeredSubSubnodeSize_prog
        (initMcfState [(0, .heapRef mcAddr)] hp jh) =
        some (.i64 (hp.centeredSubSubnodeSizeFn mcAddr), endSt) := by
  jvm_prove

theorem macroCell_cellHashCode_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_cellHashCode_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i32 h, endSt) := by
  jvm_prove

theorem macroCell_hashCode_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_hashCode_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i32 h, endSt) := by
  jvm_prove

theorem macroCell_init_1_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .null)] hp { objects := #[.instance mcfMacroCellCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfMacroCellCls []) := by
  jvm_prove

theorem macroCell_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfMacroCellCls "$stable" = some (.i32 8) := by
  jvm_prove

-- =========================================================================
-- Part 7: MacroCell_CellNode_* (11) & MacroCell_CellNode_Companion_* (3)
-- =========================================================================

theorem macroCell_CellNode_init_res_equiv
    (h lvl : UInt32) (sNw sNe sSw sSe : UInt64)
    (h1 h2 h3 h4 : UInt32) (c1 c2 c3 c4 : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 140 MacroCell_CellNode_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 h), (2, .heapRef 1),
            (3, .heapRef 2), (4, .heapRef 3), (5, .heapRef 4)] hp
          { objects := #[
              .instance mcfCellNodeCls [],
              mcfCellNodeObj h1 lvl c1 c1 c1 c1 sNw,
              mcfCellNodeObj h2 lvl c2 c2 c2 c2 sNe,
              mcfCellNodeObj h3 lvl c3 c3 c3 c3 sSw,
              mcfCellNodeObj h4 lvl c4 c4 c4 c4 sSe] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (mcfCellNodeObj h (lvl + 1) 1 2 3 4 (sNw + sNe + sSw + sSe)) := by
  apply Jvm.runJvmRes_exists_of_proj mcfHooks _ _ _ _ (fun st => st.jvmHeap.get? 0) _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step

theorem macroCell_CellNode_getHash_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_getHash_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i32 h, endSt) := by
  jvm_prove

theorem macroCell_CellNode_getNw_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_getNw_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.heapRef nw, endSt) := by
  jvm_prove

theorem macroCell_CellNode_getNe_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_getNe_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.heapRef ne, endSt) := by
  jvm_prove

theorem macroCell_CellNode_getSw_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_getSw_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.heapRef sw, endSt) := by
  jvm_prove

theorem macroCell_CellNode_getSe_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_getSe_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.heapRef se, endSt) := by
  jvm_prove

theorem macroCell_CellNode_level_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_level_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i32 lvl, endSt) := by
  jvm_prove

theorem macroCell_CellNode_size_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_size_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i64 sz, endSt) := by
  jvm_prove

theorem macroCell_CellNode_equals_self_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_CellNode_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem macroCell_CellNode_equals_nonCellNode_res_equiv (h lvl : UInt32) (nw ne sw se : Nat)
    (sz : UInt64) (h2 : UInt32) (q1 q2 q3 q4 sz2 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_CellNode_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz, mcfLevel4NodeObj h2 q1 q2 q3 q4 sz2] }) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem macroCell_CellNode_equals_sameChildren_res_equiv (h lvl : UInt32) (nw ne sw se : Nat)
    (sz1 sz2 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 80 MacroCell_CellNode_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz1, mcfCellNodeObj h lvl nw ne sw se sz2] }) =
        some (.i32 1, endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_if_acmpne_fallthrough]
  jvm_auto_step
  rw [mcf_resFast_if_acmpne_fallthrough]
  jvm_auto_step
  rw [mcf_resFast_if_acmpne_fallthrough]
  jvm_auto_step
  rw [mcf_resFast_if_acmpne_fallthrough]
  jvm_auto_step

theorem macroCell_CellNode_equals_fallback_res_equiv (h lvl : UInt32) (nw1 nw2 ne sw se : Nat)
    (hDiff : nw1 ≠ nw2) (sz1 sz2 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 80 MacroCell_CellNode_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mcfCellNodeObj h lvl nw1 ne sw se sz1, mcfCellNodeObj h lvl nw2 ne sw se sz2] }) =
        some (.i32 (if hp.cellNodeEqualsFn 0 1 then 1 else 0), endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_if_acmpne_taken hDiff]
  jvm_auto_step

theorem macroCell_CellNode_init_1_res_equiv
    (h lvl : UInt32) (sNw sNe sSw sSe : UInt64)
    (h1 h2 h3 h4 : UInt32) (c1 c2 c3 c4 : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_CellNode_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 h), (2, .heapRef 1),
            (3, .heapRef 2), (4, .heapRef 3), (5, .heapRef 4), (6, .null)] hp
          { objects := #[
              .instance mcfCellNodeCls [],
              mcfCellNodeObj h1 lvl c1 c1 c1 c1 sNw,
              mcfCellNodeObj h2 lvl c2 c2 c2 c2 sNe,
              mcfCellNodeObj h3 lvl c3 c3 c3 c3 sSw,
              mcfCellNodeObj h4 lvl c4 c4 c4 c4 sSe] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (mcfCellNodeObj h (lvl + 1) 1 2 3 4 (sNw + sNe + sSw + sSe)) := by
  apply Jvm.runJvmRes_exists_of_proj mcfHooks _ _ _ _ (fun st => st.jvmHeap.get? 0) _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  let locs0 : Nat → McfVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.i32 h)) 2 (.heapRef 1)) 3 (.heapRef 2))
      4 (.heapRef 3)) 5 (.heapRef 4)) 6 .null
  let jh0 : Jvm.JvmHeap McfExt :=
    { objects := #[
        .instance mcfCellNodeCls [],
        mcfCellNodeObj h1 lvl c1 c1 c1 c1 sNw,
        mcfCellNodeObj h2 lvl c2 c2 c2 c2 sNe,
        mcfCellNodeObj h3 lvl c3 c3 c3 c3 sSw,
        mcfCellNodeObj h4 lvl c4 c4 c4 c4 sSe] }
  let jh1 : Jvm.JvmHeap McfExt :=
    jh0.setFast 0 (mcfCellNodeObj h (lvl + 1) 1 2 3 4 (sNw + sNe + sSw + sSe))
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 6) MacroCell_CellNode_init_1_prog 0 MacroCell_CellNode_init_1_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCell_CellNode_init_1_prog 6 (MacroCell_CellNode_init_1_prog.drop 6)
        ⟨6, [.heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .i32 h, .heapRef 0], locs0, jh0, hp⟩ := fun _ => rfl
  rw [hc0 14]
  have h6 : MacroCell_CellNode_init_1_prog.drop 6 =
      [.invokespecial "com/alexvanyo/composelife/model/MacroCell$CellNode" "<init>"
        "(ILcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)V",
       .vreturn] := rfl
  rw [h6]
  have hstep :
      Jvm.stepInstr mcfHooks
        (.invokespecial "com/alexvanyo/composelife/model/MacroCell$CellNode" "<init>"
          "(ILcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)V")
        ⟨6, [.heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1, .i32 h, .heapRef 0], locs0, jh0, hp⟩ =
      Sum.inl (some ⟨7, [], locs0, jh1, hp⟩) := by
    change (if ((lvl == lvl) && (lvl == lvl) && (lvl == lvl)) = true then
      Sum.inl (some (Jvm.JvmState.mk 7 [] locs0 jh1 hp)) else Sum.inr none) =
      Sum.inl (some (Jvm.JvmState.mk 7 [] locs0 jh1 hp))
    simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [mcf_resFast_step_nb rfl (by simp) hstep]
  rfl

theorem macroCell_CellNode_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCell_CellNode_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfCellNodeCls "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfCellNodeCompCls []) := by
  jvm_prove

theorem macroCell_CellNode_Companion_init_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_Companion_init_prog
        (initMcfState [(0, .heapRef 0)] hp { objects := #[.instance mcfCellNodeCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem macroCell_CellNode_Companion_invoke_res_equiv
    (lvl : UInt32) (sNw sNe sSw sSe : UInt64)
    (h1 h2 h3 h4 : UInt32) (c1 c2 c3 c4 : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 35 MacroCell_CellNode_Companion_invoke_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2),
            (3, .heapRef 3), (4, .heapRef 4)] hp
          { objects := #[
              .instance mcfCellNodeCompCls [],
              mcfCellNodeObj h1 lvl c1 c1 c1 c1 sNw,
              mcfCellNodeObj h2 lvl c2 c2 c2 c2 sNe,
              mcfCellNodeObj h3 lvl c3 c3 c3 c3 sSw,
              mcfCellNodeObj h4 lvl c4 c4 c4 c4 sSe] }) =
        some (.heapRef 5, endSt) ∧
      endSt.jvmHeap.get? 5 =
        some (mcfCellNodeObj (hp.makeCellNodeHashFn 1 2 3 4) (lvl + 1) 1 2 3 4 (sNw + sNe + sSw + sSe)) := by
  apply Jvm.runJvmRes_exists_of_proj mcfHooks _ _ _ _ (fun st => st.jvmHeap.get? 5) _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  let locs0 : Nat → McfVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0)
      0 (.heapRef 0)) 1 (.heapRef 1)) 2 (.heapRef 2)) 3 (.heapRef 3)) 4 (.heapRef 4)
  let jh0 : Jvm.JvmHeap McfExt :=
    { objects := #[
        .instance mcfCellNodeCompCls [],
        mcfCellNodeObj h1 lvl c1 c1 c1 c1 sNw,
        mcfCellNodeObj h2 lvl c2 c2 c2 c2 sNe,
        mcfCellNodeObj h3 lvl c3 c3 c3 c3 sSw,
        mcfCellNodeObj h4 lvl c4 c4 c4 c4 sSe] }
  let jh1 : Jvm.JvmHeap McfExt :=
    (jh0.allocFast (mcfCellNodeObj (hp.makeCellNodeHashFn 1 2 3 4) (lvl + 1) 1 2 3 4 (sNw + sNe + sSw + sSe))).2
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 16) MacroCell_CellNode_Companion_invoke_prog 0 MacroCell_CellNode_Companion_invoke_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCell_CellNode_Companion_invoke_prog 16
        (MacroCell_CellNode_Companion_invoke_prog.drop 16)
        ⟨16, [.heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1], locs0, jh0, hp⟩ := fun _ => rfl
  rw [hc0 19]
  have h16 : MacroCell_CellNode_Companion_invoke_prog.drop 16 =
      .invokestatic "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_makeCellNode"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell;" ::
      MacroCell_CellNode_Companion_invoke_prog.drop 17 := rfl
  rw [h16]
  have hstep :
      Jvm.stepInstr mcfHooks
        (.invokestatic "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_makeCellNode"
          "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell;")
        ⟨16, [.heapRef 4, .heapRef 3, .heapRef 2, .heapRef 1], locs0, jh0, hp⟩ =
      Sum.inl (some ⟨17, [.heapRef 5], locs0, jh1, hp⟩) := by
    change (match (if ((lvl == lvl) && (lvl == lvl) && (lvl == lvl)) = true then
      some (5, jh1) else none) with
      | some (addr, jh') => Sum.inl (some (Jvm.JvmState.mk 17 [.heapRef addr] locs0 jh' hp))
      | none => Sum.inr none) = Sum.inl (some (Jvm.JvmState.mk 17 [.heapRef 5] locs0 jh1 hp))
    simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [mcf_resFast_step_nb rfl (by simp) hstep]
  rfl

theorem macroCell_CellNode_Companion_init_1_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_CellNode_Companion_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .null)] hp
          { objects := #[.instance mcfCellNodeCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

-- =========================================================================
-- Part 8: MacroCell_Level4Node_* (11) & MacroCell_Level4Node_Companion_* (3)
-- =========================================================================

theorem macroCell_Level4Node_init_res_equiv (h : UInt32) (nw ne sw se : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 70 MacroCell_Level4Node_init_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 h), (2, .i64 nw), (4, .i64 ne),
            (6, .i64 sw), (8, .i64 se)] hp
          { objects := #[.instance mcfLevel4NodeCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (mcfLevel4NodeObj h nw ne sw se
          ((mcfBitCount64 nw).toUInt64 + (mcfBitCount64 ne).toUInt64 +
           (mcfBitCount64 sw).toUInt64 + (mcfBitCount64 se).toUInt64)) := by
  have hbase :
      ∃ endSt,
        Jvm.runJvmRes mcfHooks 70 MacroCell_Level4Node_init_prog
          (initMcfState [(0, .heapRef 0), (1, .i32 h), (2, .i64 nw), (4, .i64 ne),
              (6, .i64 sw), (8, .i64 se)] hp
            { objects := #[.instance mcfLevel4NodeCls []] }) =
          some (.unit, endSt) ∧
        endSt.jvmHeap.get? 0 =
          some (mcfLevel4NodeObj h nw ne sw se
            (UInt64.ofBitVec ((mcfBitCount64 nw).toBitVec.signExtend 64) +
             UInt64.ofBitVec ((mcfBitCount64 ne).toBitVec.signExtend 64) +
             UInt64.ofBitVec ((mcfBitCount64 sw).toBitVec.signExtend 64) +
             UInt64.ofBitVec ((mcfBitCount64 se).toBitVec.signExtend 64))) := by
    jvm_prove
  rcases hbase with ⟨endSt, hrun, hget⟩
  rw [mcfBitCount64_signExtend nw, mcfBitCount64_signExtend ne,
      mcfBitCount64_signExtend sw, mcfBitCount64_signExtend se] at hget
  exact ⟨endSt, hrun, hget⟩

theorem macroCell_Level4Node_getHash_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_getHash_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i32 h, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_getNw_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_getNw_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i64 nw, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_getNe_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_getNe_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i64 ne, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_getSw_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_getSw_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i64 sw, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_getSe_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_getSe_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i64 se, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_level_res_equiv (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_level_prog
        (initMcfState [(0, .heapRef 0)] hp jh) =
        some (.i32 4, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_size_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_size_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i64 sz, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_equals_self_res_equiv (h : UInt32) (nw ne sw se sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_Level4Node_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 0)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_equals_nonLevel4_res_equiv (h : UInt32) (nw ne sw se sz : UInt64)
    (h2 lvl2 : UInt32) (c1 c2 c3 c4 : Nat) (sz2 : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_Level4Node_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz, mcfCellNodeObj h2 lvl2 c1 c2 c3 c4 sz2] }) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_equals_sameLeaves_res_equiv (h : UInt32) (nw ne sw se sz1 sz2 : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 70 MacroCell_Level4Node_equals_prog
        (initMcfState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz1, mcfLevel4NodeObj h nw ne sw se sz2] }) =
        some (.i32 1, endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  jvm_auto_step
  rw [mcf_resFast_if_icmpeq_taken]
  jvm_auto_step
  rw [mcf_resFast_ifne_lcmp_eq]
  jvm_auto_step
  rw [mcf_resFast_ifne_lcmp_eq]
  jvm_auto_step
  rw [mcf_resFast_ifne_lcmp_eq]
  jvm_auto_step
  rw [mcf_resFast_ifne_lcmp_eq]
  jvm_auto_step

theorem macroCell_Level4Node_init_1_res_equiv (h : UInt32) (nw ne sw se : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_Level4Node_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 h), (2, .i64 nw), (4, .i64 ne),
            (6, .i64 sw), (8, .i64 se), (10, .null)] hp
          { objects := #[.instance mcfLevel4NodeCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (mcfLevel4NodeObj h nw ne sw se
          ((mcfBitCount64 nw).toUInt64 + (mcfBitCount64 ne).toUInt64 +
           (mcfBitCount64 sw).toUInt64 + (mcfBitCount64 se).toUInt64)) := by
  jvm_prove

theorem macroCell_Level4Node_clinit_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCell_Level4Node_clinit_prog (initMcfState [] hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfLevel4NodeCls "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance mcfLevel4NodeCompCls []) := by
  jvm_prove

theorem macroCell_Level4Node_Companion_init_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_Companion_init_prog
        (initMcfState [(0, .heapRef 0)] hp { objects := #[.instance mcfLevel4NodeCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem macroCell_Level4Node_Companion_invoke_res_equiv (nw ne sw se : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCell_Level4Node_Companion_invoke_prog
        (initMcfState [(0, .heapRef 0), (1, .i64 nw), (3, .i64 ne), (5, .i64 sw), (7, .i64 se)] hp
          { objects := #[.instance mcfLevel4NodeCompCls []] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (mcfLevel4NodeObj (hp.makeLevel4HashFn nw ne sw se) nw ne sw se
          ((mcfBitCount64 nw).toUInt64 + (mcfBitCount64 ne).toUInt64 +
           (mcfBitCount64 sw).toUInt64 + (mcfBitCount64 se).toUInt64)) := by
  jvm_prove

theorem macroCell_Level4Node_Companion_init_1_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCell_Level4Node_Companion_init_1_prog
        (initMcfState [(0, .heapRef 0), (1, .null)] hp
          { objects := #[.instance mcfLevel4NodeCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

-- =========================================================================
-- Part 9: MacroCellKt_* (21)
-- =========================================================================

theorem macroCellKt_popcount64_res_equiv (x : UInt64) (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCellKt_popcount64_prog
        (initMcfState [(0, .i64 x)] hp jh) =
        some (.i32 (mcfBitCount64 x), endSt) := by
  jvm_prove

theorem macroCellKt_emptyLevel4_res_equiv (h : UInt32) (nw ne sw se sz : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCellKt_emptyLevel4_prog
        (initMcfState [] { hp with emptyLevel4Addr := 0 }
          { objects := #[mcfLevel4NodeObj h nw ne sw se sz] }) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem macroCellKt_emptySubnode_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (elems : Array McfVal) (hp : McfHeap)
    (hlvl : lvl.toNat ≤ 32) (hsz : lvl.toNat < elems.size) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 MacroCellKt_emptySubnode_prog
        (initMcfState [(0, .heapRef 0)] { hp with emptyNodesArrAddr := 1 }
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz,
                         .objArray mcfMacroCellCls elems] }) =
        some (elems[lvl.toNat], endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hco : Jvm.coerceInI32 lvl 0 32 = lvl := mcf_coerceIn_eq lvl hlvl
  have hslt : lvl.toBitVec.slt 0#32 = false := mcf_u32_slt_zero_of_lt lvl (by omega)
  let locs1 : Nat → McfVal := Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.i32 0)
  let jh0 : Jvm.JvmHeap McfExt :=
    { objects := #[mcfCellNodeObj h lvl nw ne sw se sz, .objArray mcfMacroCellCls elems] }
  let hp0 : McfHeap := { hp with emptyNodesArrAddr := 1 }
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 10) MacroCellKt_emptySubnode_prog 0 MacroCellKt_emptySubnode_prog
        ⟨0, [], Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0), jh0, hp0⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_emptySubnode_prog 10
        (MacroCellKt_emptySubnode_prog.drop 10)
        ⟨10, [.i32 32, .i32 0, .i32 lvl, .heapRef 1], locs1, jh0, hp0⟩ := fun _ => rfl
  rw [hc0 15]
  have h10 : MacroCellKt_emptySubnode_prog.drop 10 =
      [.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(III)I", .aaload, .areturn] := rfl
  rw [h10]
  have hstep1 :
      Jvm.stepInstr mcfHooks (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(III)I")
        ⟨10, [.i32 32, .i32 0, .i32 lvl, .heapRef 1], locs1, jh0, hp0⟩ =
      Sum.inl (some ⟨11, [.i32 lvl, .heapRef 1], locs1, jh0, hp0⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk 11 [.i32 (Jvm.coerceInI32 lvl 0 32), .heapRef 1] locs1 jh0 hp0)) =
      Sum.inl (some (Jvm.JvmState.mk 11 [.i32 lvl, .heapRef 1] locs1 jh0 hp0))
    rw [hco]
  rw [mcf_resFast_step_nb rfl (by simp) hstep1]
  have hstep2 :
      Jvm.stepInstr mcfHooks .aaload ⟨11, [.i32 lvl, .heapRef 1], locs1, jh0, hp0⟩ =
      Sum.inl (some ⟨12, [elems[lvl.toNat]], locs1, jh0, hp0⟩) :=
    Jvm.stepInstr_aaload mcfHooks (hget := rfl) (hslt := hslt) (hlt := hsz)
  rw [mcf_resFast_step_nb rfl (by simp) hstep2]
  rfl

theorem macroCellKt_macroCellLevel_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCellKt_macroCellLevel_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i32 lvl, endSt) := by
  jvm_prove

theorem macroCellKt_macroCellSize_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCellKt_macroCellSize_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i64 sz, endSt) := by
  jvm_prove

theorem macroCellKt_macroCellHashCode_res_equiv (h lvl : UInt32) (nw ne sw se : Nat) (sz : UInt64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCellKt_macroCellHashCode_prog
        (initMcfState [(0, .heapRef 0)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i32 h, endSt) := by
  jvm_prove

theorem macroCellKt_Level4Node_res_equiv (nw ne sw se : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 MacroCellKt_Level4Node_prog
        (initMcfState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)] hp
          { objects := #[.instance mcfLevel4NodeCompCls []],
            statics := [(mcfLevel4NodeCls, "Companion", .heapRef 0)] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (mcfLevel4NodeObj (hp.makeLevel4HashFn nw ne sw se) nw ne sw se
          ((mcfBitCount64 nw).toUInt64 + (mcfBitCount64 ne).toUInt64 +
           (mcfBitCount64 sw).toUInt64 + (mcfBitCount64 se).toUInt64)) := by
  jvm_prove

theorem macroCellKt_getSize_res_equiv (leaf : UInt64) (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 15 MacroCellKt_getSize_prog
        (initMcfState [(0, .i64 leaf)] hp jh) =
        some (.i32 (mcfBitCount64 leaf), endSt) := by
  jvm_prove

private theorem mcf_leafNode_loop_resFast
    (rem : List UInt64) (extra : Nat) (acc : UInt64) (id : Nat) (locs : Nat → McfVal)
    (maskArr : Array UInt64) (hLen : maskArr.size = 64)
    (hp : McfHeap) (hIter : mcfGetIter hp id = rem)
    (hLocAcc : locs 2 = .i64 acc) (hLocIter : locs 4 = .ext (.offsetIter id))
    (hValid : mcfAllOffsetsInLeaf rem) :
    Option.map Prod.fst
      (Jvm.runJvmResFast mcfHooks (56 * rem.length + 5 + extra) MacroCellKt_LeafNode_prog 10
        (MacroCellKt_LeafNode_prog.drop 10)
        { pc := 10, stack := [], locals := locs,
          jvmHeap := { objects := #[.longArray maskArr],
                       statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
          heap := hp }) =
      some (.i64 (mcfLeafBitsOfOffsets maskArr acc rem)) := by
  induction rem generalizing extra acc locs hp with
  | nil =>
    have hfuel : 56 * ([] : List UInt64).length + 5 + extra = extra + 5 := by simp; omega
    rw [hfuel]
    have h10 : MacroCellKt_LeafNode_prog.drop 10 =
        .aload 4 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq 67 :: MacroCellKt_LeafNode_prog.drop 13 := rfl
    rw [h10]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 11 [locs 4] locs _ hp)) = _; rw [hLocIter])]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 12 [.i32 (if (mcfGetIter hp id).isEmpty then 0 else 1)] locs _ hp)) = _
      rw [hIter])]
    simp only [List.isEmpty, ↓reduceIte]
    rw [mcf_resFast_ifeq_taken]
    have h67 : MacroCellKt_LeafNode_prog.drop 67 = [.lload 2, .lreturn] := rfl
    rw [h67]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 68 [locs 2] locs _ hp)) = _; rw [hLocAcc])]
    rfl
  | cons p rest ih =>
    have hpValid : (mcfIntOffsetX p).toNat < 8 ∧ (mcfIntOffsetY p).toNat < 8 :=
      hValid p (List.mem_cons_self)
    have hRestValid : mcfAllOffsetsInLeaf rest :=
      fun q hq => hValid q (List.mem_cons_of_mem p hq)
    have hxLt : (mcfIntOffsetX p).toNat < 8 := hpValid.1
    have hyLt : (mcfIntOffsetY p).toNat < 8 := hpValid.2
    have hXSlt0 : (mcfIntOffsetX p).toBitVec.slt (0 : UInt32).toBitVec = false :=
      mcf_u32_slt_zero_of_lt (mcfIntOffsetX p) (by omega)
    have h8SleX : (8 : UInt32).toBitVec.sle (mcfIntOffsetX p).toBitVec = false := by
      rw [mcf_u32_sle_of_lt 8 _ (by decide) (by omega)]
      exact decide_eq_false (by change ¬(8 ≤ (mcfIntOffsetX p).toNat); omega)
    have hYSlt0 : (mcfIntOffsetY p).toBitVec.slt (0 : UInt32).toBitVec = false :=
      mcf_u32_slt_zero_of_lt (mcfIntOffsetY p) (by omega)
    have h8SleY : (8 : UInt32).toBitVec.sle (mcfIntOffsetY p).toBitVec = false := by
      rw [mcf_u32_sle_of_lt 8 _ (by decide) (by omega)]
      exact decide_eq_false (by change ¬(8 ≤ (mcfIntOffsetY p).toNat); omega)
    have hIdx := mcf_u32_mul8_add_lt64 (mcfIntOffsetX p) (mcfIntOffsetY p) hxLt hyLt
    have hIdxSlt0 : (mcfIntOffsetY p * 8 + mcfIntOffsetX p).toBitVec.slt 0#32 = false :=
      mcf_u32_slt_zero_of_lt _ (by omega)
    have hIdxLt : (mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat < maskArr.size := by omega
    have hGetElem : maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat]? =
        some maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat] :=
      Array.getElem?_eq_getElem hIdxLt
    have hfuel : 56 * (p :: rest).length + 5 + extra = (56 * rest.length + 5 + extra) + 56 := by
      simp only [List.length_cons]; omega
    rw [hfuel]
    have h10 : MacroCellKt_LeafNode_prog.drop 10 =
        .aload 4 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq 67 :: .aload 4 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
        MacroCellKt_LeafNode_prog.drop 15 := rfl
    rw [h10]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 11 [locs 4] locs _ hp)) = _; rw [hLocIter])]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 12 [.i32 (if (mcfGetIter hp id).isEmpty then 0 else 1)] locs _ hp)) = _
      rw [hIter])]
    simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    rw [mcf_resFast_ifeq_fallthrough]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 14 [locs 4] locs _ hp)) = _; rw [hLocIter])]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change (match mcfGetIter hp id with
        | x :: restXs => Sum.inl (some (Jvm.JvmState.mk 15 [.ext (McfExt.boxedIntOffset x)] locs _ (mcfSetIter hp id restXs)))
        | [] => Sum.inr none) = _
      rw [hIter])]
    -- PC 15..31 (17 concrete steps) -> PC 32
    have hc1 : ∀ f,
        Jvm.runJvmResFast mcfHooks (f + 17) MacroCellKt_LeafNode_prog 15
          (MacroCellKt_LeafNode_prog.drop 15)
          ⟨15, [.ext (.boxedIntOffset p)], locs,
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ =
        Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 32
          (MacroCellKt_LeafNode_prog.drop 32)
          ⟨32, [.i32 (mcfIntOffsetX p), .i32 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ := fun _ => rfl
    rw [hc1 ((56 * rest.length + 5 + extra) + 34)]
    have h32 : MacroCellKt_LeafNode_prog.drop 32 = .if_icmpgt 44 :: MacroCellKt_LeafNode_prog.drop 33 := rfl
    rw [h32, mcf_resFast_if_icmpgt_fallthrough hXSlt0]
    have hc2 : ∀ f,
        Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_LeafNode_prog 33
          (MacroCellKt_LeafNode_prog.drop 33)
          ⟨33, [],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ =
        Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 35
          (MacroCellKt_LeafNode_prog.drop 35)
          ⟨35, [.i32 8, .i32 (mcfIntOffsetX p)],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ := fun _ => rfl
    rw [hc2 ((56 * rest.length + 5 + extra) + 31)]
    have h35 : MacroCellKt_LeafNode_prog.drop 35 = .if_icmpge 44 :: MacroCellKt_LeafNode_prog.drop 36 := rfl
    rw [h35, mcf_resFast_if_icmpge_fallthrough h8SleX]
    have hc3 : ∀ f,
        Jvm.runJvmResFast mcfHooks (f + 3) MacroCellKt_LeafNode_prog 36
          (MacroCellKt_LeafNode_prog.drop 36)
          ⟨36, [],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ =
        Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 39
          (MacroCellKt_LeafNode_prog.drop 39)
          ⟨39, [.i32 (mcfIntOffsetY p), .i32 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ := fun _ => rfl
    rw [hc3 ((56 * rest.length + 5 + extra) + 27)]
    have h39 : MacroCellKt_LeafNode_prog.drop 39 = .if_icmpgt 44 :: MacroCellKt_LeafNode_prog.drop 40 := rfl
    rw [h39, mcf_resFast_if_icmpgt_fallthrough hYSlt0]
    have hc4 : ∀ f,
        Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_LeafNode_prog 40
          (MacroCellKt_LeafNode_prog.drop 40)
          ⟨40, [],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ =
        Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 42
          (MacroCellKt_LeafNode_prog.drop 42)
          ⟨42, [.i32 8, .i32 (mcfIntOffsetY p)],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ := fun _ => rfl
    rw [hc4 ((56 * rest.length + 5 + extra) + 24)]
    have h42 : MacroCellKt_LeafNode_prog.drop 42 = .if_icmpge 44 :: MacroCellKt_LeafNode_prog.drop 43 := rfl
    rw [h42, mcf_resFast_if_icmpge_fallthrough h8SleY]
    have hc5 : ∀ f,
        Jvm.runJvmResFast mcfHooks (f + 7) MacroCellKt_LeafNode_prog 43
          (MacroCellKt_LeafNode_prog.drop 43)
          ⟨43, [],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ =
        Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 58
          (MacroCellKt_LeafNode_prog.drop 58)
          ⟨58, [.i32 (mcfIntOffsetY p * 8 + mcfIntOffsetX p), .heapRef 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 (mcfIntOffsetX p)))
              11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ := fun _ => rfl
    rw [hc5 ((56 * rest.length + 5 + extra) + 16)]
    have h58 : MacroCellKt_LeafNode_prog.drop 58 =
        .invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" ::
        .nop :: .lstore 7 :: .lload 2 :: MacroCellKt_LeafNode_prog.drop 62 := rfl
    rw [h58]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change (if (mcfIntOffsetY p * 8 + mcfIntOffsetX p).toBitVec.slt 0#32 = true then Sum.inr none
        else match maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat]? with
        | some v => Sum.inl (some (Jvm.JvmState.mk 59 [.i64 v] _ _ _))
        | none => Sum.inr none) = _
      rw [hIdxSlt0, hGetElem]; rfl)]
    rw [mcf_resFast_step_nb rfl (by simp) rfl]
    rw [mcf_resFast_step_nb rfl (by simp) rfl]
    rw [mcf_resFast_step_nb rfl (by simp) (by
      change Sum.inl (some (Jvm.JvmState.mk 62 [locs 2] _ _ _)) = _
      rw [hLocAcc])]
    have hc6 : ∀ f,
        Jvm.runJvmResFast mcfHooks (f + 5) MacroCellKt_LeafNode_prog 62
          (MacroCellKt_LeafNode_prog.drop 62)
          ⟨62, [.i64 acc],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (Jvm.setLocal locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0))
              10 (.i32 (mcfIntOffsetX p))) 11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0))
              7 (.i64 maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat]),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ =
        Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 10
          (MacroCellKt_LeafNode_prog.drop 10)
          ⟨10, [],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0))
              10 (.i32 (mcfIntOffsetX p))) 11 (.i32 (mcfIntOffsetY p))) 12 (.i32 0))
              7 (.i64 maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat]))
              2 (.i64 (acc ||| maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat])),
            { objects := #[.longArray maskArr],
              statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
            mcfSetIter hp id rest⟩ := fun _ => rfl
    rw [show 56 * rest.length + 5 + extra + 12 = (56 * rest.length + 5 + (extra + 7)) + 5 by omega,
        hc6 (56 * rest.length + 5 + (extra + 7))]
    have hIter' : mcfGetIter (mcfSetIter hp id rest) id = rest := by
      simp [mcfGetIter, mcfSetIter]
    rw [ih (extra + 7) (acc ||| maskArr[(mcfIntOffsetY p * 8 + mcfIntOffsetX p).toNat]) _ (mcfSetIter hp id rest)
      hIter' rfl (by simp [Jvm.setLocal, hLocIter]) hRestValid]
    simp only [mcfLeafBitsOfOffsets, hGetElem, Option.getD_some]

theorem macroCellKt_LeafNode_res_equiv (cells : List UInt64) (maskArr : Array UInt64)
    (hLen : maskArr.size = 64) (hValid : mcfAllOffsetsInLeaf cells) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks (56 * cells.length + 15) MacroCellKt_LeafNode_prog
        (initMcfState [(0, .ext (.offsetSet cells))] hp
          { objects := #[.longArray maskArr],
            statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] }) =
        some (.i64 (mcfLeafBitsOfOffsets maskArr 0 cells), endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hfuel : 56 * cells.length + 15 = (56 * cells.length + 5 + 0) + 10 := by omega
  rw [hfuel]
  have hpre : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 10) MacroCellKt_LeafNode_prog 0
        MacroCellKt_LeafNode_prog
        { pc := 0, stack := [],
          locals := Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.offsetSet cells)),
          jvmHeap := { objects := #[.longArray maskArr],
                       statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
          heap := hp } =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_LeafNode_prog 10
        (MacroCellKt_LeafNode_prog.drop 10)
        { pc := 10, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0)
            0 (.ext (.offsetSet cells))) 1 (.i32 0)) 2 (.i64 0)) 4 (.ext (.offsetIter hp.nextIterId)),
          jvmHeap := { objects := #[.longArray maskArr],
                       statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] },
          heap := { hp with iters := (hp.nextIterId, cells) :: hp.iters, nextIterId := hp.nextIterId + 1 } } := fun _ => rfl
  rw [hpre (56 * cells.length + 5 + 0)]
  exact mcf_leafNode_loop_resFast cells 0 0 hp.nextIterId _ maskArr hLen
    { hp with iters := (hp.nextIterId, cells) :: hp.iters, nextIterId := hp.nextIterId + 1 }
    (by simp [mcfGetIter]) (by simp [Jvm.setLocal]) (by simp [Jvm.setLocal]) hValid

theorem macroCellKt_withCell_res_equiv (h lvl x y : UInt32) (alive : Bool)
    (nw ne sw se : Nat) (sz : UInt64) (hp : McfHeap)
    (hlvl : lvl.toNat < 31)
    (hx : x.toNat < 2 ^ lvl.toNat) (hy : y.toNat < 2 ^ lvl.toNat) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 60 MacroCellKt_withCell_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 x), (2, .i32 y),
            (3, .i32 (if alive then 1 else 0))] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.heapRef (hp.macroCellWithCellFn 0 x y alive), endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hShl := mcf_shl1_toNat lvl hlvl
  have hShlLt := mcf_shl1_lt_2p31 lvl hlvl
  have hxLt31 : x.toNat < 2 ^ 31 := by
    have : 2 ^ lvl.toNat < 2 ^ 31 := Nat.pow_lt_pow_right (by omega) hlvl
    omega
  have hyLt31 : y.toNat < 2 ^ 31 := by
    have : 2 ^ lvl.toNat < 2 ^ 31 := Nat.pow_lt_pow_right (by omega) hlvl
    omega
  have hxSlt0 : x.toBitVec.slt (0 : UInt32).toBitVec = false := mcf_u32_slt_zero_of_lt x hxLt31
  have hySlt0 : y.toBitVec.slt (0 : UInt32).toBitVec = false := mcf_u32_slt_zero_of_lt y hyLt31
  have hBSleX : ((1 : UInt32) <<< (lvl &&& 31)).toBitVec.sle x.toBitVec = false := by
    rw [mcf_u32_sle_of_lt _ _ hShlLt hxLt31, hShl]
    exact decide_eq_false (by omega)
  have hBSleY : ((1 : UInt32) <<< (lvl &&& 31)).toBitVec.sle y.toBitVec = false := by
    rw [mcf_u32_sle_of_lt _ _ hShlLt hyLt31, hShl]
    exact decide_eq_false (by omega)
  let locs0 : Nat → McfVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0)
    0 (.heapRef 0)) 1 (.i32 x)) 2 (.i32 y)) 3 (.i32 (if alive then 1 else 0))
  let locs1 := Jvm.setLocal locs0 4 (.i32 lvl)
  let jh0 : Jvm.JvmHeap McfExt := { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 8) MacroCellKt_withCell_prog 0 MacroCellKt_withCell_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_withCell_prog 8 (MacroCellKt_withCell_prog.drop 8)
        ⟨8, [.i32 x, .i32 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc0 52]
  have h8 : MacroCellKt_withCell_prog.drop 8 = .if_icmpgt 24 :: MacroCellKt_withCell_prog.drop 9 := rfl
  rw [h8, mcf_resFast_if_icmpgt_fallthrough hxSlt0]
  have hc1 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 4) MacroCellKt_withCell_prog 9 (MacroCellKt_withCell_prog.drop 9)
        ⟨9, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_withCell_prog 13 (MacroCellKt_withCell_prog.drop 13)
        ⟨13, [.i32 ((1 : UInt32) <<< (lvl &&& 31)), .i32 x], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc1 47]
  have h13 : MacroCellKt_withCell_prog.drop 13 = .if_icmpge 24 :: MacroCellKt_withCell_prog.drop 14 := rfl
  rw [h13, mcf_resFast_if_icmpge_fallthrough hBSleX]
  have hc2 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 3) MacroCellKt_withCell_prog 14 (MacroCellKt_withCell_prog.drop 14)
        ⟨14, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_withCell_prog 17 (MacroCellKt_withCell_prog.drop 17)
        ⟨17, [.i32 y, .i32 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc2 43]
  have h17 : MacroCellKt_withCell_prog.drop 17 = .if_icmpgt 24 :: MacroCellKt_withCell_prog.drop 18 := rfl
  rw [h17, mcf_resFast_if_icmpgt_fallthrough hySlt0]
  have hc3 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 4) MacroCellKt_withCell_prog 18 (MacroCellKt_withCell_prog.drop 18)
        ⟨18, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_withCell_prog 22 (MacroCellKt_withCell_prog.drop 22)
        ⟨22, [.i32 ((1 : UInt32) <<< (lvl &&& 31)), .i32 y], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc3 38]
  have h22 : MacroCellKt_withCell_prog.drop 22 = .if_icmpge 24 :: MacroCellKt_withCell_prog.drop 23 := rfl
  rw [h22, mcf_resFast_if_icmpge_fallthrough hBSleY]
  cases alive <;> rfl

theorem macroCellKt_withCell_1_res_equiv (mcAddr : Nat) (offset : UInt64) (alive : Bool)
    (hp : McfHeap) (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 MacroCellKt_withCell_1_prog
        (initMcfState [(0, .heapRef mcAddr), (1, .i64 offset),
            (3, .i32 (if alive then 1 else 0))] hp jh) =
        some (.heapRef (hp.withCellFn mcAddr (mcfIntOffsetX offset) (mcfIntOffsetY offset) alive), endSt) := by
  cases alive <;> jvm_prove

theorem macroCellKt_createEmptyMacroCell_level4_res_equiv (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 40 MacroCellKt_createEmptyMacroCell_prog
        (initMcfState [(0, .i32 4)] hp) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (mcfLevel4NodeObj (hp.makeLevel4HashFn 0 0 0 0) 0 0 0 0 0) := by
  jvm_prove

theorem macroCellKt_createEmptyMacroCell_gt4_res_equiv (lvl : UInt32) (hgt : 4 < lvl.toNat)
    (hlt : lvl.toNat < 2 ^ 31) (hSub : UInt32) (c1 c2 c3 c4 : Nat) (sSub : UInt64) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 50 MacroCellKt_createEmptyMacroCell_prog
        (initMcfState [(0, .i32 lvl)] { hp with createEmptyFn := fun _ => 0 }
          { objects := #[mcfCellNodeObj hSub (lvl - 1) c1 c2 c3 c4 sSub] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (mcfCellNodeObj (hp.makeCellNodeHashFn 0 0 0 0) ((lvl - 1) + 1) 0 0 0 0
          (sSub + sSub + sSub + sSub)) := by
  apply Jvm.runJvmRes_exists_of_proj mcfHooks _ _ _ _ (fun st => st.jvmHeap.get? 1) _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have h4SleLvl : (4 : UInt32).toBitVec.sle lvl.toBitVec = true := by
    rw [mcf_u32_sle_of_lt 4 lvl (by decide) hlt]
    exact decide_eq_true (by change 4 ≤ lvl.toNat; omega)
  have hNe4 : (lvl == 4) = false := by
    apply beq_false_of_ne
    intro h; subst h; exact Nat.lt_irrefl 4 hgt
  let locs0 : Nat → McfVal := Jvm.setLocal (fun _ => .i32 0) 0 (.i32 lvl)
  let locs1 : Nat → McfVal := Jvm.setLocal locs0 1 (.heapRef 0)
  let hp0 : McfHeap := { hp with createEmptyFn := fun _ => 0 }
  let jh0 : Jvm.JvmHeap McfExt := { objects := #[mcfCellNodeObj hSub (lvl - 1) c1 c2 c3 c4 sSub] }
  let jh1 : Jvm.JvmHeap McfExt :=
    (jh0.allocFast (mcfCellNodeObj (hp.makeCellNodeHashFn 0 0 0 0) ((lvl - 1) + 1) 0 0 0 0
      (sSub + sSub + sSub + sSub))).2
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_createEmptyMacroCell_prog 0 MacroCellKt_createEmptyMacroCell_prog
        ⟨0, [], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_createEmptyMacroCell_prog 2
        (MacroCellKt_createEmptyMacroCell_prog.drop 2)
        ⟨2, [.i32 4, .i32 lvl], locs0, jh0, hp0⟩ := fun _ => rfl
  rw [hc0 48]
  have h2 : MacroCellKt_createEmptyMacroCell_prog.drop 2 =
      .if_icmpge 11 :: MacroCellKt_createEmptyMacroCell_prog.drop 3 := rfl
  rw [h2, mcf_resFast_if_icmpge_taken h4SleLvl]
  have hc1 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_createEmptyMacroCell_prog 11
        (MacroCellKt_createEmptyMacroCell_prog.drop 11)
        ⟨11, [], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_createEmptyMacroCell_prog 13
        (MacroCellKt_createEmptyMacroCell_prog.drop 13)
        ⟨13, [.i32 4, .i32 lvl], locs0, jh0, hp0⟩ := fun _ => rfl
  rw [hc1 45]
  have h13 : MacroCellKt_createEmptyMacroCell_prog.drop 13 =
      .if_icmpne 20 :: MacroCellKt_createEmptyMacroCell_prog.drop 14 := rfl
  rw [h13, mcf_resFast_if_icmpne_taken hNe4]
  have hc2 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 9) MacroCellKt_createEmptyMacroCell_prog 20
        (MacroCellKt_createEmptyMacroCell_prog.drop 20)
        ⟨20, [], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_createEmptyMacroCell_prog 29
        (MacroCellKt_createEmptyMacroCell_prog.drop 29)
        ⟨29, [.heapRef 0, .heapRef 0, .heapRef 0, .heapRef 0], locs1, jh0, hp0⟩ := fun _ => rfl
  rw [hc2 35]
  have h29 : MacroCellKt_createEmptyMacroCell_prog.drop 29 =
      [.invokestatic "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_makeCellNode"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell;",
       .areturn] := rfl
  rw [h29]
  have hstep :
      Jvm.stepInstr mcfHooks
        (.invokestatic "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_makeCellNode"
          "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell;")
        ⟨29, [.heapRef 0, .heapRef 0, .heapRef 0, .heapRef 0], locs1, jh0, hp0⟩ =
      Sum.inl (some ⟨30, [.heapRef 1], locs1, jh1, hp0⟩) := by
    change (match (if ((lvl - 1 == lvl - 1) && (lvl - 1 == lvl - 1) && (lvl - 1 == lvl - 1)) = true then
      some (1, jh1) else none) with
      | some (addr, jh') => Sum.inl (some (Jvm.JvmState.mk 30 [.heapRef addr] locs1 jh' hp0))
      | none => Sum.inr none) = Sum.inl (some (Jvm.JvmState.mk 30 [.heapRef 1] locs1 jh1 hp0))
    simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [mcf_resFast_step_nb rfl (by simp) hstep]
  rfl

theorem macroCellKt_contains_inBounds_res_equiv (leaf offset : UInt64) (hp : McfHeap)
    (jh : Jvm.JvmHeap McfExt)
    (hx : (mcfIntOffsetX offset).toNat < 8) (hy : (mcfIntOffsetY offset).toNat < 8) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 60 MacroCellKt_contains_prog
        (initMcfState [(0, .i64 leaf), (2, .i64 offset)] hp jh) =
        some (.i32 (if hp.leafContainsFn leaf (mcfIntOffsetX offset) (mcfIntOffsetY offset) then 1 else 0),
              endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hxSlt0 : (mcfIntOffsetX offset).toBitVec.slt (0 : UInt32).toBitVec = false :=
    mcf_u32_slt_zero_of_lt _ (by omega)
  have h8SleX : (8 : UInt32).toBitVec.sle (mcfIntOffsetX offset).toBitVec = false := by
    rw [mcf_u32_sle_of_lt 8 _ (by decide) (by omega)]
    exact decide_eq_false (by change ¬(8 ≤ (mcfIntOffsetX offset).toNat); omega)
  have hySlt0 : (mcfIntOffsetY offset).toBitVec.slt (0 : UInt32).toBitVec = false :=
    mcf_u32_slt_zero_of_lt _ (by omega)
  have h8SleY : (8 : UInt32).toBitVec.sle (mcfIntOffsetY offset).toBitVec = false := by
    rw [mcf_u32_sle_of_lt 8 _ (by decide) (by omega)]
    exact decide_eq_false (by change ¬(8 ≤ (mcfIntOffsetY offset).toNat); omega)
  let locs0 : Nat → McfVal := Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.i64 leaf)) 2 (.i64 offset)
  let locs1 := Jvm.setLocal (Jvm.setLocal locs0 4 (.i32 0)) 5 (.i32 (mcfIntOffsetX offset))
  let locs2 := Jvm.setLocal locs1 5 (.i32 (mcfIntOffsetY offset))
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 7) MacroCellKt_contains_prog 0 MacroCellKt_contains_prog
        ⟨0, [], locs0, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_contains_prog 7 (MacroCellKt_contains_prog.drop 7)
        ⟨7, [.i32 (mcfIntOffsetX offset), .i32 0], locs1, jh, hp⟩ := fun _ => rfl
  rw [hc0 53]
  have h7 : MacroCellKt_contains_prog.drop 7 = .if_icmpgt 22 :: MacroCellKt_contains_prog.drop 8 := rfl
  rw [h7, mcf_resFast_if_icmpgt_fallthrough hxSlt0]
  have hc1 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_contains_prog 8 (MacroCellKt_contains_prog.drop 8)
        ⟨8, [], locs1, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_contains_prog 10 (MacroCellKt_contains_prog.drop 10)
        ⟨10, [.i32 8, .i32 (mcfIntOffsetX offset)], locs1, jh, hp⟩ := fun _ => rfl
  rw [hc1 50]
  have h10 : MacroCellKt_contains_prog.drop 10 = .if_icmpge 22 :: MacroCellKt_contains_prog.drop 11 := rfl
  rw [h10, mcf_resFast_if_icmpge_fallthrough h8SleX]
  have hc2 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 6) MacroCellKt_contains_prog 11 (MacroCellKt_contains_prog.drop 11)
        ⟨11, [], locs1, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_contains_prog 17 (MacroCellKt_contains_prog.drop 17)
        ⟨17, [.i32 (mcfIntOffsetY offset), .i32 0], locs2, jh, hp⟩ := fun _ => rfl
  rw [hc2 43]
  have h17 : MacroCellKt_contains_prog.drop 17 = .if_icmpgt 22 :: MacroCellKt_contains_prog.drop 18 := rfl
  rw [h17, mcf_resFast_if_icmpgt_fallthrough hySlt0]
  have hc3 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_contains_prog 18 (MacroCellKt_contains_prog.drop 18)
        ⟨18, [], locs2, jh, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_contains_prog 20 (MacroCellKt_contains_prog.drop 20)
        ⟨20, [.i32 8, .i32 (mcfIntOffsetY offset)], locs2, jh, hp⟩ := fun _ => rfl
  rw [hc3 40]
  have h20 : MacroCellKt_contains_prog.drop 20 = .if_icmpge 22 :: MacroCellKt_contains_prog.drop 21 := rfl
  rw [h20, mcf_resFast_if_icmpge_fallthrough h8SleY]
  rfl

theorem macroCellKt_contains_1_empty_res_equiv (h lvl x y : UInt32) (nw ne sw se : Nat)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 MacroCellKt_contains_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 x), (2, .i32 y)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se 0] }) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem macroCellKt_contains_1_nonEmpty_res_equiv (h lvl x y : UInt32) (nw ne sw se : Nat)
    (sz : UInt64) (hne : sz ≠ 0) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 MacroCellKt_contains_1_prog
        (initMcfState [(0, .heapRef 0), (1, .i32 x), (2, .i32 y)] hp
          { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }) =
        some (.i32 (if hp.macroCellContainsFn 0 x y then 1 else 0), endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hNe0 : (sz == 0) = false := beq_false_of_ne hne
  have hLcmpNe0 : ((if sz == 0 then (0 : UInt32)
      else if sz.toBitVec.slt 0#64 then 4294967295 else 1) == 0) = false := by
    rw [hNe0]
    cases sz.toBitVec.slt 0#64 <;> decide
  let locs0 : Nat → McfVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0)
    0 (.heapRef 0)) 1 (.i32 x)) 2 (.i32 y)
  let jh0 : Jvm.JvmHeap McfExt := { objects := #[mcfCellNodeObj h lvl nw ne sw se sz] }
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 7) MacroCellKt_contains_1_prog 0 MacroCellKt_contains_1_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_contains_1_prog 7 (MacroCellKt_contains_1_prog.drop 7)
        ⟨7, [.i32 (if sz == 0 then 0 else if sz.toBitVec.slt 0#64 then 4294967295 else 1)],
          locs0, jh0, hp⟩ := fun _ => rfl
  rw [hc0 18]
  have h7 : MacroCellKt_contains_1_prog.drop 7 = .ifne 10 :: MacroCellKt_contains_1_prog.drop 8 := rfl
  rw [h7, mcf_resFast_ifne_taken hLcmpNe0]
  rfl

theorem macroCellKt_contains_2_res_equiv (mcAddr : Nat) (offset : UInt64) (hp : McfHeap)
    (jh : Jvm.JvmHeap McfExt) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 25 MacroCellKt_contains_2_prog
        (initMcfState [(0, .heapRef mcAddr), (1, .i64 offset)] hp jh) =
        some (.i32 (if hp.containsFn mcAddr (mcfIntOffsetX offset) (mcfIntOffsetY offset) then 1 else 0),
              endSt) := by
  jvm_prove

theorem macroCellKt_cellToLeafMask_res_equiv (x y : UInt32) (maskArr : Array UInt64)
    (hLen : maskArr.size = 64) (hx : x.toNat < 8) (hy : y.toNat < 8) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 60 MacroCellKt_cellToLeafMask_prog
        (initMcfState [(0, .i32 x), (1, .i32 y)] hp
          { objects := #[.longArray maskArr],
            statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] }) =
        some (.i64 (maskArr[y.toNat * 8 + x.toNat]'(by omega)), endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hxSlt0 : x.toBitVec.slt (0 : UInt32).toBitVec = false := mcf_u32_slt_zero_of_lt x (by omega)
  have h8SleX : (8 : UInt32).toBitVec.sle x.toBitVec = false := by
    rw [mcf_u32_sle_of_lt 8 x (by decide) (by omega)]
    exact decide_eq_false (by change ¬(8 ≤ x.toNat); omega)
  have hySlt0 : y.toBitVec.slt (0 : UInt32).toBitVec = false := mcf_u32_slt_zero_of_lt y (by omega)
  have h8SleY : (8 : UInt32).toBitVec.sle y.toBitVec = false := by
    rw [mcf_u32_sle_of_lt 8 y (by decide) (by omega)]
    exact decide_eq_false (by change ¬(8 ≤ y.toNat); omega)
  have hIdx := mcf_u32_mul8_add_lt64 x y hx hy
  have hIdxSlt0 : (y * 8 + x).toBitVec.slt 0#32 = false := mcf_u32_slt_zero_of_lt _ (by omega)
  have hIdxLt : (y * 8 + x).toNat < maskArr.size := by omega
  have hGet : maskArr[(y * 8 + x).toNat]? = some (maskArr[y.toNat * 8 + x.toNat]'(by omega)) := by
    rw [Array.getElem?_eq_getElem hIdxLt]
    congr 1
    simp [hIdx.1]
  let locs0 : Nat → McfVal := Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.i32 x)) 1 (.i32 y)
  let locs1 := Jvm.setLocal locs0 2 (.i32 0)
  let jh0 : Jvm.JvmHeap McfExt :=
    { objects := #[.longArray maskArr], statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] }
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 4) MacroCellKt_cellToLeafMask_prog 0 MacroCellKt_cellToLeafMask_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_cellToLeafMask_prog 4 (MacroCellKt_cellToLeafMask_prog.drop 4)
        ⟨4, [.i32 x, .i32 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc0 56]
  have h4 : MacroCellKt_cellToLeafMask_prog.drop 4 = .if_icmpgt 16 :: MacroCellKt_cellToLeafMask_prog.drop 5 := rfl
  rw [h4, mcf_resFast_if_icmpgt_fallthrough hxSlt0]
  have hc1 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_cellToLeafMask_prog 5 (MacroCellKt_cellToLeafMask_prog.drop 5)
        ⟨5, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_cellToLeafMask_prog 7 (MacroCellKt_cellToLeafMask_prog.drop 7)
        ⟨7, [.i32 8, .i32 x], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc1 53]
  have h7 : MacroCellKt_cellToLeafMask_prog.drop 7 = .if_icmpge 16 :: MacroCellKt_cellToLeafMask_prog.drop 8 := rfl
  rw [h7, mcf_resFast_if_icmpge_fallthrough h8SleX]
  have hc2 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 3) MacroCellKt_cellToLeafMask_prog 8 (MacroCellKt_cellToLeafMask_prog.drop 8)
        ⟨8, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_cellToLeafMask_prog 11 (MacroCellKt_cellToLeafMask_prog.drop 11)
        ⟨11, [.i32 y, .i32 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc2 49]
  have h11 : MacroCellKt_cellToLeafMask_prog.drop 11 = .if_icmpgt 16 :: MacroCellKt_cellToLeafMask_prog.drop 12 := rfl
  rw [h11, mcf_resFast_if_icmpgt_fallthrough hySlt0]
  have hc3 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_cellToLeafMask_prog 12 (MacroCellKt_cellToLeafMask_prog.drop 12)
        ⟨12, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_cellToLeafMask_prog 14 (MacroCellKt_cellToLeafMask_prog.drop 14)
        ⟨14, [.i32 8, .i32 y], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc3 46]
  have h14 : MacroCellKt_cellToLeafMask_prog.drop 14 = .if_icmpge 16 :: MacroCellKt_cellToLeafMask_prog.drop 15 := rfl
  rw [h14, mcf_resFast_if_icmpge_fallthrough h8SleY]
  have hc4 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 7) MacroCellKt_cellToLeafMask_prog 15 (MacroCellKt_cellToLeafMask_prog.drop 15)
        ⟨15, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_cellToLeafMask_prog 30 (MacroCellKt_cellToLeafMask_prog.drop 30)
        ⟨30, [.i32 (y * 8 + x), .heapRef 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc4 38]
  have h30 : MacroCellKt_cellToLeafMask_prog.drop 30 =
      [.invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J", .lreturn] := rfl
  rw [h30]
  have hstep :
      Jvm.stepInstr mcfHooks (.invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J")
        ⟨30, [.i32 (y * 8 + x), .heapRef 0], locs1, jh0, hp⟩ =
      Sum.inl (some ⟨31, [.i64 (maskArr[y.toNat * 8 + x.toNat]'(by omega))], locs1, jh0, hp⟩) := by
    change (if (y * 8 + x).toBitVec.slt 0#32 = true then Sum.inr none
      else match maskArr[(y * 8 + x).toNat]? with
      | some v => Sum.inl (some (Jvm.JvmState.mk 31 [.i64 v] locs1 jh0 hp))
      | none => Sum.inr none) = _
    rw [hIdxSlt0, hGet]; rfl
  rw [mcf_resFast_step_nb rfl (by simp) hstep]
  rfl

theorem macroCellKt_toMask_res_equiv (offset : UInt64) (maskArr : Array UInt64)
    (hLen : maskArr.size = 64)
    (hx : (mcfIntOffsetX offset).toNat < 8) (hy : (mcfIntOffsetY offset).toNat < 8) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 70 MacroCellKt_toMask_prog
        (initMcfState [(0, .i64 offset)] hp
          { objects := #[.longArray maskArr],
            statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] }) =
        some (.i64 (maskArr[(mcfIntOffsetY offset).toNat * 8 + (mcfIntOffsetX offset).toNat]'(by omega)),
              endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hxSlt0 : (mcfIntOffsetX offset).toBitVec.slt (0 : UInt32).toBitVec = false :=
    mcf_u32_slt_zero_of_lt _ (by omega)
  have h8SleX : (8 : UInt32).toBitVec.sle (mcfIntOffsetX offset).toBitVec = false := by
    rw [mcf_u32_sle_of_lt 8 _ (by decide) (by omega)]
    exact decide_eq_false (by change ¬(8 ≤ (mcfIntOffsetX offset).toNat); omega)
  have hySlt0 : (mcfIntOffsetY offset).toBitVec.slt (0 : UInt32).toBitVec = false :=
    mcf_u32_slt_zero_of_lt _ (by omega)
  have h8SleY : (8 : UInt32).toBitVec.sle (mcfIntOffsetY offset).toBitVec = false := by
    rw [mcf_u32_sle_of_lt 8 _ (by decide) (by omega)]
    exact decide_eq_false (by change ¬(8 ≤ (mcfIntOffsetY offset).toNat); omega)
  have hIdx := mcf_u32_mul8_add_lt64 (mcfIntOffsetX offset) (mcfIntOffsetY offset) hx hy
  have hIdxSlt0 : (mcfIntOffsetY offset * 8 + mcfIntOffsetX offset).toBitVec.slt 0#32 = false :=
    mcf_u32_slt_zero_of_lt _ (by omega)
  have hIdxLt : (mcfIntOffsetY offset * 8 + mcfIntOffsetX offset).toNat < maskArr.size := by omega
  have hGet : maskArr[(mcfIntOffsetY offset * 8 + mcfIntOffsetX offset).toNat]? =
      some (maskArr[(mcfIntOffsetY offset).toNat * 8 + (mcfIntOffsetX offset).toNat]'(by omega)) := by
    rw [Array.getElem?_eq_getElem hIdxLt]
    congr 1
    simp [hIdx.1]
  let locs0 : Nat → McfVal := Jvm.setLocal (fun _ => .i32 0) 0 (.i64 offset)
  let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0 2 (.i32 0))
    3 (.i32 (mcfIntOffsetX offset))) 4 (.i32 (mcfIntOffsetY offset))) 5 (.i32 0)
  let jh0 : Jvm.JvmHeap McfExt :=
    { objects := #[.longArray maskArr], statics := [(mcfMacroCellKtCls, "maskArray", .heapRef 0)] }
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 12) MacroCellKt_toMask_prog 0 MacroCellKt_toMask_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_toMask_prog 12 (MacroCellKt_toMask_prog.drop 12)
        ⟨12, [.i32 (mcfIntOffsetX offset), .i32 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc0 58]
  have h12 : MacroCellKt_toMask_prog.drop 12 = .if_icmpgt 24 :: MacroCellKt_toMask_prog.drop 13 := rfl
  rw [h12, mcf_resFast_if_icmpgt_fallthrough hxSlt0]
  have hc1 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_toMask_prog 13 (MacroCellKt_toMask_prog.drop 13)
        ⟨13, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_toMask_prog 15 (MacroCellKt_toMask_prog.drop 15)
        ⟨15, [.i32 8, .i32 (mcfIntOffsetX offset)], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc1 55]
  have h15 : MacroCellKt_toMask_prog.drop 15 = .if_icmpge 24 :: MacroCellKt_toMask_prog.drop 16 := rfl
  rw [h15, mcf_resFast_if_icmpge_fallthrough h8SleX]
  have hc2 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 3) MacroCellKt_toMask_prog 16 (MacroCellKt_toMask_prog.drop 16)
        ⟨16, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_toMask_prog 19 (MacroCellKt_toMask_prog.drop 19)
        ⟨19, [.i32 (mcfIntOffsetY offset), .i32 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc2 51]
  have h19 : MacroCellKt_toMask_prog.drop 19 = .if_icmpgt 24 :: MacroCellKt_toMask_prog.drop 20 := rfl
  rw [h19, mcf_resFast_if_icmpgt_fallthrough hySlt0]
  have hc3 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 2) MacroCellKt_toMask_prog 20 (MacroCellKt_toMask_prog.drop 20)
        ⟨20, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_toMask_prog 22 (MacroCellKt_toMask_prog.drop 22)
        ⟨22, [.i32 8, .i32 (mcfIntOffsetY offset)], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc3 48]
  have h22 : MacroCellKt_toMask_prog.drop 22 = .if_icmpge 24 :: MacroCellKt_toMask_prog.drop 23 := rfl
  rw [h22, mcf_resFast_if_icmpge_fallthrough h8SleY]
  have hc4 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 7) MacroCellKt_toMask_prog 23 (MacroCellKt_toMask_prog.drop 23)
        ⟨23, [], locs1, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_toMask_prog 38 (MacroCellKt_toMask_prog.drop 38)
        ⟨38, [.i32 (mcfIntOffsetY offset * 8 + mcfIntOffsetX offset), .heapRef 0], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc4 40]
  have h38 : MacroCellKt_toMask_prog.drop 38 =
      [.invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J", .lreturn] := rfl
  rw [h38]
  have hstep :
      Jvm.stepInstr mcfHooks (.invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J")
        ⟨38, [.i32 (mcfIntOffsetY offset * 8 + mcfIntOffsetX offset), .heapRef 0], locs1, jh0, hp⟩ =
      Sum.inl (some ⟨39, [.i64 (maskArr[(mcfIntOffsetY offset).toNat * 8 + (mcfIntOffsetX offset).toNat]'(by omega))],
        locs1, jh0, hp⟩) := by
    change (if (mcfIntOffsetY offset * 8 + mcfIntOffsetX offset).toBitVec.slt 0#32 = true then Sum.inr none
      else match maskArr[(mcfIntOffsetY offset * 8 + mcfIntOffsetX offset).toNat]? with
      | some v => Sum.inl (some (Jvm.JvmState.mk 39 [.i64 v] locs1 jh0 hp))
      | none => Sum.inr none) = _
    rw [hIdxSlt0, hGet]; rfl
  rw [mcf_resFast_step_nb rfl (by simp) hstep]
  rfl

theorem macroCellKt_getMaskArray_res_equiv (arrAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCellKt_getMaskArray_prog
        (initMcfState [] hp
          { statics := [(mcfMacroCellKtCls, "maskArray", .heapRef arrAddr)] }) =
        some (.heapRef arrAddr, endSt) := by
  jvm_prove

theorem macroCellKt_intOffsetFromBit_res_equiv (bit : UInt32) (hbit : bit.toNat < 64)
    (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 20 MacroCellKt_intOffsetFromBit_prog
        (initMcfState [(0, .i32 bit)] hp
          { objects := #[
              .objArray "androidx/compose/ui/unit/IntOffset" mcfExpectedIntOffsets,
              .instance "java/util/List" [("arr", .heapRef 0)]],
            statics := [(mcfMacroCellKtCls, "intOffsetList", .heapRef 1)] }) =
        some (.i64 (mcfPackIntOffset (mcfBitToX bit) (mcfBitToY bit)), endSt) := by
  apply Jvm.runJvmRes_exists_of_fast mcfHooks _ _ _ _ rfl
  dsimp only [initMcfState, Jvm.initJvmState, List.foldl]
  have hSlt0 : bit.toBitVec.slt 0#32 = false := mcf_u32_slt_zero_of_lt bit (by omega)
  have hGet : mcfExpectedIntOffsets[bit.toNat]? =
      some (.ext (.boxedIntOffset (mcfPackIntOffset (mcfBitToX bit) (mcfBitToY bit)))) := by
    have hlt : bit.toNat < mcfExpectedIntOffsets.size := by
      simp [mcfExpectedIntOffsets, hbit]
    rw [Array.getElem?_eq_getElem hlt]
    simp [mcfExpectedIntOffsets, UInt32.ofNat_toNat]
  let locs0 : Nat → McfVal := Jvm.setLocal (fun _ => .i32 0) 0 (.i32 bit)
  let locs1 := Jvm.setLocal locs0 1 (.i32 0)
  let jh0 : Jvm.JvmHeap McfExt :=
    { objects := #[
        .objArray "androidx/compose/ui/unit/IntOffset" mcfExpectedIntOffsets,
        .instance "java/util/List" [("arr", .heapRef 0)]],
      statics := [(mcfMacroCellKtCls, "intOffsetList", .heapRef 1)] }
  have hc0 : ∀ f,
      Jvm.runJvmResFast mcfHooks (f + 4) MacroCellKt_intOffsetFromBit_prog 0 MacroCellKt_intOffsetFromBit_prog
        ⟨0, [], locs0, jh0, hp⟩ =
      Jvm.runJvmResFast mcfHooks f MacroCellKt_intOffsetFromBit_prog 4 (MacroCellKt_intOffsetFromBit_prog.drop 4)
        ⟨4, [.i32 bit, .heapRef 1], locs1, jh0, hp⟩ := fun _ => rfl
  rw [hc0 16]
  have h4 : MacroCellKt_intOffsetFromBit_prog.drop 4 =
      .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" ::
      MacroCellKt_intOffsetFromBit_prog.drop 5 := rfl
  rw [h4]
  have hstep :
      Jvm.stepInstr mcfHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        ⟨4, [.i32 bit, .heapRef 1], locs1, jh0, hp⟩ =
      Sum.inl (some ⟨5, [.ext (.boxedIntOffset (mcfPackIntOffset (mcfBitToX bit) (mcfBitToY bit)))],
        locs1, jh0, hp⟩) := by
    change (if bit.toBitVec.slt 0#32 = true then Sum.inr none
      else match mcfExpectedIntOffsets[bit.toNat]? with
      | some v => Sum.inl (some (Jvm.JvmState.mk 5 [v] locs1 jh0 hp))
      | none => Sum.inr none) = _
    rw [hSlt0, hGet]; rfl
  rw [mcf_resFast_step_nb rfl (by simp) hstep]
  rfl

theorem macroCellKt_getIntOffsetList_res_equiv (listAddr : Nat) (hp : McfHeap) :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 10 MacroCellKt_getIntOffsetList_prog
        (initMcfState [] hp
          { statics := [(mcfMacroCellKtCls, "intOffsetList", .heapRef listAddr)] }) =
        some (.heapRef listAddr, endSt) := by
  jvm_prove

theorem macroCellKt_clinit_res_equiv :
    ∃ endSt,
      Jvm.runJvmRes mcfHooks 800 MacroCellKt_clinit_prog (initMcfState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcfMacroCellKtCls "maskArray" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? mcfMacroCellKtCls "intOffsetList" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 0 = some (.longArray mcfExpectedMaskArray) ∧
      endSt.jvmHeap.get? 1 = some (.objArray "androidx/compose/ui/unit/IntOffset" mcfExpectedIntOffsets) ∧
      endSt.jvmHeap.get? 2 = some (.instance "java/util/List" [("arr", .heapRef 1)]) := by
  jvm_prove

end Algorithm.KotlinJvmVerification
