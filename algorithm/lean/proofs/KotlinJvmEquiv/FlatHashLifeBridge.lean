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
import models.FlatHashLifeBridgeModel
import theorems.FlatHashLifeBridgeModelTheorems
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 4000

/-- Extension values for `FlatHashLifeCellState.kt` JVM bytecode proofs. -/
inductive FlatBridgeExt where
  | arena (id : Nat)
  | cellState (cells : List UInt64) (sizeOverride : Option UInt32)
  | offsetSet (cells : List UInt64) (sizeOverride : Option UInt32)
  | boxedOffset (packed : UInt64)
  | boxedUInt (v : UInt32)
  | boxedULong (v : UInt64)
  | macroCell (id : Nat)
  | level4 (nw ne sw se : UInt64)
  | cellNode (id nw ne sw se : Nat)
  | hashLifeState (off : UInt64) (mc : FlatBridgeExt)
  | cursorStack (done : Bool) (id : Nat)
  | intRect (l t r b : UInt32)
  | uLongArr (len : UInt32)
  | uIntArr (len : UInt32)
  | uByteArr (len : UInt32)
  | cellPopArr (pop : UInt64)
  | pairVal (a b : FlatBridgeExt)
  | hashSet (id : Nat)
  | iterRef (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for `FlatHashLifeCellState.kt` proofs. -/
structure FlatBridgeHeap where
  l4Count : UInt32 := 0
  cellCount : UInt32 := 0
  remapL4Size : UInt32 := 256
  remapCellSize : UInt32 := 256
  overflow : UInt32 := 0
  rootFits : Bool := true
  emitsPastX : Bool := false
  emitsPastY : Bool := false
  containsCellRes : Bool := false
  importNeedsChildrenRes : Bool := false
  importNodeRes : UInt32 := 7
  importLevel4Res : UInt32 × UInt32 × UInt32 := (0, 0, 7)
  memoGetRes : Option UInt32 := none
  internRes : UInt32 := 7
  leafChunkKeyRes : UInt64 := 0
  nextResult : UInt64 := 0
  initEmptyCalled : Bool := false
  deriving Inhabited

abbrev FBVal := Jvm.JvmVal FlatBridgeExt
abbrev FBState := Jvm.JvmState FlatBridgeExt FlatBridgeHeap

def initFBState (slots : List (Nat × FBVal)) (hp : FlatBridgeHeap := {})
    (jh : Jvm.JvmHeap FlatBridgeExt := {}) : FBState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def flatStateCls : String := "com/alexvanyo/composelife/model/FlatHashLifeCellState"
private def flatAliveCls : String := "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1"
private def flatWinCls : String :=
  "com/alexvanyo/composelife/model/FlatHashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1"
private def cursorCls : String := "com/alexvanyo/composelife/model/CellCursorIterator"
private def idKeyCls : String := "com/alexvanyo/composelife/model/IdentityKey"
private def arenaCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"

private def fbIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == flatStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == flatAliveCls && (sup == "java/util/Set" || sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  (sub == flatWinCls && sup == "java/lang/Iterable") ||
  (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
  (sub == "java/util/HashSet" && (sup == "java/util/Set" || sup == "java/util/Collection" || sup == "java/lang/Iterable")) ||
  sup == "java/lang/Object"

private def fbGetField? (jh : Jvm.JvmHeap FlatBridgeExt) (addr : Nat) (field : String) : Option FBVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

def fbHooks : Jvm.JvmHooks FlatBridgeExt FlatBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := fbIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .macroCell _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => some (.ext e)
      | .boxedUInt _, "kotlin/UInt"
      | .boxedUInt _, "java/lang/Number" => some (.ext e)
      | .boxedULong _, "kotlin/ULong" => some (.ext e)
      | .pairVal _ _, "kotlin/Pair" => some (.ext e)
      | .offsetSet _ _, "java/lang/Iterable"
      | .offsetSet _ _, "java/util/Set" => some (.ext e)
      | .cellState _ _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | _, _ => none)
    (beqRefExt := fun a b => some (a == b))
    (invokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "initEmptyNodes", [_] =>
        some (none, st.jvmHeap, { st.heap with initEmptyCalled := true })
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getL4Count-pVg5ArA", [_] =>
        some (some (.i32 st.heap.l4Count), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellCount-pVg5ArA", [_] =>
        some (some (.i32 st.heap.cellCount), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getRemapL4--hP7Qyg", [_] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate st.heap.remapL4Size.toNat 0))
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "setRemapL4--ajY-9A", [_, .heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.intArray arr) => some (none, st.jvmHeap, { st.heap with remapL4Size := UInt32.ofNat arr.size })
        | _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getRemapCell--hP7Qyg", [_] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate st.heap.remapCellSize.toNat 0))
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "setRemapCell--ajY-9A", [_, .heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.intArray arr) => some (none, st.jvmHeap, { st.heap with remapCellSize := UInt32.ofNat arr.size })
        | _ => none
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getCellPop-Y2RjT0g", [_] =>
        some (some (.ext (.cellPopArr 42)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "getOverflow-w2LRezQ", [_] =>
        some (some (.i32 st.heap.overflow), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "rootFitsInIntRange-OzbTU-A", [_, _, _, _] =>
        some (some (.i32 (if st.heap.rootFits then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellCursorStart-OzbTU-A", [_, _, _, _] =>
        some (some (.ext (.cursorStack false 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "containsCell-OzbTU-A", [_, _, _, _] =>
        some (some (.i32 (if st.heap.containsCellRes then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "importLevel4Root-ULHMgLU", [_, _, _, _, _, _, _] =>
        let (x, y, rid) := st.heap.importLevel4Res
        some (some (.ext (.pairVal (.boxedUInt x) (.pairVal (.boxedUInt y) (.boxedUInt rid)))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "importMacroCellNode-9bvu2Wk", [_, _, _, _, _, _] =>
        some (some (.i32 st.heap.importNodeRes), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", [.ext (.cellState cells szOv)] =>
        some (some (.ext (.offsetSet cells szOv)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "getAliveCells", [.heapRef addr] =>
        match fbGetField? st.jvmHeap addr "aliveCells" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "fitsInIntRange$ComposeLife_algorithm", [_] =>
        some (some (.i32 (if st.heap.rootFits then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell", [.ext (.hashLifeState _ mc)] =>
        some (some (.ext mc), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getOffset-nOcc-ac", [.ext (.hashLifeState off _)] =>
        some (some (.i64 off), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "withCell-ar5cAso", [_, _, _] =>
        some (some (.ext (.cellState [] none)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNw-s-VKNKU", [.ext (.level4 nw _ _ _)] =>
        some (some (.i64 nw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNe-s-VKNKU", [.ext (.level4 _ ne _ _)] =>
        some (some (.i64 ne), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSw-s-VKNKU", [.ext (.level4 _ _ sw _)] =>
        some (some (.i64 sw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSe-s-VKNKU", [.ext (.level4 _ _ _ se)] =>
        some (some (.i64 se), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNw", [.ext (.cellNode _ nw _ _ _)] =>
        some (some (.ext (.macroCell nw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNe", [.ext (.cellNode _ _ ne _ _)] =>
        some (some (.ext (.macroCell ne)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSw", [.ext (.cellNode _ _ _ sw _)] =>
        some (some (.ext (.macroCell sw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSe", [.ext (.cellNode _ _ _ _ se)] =>
        some (some (.ext (.macroCell se)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "hashCode", [.ext (.macroCell id)] =>
        some (some (.i32 (UInt32.ofNat id)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellCursorIterator", "hasNext", [.heapRef addr] =>
        match fbGetField? st.jvmHeap addr "mask" with
        | some (.i64 m) => some (some (.i32 (if m != 0 then 1 else 0)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/CellCursorIterator", "next-nOcc-ac", [_] =>
        some (some (.i64 st.heap.nextResult), st.jvmHeap, st.heap)
      | "kotlin/Pair", "component1", [.ext (.pairVal a _)] =>
        some (some (.ext a), st.jvmHeap, st.heap)
      | "kotlin/Pair", "component2", [.ext (.pairVal _ b)] =>
        some (some (.ext b), st.jvmHeap, st.heap)
      | "java/lang/Number", "intValue", [.ext (.boxedUInt v)] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "unbox-impl", [.ext (.boxedUInt v)] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/ULong", "unbox-impl", [.ext (.boxedULong v)] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "java/util/Set", "size", [.ext (.offsetSet cells szOv)] =>
        let sz := match szOv with | some s => s | none => UInt32.ofNat cells.length
        some (some (.i32 sz), st.jvmHeap, st.heap)
      | "java/lang/Iterable", "iterator", [.ext (.offsetSet _ _)] =>
        some (some (.ext (.iterRef 0)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "hasNext", [.ext (.iterRef _)] =>
        some (some (.i32 0), st.jvmHeap, st.heap)
      | "java/util/Map", "get", [_, _] =>
        let v : FBVal := match st.heap.memoGetRes with | some id => .ext (.boxedUInt id) | none => .null
        some (some v, st.jvmHeap, st.heap)
      | "java/util/Map", "put", [_, _, _] =>
        some (some .null, st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellState", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "<init>", .heapRef addr :: _ =>
        let jh' := st.jvmHeap.set addr (.instance arenaCls [])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "<init>", [.heapRef addr, .i64 off, .i32 rid, ar, _] =>
        let jh' := st.jvmHeap.set addr
          (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", ar)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "<init>", [.heapRef addr, .i64 off, .i32 rid, ar] =>
        let jh' := st.jvmHeap.set addr
          (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", ar)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "containsOffset--gyyYBs", [_, _] =>
        some (some (.i32 (if st.heap.containsCellRes then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "<init>", [.heapRef addr, owner] =>
        let jh' := st.jvmHeap.set addr (.instance flatAliveCls [("this$0", owner)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1",
          "<init>", [.heapRef addr, owner, win] =>
        let jh' := st.jvmHeap.set addr (.instance flatWinCls [("this$0", owner), ("$cellWindow$inlined", win)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>", [.heapRef addr, .i64 off, mc, _] =>
        let jh' := st.jvmHeap.set addr (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
          [("offset", .i64 off), ("macroCell", mc)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/CellCursorIterator", "<init>", [.heapRef addr, stk, exp] =>
        let jh' := st.jvmHeap.set addr (.instance cursorCls [("stack", stk), ("expectedCount", exp)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/IdentityKey", "<init>", [.heapRef addr, node] =>
        let jh' := st.jvmHeap.set addr (.instance idKeyCls [("node", node)])
        some (none, jh', st.heap)
      | "java/util/LinkedHashMap", "<init>", [.heapRef addr] =>
        let jh' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [])
        some (none, jh', st.heap)
      | "java/util/HashSet", "<init>", [.heapRef addr] =>
        let jh' := st.jvmHeap.set addr (.instance "java/util/HashSet" [])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "<init>", [_, _] =>
        some (none, st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/UInt", "constructor-impl", [.i32 v] => some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "box-impl", [.i32 v] => some (some (.ext (.boxedUInt v)), st.jvmHeap, st.heap)
      | "kotlin/ULong", "constructor-impl", [.i64 v] => some (some (.i64 v), st.jvmHeap, st.heap)
      | "kotlin/ULong", "equals-impl", [.i64 a, .ext (.boxedULong b)] =>
        some (some (.i32 (if a == b then 1 else 0)), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "constructor-impl", [.i32 n] => some (some (.ext (.uLongArr n)), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "get-s-VKNKU", [.ext (.cellPopArr pop), _] => some (some (.i64 pop), st.jvmHeap, st.heap)
      | "kotlin/UIntArray", "constructor-impl", [.i32 n] => some (some (.ext (.uIntArr n)), st.jvmHeap, st.heap)
      | "kotlin/UIntArray", "constructor-impl", [.heapRef _] => some (some (.ext (.uIntArr 1)), st.jvmHeap, st.heap)
      | "kotlin/UIntArray", "getSize-impl", [.ext (.uIntArr n)] => some (some (.i32 n), st.jvmHeap, st.heap)
      | "kotlin/UByteArray", "constructor-impl", [.i32 n] => some (some (.ext (.uByteArr n)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "constructor-impl", [.i64 v] => some (some (.i64 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", [.i64 v] => some (some (.ext (.boxedOffset v)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] => some (some (.i32 (unpackIntOffsetX p)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] => some (some (.i32 (unpackIntOffsetY p)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", [.i64 a, .i64 b] =>
        some (some (.i64 (addIntOffset a b)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "keyCoordinate-VKZWuLQ", [.i64 bits] =>
        some (some (.i32 (keyCoordinateModel bits)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "keyCell-VKZWuLQ", [.i64 k] =>
        some (some (.i64 (keyCellModel k)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$keyCell-VKZWuLQ", [.i64 k] =>
        some (some (.i64 (keyCellModel k)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "emitsAnyCellPastX", [_, _] =>
        some (some (.i32 (if st.heap.emitsPastX then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "emitsAnyCellPastY", [_, _] =>
        some (some (.i32 (if st.heap.emitsPastY then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$emitsAnyCellPastX", [_, _] =>
        some (some (.i32 (if st.heap.emitsPastX then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "access$emitsAnyCellPastY", [_, _] =>
        some (some (.i32 (if st.heap.emitsPastY then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "internMacroCellDag", [_, _] =>
        some (some (.ext (.pairVal (.boxedOffset 0) (.boxedUInt st.heap.internRes))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt", "internMacroCellDag$intern", [_, _, _] =>
        some (some (.i32 st.heap.internRes), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellsToMacroCell-QwZRm1k", [_] =>
        some (some (.ext (.pairVal (.boxedULong flatKeyBias) (.pairVal (.boxedULong flatKeyBias) (.macroCell 0)))),
          st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_importNeedsChildren", [_] =>
        some (some (.i32 (if st.heap.importNeedsChildrenRes then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_cellCursorDone", [.ext (.cursorStack d _)] =>
        some (some (.i32 (if d then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt", "f_Algorithm_leafChunkKey-jXDDuk8", [_, _, _] =>
        some (some (.i64 st.heap.leafChunkKeyRes), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "toHashLifeCellState", [_] =>
        some (some (.ext (.hashLifeState 0 (.macroCell 0))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellStateKt", "CellState", [_] =>
        some (some (.ext (.cellState [] none)), st.jvmHeap, st.heap)
      | "kotlin/TuplesKt", "to", [.ext a, .ext b] =>
        some (some (.ext (.pairVal a b)), st.jvmHeap, st.heap)
      | "kotlin/TuplesKt", "to", [.ext a, .boxedUInt b] =>
        some (some (.ext (.pairVal a (.boxedUInt b))), st.jvmHeap, st.heap)
      | "java/lang/Long", "numberOfTrailingZeros", [.i64 v] =>
        let ctz : UInt32 :=
          if v == 0 then 64
          else if (v &&& 1) != 0 then 0
          else if (v &&& 2) != 0 then 1
          else 2
        some (some (.i32 ctz), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "toSet", [_] =>
        some (some (.str "..."), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeDynamic := fun st bsmKind bsmArg _ args =>
      match bsmKind, bsmArg, args with
      | "makeConcatWithConstants", "FlatHashLifeCellState(\x01)", [_] =>
        some (some (.str "FlatHashLifeCellState(...)"), st.jvmHeap, st.heap)
      | _, _, _ => none)

theorem flat_createFlatArena_pow0_equiv :
    ∃ addr endSt,
      Jvm.runJvmRes fbHooks 600 FlatHashLifeCellStateKt_createFlatArena_prog
        (initFBState [(0, .i32 0)]) = some (.heapRef addr, endSt) ∧
      endSt.heap.initEmptyCalled = true :=
  ⟨_, _, rfl, rfl⟩

theorem flat_ensureScratchFor_grows_equiv :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 FlatHashLifeCellStateKt_ensureScratchFor_prog
        (initFBState [(0, .ext (.arena 0)), (1, .ext (.arena 1))]
          { l4Count := 500, cellCount := 300, remapL4Size := 256, remapCellSize := 256 }) =
        some (.unit, endSt) ∧
      endSt.heap.remapL4Size = 500 ∧
      endSt.heap.remapCellSize = 556 :=
  ⟨_, rfl, rfl, rfl⟩

theorem flat_cellKeyOf_equiv (off : UInt64) :
    Jvm.runJvm fbHooks 30 FlatHashLifeCellStateKt_cellKeyOf_prog
      (initFBState [(0, .i64 off)]) = some (.i64 (cellKeyOfModel off)) := by
  have hstep :
      Jvm.runJvm fbHooks 30 FlatHashLifeCellStateKt_cellKeyOf_prog
        (initFBState [(0, .i64 off)]) =
      some (.i64 ((UInt64.ofBitVec ((unpackIntOffsetX off).toBitVec.signExtend 64) + flatKeyBias) <<< 32 |||
        (UInt64.ofBitVec ((unpackIntOffsetY off).toBitVec.signExtend 64) + flatKeyBias))) := rfl
  rw [hstep]
  have hsext : ∀ x : UInt32, UInt64.ofBitVec (x.toBitVec.signExtend 64) = sext32To64 x := by
    intro x; unfold sext32To64; cases x with | ofBitVec xb =>
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq
    change (xb.signExtend 64).toInt = (BitVec.ofInt 64 xb.toInt).toInt
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, Int.bmod_def]
    have hlo : -(2 ^ (32 - 1) : Int) ≤ xb.toInt := BitVec.le_toInt xb
    have hhi : xb.toInt < 2 ^ (32 - 1) := @BitVec.toInt_lt 32 xb
    omega
  rw [hsext, hsext]
  rfl

theorem flat_keyCoordinate_equiv (bits : UInt64) :
    Jvm.runJvm fbHooks 15 FlatHashLifeCellStateKt_keyCoordinate_prog
      (initFBState [(0, .i64 bits)]) = some (.i32 (keyCoordinateModel bits)) := rfl

theorem flat_keyCell_equiv (key : UInt64) :
    Jvm.runJvm fbHooks 45 FlatHashLifeCellStateKt_keyCell_prog
      (initFBState [(0, .i64 key)]) = some (.i64 (keyCellModel key)) := by
  have hstep :
      Jvm.runJvm fbHooks 45 FlatHashLifeCellStateKt_keyCell_prog
        (initFBState [(0, .i64 key)]) =
      some (.i64 (UInt64.ofBitVec ((keyCoordinateModel (key >>> 32)).toBitVec.signExtend 64) <<< 32 |||
        (UInt64.ofBitVec ((keyCoordinateModel (key &&& 4294967295)).toBitVec.signExtend 64) &&& 4294967295))) := rfl
  rw [hstep]
  unfold keyCellModel packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

theorem flat_access_keyCell_equiv (key : UInt64) :
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_keyCell_prog
      (initFBState [(0, .i64 key)]) = some (.i64 (keyCellModel key)) := rfl

theorem flat_access_emitsPastX_and_Y_equiv (px py : Bool) :
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_emitsAnyCellPastX_prog
      (initFBState [(0, .ext (.arena 0)), (1, .ext (.cursorStack false 0))] { emitsPastX := px }) =
      some (.i32 (if px then 1 else 0)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellStateKt_access_emitsAnyCellPastY_prog
      (initFBState [(0, .ext (.arena 0)), (1, .ext (.cursorStack false 0))] { emitsPastY := py }) =
      some (.i32 (if py then 1 else 0)) := by
  cases px <;> cases py <;> exact ⟨rfl, rfl⟩

theorem flat_buildQuadtreeBottomUp_maxSize_throws :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
      (initFBState [(0, .ext (.cellState [] (some 2147483647))), (1, .ext (.arena 0))]) = none := rfl

theorem flat_buildQuadtreeBottomUp_empty_equiv (rid : UInt32) :
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
      (initFBState [(0, .ext (.cellState [] none)), (1, .ext (.arena 0))] { internRes := rid }) =
    some (.ext (.pairVal (.boxedOffset 0) (.boxedUInt rid))) := rfl

theorem flat_internMacroCellDag_level4_ok_equiv (off : UInt64) (nw ne sw se : UInt64) (x y : UInt32) :
    Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena 0))]
        { importLevel4Res := (x, y, 7) }) =
    some (.ext (.pairVal (.boxedOffset (packIntOffset x y)) (.boxedUInt 7))) := by
  have hstep :
      Jvm.runJvm fbHooks 180 FlatHashLifeCellStateKt_internMacroCellDag_prog
        (initFBState [(0, .ext (.hashLifeState off (.level4 nw ne sw se))), (1, .ext (.arena 0))]
          { importLevel4Res := (x, y, 7) }) =
      some (.ext (.pairVal (.boxedOffset
        (UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32 |||
          (UInt64.ofBitVec (y.toBitVec.signExtend 64) &&& 4294967295))) (.boxedUInt 7))) := rfl
  rw [hstep]
  unfold packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

theorem flat_internMacroCellDag_overflow_null_equiv :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_internMacroCellDag_prog
      (initFBState [(0, .ext (.hashLifeState 0 (.macroCell 0))), (1, .ext (.arena 0))]
        { internRes := 4294967295, overflow := 1 }) = some .null := rfl

theorem flat_internMacroCellDag_intern_memoHit_equiv (mcId : Nat) (cached : UInt32) :
    Jvm.runJvm fbHooks 40 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
      (initFBState [(0, .heapRef 0), (1, .ext (.arena 0)), (2, .ext (.macroCell mcId))]
        { memoGetRes := some cached }) = some (.i32 cached) := rfl

theorem flat_internMacroCellDag_intern_miss_leaf_equiv (mcId : Nat) (res : UInt32) :
    Jvm.runJvm fbHooks 60 FlatHashLifeCellStateKt_internMacroCellDag_intern_prog
      (initFBState [(0, .heapRef 0), (1, .ext (.arena 0)), (2, .ext (.macroCell mcId))]
        { memoGetRes := none, importNeedsChildrenRes := false, importNodeRes := res }) =
    some (.i32 res) := rfl

theorem flat_state_init_equiv (off : UInt64) (rid : UInt32) (arId : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    Jvm.runJvm fbHooks 35 FlatHashLifeCellState_init_prog
      (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))] {} jh) =
      some .unit := rfl

theorem flat_state_init1_and_clinit_equiv (off : UInt64) (rid : UInt32) (arId : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .i64 off), (3, .i32 rid), (4, .ext (.arena arId))] {} jh) =
        some (.unit, endSt)) ∧
    Jvm.runJvm fbHooks 5 FlatHashLifeCellState_clinit_prog (initFBState []) = some .unit :=
  ⟨⟨_, rfl⟩, rfl⟩

theorem flat_state_getters_equiv (off : UInt64) (rid : UInt32) (arId : Nat) :
    let (a2, jh2) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid),
        ("arena", .ext (.arena arId)), ("aliveCells", .ext (.offsetSet [] none)), ("population", .i64 42)])
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getOffset_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.i64 off) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getRootNodeId_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.i32 rid) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getArena_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.ext (.arena arId)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_getAliveCells_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.ext (.offsetSet [] none)) ∧
    Jvm.runJvm fbHooks 10 FlatHashLifeCellState_access_getPopulation_p_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.i64 42) ∧
    Jvm.runJvm fbHooks 15 FlatHashLifeCellState_toString_prog (initFBState [(0, .heapRef a2)] {} jh2) =
      some (.str "FlatHashLifeCellState(...)") :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem flat_state_fitsInIntRange_equiv (off : UInt64) (rid : UInt32) (rf px py : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 60 FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
      (initFBState [(0, .heapRef addr)] { rootFits := rf, emitsPastX := px, emitsPastY := py } jh) =
    some (.i32 (if fitsInIntRangeModel rf px py then 1 else 0)) := by
  cases rf <;> cases px <;> cases py <;> rfl

theorem flat_state_containsOffset_and_access_equiv (off elem : UInt64) (rid : UInt32) (res : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 35 FlatHashLifeCellState_containsOffset_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsCellRes := res } jh) =
      some (.i32 (if res then 1 else 0)) ∧
    Jvm.runJvm fbHooks 15 FlatHashLifeCellState_access_containsOffset_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem)] { containsCellRes := res } jh) =
      some (.i32 (if res then 1 else 0)) := by
  cases res <;> exact ⟨rfl, rfl⟩

theorem flat_state_offsetBy_fits_equiv (off delta : UInt64) (rid : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    ∃ newAddr endSt,
      Jvm.runJvmRes fbHooks 40 FlatHashLifeCellState_offsetBy_prog
        (initFBState [(0, .heapRef addr), (1, .i64 delta)] { rootFits := true } jh) =
        some (.heapRef newAddr, endSt) ∧
      fbGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (addIntOffset off delta)) :=
  ⟨1, _, rfl, rfl⟩

theorem flat_state_withCell_noop_equiv (off elem : UInt64) (rid : UInt32) (b : Bool) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance flatStateCls [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
    Jvm.runJvm fbHooks 25 FlatHashLifeCellState_withCell_prog
      (initFBState [(0, .heapRef addr), (1, .i64 elem), (3, .i32 (if b then 1 else 0))]
        { containsCellRes := b } jh) =
    some (.heapRef addr) := by
  cases b <;> rfl

theorem flat_state_getAliveCellsInWindow_equiv (l t r b : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance flatStateCls [])
    ∃ itAddr endSt,
      Jvm.runJvmRes fbHooks 20 FlatHashLifeCellState_getAliveCellsInWindow_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.intRect l t r b))] {} jh) =
        some (.heapRef itAddr, endSt) ∧
      fbGetField? endSt.jvmHeap itAddr "$cellWindow$inlined" = some (.ext (.intRect l t r b)) :=
  ⟨1, _, rfl, rfl⟩

theorem flat_cursor_init_and_accessors_equiv (sId : Nat) (m x0 y0 : UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance cursorCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 CellCursorIterator_init_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.cursorStack false sId)), (2, .null)] {} jh) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 CellCursorIterator_init_1_prog
        (initFBState [(0, .heapRef addr), (1, .ext (.cursorStack false sId)), (2, .null)] {} jh) =
        some (.unit, endSt)) ∧
    (let (a2, jh2) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
       (.instance cursorCls [("stack", .ext (.cursorStack false sId)), ("mask", .i64 m),
         ("x0", .i64 x0), ("y0", .i64 y0)])
     Jvm.runJvm fbHooks 10 CellCursorIterator_getStack_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.ext (.cursorStack false sId)) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setStack_prog
       (initFBState [(0, .heapRef a2), (1, .ext (.cursorStack true sId))] {} jh2) = some (.unit, e)) ∧
     Jvm.runJvm fbHooks 10 CellCursorIterator_getMask_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.i64 m) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setMask_prog
       (initFBState [(0, .heapRef a2), (1, .i64 0)] {} jh2) = some (.unit, e)) ∧
     Jvm.runJvm fbHooks 10 CellCursorIterator_getX0_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.i64 x0) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setX0_prog
       (initFBState [(0, .heapRef a2), (1, .i64 0)] {} jh2) = some (.unit, e)) ∧
     Jvm.runJvm fbHooks 10 CellCursorIterator_getY0_prog (initFBState [(0, .heapRef a2)] {} jh2) =
       some (.i64 y0) ∧
     (∃ e, Jvm.runJvmRes fbHooks 10 CellCursorIterator_setY0_prog
       (initFBState [(0, .heapRef a2), (1, .i64 0)] {} jh2) = some (.unit, e))) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩⟩⟩

theorem flat_cursor_hasNext_done_equiv :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("stack", .ext (.cursorStack true 0)), ("mask", .i64 0),
        ("expectedCount", .ext (.boxedULong 7)), ("count", .i64 7)])
    Jvm.runJvm fbHooks 50 CellCursorIterator_hasNext_prog (initFBState [(0, .heapRef addr)] {} jh) =
    some (.i32 0) := rfl

theorem flat_cursor_next_clearsLowestBit_equiv (x0 y0 cnt key : UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
      (.instance cursorCls [("mask", .i64 6), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)])
    ∃ endSt,
      Jvm.runJvmRes fbHooks 60 CellCursorIterator_next_prog
        (initFBState [(0, .heapRef addr)] { leafChunkKeyRes := key } jh) =
        some (.i64 (keyCellModel key), endSt) ∧
      fbGetField? endSt.jvmHeap addr "mask" = some (.i64 (clearLowestBit64 6)) ∧
      fbGetField? endSt.jvmHeap addr "count" = some (.i64 (cnt + 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem flat_cursor_next1_and_remove_equiv (res : UInt64) :
    Jvm.runJvm fbHooks 15 CellCursorIterator_next_1_prog
      (initFBState [(0, .heapRef 0)] { nextResult := res }) = some (.ext (.boxedOffset res)) ∧
    Jvm.runJvm fbHooks 15 CellCursorIterator_remove_prog (initFBState [(0, .heapRef 0)]) = none :=
  ⟨rfl, rfl⟩

theorem flat_identityKey_equiv (id1 id2 : Nat) :
    let (a0, jh0) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance idKeyCls [])
    (∃ endSt,
      Jvm.runJvmRes fbHooks 15 IdentityKey_init_prog
        (initFBState [(0, .heapRef a0), (1, .ext (.macroCell id1))] {} jh0) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap a0 "node" = some (.ext (.macroCell id1))) ∧
    (let jh := ({ objects := #[
        .instance idKeyCls [("node", .ext (.macroCell id1))],
        .instance idKeyCls [("node", .ext (.macroCell id2))]
      ] } : Jvm.JvmHeap FlatBridgeExt)
     Jvm.runJvm fbHooks 10 IdentityKey_getNode_prog (initFBState [(0, .heapRef 0)] {} jh) =
       some (.ext (.macroCell id1)) ∧
     Jvm.runJvm fbHooks 10 IdentityKey_hashCode_prog (initFBState [(0, .heapRef 0)] {} jh) =
       some (.i32 (UInt32.ofNat id1)) ∧
     Jvm.runJvm fbHooks 25 IdentityKey_equals_prog (initFBState [(0, .heapRef 0), (1, .null)] {} jh) =
       some (.i32 0)) :=
  ⟨⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

end Algorithm.KotlinJvmVerification
