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
import models.HashLifeBridgeModel
import theorems.HashLifeBridgeModelTheorems
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 20000

/-- Extension values for `MacroCell.jb.kt` and `HashLifeCellState.kt` JVM bytecode proofs. -/
inductive HLBridgeExt where
  | cellState (cells : List UInt64)
  | offsetSet (cells : List UInt64)
  | boxedOffset (packed : UInt64)
  | offsetList (elems : List UInt64)
  | macroCell (level : UInt32) (size : UInt64) (tag : Nat)
  | level4 (nw ne sw se : UInt64) (size : UInt64)
  | cellNode (level : UInt32) (size : UInt64) (nw ne sw se : Nat)
  | intRect (l t r b : UInt32)
  | seqScope (id : Nat)
  | cont (id : Nat)
  | suspended
  | unitObj
  | iterObj (id : Nat)
  | iterRef (id : Nat)
  | intOffsetList
  | maskArr
  | level4Companion
  | cellNodeCompanion
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for `MacroCell.jb.kt` and `HashLifeCellState.kt` proofs. -/
structure HLBridgeHeap where
  iters : List (Nat × List (Jvm.JvmVal HLBridgeExt)) := []
  lists : List (Nat × List (Jvm.JvmVal HLBridgeExt)) := []
  nextIterId : Nat := 0
  nextListId : Nat := 0
  yielded : List UInt64 := []
  expandTag : Nat → Nat := fun t => t + 1
  withCellTag : Nat → UInt32 → UInt32 → Bool → Nat := fun t _ _ _ => t
  createNodeTag : UInt64 → UInt32 → Nat := fun _ lv => lv.toNat
  deriving Inhabited

abbrev HLVal := Jvm.JvmVal HLBridgeExt
abbrev HLState := Jvm.JvmState HLBridgeExt HLBridgeHeap

def initHLState (slots : List (Nat × HLVal)) (hp : HLBridgeHeap := {})
    (jh : Jvm.JvmHeap HLBridgeExt := {}) : HLState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def hlStateCls : String := "com/alexvanyo/composelife/model/HashLifeCellState"
private def hlYieldCls : String := "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1"
private def hlIterCls : String := "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1"
private def hlAliveCls : String := "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1"
private def hlWinIterCls : String :=
  "com/alexvanyo/composelife/model/HashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1"

private def hlIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == hlStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == hlAliveCls && (sup == "java/util/Set" || sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  (sub == hlWinIterCls && sup == "java/lang/Iterable") ||
  (sub == hlIterCls && sup == "kotlin/jvm/functions/Function2") ||
  (sub == "java/util/ArrayList" &&
    (sup == "java/util/List" || sup == "java/util/Collection" || sup == "java/lang/Iterable")) ||
  sup == "java/lang/Object"

private def hlGetField? (jh : Jvm.JvmHeap HLBridgeExt) (addr : Nat) (field : String) : Option HLVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def hlGetList (hp : HLBridgeHeap) (id : Nat) : List HLVal :=
  match hp.lists.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def hlSetList (hp : HLBridgeHeap) (id : Nat) (xs : List HLVal) : HLBridgeHeap :=
  { hp with lists := (id, xs) :: hp.lists.filter (fun p => p.1 != id) }

private def hlGetIter (hp : HLBridgeHeap) (id : Nat) : List HLVal :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def hlSetIter (hp : HLBridgeHeap) (id : Nat) (xs : List HLVal) : HLBridgeHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

private def intOffsetFromBitPacked (i : UInt32) : UInt64 :=
  packIntOffset (i % 8) (i / 8)

def hlBridgeHooks : Jvm.JvmHooks HLBridgeExt HLBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := hlIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node" => true
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => some (.ext e)
      | .offsetSet _, "java/util/Set"
      | .offsetSet _, "java/util/Collection"
      | .offsetSet _, "java/lang/Iterable" => some (.ext e)
      | .cellState _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | _, _ => none)
    (beqRefExt := fun a b => some (a == b))
    (getStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "Companion" =>
        some (.ext .level4Companion)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "Companion" =>
        some (.ext .cellNodeCompanion)
      | "kotlin/Unit", "INSTANCE" =>
        some (.ext .unitObj)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (invokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", [.ext (.cellState cells)] =>
        some (some (.ext (.offsetSet cells)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getAliveCells", [.heapRef addr] =>
        match hlGetField? st.jvmHeap addr "aliveCells" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell", [.heapRef addr] =>
        match hlGetField? st.jvmHeap addr "macroCell" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getOffset-nOcc-ac", [.heapRef addr] =>
        match hlGetField? st.jvmHeap addr "offset" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "offsetBy--gyyYBs", [.heapRef addr, .i64 delta] =>
        match hlGetField? st.jvmHeap addr "offset", hlGetField? st.jvmHeap addr "macroCell" with
        | some (.i64 cur), some mc =>
          let (newAddr, jh') := st.jvmHeap.alloc
            (.instance hlStateCls [("offset", .i64 (addIntOffset cur delta)), ("macroCell", mc)])
          some (some (.heapRef newAddr), jh', st.heap)
        | _, _ => none
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", [.ext (.macroCell lv _ _)] =>
        some (some (.i32 lv), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", [.ext (.level4 _ _ _ _ _)] =>
        some (some (.i32 4), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", [.ext (.cellNode lv _ _ _ _ _)] =>
        some (some (.i32 lv), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", [.ext (.macroCell _ sz _)] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", [.ext (.level4 _ _ _ _ sz)] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", [.ext (.cellNode _ sz _ _ _ _)] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", "invoke-2jIhpxI",
          [.ext .level4Companion, .i64 nw, .i64 ne, .i64 sw, .i64 se] =>
        some (some (.ext (.level4 nw ne sw se 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion", "invoke",
          [.ext .cellNodeCompanion, .ext (.macroCell lv _ nw), .ext (.macroCell _ _ ne),
           .ext (.macroCell _ _ sw), .ext (.macroCell _ _ se)] =>
        some (some (.ext (.cellNode (lv + 1) 0 nw ne sw se)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", [.ext (.boxedOffset packed)] =>
        some (some (.i64 packed), st.jvmHeap, st.heap)
      | "kotlin/sequences/SequenceScope", "yield", [.ext (.seqScope _), .ext (.boxedOffset packed), _] =>
        some (some (.ext .unitObj), st.jvmHeap, { st.heap with yielded := st.heap.yielded ++ [packed] })
      | _, _, _ => none)
    (invokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "java/util/List", "get", [.ext .intOffsetList, .i32 idx] =>
        some (some (.ext (.boxedOffset (intOffsetFromBitPacked idx))), st.jvmHeap, st.heap)
      | "java/util/Set", "contains", [.ext (.offsetSet cells), .ext (.boxedOffset p)] =>
        some (some (.i32 (if cells.contains p then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Collection", "isEmpty", [.ext (.offsetList xs)] =>
        some (some (.i32 (if xs.isEmpty then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Collection", "size", [.ext (.offsetList xs)] =>
        some (some (.i32 (UInt32.ofNat xs.length)), st.jvmHeap, st.heap)
      | "java/util/Collection", "iterator", [.ext (.offsetList xs)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, xs.map (fun p => .ext (.boxedOffset p))) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/lang/Iterable", "iterator", [.ext (.offsetSet cells)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, cells.map (fun p => .ext (.boxedOffset p))) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/util/Iterator", "hasNext", [.ext (.iterRef id)] =>
        some (some (.i32 (if (hlGetIter st.heap id).isEmpty then 0 else 1)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "next", [.ext (.iterRef id)] =>
        match hlGetIter st.heap id with
        | x :: rest => some (some x, st.jvmHeap, hlSetIter st.heap id rest)
        | [] => none
      | "java/util/Collection", "add", [.heapRef addr, v] =>
        match hlGetField? st.jvmHeap addr "listId" with
        | some (.i32 id) =>
          let cur := hlGetList st.heap id.toNat
          some (some (.i32 1), st.jvmHeap, hlSetList st.heap id.toNat (cur ++ [v]))
        | _ => none
      | _, _, _ => none)
    (invokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellState", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>", [.heapRef addr, .i64 off, mc, _] =>
        let jh' := st.jvmHeap.set addr (.instance hlStateCls [("offset", .i64 off), ("macroCell", mc)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>", [.heapRef addr, .i64 off, mc] =>
        let jh' := st.jvmHeap.set addr (.instance hlStateCls [("offset", .i64 off), ("macroCell", mc)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "<init>", [.heapRef addr, owner] =>
        let jh' := st.jvmHeap.set addr (.instance hlAliveCls [("this$0", owner)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1",
          "<init>", [.heapRef addr, owner, win] =>
        let jh' := st.jvmHeap.set addr (.instance hlWinIterCls [("this$0", owner), ("$cellWindow$inlined", win)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1", "<init>", [.heapRef addr, c] =>
        let jh' := st.jvmHeap.set addr (.instance hlYieldCls [("label", .i32 0), ("result", .ext .unitObj), ("cont", c)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1", "<init>",
          [.heapRef addr, mc, win, lv, _, off, diff, _] =>
        let jh' := st.jvmHeap.set addr
          (.instance hlIterCls [("mc", mc), ("win", win), ("lv", lv), ("off", off), ("diff", diff)])
        some (none, jh', st.heap)
      | "java/util/ArrayList", "<init>", [.heapRef addr, _] =>
        let id := st.heap.nextListId
        let hp' := { st.heap with lists := (id, []) :: st.heap.lists, nextListId := id + 1 }
        let jh' := st.jvmHeap.set addr (.instance "java/util/ArrayList" [("listId", .i32 (UInt32.ofNat id))])
        some (none, jh', hp')
      | _, _, _ => none)
    (invokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/MacroCellKt", "getIntOffsetList", [] =>
        some (some (.ext .intOffsetList), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellKt", "getMaskArray", [] =>
        some (some (.ext .maskArr), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellKt", "withCell",
          [.ext (.macroCell lv sz tag), .i32 tx, .i32 ty, .i32 b] =>
        some (some (.ext (.macroCell lv sz (st.heap.withCellTag tag tx ty (b != 0)))), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "get-s-VKNKU", [.ext .maskArr, .i32 idx] =>
        some (some (.i64 ((1 : UInt64) <<< idx.toUInt64)), st.jvmHeap, st.heap)
      | "kotlin/ULong", "constructor-impl", [.i64 v] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "constructor-impl", [.i32 v] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "constructor-impl", [.i64 v] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", [.i64 v] =>
        some (some (.ext (.boxedOffset v)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", [.i64 a, .i64 b] =>
        some (some (.i64 (addIntOffset a b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "minus-qkQi6aY", [.i64 a, .i64 b] =>
        some (some (.i64 (subIntOffset a b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] =>
        some (some (.i32 (unpackIntOffsetX p)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] =>
        some (some (.i32 (unpackIntOffsetY p)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getLeft-impl", [.ext (.intRect l _ _ _)] =>
        some (some (.i32 l), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getTop-impl", [.ext (.intRect _ t _ _)] =>
        some (some (.i32 t), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getRight-impl", [.ext (.intRect _ _ r _)] =>
        some (some (.i32 r), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getBottom-impl", [.ext (.intRect _ _ _ b)] =>
        some (some (.i32 b), st.jvmHeap, st.heap)
      | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", [] =>
        some (some (.ext .suspended), st.jvmHeap, st.heap)
      | "kotlin/ResultKt", "throwOnFailure", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/InlineMarker", "mark", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlin/sequences/SequencesKt", "iterator", [.heapRef addr] =>
        some (some (.ext (.iterObj addr)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "createMacroCell-70tqf50", [_, .i64 off, .i32 lv] =>
        some (some (.ext (.macroCell lv 0 (st.heap.createNodeTag off lv))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_minimumMacroCellLevel-WZ4Q5Ns", [.i32 _] =>
        some (some (.i32 4), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_expandCentered",
          [.ext (.macroCell lv sz tag)] =>
        some (some (.ext (.macroCell (lv + 1) sz (st.heap.expandTag tag))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "expandCentered", [.heapRef addr] =>
        match hlGetField? st.jvmHeap addr "offset", hlGetField? st.jvmHeap addr "macroCell" with
        | some (.i64 off), some (.ext (.macroCell lv sz tag)) =>
          let newOff := hashLifeExpandOffset off lv
          let newMc := HLBridgeExt.macroCell (lv + 1) sz (st.heap.expandTag tag)
          let (newAddr, jh') := st.jvmHeap.alloc
            (.instance hlStateCls [("offset", .i64 newOff), ("macroCell", .ext newMc)])
          some (some (.heapRef newAddr), jh', st.heap)
        | _, _ => none
      | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault", [_, .i32 d] =>
        some (some (.i32 d), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "minOrNull", [.heapRef addr] =>
        match hlGetField? st.jvmHeap addr "listId" with
        | some (.i32 id) =>
          match hlGetList st.heap id.toNat with
          | [] => some (some .null, st.jvmHeap, st.heap)
          | v :: _ => some (some v, st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/collections/CollectionsKt", "maxOrNull", [.heapRef addr] =>
        match hlGetField? st.jvmHeap addr "listId" with
        | some (.i32 id) =>
          match hlGetList st.heap id.toNat with
          | [] => some (some .null, st.jvmHeap, st.heap)
          | v :: _ => some (some v, st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/collections/CollectionsKt", "toSet", [_] =>
        some (some (.str "..."), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeDynamic := fun st bsmKind bsmArg _ args =>
      match bsmKind, bsmArg, args with
      | "makeConcatWithConstants", "HashLifeCellState(\x01)", [_] =>
        some (some (.str "HashLifeCellState(...)"), st.jvmHeap, st.heap)
      | _, _, _ => none)

private theorem u32_shl_and31 (a b : UInt32) : a <<< (b &&& 31) = a <<< b := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec <<< ((b &&& 31).toNat % 32) = a.toBitVec <<< (b.toNat % 32)
  have h1 : (b &&& 31).toNat = b.toNat % 32 := by
    rw [UInt32.toNat_and]
    have h5 : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl
    rw [h5, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.mod_mod]

private theorem createLeafNode_loop_zero :
    ∀ (k : Nat), k ≤ 64 → ∀ (off : UInt64) (locs : Nat → HLVal) (hp : HLBridgeHeap) (jh : Jvm.JvmHeap HLBridgeExt),
      locs 0 = .ext (.cellState []) →
      locs 1 = .i64 off →
      locs 4 = .i64 0 →
      locs 6 = .i32 (UInt32.ofNat (64 - k)) →
      Jvm.runJvm hlBridgeHooks (31 * k + 10) MacroCell_jbKt_createLeafNode_prog
        { pc := 9, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
      some (.i64 0)
  | 0, _, _, locs, hp, jh, _, _, h4, h6 => by
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h6]
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h4]
    rfl
  | k + 1, hk, off, locs, hp, jh, h0, h1, h4, h6 => by
    have hfuel : 31 * (k + 1) + 10 = (31 * k + 10) + 31 := by omega
    have hsle : ((64 : UInt32).toBitVec.sle (UInt32.ofNat (64 - (k + 1))).toBitVec) = false := by
      have hm : 64 - (k + 1) < 64 := by omega
      change BitVec.sle (BitVec.ofNat 32 64) (BitVec.ofNat 32 (64 - (k + 1))) = false
      rw [BitVec.sle_eq_decide]
      have h1' : (BitVec.ofNat 32 64).toInt = 64 := rfl
      have h2' : (BitVec.ofNat 32 (64 - (k + 1))).toInt = (64 - (k + 1) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [BitVec.toNat_ofNat]
        split <;> omega
      rw [h1', h2']
      exact decide_eq_false (by omega)
    have hinc : UInt32.ofNat (64 - (k + 1)) + 1 = UInt32.ofNat (64 - k) := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((64 - (k + 1)) % 4294967296 + 1) % 4294967296 = (64 - k) % 4294967296
      omega
    rw [hfuel, Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h6]
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
    rw [hsle]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvm]
    dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h0]
    have hmid1 : ∀ f,
        Jvm.runJvm hlBridgeHooks (f + 3) MacroCell_jbKt_createLeafNode_prog
          { pc := 13, stack := [.ext (.cellState [])], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
          { pc := 16, stack := [.i32 (UInt32.ofNat (64 - (k + 1))), .i64 off, .ext (.offsetSet [])],
            locals := locs, jvmHeap := jh, heap := hp } := by
      intro f
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      change Jvm.runJvm hlBridgeHooks (f + 2) MacroCell_jbKt_createLeafNode_prog
        { pc := 14, stack := [.ext (.offsetSet [])], locals := locs, jvmHeap := jh, heap := hp } = _
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h1]
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h6]
    have hmid2 : ∀ f,
        Jvm.runJvm hlBridgeHooks (f + 14) MacroCell_jbKt_createLeafNode_prog
          { pc := 16, stack := [.i32 (UInt32.ofNat (64 - (k + 1))), .i64 off, .ext (.offsetSet [])],
            locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
          { pc := 32, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0))
              7 (.i64 0),
            jvmHeap := jh, heap := hp } := by
      intro f
      have h1 :
          Jvm.runJvm hlBridgeHooks (f + 14) MacroCell_jbKt_createLeafNode_prog
            { pc := 16, stack := [.i32 (UInt32.ofNat (64 - (k + 1))), .i64 off, .ext (.offsetSet [])],
              locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvm hlBridgeHooks (f + 3) MacroCell_jbKt_createLeafNode_prog
            { pc := 27, stack := [.i32 0],
              locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0),
              jvmHeap := jh, heap := hp } := rfl
      rw [h1, Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hite0 : ∀ (j e : Option HLVal), hlBridgeHooks.iteZero? (.i32 0) j e = j := by
        intro j e
        dsimp only [hlBridgeHooks, mkSimpleHooks, Jvm.JvmVal.asI32?]
        rw [Jvm.defaultIteVal_eq_if]
        rfl
      rw [hite0]
      rfl
    have hmid3 : ∀ f,
        Jvm.runJvm hlBridgeHooks (f + 10) MacroCell_jbKt_createLeafNode_prog
          { pc := 32, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0))
              7 (.i64 0),
            jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
          { pc := 9, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9
              (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0)) 7 (.i64 0)) 4 (.i64 0))
              6 (.i32 (UInt32.ofNat (64 - k))),
            jvmHeap := jh, heap := hp } := by
      intro f
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
      rw [h4]
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
      rw [h6]
      have hshl0 : ((0 : UInt64) <<< ((UInt32.ofNat (64 - (k + 1)) &&& 63).toUInt64)) = 0 := by
        apply UInt64.eq_of_toBitVec_eq; simp
      have htail :
          Jvm.runJvm hlBridgeHooks (f + 7) MacroCell_jbKt_createLeafNode_prog
            { pc := 35,
              stack := [.i32 (UInt32.ofNat (64 - (k + 1))), .i64 0, .i64 0],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0))
                7 (.i64 0),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
            { pc := 9, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9
                (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0)) 7 (.i64 0)) 4 (.i64 0))
                6 (.i32 (UInt32.ofNat (64 - k))),
              jvmHeap := jh, heap := hp } := by
        rw [Jvm.runJvm]
        dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI64?, Jvm.JvmVal.asI32?]
        rw [hshl0]
        have h36 :
            Jvm.runJvm hlBridgeHooks (f + 6) MacroCell_jbKt_createLeafNode_prog
              { pc := 36, stack := [.i64 0, .i64 0],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0))
                  7 (.i64 0),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvm hlBridgeHooks (f + 2) MacroCell_jbKt_createLeafNode_prog
              { pc := 40, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9
                  (.i32 (UInt32.ofNat (64 - (k + 1))))) 10 (.i32 0)) 7 (.i64 0)) 4 (.i64 0),
                jvmHeap := jh, heap := hp } := rfl
        exact h36.trans (by
          rw [Jvm.runJvm]
          dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
          rw [h6]
          simp only [Nat.reduceEqDiff, ↓reduceIte, Jvm.JvmVal.asI32?]
          have h1u : Int32.toUInt32 1 = 1 := rfl
          rw [h1u, hinc]
          rfl)
      exact htail
    exact ((hmid1 (31 * k + 10 + 24)).trans ((hmid2 (31 * k + 10 + 10)).trans (hmid3 (31 * k + 10)))).trans
      (createLeafNode_loop_zero k (by omega) off _ hp jh (by simp [Jvm.setLocal, h0]) (by simp [Jvm.setLocal, h1]) rfl rfl)

theorem macroCell_createLeafNode_empty_equiv (off : UInt64) :
    Jvm.runJvm hlBridgeHooks (31 * 64 + 10 + 9) MacroCell_jbKt_createLeafNode_prog
      (initHLState [(0, .ext (.cellState [])), (1, .i64 off)]) =
    some (.i64 0) := by
  have hinit : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 9) MacroCell_jbKt_createLeafNode_prog
        (initHLState [(0, .ext (.cellState [])), (1, .i64 off)]) =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
        { pc := 9, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initHLState [(0, .ext (.cellState [])), (1, .i64 off)]).locals 3 (.i32 0)) 4 (.i64 0)) 6 (.i32 0),
          jvmHeap := {}, heap := {} } := fun _ => rfl
  rw [hinit]
  exact createLeafNode_loop_zero 64 (by omega) off _ {} {} rfl rfl rfl rfl

theorem macroCell_createMacroCell_gt4_equiv (cells : List UInt64) (off : UInt64) (hp : HLBridgeHeap) :
    Jvm.runJvm hlBridgeHooks 150 MacroCell_jbKt_createMacroCell_prog
      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 5)] hp) =
    some (.ext (.cellNode 5 0
      (hp.createNodeTag off 4)
      (hp.createNodeTag (addIntOffset off (packIntOffset 16 0)) 4)
      (hp.createNodeTag (addIntOffset off (packIntOffset 0 16)) 4)
      (hp.createNodeTag (addIntOffset off (packIntOffset 16 16)) 4))) := rfl

set_option maxHeartbeats 1000000 in
theorem macroCell_yieldLeafNode_zero_equiv :
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 1200 MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope 0)), (1, .i64 0), (3, .i64 0),
          (5, .ext (.intRect 0 0 8 8)), (6, .ext (.cont 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = [] :=
  ⟨_, rfl, rfl⟩

set_option maxHeartbeats 1500000 in
theorem macroCell_yieldLeafNode_forInline_zero_equiv :
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 1800 MacroCell_jbKt_yieldLeafNode_wTtEPe8__forInline_prog
        (initHLState [(0, .ext (.seqScope 0)), (1, .i64 0), (3, .i64 0),
          (5, .ext (.intRect 0 0 8 8)), (6, .ext (.cont 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = [] :=
  ⟨_, rfl, rfl⟩

theorem macroCell_iterator_equiv (lv : UInt32) (sz : UInt64) (tag : Nat) (off : UInt64) (l t r b : UInt32) :
    ∃ addr endSt,
      Jvm.runJvmRes hlBridgeHooks 40 MacroCell_jbKt_iterator_prog
        (initHLState [(0, .ext (.macroCell lv sz tag)), (1, .i64 off), (3, .ext (.intRect l t r b))]) =
        some (.ext (.iterObj addr), endSt) ∧
      hlGetField? endSt.jvmHeap addr "diff" = some (.i32 ((1 : UInt32) <<< (lv - 1))) := by
  refine ⟨0, _, rfl, ?_⟩
  change some (Jvm.JvmVal.i32 ((1 : UInt32) <<< ((lv - 1) &&& 31))) =
    some (Jvm.JvmVal.i32 ((1 : UInt32) <<< (lv - 1)))
  rw [u32_shl_and31]

theorem macroCell_leafContainsAll_nil_equiv (leaf : UInt64) :
    Jvm.runJvm hlBridgeHooks 30 MacroCell_jbKt_containsAll_prog
      (initHLState [(0, .i64 leaf), (2, .ext (.offsetList []))]) =
    some (.i32 1) := rfl

theorem macroCell_leafContainsAll_single_equiv :
    let t := packIntOffset 3 2
    Jvm.runJvm hlBridgeHooks 120 MacroCell_jbKt_containsAll_prog
      (initHLState [(0, .i64 ((1 : UInt64) <<< 19)), (2, .ext (.offsetList [t]))]) =
      some (.i32 1) ∧
    Jvm.runJvm hlBridgeHooks 120 MacroCell_jbKt_containsAll_prog
      (initHLState [(0, .i64 0), (2, .ext (.offsetList [t]))]) =
      some (.i32 0) :=
  ⟨rfl, rfl⟩

theorem macroCell_containsAll_empty_targets_equiv (lv : UInt32) (sz : UInt64) (tag : Nat) :
    Jvm.runJvm hlBridgeHooks 12 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext (.macroCell lv sz tag)), (1, .ext (.offsetList []))]) =
    some (.i32 1) := rfl

theorem hashLifeCellState_toHashLife_shortCircuit_equiv (off : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    Jvm.runJvm hlBridgeHooks 20 HashLifeCellStateKt_toHashLifeCellState_prog
      (initHLState [(0, .heapRef addr)] {} jh) =
    some (.heapRef addr) := rfl

theorem hashLifeCellState_toHashLife_empty_equiv (tagFn : UInt64 → UInt32 → Nat) :
    ∃ addr endSt,
      Jvm.runJvmRes hlBridgeHooks 250 HashLifeCellStateKt_toHashLifeCellState_prog
        (initHLState [(0, .ext (.cellState []))] { createNodeTag := tagFn } {}) =
        some (.heapRef addr, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 (packIntOffset 0 0)) ∧
      hlGetField? endSt.jvmHeap addr "macroCell" =
        some (.ext (.macroCell 4 0 (tagFn (packIntOffset 0 0) 4))) :=
  ⟨2, _, rfl, rfl, rfl⟩

theorem hashLifeCellState_expandCentered_equiv
    (off : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) (hp : HLBridgeHeap) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 80 HashLifeCellStateKt_expandCentered_prog
        (initHLState [(0, .heapRef addr)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (hashLifeExpandOffset off lv)) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell (lv + 1) sz (hp.expandTag tag))) := by
  dsimp only
  refine ⟨1, _, rfl, ?_, rfl⟩
  let d' : UInt32 := 4294967293 * ((1 : UInt32) <<< ((lv - 1) &&& 31))
  change some (Jvm.JvmVal.i64 (addIntOffset off
    (UInt64.ofBitVec (d'.toBitVec.signExtend 64) <<< 32 |||
      (UInt64.ofBitVec (d'.toBitVec.signExtend 64) &&& (4294967295 : UInt64))))) =
    some (Jvm.JvmVal.i64 (hashLifeExpandOffset off lv))
  have hd : d' = expandCenteredDelta lv := by
    dsimp only [d', expandCenteredDelta]
    rw [u32_shl_and31]
  unfold hashLifeExpandOffset packIntOffset
  dsimp only
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32, hd]

theorem hashLifeCellState_init_equiv (off : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc (.instance hlStateCls [])
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 30 HashLifeCellState_init_prog
        (initHLState [(0, .heapRef addr), (1, .i64 off), (3, .ext (.macroCell lv sz tag))] {} jh) =
        some (.unit, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap addr "macroCell" = some (.ext (.macroCell lv sz tag)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem hashLifeCellState_init1_equiv (off : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc (.instance hlStateCls [])
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 15 HashLifeCellState_init_1_prog
        (initHLState [(0, .heapRef addr), (1, .i64 off), (3, .ext (.macroCell lv sz tag))] {} jh) =
        some (.unit, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 off) :=
  ⟨_, rfl, rfl⟩

theorem hashLifeCellState_getOffset_equiv (off : UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc (.instance hlStateCls [("offset", .i64 off)])
    Jvm.runJvm hlBridgeHooks 10 HashLifeCellState_getOffset_prog
      (initHLState [(0, .heapRef addr)] {} jh) = some (.i64 off) := rfl

theorem hashLifeCellState_getMacroCell_equiv (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("macroCell", .ext (.macroCell lv sz tag))])
    Jvm.runJvm hlBridgeHooks 10 HashLifeCellState_getMacroCell_prog
      (initHLState [(0, .heapRef addr)] {} jh) = some (.ext (.macroCell lv sz tag)) := rfl

theorem hashLifeCellState_getAliveCells_equiv (cells : List UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("aliveCells", .ext (.offsetSet cells))])
    Jvm.runJvm hlBridgeHooks 10 HashLifeCellState_getAliveCells_prog
      (initHLState [(0, .heapRef addr)] {} jh) = some (.ext (.offsetSet cells)) := rfl

theorem hashLifeCellState_offsetBy_equiv (off delta : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 20 HashLifeCellState_offsetBy_prog
        (initHLState [(0, .heapRef addr), (1, .i64 delta)] {} jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (hashLifeOffsetBy off delta)) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" = some (.ext (.macroCell lv sz tag)) :=
  ⟨1, _, rfl, rfl, rfl⟩

theorem hashLifeCellState_offsetBy1_equiv (off delta : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 15 HashLifeCellState_offsetBy_1_prog
        (initHLState [(0, .heapRef addr), (1, .i64 delta)] {} jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 (hashLifeOffsetBy off delta)) :=
  ⟨1, _, rfl, rfl⟩

theorem hashLifeCellState_withCell_inBounds_equiv
    (sz : UInt64) (tag : Nat) (isAlive : Bool) (hp : HLBridgeHeap) :
    let off := packIntOffset 10 20
    let target := packIntOffset 13 25
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell 4 sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 120 HashLifeCellState_withCell_prog
        (initHLState [(0, .heapRef addr), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell 4 sz (hp.withCellTag tag 3 5 isAlive))) := by
  cases isAlive <;> exact ⟨1, _, rfl, rfl, rfl⟩

theorem hashLifeCellState_getAliveCellsInWindow_equiv (l t r b : UInt32) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc (.instance hlStateCls [])
    ∃ itAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 20 HashLifeCellState_getAliveCellsInWindow_prog
        (initHLState [(0, .heapRef addr), (1, .ext (.intRect l t r b))] {} jh) =
        some (.heapRef itAddr, endSt) ∧
      hlGetField? endSt.jvmHeap itAddr "$cellWindow$inlined" = some (.ext (.intRect l t r b)) :=
  ⟨1, _, rfl, rfl⟩

theorem hashLifeCellState_toString_equiv (cells : List UInt64) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("aliveCells", .ext (.offsetSet cells))])
    Jvm.runJvm hlBridgeHooks 15 HashLifeCellState_toString_prog
      (initHLState [(0, .heapRef addr)] {} jh) = some (.str "HashLifeCellState(...)") := rfl

theorem hashLifeCellState_clinit_equiv :
    Jvm.runJvm hlBridgeHooks 5 HashLifeCellState_clinit_prog (initHLState []) = some .unit := rfl

end Algorithm.KotlinJvmVerification
