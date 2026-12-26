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
import AlgorithmDefs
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
  | resultFailure
  deriving DecidableEq, Repr, Inhabited

/-- Fail-closed reference-identity comparison on `HLBridgeExt`: returns `some` only for true JVM singletons. -/
private def hlBeqRefExt : HLBridgeExt → HLBridgeExt → Option Bool
  | .suspended, .suspended => some true
  | .unitObj, .unitObj => some true
  | .intOffsetList, .intOffsetList => some true
  | .maskArr, .maskArr => some true
  | .level4Companion, .level4Companion => some true
  | .cellNodeCompanion, .cellNodeCompanion => some true
  | .suspended, _ | _, .suspended => some false
  | .unitObj, _ | _, .unitObj => some false
  | .intOffsetList, .offsetList _ | .offsetList _, .intOffsetList => none
  | .intOffsetList, _ | _, .intOffsetList => some false
  | .maskArr, _ | _, .maskArr => some false
  | .level4Companion, _ | _, .level4Companion => some false
  | .cellNodeCompanion, _ | _, .cellNodeCompanion => some false
  | _, _ => none

/-- Auxiliary heap state for `MacroCell.jb.kt` and `HashLifeCellState.kt` proofs. -/
structure HLBridgeHeap where
  iters : List (Nat × List (Jvm.JvmVal HLBridgeExt)) := []
  lists : List (Nat × List (Jvm.JvmVal HLBridgeExt)) := []
  nextIterId : Nat := 0
  nextListId : Nat := 0
  yielded : List UInt64 := []
  expandTag : Nat → Nat := fun t => t + 1
  withCellTag : Nat → UInt32 → UInt32 → Bool → Nat := fun t _ _ _ => t
  createNodeTag : List UInt64 → UInt64 → UInt32 → Nat := fun _ _ lv => lv.toNat
  createNodeSize : List UInt64 → UInt64 → UInt32 → UInt64 := fun _ _ _ => 0
  containsAllFn : Nat → List UInt64 → Bool := fun _ _ => true
  minMacroLevel : UInt32 → UInt32 :=
    fun span => if span ≤ 16 then 4 else if (span - 1).log2 + 1 < 4 then 4 else (span - 1).log2 + 1
  suspendOnYield : Bool := false
  deriving Inhabited

abbrev HLVal := Jvm.JvmVal HLBridgeExt
abbrev HLState := Jvm.JvmState HLBridgeExt HLBridgeHeap

def initHLState (slots : List (Nat × HLVal)) (hp : HLBridgeHeap := {})
    (jh : Jvm.JvmHeap HLBridgeExt := {}) : HLState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def hlStateCls : String := "com/alexvanyo/composelife/model/HashLifeCellState"
def hlYieldCls : String := "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1"
def hlIterCls : String := "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1"
def hlAliveCls : String := "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1"
def hlWinIterCls : String :=
  "com/alexvanyo/composelife/model/HashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1"

def hlIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == hlStateCls && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == hlAliveCls && (sup == "java/util/Set" || sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  (sub == hlWinIterCls && sup == "java/lang/Iterable") ||
  (sub == hlIterCls && sup == "kotlin/jvm/functions/Function2") ||
  (sub == "java/util/ArrayList" &&
    (sup == "java/util/List" || sup == "java/util/Collection" || sup == "java/lang/Iterable")) ||
  (sub == "kotlin/Pair" && sup == "java/io/Serializable") ||
  bridgeStdIsSubtypeOf sub sup

def hlHasClass (jh : Jvm.JvmHeap HLBridgeExt) (addr : Nat) (expectedCls : String) : Bool :=
  match jh.get? addr with
  | some (.instance cls _) => cls == expectedCls
  | _ => false

def hlGetField? (jh : Jvm.JvmHeap HLBridgeExt) (addr : Nat) (field : String) : Option HLVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

def hlGetInstanceField? (jh : Jvm.JvmHeap HLBridgeExt) (addr : Nat)
    (expectedCls field : String) : Option HLVal :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == expectedCls then (fields.find? (fun (f, _) => f == field)).map Prod.snd else none
  | _ => none

def isMacroCellExt : HLBridgeExt → Bool
  | .macroCell _ _ _ | .level4 _ _ _ _ _ | .cellNode _ _ _ _ _ _ => true
  | _ => false

def isValidCont (jh : Jvm.JvmHeap HLBridgeExt) : HLVal → Bool
  | .ext (.cont _) => true
  | .heapRef addr => hlHasClass jh addr hlYieldCls
  | _ => false

def hlGetArrayListElems? (jh : Jvm.JvmHeap HLBridgeExt) (addr : Nat) : Option (Array HLVal) :=
  match hlGetInstanceField? jh addr "java/util/ArrayList" "arr" with
  | some (.heapRef arrAddr) =>
    match jh.get? arrAddr with
    | some (.objArray _ elems) => some elems
    | _ => none
  | _ => none

def hlGetIter (hp : HLBridgeHeap) (id : Nat) : List HLVal :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

def hlSetIter (hp : HLBridgeHeap) (id : Nat) (xs : List HLVal) : HLBridgeHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

/-- Morton (Z-order) bit-to-`(x, y)` decoding matching `MacroCellKt.intOffsetList`. -/
def intOffsetFromBitPacked (i : UInt32) : UInt64 :=
  let x : UInt32 := (i &&& (1 : UInt32)) ||| ((i >>> (1 : UInt32)) &&& (2 : UInt32)) |||
    ((i >>> (2 : UInt32)) &&& (4 : UInt32))
  let y : UInt32 := ((i >>> (1 : UInt32)) &&& (1 : UInt32)) ||| ((i >>> (2 : UInt32)) &&& (2 : UInt32)) |||
    ((i >>> (3 : UInt32)) &&& (4 : UInt32))
  packIntOffset x y

theorem intOffsetFromBitPacked_mortonIndex (x y : Nat) (hx : x < 8) (hy : y < 8) :
    intOffsetFromBitPacked (UInt32.ofNat (Algorithm.mortonIndex x y)) =
      packIntOffset (UInt32.ofNat x) (UInt32.ofNat y) := by
  have hall : ∀ (a b : Fin 8),
      intOffsetFromBitPacked (UInt32.ofNat (Algorithm.mortonIndex a.val b.val)) =
        packIntOffset (UInt32.ofNat a.val) (UInt32.ofNat b.val) := by decide
  exact hall ⟨x, hx⟩ ⟨y, hy⟩

theorem mortonIndex_intOffsetFromBitPacked (i : Nat) (hi : i < 64) :
    let p := intOffsetFromBitPacked (UInt32.ofNat i)
    Algorithm.mortonIndex (unpackIntOffsetX p).toNat (unpackIntOffsetY p).toNat = i := by
  have hall : ∀ (k : Fin 64),
      let p := intOffsetFromBitPacked (UInt32.ofNat k.val)
      Algorithm.mortonIndex (unpackIntOffsetX p).toNat (unpackIntOffsetY p).toNat = k.val := by decide
  exact hall ⟨i, hi⟩

/-- 64-bit population count (SWAR) matching `Algorithm.popcount64`. -/
def hlPopcount64 (x : UInt64) : UInt64 :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0F0F0F0F0F0F0F0F
  let h01 : UInt64 := 0x0101010101010101
  let x1 := x - ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x3 := (x2 + (x2 >>> 4)) &&& m4
  (x3 * h01) >>> 56

/-- Signed 32-bit minimum fold over `.boxedInt` elements; fails closed (`none`) on any non-`.boxedInt`. -/
def hlFoldBoxedIntMinAux (acc : UInt32) : List HLVal → Option UInt32
  | [] => some acc
  | .boxedInt v :: rest =>
    hlFoldBoxedIntMinAux (if v.toBitVec.slt acc.toBitVec then v else acc) rest
  | _ :: _ => none

/-- Signed 32-bit maximum fold over `.boxedInt` elements; fails closed (`none`) on any non-`.boxedInt`. -/
def hlFoldBoxedIntMaxAux (acc : UInt32) : List HLVal → Option UInt32
  | [] => some acc
  | .boxedInt v :: rest =>
    hlFoldBoxedIntMaxAux (if acc.toBitVec.slt v.toBitVec then v else acc) rest
  | _ :: _ => none

/-- Model of `CollectionsKt.minOrNull` on `List<Int>`: `.null` on empty, signed `Int32` min on `.boxedInt`s,
failing closed (`none`) on any non-`.boxedInt` element. -/
def hlMinOrNull : List HLVal → Option HLVal
  | [] => some .null
  | .boxedInt v :: rest => (hlFoldBoxedIntMinAux v rest).map .boxedInt
  | _ :: _ => none

/-- Model of `CollectionsKt.maxOrNull` on `List<Int>`: `.null` on empty, signed `Int32` max on `.boxedInt`s,
failing closed (`none`) on any non-`.boxedInt` element. -/
def hlMaxOrNull : List HLVal → Option HLVal
  | [] => some .null
  | .boxedInt v :: rest => (hlFoldBoxedIntMaxAux v rest).map .boxedInt
  | _ :: _ => none

def hlListGetStep (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (idx : UInt32) :
    Option (Option HLVal × Jvm.JvmHeap HLBridgeExt × HLBridgeHeap) :=
  if idx.toNat < 64 then
    some (some (.ext (.boxedOffset (intOffsetFromBitPacked idx))), jh, hp)
  else none

def hlMaskGetStep (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (idx : UInt32) :
    Option (Option HLVal × Jvm.JvmHeap HLBridgeExt × HLBridgeHeap) :=
  if idx.toNat < 64 then
    some (some (.i64 ((1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex (idx.toNat % 8) (idx.toNat / 8)))), jh, hp)
  else none

def hlIterHasNextStep (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (id : Nat) :
    Option (Option HLVal × Jvm.JvmHeap HLBridgeExt × HLBridgeHeap) :=
  some (some (.i32 (if (hlGetIter hp id).isEmpty then 0 else 1)), jh, hp)

def hlIterNextStep (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (id : Nat) :
    Option (Option HLVal × Jvm.JvmHeap HLBridgeExt × HLBridgeHeap) :=
  match hlGetIter hp id with
  | x :: rest => some (some x, jh, hlSetIter hp id rest)
  | [] => none

def hlCellNodeInvokeStep (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap)
    (lv lvNe lvSw lvSe : UInt32) (szNw szNe szSw szSe : UInt64) (nw ne sw se : Nat) :
    Option (Option HLVal × Jvm.JvmHeap HLBridgeExt × HLBridgeHeap) :=
  if lv == lvNe && lv == lvSw && lv == lvSe then
    let sz := szNw + szNe + szSw + szSe
    some (some (.ext (.cellNode (lv + 1) sz nw ne sw se)), jh, hp)
  else none

def hlBridgeHooks : Jvm.JvmHooks HLBridgeExt HLBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := hlIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell"
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell"
      | .macroCell _ _ _, "com/alexvanyo/composelife/model/MacroCell"
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset"
      | .offsetSet _, "java/util/Set"
      | .offsetSet _, "java/util/Collection"
      | .offsetSet _, "java/lang/Iterable"
      | .offsetList _, "java/util/List"
      | .offsetList _, "java/util/Collection"
      | .offsetList _, "java/lang/Iterable"
      | .cellState _, "com/alexvanyo/composelife/model/CellState"
      | .intRect _ _ _ _, "androidx/compose/ui/unit/IntRect"
      | .seqScope _, "kotlin/sequences/SequenceScope" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .cellNode _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .macroCell _ _ _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => some (.ext e)
      | .offsetSet _, "java/util/Set"
      | .offsetSet _, "java/util/Collection"
      | .offsetSet _, "java/lang/Iterable" => some (.ext e)
      | .offsetList _, "java/util/List"
      | .offsetList _, "java/util/Collection"
      | .offsetList _, "java/lang/Iterable" => some (.ext e)
      | .cellState _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | .intRect _ _ _ _, "androidx/compose/ui/unit/IntRect" => some (.ext e)
      | .seqScope _, "kotlin/sequences/SequenceScope" => some (.ext e)
      | _, _ => none)
    (beqRefExt := hlBeqRefExt)
    (getStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "Companion" =>
        some (.ext .level4Companion)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "Companion" =>
        some (.ext .cellNodeCompanion)
      | "kotlin/Unit", "INSTANCE" =>
        some (.ext .unitObj)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (invokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", "()Ljava/util/Set;",
          [.ext (.cellState cells)] =>
        some (some (.ext (.offsetSet cells)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getAliveCells", "()Ljava/util/Set;",
          [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr hlStateCls "aliveCells" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr hlStateCls "macroCell" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getOffset-nOcc-ac", "()J",
          [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr hlStateCls "offset" with
        | some (.i64 v) => some (some (.i64 v), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "offsetBy--gyyYBs",
          "(J)Lcom/alexvanyo/composelife/model/HashLifeCellState;", [.heapRef addr, .i64 delta] =>
        match hlGetInstanceField? st.jvmHeap addr hlStateCls "offset",
              hlGetInstanceField? st.jvmHeap addr hlStateCls "macroCell" with
        | some (.i64 cur), some (.ext mc) =>
          if isMacroCellExt mc then
            let (newAddr, jh') := st.jvmHeap.alloc
              (.instance hlStateCls [("offset", .i64 (addIntOffset cur delta)), ("macroCell", .ext mc)])
            some (some (.heapRef newAddr), jh', st.heap)
          else none
        | _, _ => none
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I",
          [.ext (.macroCell lv _ _)] =>
        some (some (.i32 lv), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I",
          [.ext (.level4 _ _ _ _ _)] =>
        some (some (.i32 4), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I",
          [.ext (.cellNode lv _ _ _ _ _)] =>
        some (some (.i32 lv), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", "()J",
          [.ext (.macroCell _ sz _)] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", "()J",
          [.ext (.level4 _ _ _ _ sz)] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", "()J",
          [.ext (.cellNode _ sz _ _ _ _)] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNw-s-VKNKU", "()J",
          [.ext (.level4 nw _ _ _ _)] =>
        some (some (.i64 nw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNe-s-VKNKU", "()J",
          [.ext (.level4 _ ne _ _ _)] =>
        some (some (.i64 ne), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSw-s-VKNKU", "()J",
          [.ext (.level4 _ _ sw _ _)] =>
        some (some (.i64 sw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSe-s-VKNKU", "()J",
          [.ext (.level4 _ _ _ se _)] =>
        some (some (.i64 se), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNw",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.cellNode lv _ nw _ _ _)] =>
        some (some (.ext (.macroCell (lv - 1) 0 nw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNe",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.cellNode lv _ _ ne _ _)] =>
        some (some (.ext (.macroCell (lv - 1) 0 ne)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSw",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.cellNode lv _ _ _ sw _)] =>
        some (some (.ext (.macroCell (lv - 1) 0 sw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSe",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.cellNode lv _ _ _ _ se)] =>
        some (some (.ext (.macroCell (lv - 1) 0 se)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", "invoke-2jIhpxI",
          "(JJJJ)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
          [.ext .level4Companion, .i64 nw, .i64 ne, .i64 sw, .i64 se] =>
        let sz := hlPopcount64 nw + hlPopcount64 ne + hlPopcount64 sw + hlPopcount64 se
        some (some (.ext (.level4 nw ne sw se sz)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion", "invoke",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
          [.ext .cellNodeCompanion, .ext (.macroCell lv szNw nw), .ext (.macroCell lvNe szNe ne),
           .ext (.macroCell lvSw szSw sw), .ext (.macroCell lvSe szSe se)] =>
        hlCellNodeInvokeStep st.jvmHeap st.heap lv lvNe lvSw lvSe szNw szNe szSw szSe nw ne sw se
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", [.ext (.boxedOffset packed)] =>
        some (some (.i64 packed), st.jvmHeap, st.heap)
      | "kotlin/sequences/SequenceScope", "yield",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [.ext (.seqScope _), .ext (.boxedOffset packed), cont] =>
        if isValidCont st.jvmHeap cont then
          let ret := if st.heap.suspendOnYield then .ext .suspended else .ext .unitObj
          some (some ret, st.jvmHeap, { st.heap with yielded := st.heap.yielded ++ [packed] })
        else none
      | "java/util/ArrayList", "add", "(Ljava/lang/Object;)Z", [.heapRef addr, v] =>
        if v.isRef then
          match hlGetInstanceField? st.jvmHeap addr "java/util/ArrayList" "arr" with
          | some (.heapRef arrAddr) =>
            match st.jvmHeap.get? arrAddr with
            | some (.objArray arrCls elems) =>
              let jh' := st.jvmHeap.set arrAddr (.objArray arrCls (elems.push v))
              some (some (.i32 1), jh', st.heap)
            | _ => none
          | _ => none
        else none
      | "kotlin/Pair", "component1", "()Ljava/lang/Object;", [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr "kotlin/Pair" "first" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "kotlin/Pair", "component2", "()Ljava/lang/Object;", [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr "kotlin/Pair" "second" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | _, _, _, _ => none)
    (invokeInterface := fun st cls method desc args =>
      match cls, method, desc, args with
      | "java/util/List", "get", "(I)Ljava/lang/Object;", [.ext .intOffsetList, .i32 idx] =>
        hlListGetStep st.jvmHeap st.heap idx
      | "java/util/Set", "contains", "(Ljava/lang/Object;)Z",
          [.ext (.offsetSet cells), .ext (.boxedOffset p)] =>
        some (some (.i32 (if cells.contains p then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Collection", "isEmpty", "()Z", [.ext (.offsetList xs)] =>
        some (some (.i32 (if xs.isEmpty then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Collection", "isEmpty", "()Z", [.heapRef addr] =>
        match hlGetArrayListElems? st.jvmHeap addr with
        | some elems =>
          some (some (.i32 (if elems.isEmpty then 1 else 0)), st.jvmHeap, st.heap)
        | none => none
      | "java/util/Collection", "size", "()I", [.ext (.offsetList xs)] =>
        some (some (.i32 (UInt32.ofNat xs.length)), st.jvmHeap, st.heap)
      | "java/util/Collection", "size", "()I", [.heapRef addr] =>
        match hlGetArrayListElems? st.jvmHeap addr with
        | some elems =>
          some (some (.i32 (UInt32.ofNat elems.size)), st.jvmHeap, st.heap)
        | none => none
      | "java/util/Collection", "iterator", "()Ljava/util/Iterator;", [.ext (.offsetList xs)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, xs.map (fun p => .ext (.boxedOffset p))) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/util/Collection", "iterator", "()Ljava/util/Iterator;", [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr "java/util/ArrayList" "arr" with
        | some arrRef =>
          let (itAddr, jh') := st.jvmHeap.alloc (.instance "java/util/Iterator" [("arr", arrRef), ("idx", .i32 0)])
          some (some (.heapRef itAddr), jh', st.heap)
        | none => none
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", [.ext (.offsetSet cells)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, cells.map (fun p => .ext (.boxedOffset p))) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", [.ext (.offsetList xs)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, xs.map (fun p => .ext (.boxedOffset p))) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/util/Iterator", "hasNext", "()Z", [.ext (.iterRef id)] =>
        hlIterHasNextStep st.jvmHeap st.heap id
      | "java/util/Iterator", "next", "()Ljava/lang/Object;", [.ext (.iterRef id)] =>
        hlIterNextStep st.jvmHeap st.heap id
      | _, _, _, _ => none)
    (invokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/model/CellState", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == "com/alexvanyo/composelife/model/CellState" ||
             hlIsSubtype objCls "com/alexvanyo/composelife/model/CellState" then
            some (none, st.jvmHeap, st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>",
          "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          [.heapRef addr, .i64 off, .ext mc, .null] =>
        if hlHasClass st.jvmHeap addr hlStateCls && isMacroCellExt mc then
          let jh' := st.jvmHeap.set addr (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext mc)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>",
          "(JLcom/alexvanyo/composelife/model/MacroCell;)V",
          [.heapRef addr, .i64 off, .ext mc] =>
        if hlHasClass st.jvmHeap addr hlStateCls && isMacroCellExt mc then
          let jh' := st.jvmHeap.set addr (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext mc)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "<init>",
          "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)V",
          [.heapRef addr, .heapRef ownerAddr] =>
        if hlHasClass st.jvmHeap addr hlAliveCls && hlHasClass st.jvmHeap ownerAddr hlStateCls then
          let jh' := st.jvmHeap.set addr (.instance hlAliveCls [("this$0", .heapRef ownerAddr)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/HashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1",
          "<init>", "(Lcom/alexvanyo/composelife/model/HashLifeCellState;Landroidx/compose/ui/unit/IntRect;)V",
          [.heapRef addr, .heapRef ownerAddr, .ext (.intRect l t r b)] =>
        if hlHasClass st.jvmHeap addr hlWinIterCls && hlHasClass st.jvmHeap ownerAddr hlStateCls then
          let jh' := st.jvmHeap.set addr
            (.instance hlWinIterCls [("this$0", .heapRef ownerAddr), ("$cellWindow$inlined", .ext (.intRect l t r b))])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1", "<init>",
          "(Lkotlin/coroutines/Continuation;)V", [.heapRef addr, c] =>
        if hlHasClass st.jvmHeap addr hlYieldCls && isValidCont st.jvmHeap c then
          let jh' := st.jvmHeap.set addr
            (.instance hlYieldCls [("label", .i32 0), ("result", .ext .unitObj), ("cont", c)])
          some (none, jh', st.heap)
        else none
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1", "<init>",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Landroidx/compose/ui/unit/IntRect;ILcom/alexvanyo/composelife/model/MacroCell;JILkotlin/coroutines/Continuation;)V",
          [.heapRef addr, .ext mc, .ext (.intRect l t r b), .i32 lv, .ext mc2, .i64 off, .i32 diff, c] =>
        if hlHasClass st.jvmHeap addr hlIterCls && isMacroCellExt mc && isMacroCellExt mc2 &&
           (c.isNull || isValidCont st.jvmHeap c) then
          let jh' := st.jvmHeap.set addr
            (.instance hlIterCls
              [("mc", .ext mc), ("win", .ext (.intRect l t r b)), ("lv", .i32 lv),
               ("off", .i64 off), ("diff", .i32 diff)])
          some (none, jh', st.heap)
        else none
      | "java/util/ArrayList", "<init>", "(I)V", [.heapRef addr, .i32 cap] =>
        if hlHasClass st.jvmHeap addr "java/util/ArrayList" && !(cap.toBitVec.slt 0#32) then
          let (arrAddr, jh1) := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
          let jh2 := jh1.set addr (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
          some (none, jh2, st.heap)
        else none
      | "java/util/ArrayList", "<init>", "()V", [.heapRef addr] =>
        if hlHasClass st.jvmHeap addr "java/util/ArrayList" then
          let (arrAddr, jh1) := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
          let jh2 := jh1.set addr (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
          some (none, jh2, st.heap)
        else none
      | "kotlin/Pair", "<init>", "(Ljava/lang/Object;Ljava/lang/Object;)V", [.heapRef addr, fst, snd] =>
        if hlHasClass st.jvmHeap addr "kotlin/Pair" && fst.isRef && snd.isRef then
          let jh' := st.jvmHeap.set addr (.instance "kotlin/Pair" [("first", fst), ("second", snd)])
          some (none, jh', st.heap)
        else none
      | _, _, _, _ => none)
    (invokeStatic := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/model/MacroCellKt", "getIntOffsetList", "()Ljava/util/List;", [] =>
        some (some (.ext .intOffsetList), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellKt", "getMaskArray", "()[J", [] =>
        some (some (.ext .maskArr), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellKt", "withCell",
          "(Lcom/alexvanyo/composelife/model/MacroCell;IIZ)Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.macroCell lv sz tag), .i32 tx, .i32 ty, .i32 b] =>
        some (some (.ext (.macroCell lv sz (st.heap.withCellTag tag tx ty (b != 0)))), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "get-s-VKNKU", "([JI)J", [.ext .maskArr, .i32 idx] =>
        hlMaskGetStep st.jvmHeap st.heap idx
      | "kotlin/ULong", "constructor-impl", "(J)J", [.i64 v] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "constructor-impl", "(I)I", [.i32 v] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", [.i64 v] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", [.i64 v] =>
        some (some (.ext (.boxedOffset v)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", "(JJ)J", [.i64 a, .i64 b] =>
        some (some (.i64 (addIntOffset a b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "minus-qkQi6aY", "(JJ)J", [.i64 a, .i64 b] =>
        some (some (.i64 (subIntOffset a b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", [.i64 p] =>
        some (some (.i32 (unpackIntOffsetX p)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", [.i64 p] =>
        some (some (.i32 (unpackIntOffsetY p)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getLeft-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
          [.ext (.intRect l _ _ _)] =>
        some (some (.i32 l), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getTop-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
          [.ext (.intRect _ t _ _)] =>
        some (some (.i32 t), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getRight-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
          [.ext (.intRect _ _ r _)] =>
        some (some (.i32 r), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getBottom-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
          [.ext (.intRect _ _ _ b)] =>
        some (some (.i32 b), st.jvmHeap, st.heap)
      | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", [] =>
        some (some (.ext .suspended), st.jvmHeap, st.heap)
      | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", [.ext .unitObj] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/InlineMarker", "mark", "(I)V", [.i32 _] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlin/sequences/SequencesKt", "iterator", "(Lkotlin/jvm/functions/Function2;)Ljava/util/Iterator;",
          [.heapRef addr] =>
        if hlHasClass st.jvmHeap addr hlIterCls then
          some (some (.ext (.iterObj addr)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "createMacroCell-70tqf50",
          "(Lcom/alexvanyo/composelife/model/CellState;JI)Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.cellState cells), .i64 off, .i32 lv] =>
        some (some (.ext (.macroCell lv (st.heap.createNodeSize cells off lv) (st.heap.createNodeTag cells off lv))),
          st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "containsAll",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z",
          [.ext (.macroCell _ _ tag), .ext (.offsetList xs)] =>
        some (some (.i32 (if st.heap.containsAllFn tag xs then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "containsAll",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z",
          [.ext (.macroCell _ _ tag), .heapRef addr] =>
        match hlGetArrayListElems? st.jvmHeap addr with
        | some elems =>
          match elems.toList.mapM (fun | .ext (.boxedOffset p) => some p | _ => none) with
          | some xs => some (some (.i32 (if st.heap.containsAllFn tag xs then 1 else 0)), st.jvmHeap, st.heap)
          | none => none
        | none => none
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_minimumMacroCellLevel-WZ4Q5Ns",
          "(I)I", [.i32 span] =>
        some (some (.i32 (st.heap.minMacroLevel span)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_expandCentered",
          "(Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.macroCell lv sz tag)] =>
        some (some (.ext (.macroCell (lv + 2) sz (st.heap.expandTag tag))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "expandCentered",
          "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
          [.heapRef addr] =>
        match hlGetInstanceField? st.jvmHeap addr hlStateCls "offset",
              hlGetInstanceField? st.jvmHeap addr hlStateCls "macroCell" with
        | some (.i64 off), some (.ext (.macroCell lv sz tag)) =>
          let newOff := hashLifeExpandOffset off lv
          let newMc := HLBridgeExt.macroCell (lv + 2) sz (st.heap.expandTag tag)
          let (newAddr, jh') := st.jvmHeap.alloc
            (.instance hlStateCls [("offset", .i64 newOff), ("macroCell", .ext newMc)])
          some (some (.heapRef newAddr), jh', st.heap)
        | _, _ => none
      | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I",
          [.ext (.offsetSet cells), .i32 _] =>
        some (some (.i32 (UInt32.ofNat cells.length)), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I",
          [.ext (.offsetList xs), .i32 _] =>
        some (some (.i32 (UInt32.ofNat xs.length)), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I",
          [.heapRef addr, .i32 _] =>
        match hlGetArrayListElems? st.jvmHeap addr with
        | some elems =>
          some (some (.i32 (UInt32.ofNat elems.size)), st.jvmHeap, st.heap)
        | none => none
      | "kotlin/collections/CollectionsKt", "minOrNull", "(Ljava/lang/Iterable;)Ljava/lang/Comparable;",
          [.heapRef addr] =>
        match hlGetArrayListElems? st.jvmHeap addr with
        | some elems =>
          match hlMinOrNull elems.toList with
          | some res => some (some res, st.jvmHeap, st.heap)
          | none => none
        | none => none
      | "kotlin/collections/CollectionsKt", "maxOrNull", "(Ljava/lang/Iterable;)Ljava/lang/Comparable;",
          [.heapRef addr] =>
        match hlGetArrayListElems? st.jvmHeap addr with
        | some elems =>
          match hlMaxOrNull elems.toList with
          | some res => some (some res, st.jvmHeap, st.heap)
          | none => none
        | none => none
      | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
          [.ext (.offsetSet cells)] =>
        some (some (.ext (.offsetSet cells)), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (formatConcatArgExt := fun _ _ v =>
      match v with
      | .ext (.offsetSet cells) => some (formatOffsetSet cells)
      | _ => none)

instance : Jvm.HasDefaultIsZero hlBridgeHooks where
  isZero?_eq := rfl

theorem hl_iteZero :
    ∀ (v : HLVal) (t e : Option HLVal),
      hlBridgeHooks.iteZero? v t e =
        match hlBridgeHooks.isZero? v with | some true => t | some false => e | none => none := by
  intro v t e
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv == 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases (iv == 0) <;> rfl

theorem hl_iteNonZero :
    ∀ (v : HLVal) (t e : Option HLVal),
      hlBridgeHooks.iteNonZero? v t e =
        match hlBridgeHooks.isZero? v with | some true => e | some false => t | none => none := by
  intro v t e
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv != 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  cases v.asI32? with
  | none => rfl
  | some iv =>
    dsimp only [Option.map]
    rw [Jvm.defaultIteVal_eq_if]
    change (if (!(iv == 0)) = true then t else e) = _
    cases (iv == 0) <;> rfl

theorem u32_shl_and31 (a b : UInt32) : a <<< (b &&& 31) = a <<< b := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec <<< ((b &&& 31).toNat % 32) = a.toBitVec <<< (b.toNat % 32)
  have h1 : (b &&& 31).toNat = b.toNat % 32 := by
    rw [UInt32.toNat_and]
    have h5 : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl
    rw [h5, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.mod_mod]

private theorem u64_shl_and63 (a : UInt64) (b : UInt32) :
    a <<< (b &&& 63).toUInt64 = a <<< b.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec <<< ((b &&& 63).toUInt64.toNat % 64) = a.toBitVec <<< (b.toUInt64.toNat % 64)
  have h1 : (b &&& 63).toUInt64.toNat = b.toNat % 64 := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_and]
    have h6 : (63 : UInt32).toNat = 2 ^ 6 - 1 := rfl
    rw [h6, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, UInt32.toNat_toUInt64, Nat.mod_mod]

/-- Pure specification of `createLeafNode`'s 64-bit accumulation loop from index `64 - k` to `63`. -/
def createLeafNodeFrom (cells : List UInt64) (off acc : UInt64) : Nat → UInt64
  | 0 => acc
  | k + 1 =>
    let idx := UInt32.ofNat (64 - (k + 1))
    let bit : UInt64 := if cells.contains (addIntOffset off (intOffsetFromBitPacked idx)) then 1 else 0
    createLeafNodeFrom cells off (acc ||| (bit <<< idx.toUInt64)) k

/-- Pure specification of `MacroCell.jb.kt`'s `createLeafNode(cellState, offset)`. -/
def createLeafNodeSpec (cells : List UInt64) (off : UInt64) : UInt64 :=
  createLeafNodeFrom cells off 0 64

private theorem createLeafNodeFrom_empty (off : UInt64) :
    ∀ k, createLeafNodeFrom [] off 0 k = 0
  | 0 => rfl
  | k + 1 => by
    unfold createLeafNodeFrom
    have hshl0 : (0 : UInt64) <<< (UInt32.ofNat (64 - (k + 1))).toUInt64 = 0 := by
      apply UInt64.eq_of_toBitVec_eq; simp
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, hshl0]
    exact createLeafNodeFrom_empty off k

private theorem hl_list_get_step (pc : Nat) (idx : UInt32) (off : UInt64) (cells : List UInt64)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (hlt : idx.toNat < 64) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
      ({ pc := pc, stack := [.i32 idx, .ext .intOffsetList, .i64 off, .ext (.offsetSet cells)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      .inl (some ({ pc := pc + 1,
                    stack := [.ext (.boxedOffset (intOffsetFromBitPacked idx)), .i64 off, .ext (.offsetSet cells)],
                    locals := locs, jvmHeap := jh, heap := hp } : HLState)) := by
  have h0 : Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
      ({ pc := pc, stack := [.i32 idx, .ext .intOffsetList, .i64 off, .ext (.offsetSet cells)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      hlBridgeHooks.stepInvokeInterface
        ({ pc := pc, stack := [.i32 idx, .ext .intOffsetList, .i64 off, .ext (.offsetSet cells)],
           locals := locs, jvmHeap := jh, heap := hp } : HLState)
        "java/util/List" "get" "(I)Ljava/lang/Object;" := rfl
  rw [h0]; unfold hlBridgeHooks
  apply mkSimpleHooks_stepInvokeInterface_some
    (args := [.ext HLBridgeExt.intOffsetList, .i32 idx])
    (rest := [.i64 off, .ext (HLBridgeExt.offsetSet cells)])
    (ret := .ext (HLBridgeExt.boxedOffset (intOffsetFromBitPacked idx)))
  · rfl
  · change hlListGetStep jh hp idx = _
    unfold hlListGetStep
    simp only [hlt, ↓reduceIte]

private theorem createLeafNode_loop :
    ∀ (k : Nat), k ≤ 64 →
      ∀ (extra : Nat) (cells : List UInt64) (off acc : UInt64)
        (locs : Nat → HLVal) (hp : HLBridgeHeap) (jh : Jvm.JvmHeap HLBridgeExt),
        locs 0 = .ext (.cellState cells) →
        locs 1 = .i64 off →
        locs 4 = .i64 acc →
        locs 6 = .i32 (UInt32.ofNat (64 - k)) →
        Jvm.runJvm hlBridgeHooks (32 * k + 10 + extra) MacroCell_jbKt_createLeafNode_prog
          { pc := 9, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        some (.i64 (createLeafNodeFrom cells off acc k))
  | 0, _, extra, _, _, acc, locs, hp, jh, _, _, h4, h6 => by
    have h0fuel : 32 * 0 + 10 + extra = (extra + 6) + 4 := by omega
    rw [h0fuel, Jvm.runJvm]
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
  | k + 1, hk, extra, cells, off, acc, locs, hp, jh, h0, h1, h4, h6 => by
    let idx : UInt32 := UInt32.ofNat (64 - (k + 1))
    have hidxLt : idx.toNat < 64 := by
      change (64 - (k + 1)) % 4294967296 < 64
      omega
    have hsle : ((64 : UInt32).toBitVec.sle idx.toBitVec) = false := by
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
    have hinc : idx + 1 = UInt32.ofNat (64 - k) := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((64 - (k + 1)) % 4294967296 + 1) % 4294967296 = (64 - k) % 4294967296
      omega
    have hfuel : 32 * (k + 1) + 10 + extra = (32 * k + 10 + extra) + 32 := by omega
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
          { pc := 13, stack := [.ext (.cellState cells)], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
          { pc := 16, stack := [.i32 idx, .i64 off, .ext (.offsetSet cells)],
            locals := locs, jvmHeap := jh, heap := hp } := by
      intro f
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      change Jvm.runJvm hlBridgeHooks (f + 2) MacroCell_jbKt_createLeafNode_prog
        { pc := 14, stack := [.ext (.offsetSet cells)], locals := locs, jvmHeap := jh, heap := hp } = _
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h1]
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h6]
    have hmid2 : ∀ f,
        Jvm.runJvm hlBridgeHooks (f + 11) MacroCell_jbKt_createLeafNode_prog
          { pc := 16, stack := [.i32 idx, .i64 off, .ext (.offsetSet cells)],
            locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
          { pc := 27,
            stack := [.i32 (if cells.contains (addIntOffset off (intOffsetFromBitPacked idx)) then 1 else 0)],
            locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0),
            jvmHeap := jh, heap := hp } := by
      intro f
      have h16_21 :
          Jvm.runJvm hlBridgeHooks (f + 11) MacroCell_jbKt_createLeafNode_prog
            { pc := 16, stack := [.i32 idx, .i64 off, .ext (.offsetSet cells)],
              locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvm hlBridgeHooks (f + 6) MacroCell_jbKt_createLeafNode_prog
            { pc := 21, stack := [.i32 idx, .ext .intOffsetList, .i64 off, .ext (.offsetSet cells)],
              locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0),
              jvmHeap := jh, heap := hp } := rfl
      have h21_22 :
          Jvm.runJvm hlBridgeHooks (f + 6) MacroCell_jbKt_createLeafNode_prog
            { pc := 21, stack := [.i32 idx, .ext .intOffsetList, .i64 off, .ext (.offsetSet cells)],
              locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvm hlBridgeHooks (f + 5) MacroCell_jbKt_createLeafNode_prog
            { pc := 22,
              stack := [.ext (.boxedOffset (intOffsetFromBitPacked idx)), .i64 off, .ext (.offsetSet cells)],
              locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0),
              jvmHeap := jh, heap := hp } := by
        rw [Jvm.runJvm_nonbranch hlBridgeHooks (f + 5) MacroCell_jbKt_createLeafNode_prog _ _ rfl rfl]
        rw [hl_list_get_step 21 idx off cells _ jh hp hidxLt]
      rw [h16_21, h21_22]
      rfl
    have htail : ∀ (f : Nat) (bit : UInt64),
        Jvm.runJvm hlBridgeHooks (f + 10) MacroCell_jbKt_createLeafNode_prog
          { pc := 32, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0)) 7 (.i64 bit),
            jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
          { pc := 9, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9
              (.i32 idx)) 10 (.i32 0)) 7 (.i64 bit)) 4 (.i64 (acc ||| (bit <<< idx.toUInt64))))
              6 (.i32 (UInt32.ofNat (64 - k))),
            jvmHeap := jh, heap := hp } := by
      intro f bit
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
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_createLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI64?, Jvm.JvmVal.asI32?]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [u64_shl_and63]
      have h36 :
          Jvm.runJvm hlBridgeHooks (f + 6) MacroCell_jbKt_createLeafNode_prog
            { pc := 36, stack := [.i64 (bit <<< idx.toUInt64), .i64 acc],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0)) 7 (.i64 bit),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvm hlBridgeHooks (f + 2) MacroCell_jbKt_createLeafNode_prog
            { pc := 40, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9
                (.i32 idx)) 10 (.i32 0)) 7 (.i64 bit)) 4 (.i64 (acc ||| (bit <<< idx.toUInt64))),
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
    have hpc13 :
        Jvm.runJvm hlBridgeHooks (32 * k + 10 + extra + 28) MacroCell_jbKt_createLeafNode_prog
          { pc := 13, stack := [.ext (.cellState cells)], locals := locs, jvmHeap := jh, heap := hp } =
        some (.i64 (createLeafNodeFrom cells off acc (k + 1))) := by
      rw [show 32 * k + 10 + extra + 28 = (32 * k + 10 + extra + 25) + 3 by omega]
      rw [hmid1 (32 * k + 10 + extra + 25),
        show 32 * k + 10 + extra + 25 = (32 * k + 10 + extra + 14) + 11 by omega,
        hmid2 (32 * k + 10 + extra + 14)]
      unfold createLeafNodeFrom
      dsimp only [idx]
      cases hb : cells.contains (addIntOffset off (intOffsetFromBitPacked idx)) with
      | true =>
        simp only [↓reduceIte]
        have hbranch :
            Jvm.runJvm hlBridgeHooks ((32 * k + 10 + extra) + 14) MacroCell_jbKt_createLeafNode_prog
              { pc := 27, stack := [.i32 1],
                locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvm hlBridgeHooks ((32 * k + 10 + extra) + 10) MacroCell_jbKt_createLeafNode_prog
              { pc := 32, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0)) 7 (.i64 1),
                jvmHeap := jh, heap := hp } := by
          rw [Jvm.runJvm]
          dsimp only [MacroCell_jbKt_createLeafNode_prog, List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [hl_iteZero]
          rfl
        rw [hbranch, htail (32 * k + 10 + extra) 1]
        exact createLeafNode_loop k (by omega) extra cells off (acc ||| ((1 : UInt64) <<< idx.toUInt64))
          _ hp jh (by simp [Jvm.setLocal, h0]) (by simp [Jvm.setLocal, h1]) rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hbranch :
            Jvm.runJvm hlBridgeHooks ((32 * k + 10 + extra) + 14) MacroCell_jbKt_createLeafNode_prog
              { pc := 27, stack := [.i32 0],
                locals := Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvm hlBridgeHooks ((32 * k + 10 + (extra + 1)) + 10) MacroCell_jbKt_createLeafNode_prog
              { pc := 32, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 9 (.i32 idx)) 10 (.i32 0)) 7 (.i64 0),
                jvmHeap := jh, heap := hp } := by
          have hstep : (32 * k + 10 + extra) + 14 = ((32 * k + 10 + (extra + 1)) + 10) + 3 := by omega
          rw [hstep, Jvm.runJvm]
          dsimp only [MacroCell_jbKt_createLeafNode_prog, List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [hl_iteZero]
          rfl
        rw [hbranch, htail (32 * k + 10 + (extra + 1)) 0]
        exact createLeafNode_loop k (by omega) (extra + 1) cells off (acc ||| ((0 : UInt64) <<< idx.toUInt64))
          _ hp jh (by simp [Jvm.setLocal, h0]) (by simp [Jvm.setLocal, h1]) rfl rfl
    exact hpc13

theorem macroCell_createLeafNode_equiv (cells : List UInt64) (off : UInt64) :
    Jvm.runJvm hlBridgeHooks (32 * 64 + 10 + 9) MacroCell_jbKt_createLeafNode_prog
      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off)]) =
    some (.i64 (createLeafNodeSpec cells off)) := by
  have hinit : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 9) MacroCell_jbKt_createLeafNode_prog
        (initHLState [(0, .ext (.cellState cells)), (1, .i64 off)]) =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createLeafNode_prog
        { pc := 9, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initHLState [(0, .ext (.cellState cells)), (1, .i64 off)]).locals 3 (.i32 0)) 4 (.i64 0)) 6 (.i32 0),
          jvmHeap := {}, heap := {} } := fun _ => rfl
  rw [hinit]
  exact createLeafNode_loop 64 (by omega) 0 cells off 0 _ {} {} rfl rfl rfl rfl

theorem macroCell_createLeafNode_empty_equiv (off : UInt64) :
    Jvm.runJvm hlBridgeHooks (32 * 64 + 10 + 9) MacroCell_jbKt_createLeafNode_prog
      (initHLState [(0, .ext (.cellState [])), (1, .i64 off)]) =
    some (.i64 0) := by
  rw [macroCell_createLeafNode_equiv]
  unfold createLeafNodeSpec
  rw [createLeafNodeFrom_empty]

theorem macroCell_createLeafNode_nonEmpty_equiv :
    let off := packIntOffset 10 20
    let cells := [packIntOffset 10 20, packIntOffset 13 22, packIntOffset 17 27, packIntOffset 100 100]
    Jvm.runJvm hlBridgeHooks (32 * 64 + 10 + 9) MacroCell_jbKt_createLeafNode_prog
      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off)]) =
    some (.i64 (((1 : UInt64) <<< 0) ||| ((1 : UInt64) <<< 13) ||| ((1 : UInt64) <<< 63))) := by
  dsimp only
  rw [macroCell_createLeafNode_equiv]
  rfl

/-- Exact 33-instruction bytecode sequence of each inlined `createLeafNode` loop in `createMacroCell(level = 4)`. -/
private def inlinedLeafLoopInstrs (p0 : Nat) : List Jvm.JvmInstr :=
  [ .iload 11, .iconst 64, .if_icmpge (p0 + 33),
    .aload 5, .invokevirtual "com/alexvanyo/composelife/model/CellState" "getAliveCells" "()Ljava/util/Set;",
    .lload 6, .iload 11, .istore 12, .iconst 0, .istore 13,
    .invokestatic "com/alexvanyo/composelife/model/MacroCellKt" "getIntOffsetList" "()Ljava/util/List;",
    .iload 12, .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;",
    .checkcast "androidx/compose/ui/unit/IntOffset",
    .invokevirtual "androidx/compose/ui/unit/IntOffset" "unbox-impl" "()J",
    .invokestatic "androidx/compose/ui/unit/IntOffset" "plus-qkQi6aY" "(JJ)J",
    .invokestatic "androidx/compose/ui/unit/IntOffset" "box-impl" "(J)Landroidx/compose/ui/unit/IntOffset;",
    .invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z",
    .ifeq (p0 + 21), .lconst 1, .goto (p0 + 22), .lconst 0, .lstore 14,
    .lload 9, .lload 14, .iload 11, .lshl,
    .invokestatic "kotlin/ULong" "constructor-impl" "(J)J", .lor,
    .invokestatic "kotlin/ULong" "constructor-impl" "(J)J", .lstore 9,
    .iinc 11 1, .goto p0 ]

private theorem getElem?_of_take_drop {α : Type} {xs ys : List α} {p0 i n : Nat}
    (h : (xs.drop p0).take n = ys) (hi : i < n) :
    xs[p0 + i]? = ys[i]? := by
  have h1 : xs[p0 + i]? = (xs.drop p0)[i]? := by simp
  have h2 : ((xs.drop p0).take n)[i]? = (xs.drop p0)[i]? := by simp [hi]
  rw [h1, ← h2, h]

private theorem hl_run_nonbranch_step {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : HLState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hlBridgeHooks instr st = .inl (some st')) :
    Jvm.runJvm hlBridgeHooks (fuel + 1) prog st = Jvm.runJvm hlBridgeHooks fuel prog st' := by
  rw [Jvm.runJvm_nonbranch hlBridgeHooks fuel prog st instr hget hnbr, hstep]

private theorem inlined_leaf_loop (prog : List Jvm.JvmInstr) (p0 : Nat)
    (hslice : (prog.drop p0).take 33 = inlinedLeafLoopInstrs p0) :
    ∀ (k : Nat), k ≤ 64 →
      ∀ (cells : List UInt64) (off acc : UInt64)
        (locs : Nat → HLVal) (hp : HLBridgeHeap) (jh : Jvm.JvmHeap HLBridgeExt),
        locs 5 = .ext (.cellState cells) →
        locs 6 = .i64 off →
        locs 9 = .i64 acc →
        locs 11 = .i32 (UInt32.ofNat (64 - k)) →
        ∃ (delta : Nat) (locs' : Nat → HLVal),
          (∀ i, i ≠ 9 → i ≠ 11 → i ≠ 12 → i ≠ 13 → i ≠ 14 → locs' i = locs i) ∧
          locs' 9 = .i64 (createLeafNodeFrom cells off acc k) ∧
          ∀ (fuel : Nat),
            Jvm.runJvm hlBridgeHooks (32 * k + 3 + fuel) prog
              { pc := p0, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
            Jvm.runJvm hlBridgeHooks (delta + fuel) prog
              { pc := p0 + 33, stack := [], locals := locs', jvmHeap := jh, heap := hp }
  | 0, _, cells, off, acc, locs, hp, jh, _, _, h9, h11 => by
    refine ⟨0, locs, fun _ _ _ _ _ _ => rfl, h9, fun fuel => ?_⟩
    have hp0 : prog[p0]? = some (.iload 11) := by
      simpa [inlinedLeafLoopInstrs] using getElem?_of_take_drop hslice (i := 0) (by omega)
    have hp1 : prog[p0 + 1]? = some (.iconst 64) := getElem?_of_take_drop hslice (i := 1) (by omega)
    have hp2 : prog[p0 + 2]? = some (.if_icmpge (p0 + 33)) := getElem?_of_take_drop hslice (i := 2) (by omega)
    have hf : 32 * 0 + 3 + fuel = fuel + 1 + 1 + 1 := by omega
    rw [hf]
    rw [hl_run_nonbranch_step hp0 rfl rfl]; dsimp only
    rw [h11]
    rw [hl_run_nonbranch_step hp1 rfl rfl]; dsimp only
    rw [Jvm.runJvm, show p0 + 1 + 1 = p0 + 2 by omega, hp2]
    dsimp only [Jvm.JvmVal.asI32?]
    have h0f : 0 + fuel = fuel := by omega
    rw [h0f]
    rfl
  | k + 1, hk, cells, off, acc, locs, hp, jh, h5, h6, h9, h11 => by
    let idx : UInt32 := UInt32.ofNat (64 - (k + 1))
    have hidxLt : idx.toNat < 64 := by
      change (64 - (k + 1)) % 4294967296 < 64
      omega
    have hsle : ((64 : UInt32).toBitVec.sle idx.toBitVec) = false := by
      change BitVec.sle (BitVec.ofNat 32 64) (BitVec.ofNat 32 (64 - (k + 1))) = false
      rw [BitVec.sle_eq_decide]
      have h1' : (BitVec.ofNat 32 64).toInt = 64 := rfl
      have h2' : (BitVec.ofNat 32 (64 - (k + 1))).toInt = (64 - (k + 1) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [BitVec.toNat_ofNat]
        split <;> omega
      rw [h1', h2']
      exact decide_eq_false (by omega)
    have hinc : idx + 1 = UInt32.ofNat (64 - k) := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((64 - (k + 1)) % 4294967296 + 1) % 4294967296 = (64 - k) % 4294967296
      omega
    let getP (i : Nat) (hi : i < 33) := getElem?_of_take_drop hslice (i := i) hi
    let locs12 := Jvm.setLocal locs 12 (.i32 idx)
    let locs13 := Jvm.setLocal locs12 13 (.i32 0)
    have hStep0_18 : ∀ (f : Nat),
        Jvm.runJvm hlBridgeHooks (f + 18) prog
          { pc := p0, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f prog
          { pc := p0 + 18,
            stack := [.i32 (if cells.contains (addIntOffset off (intOffsetFromBitPacked idx)) then 1 else 0)],
            locals := locs13, jvmHeap := jh, heap := hp } := by
      intro f
      have hp0 : prog[p0]? = some (.iload 11) := by
        simpa [inlinedLeafLoopInstrs] using getP 0 (by omega)
      have hp1 : prog[p0 + 1]? = some (.iconst 64) := getP 1 (by omega)
      have hp2 : prog[p0 + 2]? = some (.if_icmpge (p0 + 33)) := getP 2 (by omega)
      rw [hl_run_nonbranch_step hp0 rfl rfl]; dsimp only
      rw [h11]
      rw [hl_run_nonbranch_step hp1 rfl rfl]; dsimp only
      rw [Jvm.runJvm, show p0 + 1 + 1 = p0 + 2 by omega, hp2]
      dsimp only [Jvm.JvmVal.asI32?]
      rw [hsle]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show p0 + 2 + 1 = p0 + 3 by omega]
      rw [hl_run_nonbranch_step (getP 3 (by omega)) rfl rfl]; dsimp only
      rw [h5]
      rw [show p0 + 3 + 1 = p0 + 4 by omega]
      rw [hl_run_nonbranch_step (getP 4 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 4 + 1 = p0 + 5 by omega]
      rw [hl_run_nonbranch_step (getP 5 (by omega)) rfl rfl]; dsimp only
      rw [h6]
      rw [show p0 + 5 + 1 = p0 + 6 by omega]
      rw [hl_run_nonbranch_step (getP 6 (by omega)) rfl rfl]; dsimp only
      rw [h11]
      rw [show p0 + 6 + 1 = p0 + 7 by omega]
      rw [hl_run_nonbranch_step (getP 7 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 7 + 1 = p0 + 8 by omega]
      rw [hl_run_nonbranch_step (getP 8 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 8 + 1 = p0 + 9 by omega]
      rw [hl_run_nonbranch_step (getP 9 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 9 + 1 = p0 + 10 by omega]
      rw [hl_run_nonbranch_step (getP 10 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 10 + 1 = p0 + 11 by omega]
      rw [hl_run_nonbranch_step (getP 11 (by omega)) rfl rfl]; dsimp only
      have h13_12 : locs13 12 = .i32 idx := by simp [locs13, locs12, Jvm.setLocal]
      rw [show Jvm.setLocal (Jvm.setLocal locs 12 (.i32 idx)) 13 (.i32 0) = locs13 from rfl, h13_12]
      rw [show p0 + 11 + 1 = p0 + 12 by omega]
      change Jvm.runJvm hlBridgeHooks (f + 6) prog
        { pc := p0 + 12,
          stack := [.i32 idx, .ext .intOffsetList, .i64 off, .ext (.offsetSet cells)],
          locals := locs13, jvmHeap := jh, heap := hp } = _
      rw [hl_run_nonbranch_step (getP 12 (by omega)) rfl (hl_list_get_step (p0 + 12) idx off cells locs13 jh hp hidxLt)]
      rw [show p0 + 12 + 1 = p0 + 13 by omega]
      rw [hl_run_nonbranch_step (getP 13 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 13 + 1 = p0 + 14 by omega]
      rw [hl_run_nonbranch_step (getP 14 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 14 + 1 = p0 + 15 by omega]
      rw [hl_run_nonbranch_step (getP 15 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 15 + 1 = p0 + 16 by omega]
      rw [hl_run_nonbranch_step (getP 16 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 16 + 1 = p0 + 17 by omega]
      rw [hl_run_nonbranch_step (getP 17 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 17 + 1 = p0 + 18 by omega]
      rfl
    have hTail : ∀ (f : Nat) (bit : UInt64),
        Jvm.runJvm hlBridgeHooks (f + 10) prog
          { pc := p0 + 23, stack := [], locals := Jvm.setLocal locs13 14 (.i64 bit), jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f prog
          { pc := p0, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs13 14 (.i64 bit))
              9 (.i64 (acc ||| (bit <<< idx.toUInt64)))) 11 (.i32 (UInt32.ofNat (64 - k))),
            jvmHeap := jh, heap := hp } := by
      intro f bit
      let locs14 := Jvm.setLocal locs13 14 (.i64 bit)
      have h14_9 : locs14 9 = .i64 acc := by simp [locs14, locs13, locs12, Jvm.setLocal, h9]
      have h14_11 : locs14 11 = .i32 idx := by simp [locs14, locs13, locs12, Jvm.setLocal, h11, idx]
      have h14_14 : locs14 14 = .i64 bit := by simp [locs14, Jvm.setLocal]
      have hp32 : prog[p0 + 32]? = some (.goto p0) := getP 32 (by omega)
      change Jvm.runJvm hlBridgeHooks (f + 10) prog
          { pc := p0 + 23, stack := [], locals := locs14, jvmHeap := jh, heap := hp } = _
      rw [hl_run_nonbranch_step (getP 23 (by omega)) rfl rfl]; dsimp only
      rw [h14_9]
      rw [show p0 + 23 + 1 = p0 + 24 by omega]
      rw [hl_run_nonbranch_step (getP 24 (by omega)) rfl rfl]; dsimp only
      rw [h14_14]
      rw [show p0 + 24 + 1 = p0 + 25 by omega]
      rw [hl_run_nonbranch_step (getP 25 (by omega)) rfl rfl]; dsimp only
      rw [h14_11]
      rw [show p0 + 25 + 1 = p0 + 26 by omega]
      rw [hl_run_nonbranch_step (getP 26 (by omega)) rfl rfl]; dsimp only
      rw [u64_shl_and63]
      rw [show p0 + 26 + 1 = p0 + 27 by omega]
      rw [hl_run_nonbranch_step (getP 27 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 27 + 1 = p0 + 28 by omega]
      rw [hl_run_nonbranch_step (getP 28 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 28 + 1 = p0 + 29 by omega]
      rw [hl_run_nonbranch_step (getP 29 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 29 + 1 = p0 + 30 by omega]
      rw [hl_run_nonbranch_step (getP 30 (by omega)) rfl rfl]; dsimp only
      rw [show p0 + 30 + 1 = p0 + 31 by omega]
      have hstep31 :
          Jvm.stepInstr hlBridgeHooks (.iinc 11 1)
            { pc := p0 + 31, stack := [],
              locals := Jvm.setLocal locs14 9 (.i64 (acc ||| (bit <<< idx.toUInt64))),
              jvmHeap := jh, heap := hp } =
          .inl (some
            { pc := p0 + 32, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs14 9 (.i64 (acc ||| (bit <<< idx.toUInt64))))
                11 (.i32 (UInt32.ofNat (64 - k))),
              jvmHeap := jh, heap := hp }) := by
        dsimp only [Jvm.stepInstr, Jvm.setLocal]
        simp only [Nat.reduceEqDiff, ↓reduceIte, h14_11, Jvm.JvmVal.asI32?]
        have h1u : Int32.toUInt32 1 = 1 := rfl
        rw [h1u, hinc, show p0 + 31 + 1 = p0 + 32 by omega]
      rw [hl_run_nonbranch_step (getP 31 (by omega)) rfl hstep31]
      rw [Jvm.runJvm, hp32]; dsimp only [Jvm.stepInstr]
    unfold createLeafNodeFrom
    dsimp only [idx]
    cases hb : cells.contains (addIntOffset off (intOffsetFromBitPacked idx)) with
    | true =>
      simp only [↓reduceIte]
      let locsNext := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs13 14 (.i64 1))
        9 (.i64 (acc ||| ((1 : UInt64) <<< idx.toUInt64)))) 11 (.i32 (UInt32.ofNat (64 - k)))
      have ⟨delta, locs', hpres, h9', hrun⟩ :=
        inlined_leaf_loop prog p0 hslice k (by omega) cells off
          (acc ||| ((1 : UInt64) <<< idx.toUInt64)) locsNext hp jh
          (by simp [locsNext, locs13, locs12, Jvm.setLocal, h5])
          (by simp [locsNext, locs13, locs12, Jvm.setLocal, h6])
          (by simp [locsNext, Jvm.setLocal])
          (by simp [locsNext, Jvm.setLocal])
      refine ⟨delta, locs', ?_, h9', fun fuel => ?_⟩
      · intro i hi9 hi11 hi12 hi13 hi14
        rw [hpres i hi9 hi11 hi12 hi13 hi14]
        simp [locsNext, locs13, locs12, Jvm.setLocal, hi9, hi11, hi12, hi13, hi14]
      · rw [show 32 * (k + 1) + 3 + fuel = (32 * k + 3 + fuel + 14) + 18 by omega]
        rw [hStep0_18, hb]; simp only [↓reduceIte]
        have hp18 : prog[p0 + 18]? = some (.ifeq (p0 + 21)) := getP 18 (by omega)
        have hp20 : prog[p0 + 20]? = some (.goto (p0 + 22)) := getP 20 (by omega)
        rw [Jvm.runJvm, hp18]; dsimp only; rw [hl_iteZero]
        rw [show hlBridgeHooks.isZero? (.i32 1) = some false from rfl]; dsimp only
        rw [show p0 + 18 + 1 = p0 + 19 by omega]
        rw [hl_run_nonbranch_step (getP 19 (by omega)) rfl rfl]; dsimp only
        rw [show p0 + 19 + 1 = p0 + 20 by omega]
        rw [Jvm.runJvm, hp20]; dsimp only [Jvm.stepInstr]
        rw [hl_run_nonbranch_step (getP 22 (by omega)) rfl rfl]; dsimp only
        rw [show p0 + 22 + 1 = p0 + 23 by omega]
        rw [hTail (32 * k + 3 + fuel) 1]
        exact hrun fuel
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let locsNext := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs13 14 (.i64 0))
        9 (.i64 (acc ||| ((0 : UInt64) <<< idx.toUInt64)))) 11 (.i32 (UInt32.ofNat (64 - k)))
      have ⟨delta, locs', hpres, h9', hrun⟩ :=
        inlined_leaf_loop prog p0 hslice k (by omega) cells off
          (acc ||| ((0 : UInt64) <<< idx.toUInt64)) locsNext hp jh
          (by simp [locsNext, locs13, locs12, Jvm.setLocal, h5])
          (by simp [locsNext, locs13, locs12, Jvm.setLocal, h6])
          (by simp [locsNext, Jvm.setLocal])
          (by simp [locsNext, Jvm.setLocal])
      refine ⟨delta + 1, locs', ?_, h9', fun fuel => ?_⟩
      · intro i hi9 hi11 hi12 hi13 hi14
        rw [hpres i hi9 hi11 hi12 hi13 hi14]
        simp [locsNext, locs13, locs12, Jvm.setLocal, hi9, hi11, hi12, hi13, hi14]
      · rw [show 32 * (k + 1) + 3 + fuel = (32 * k + 3 + (1 + fuel) + 13) + 18 by omega]
        rw [hStep0_18, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hp18 : prog[p0 + 18]? = some (.ifeq (p0 + 21)) := getP 18 (by omega)
        rw [Jvm.runJvm, hp18]; dsimp only; rw [hl_iteZero]
        rw [show hlBridgeHooks.isZero? (.i32 0) = some true from rfl]; dsimp only
        rw [hl_run_nonbranch_step (getP 21 (by omega)) rfl rfl]; dsimp only
        rw [show p0 + 21 + 1 = p0 + 22 by omega]
        rw [hl_run_nonbranch_step (getP 22 (by omega)) rfl rfl]; dsimp only
        rw [show p0 + 22 + 1 = p0 + 23 by omega]
        rw [hTail (32 * k + 3 + (1 + fuel)) 0]
        rw [hrun (1 + fuel), show delta + (1 + fuel) = delta + 1 + fuel by omega]

set_option maxHeartbeats 1200000 in
theorem macroCell_createMacroCell_level4_equiv (cells : List UInt64) (off : UInt64) :
    let nw := createLeafNodeSpec cells off
    let ne := createLeafNodeSpec cells (addIntOffset off (packIntOffset 8 0))
    let sw := createLeafNodeSpec cells (addIntOffset off (packIntOffset 0 8))
    let se := createLeafNodeSpec cells (addIntOffset off (packIntOffset 8 8))
    let sz := hlPopcount64 nw + hlPopcount64 ne + hlPopcount64 sw + hlPopcount64 se
    Jvm.runJvm hlBridgeHooks (4 * (32 * 64 + 3) + 200) MacroCell_jbKt_createMacroCell_prog
      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 4)]) =
    some (.ext (.level4 nw ne sw se sz)) := by
  dsimp only
  let st0 := initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 4)]
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal st0.locals 4 (.i32 8)) 5 (.ext (.cellState cells))) 6 (.i64 off))
    16 (.ext .level4Companion)) 8 (.i32 0)) 9 (.i64 0)) 11 (.i32 0)
  have h0_24 : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 24) MacroCell_jbKt_createMacroCell_prog st0 =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createMacroCell_prog
        { pc := 24, stack := [], locals := locs0, jvmHeap := {}, heap := {} } := fun _ => rfl
  rw [show 4 * (32 * 64 + 3) + 200 = (32 * 64 + 3 + (3 * (32 * 64 + 3) + 176)) + 24 by omega, h0_24]
  have ⟨d1, locs1, hp1, h1_9, hrun1⟩ :=
    inlined_leaf_loop MacroCell_jbKt_createMacroCell_prog 24 rfl 64 (by omega) cells off 0 locs0 {} {} rfl rfl rfl rfl
  rw [hrun1 (3 * (32 * 64 + 3) + 176)]
  have h1_0 : locs1 0 = .ext (.cellState cells) := by rw [hp1 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl
  have h1_1 : locs1 1 = .i64 off := by rw [hp1 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl
  have h1_4 : locs1 4 = .i32 8 := by rw [hp1 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl
  have h1_16 : locs1 16 = .ext .level4Companion := by rw [hp1 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl
  let nw := createLeafNodeSpec cells off
  let locs1' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal locs1
        17 (.i64 nw)) 5 (.ext (.cellState cells))) 6 (.i32 8)) 7 (.i32 0)) 8 (.i32 0))
      9 (.i32 8)) 10 (.i32 0)) 11 (.i32 0))
    6 (.i64 (addIntOffset off (packIntOffset 8 0)))) 17 (.i64 nw)) 16 (.ext .level4Companion))
    8 (.i32 0)) 9 (.i64 0)) 11 (.i32 0)
  have h57_96 : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 39) MacroCell_jbKt_createMacroCell_prog
        { pc := 57, stack := [], locals := locs1, jvmHeap := {}, heap := {} } =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createMacroCell_prog
        { pc := 96, stack := [], locals := locs1', jvmHeap := {}, heap := {} } := by
    intro f
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; rw [h1_9]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h1_16]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h1_0]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h1_1]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h1_4]
    rfl
  rw [show d1 + (3 * (32 * 64 + 3) + 176) = (32 * 64 + 3 + (d1 + 2 * (32 * 64 + 3) + 137)) + 39 by omega]
  rw [h57_96]
  have ⟨d2, locs2, hp2, h2_9, hrun2⟩ :=
    inlined_leaf_loop MacroCell_jbKt_createMacroCell_prog 96 rfl 64 (by omega)
      cells (addIntOffset off (packIntOffset 8 0)) 0 locs1' {} {}
      (by simp [locs1', Jvm.setLocal]) (by simp [locs1', Jvm.setLocal])
      (by simp [locs1', Jvm.setLocal]) (by simp [locs1', Jvm.setLocal])
  rw [hrun2 (d1 + 2 * (32 * 64 + 3) + 137)]
  have h2_0 : locs2 0 = .ext (.cellState cells) := by
    rw [hp2 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs1', Jvm.setLocal, h1_0]
  have h2_1 : locs2 1 = .i64 off := by
    rw [hp2 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs1', Jvm.setLocal, h1_1]
  have h2_4 : locs2 4 = .i32 8 := by
    rw [hp2 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs1', Jvm.setLocal, h1_4]
  have h2_16 : locs2 16 = .ext .level4Companion := by
    rw [hp2 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs1', Jvm.setLocal]
  have h2_17 : locs2 17 = .i64 nw := by
    rw [hp2 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs1', Jvm.setLocal]
  let ne := createLeafNodeSpec cells (addIntOffset off (packIntOffset 8 0))
  let locs2' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs2
        19 (.i64 ne)) 5 (.ext (.cellState cells))) 6 (.i32 0)) 7 (.i32 8)) 8 (.i32 0))
      9 (.i32 0)) 10 (.i32 8)) 11 (.i32 0))
    6 (.i64 (addIntOffset off (packIntOffset 0 8)))) 19 (.i64 ne)) 17 (.i64 nw))
    16 (.ext .level4Companion)) 8 (.i32 0)) 9 (.i64 0)) 11 (.i32 0)
  have h129_170 : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 41) MacroCell_jbKt_createMacroCell_prog
        { pc := 129, stack := [], locals := locs2, jvmHeap := {}, heap := {} } =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createMacroCell_prog
        { pc := 170, stack := [], locals := locs2', jvmHeap := {}, heap := {} } := by
    intro f
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; rw [h2_9]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h2_16]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h2_17]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h2_0]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h2_1]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h2_4]
    rfl
  rw [show d2 + (d1 + 2 * (32 * 64 + 3) + 137) = (32 * 64 + 3 + (d2 + d1 + (32 * 64 + 3) + 96)) + 41 by omega]
  rw [h129_170]
  have ⟨d3, locs3, hp3, h3_9, hrun3⟩ :=
    inlined_leaf_loop MacroCell_jbKt_createMacroCell_prog 170 rfl 64 (by omega)
      cells (addIntOffset off (packIntOffset 0 8)) 0 locs2' {} {}
      (by simp [locs2', Jvm.setLocal]) (by simp [locs2', Jvm.setLocal])
      (by simp [locs2', Jvm.setLocal]) (by simp [locs2', Jvm.setLocal])
  rw [hrun3 (d2 + d1 + (32 * 64 + 3) + 96)]
  have h3_0 : locs3 0 = .ext (.cellState cells) := by
    rw [hp3 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs2', Jvm.setLocal, h2_0]
  have h3_1 : locs3 1 = .i64 off := by
    rw [hp3 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs2', Jvm.setLocal, h2_1]
  have h3_4 : locs3 4 = .i32 8 := by
    rw [hp3 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs2', Jvm.setLocal, h2_4]
  have h3_16 : locs3 16 = .ext .level4Companion := by
    rw [hp3 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs2', Jvm.setLocal]
  have h3_17 : locs3 17 = .i64 nw := by
    rw [hp3 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs2', Jvm.setLocal]
  have h3_19 : locs3 19 = .i64 ne := by
    rw [hp3 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs2', Jvm.setLocal]
  let sw := createLeafNodeSpec cells (addIntOffset off (packIntOffset 0 8))
  let locs3' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs3
        21 (.i64 sw)) 5 (.ext (.cellState cells))) 6 (.i32 8)) 7 (.i32 8)) 8 (.i32 0))
      9 (.i32 8)) 10 (.i32 8)) 11 (.i32 0))
    6 (.i64 (addIntOffset off (packIntOffset 8 8)))) 21 (.i64 sw)) 19 (.i64 ne))
    17 (.i64 nw)) 16 (.ext .level4Companion)) 8 (.i32 0)) 9 (.i64 0)) 11 (.i32 0)
  have h203_246 : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 43) MacroCell_jbKt_createMacroCell_prog
        { pc := 203, stack := [], locals := locs3, jvmHeap := {}, heap := {} } =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_createMacroCell_prog
        { pc := 246, stack := [], locals := locs3', jvmHeap := {}, heap := {} } := by
    intro f
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; rw [h3_9]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_16]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_17]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_19]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_0]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_1]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_4]
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
    rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h3_4]
    rfl
  rw [show d3 + (d2 + d1 + (32 * 64 + 3) + 96) = (32 * 64 + 3 + (d3 + d2 + d1 + 53)) + 43 by omega]
  rw [h203_246]
  have ⟨d4, locs4, hp4, h4_9, hrun4⟩ :=
    inlined_leaf_loop MacroCell_jbKt_createMacroCell_prog 246 rfl 64 (by omega)
      cells (addIntOffset off (packIntOffset 8 8)) 0 locs3' {} {}
      (by simp [locs3', Jvm.setLocal]) (by simp [locs3', Jvm.setLocal])
      (by simp [locs3', Jvm.setLocal]) (by simp [locs3', Jvm.setLocal])
  rw [hrun4 (d3 + d2 + d1 + 53)]
  have h4_16 : locs4 16 = .ext .level4Companion := by
    rw [hp4 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs3', Jvm.setLocal]
  have h4_17 : locs4 17 = .i64 nw := by
    rw [hp4 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs3', Jvm.setLocal]
  have h4_19 : locs4 19 = .i64 ne := by
    rw [hp4 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs3', Jvm.setLocal]
  have h4_21 : locs4 21 = .i64 sw := by
    rw [hp4 21 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [locs3', Jvm.setLocal]
  rw [show d4 + (d3 + d2 + d1 + 53) = (d4 + d3 + d2 + d1 + 42) + 11 by omega]
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; rw [h4_9]
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h4_16]
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h4_17]
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h4_19]
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte, h4_21]
  rw [hl_run_nonbranch_step (by rfl) rfl rfl]; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
  rfl

theorem macroCell_createMacroCell_level4_nonEmpty_equiv :
    let off := packIntOffset 10 20
    let cells :=
      [ packIntOffset 10 20,  -- NW (0,0) -> Morton bit 0
        packIntOffset 19 21,  -- NE (1,1) -> Morton bit 3
        packIntOffset 12 30,  -- SW (2,2) -> Morton bit 12
        packIntOffset 18 28,  -- SE (0,0) -> Morton bit 0
        packIntOffset 25 35,  -- SE (7,7) -> Morton bit 63
        packIntOffset 26 20 ] -- outside 16x16 window -> ignored
    Jvm.runJvm hlBridgeHooks (4 * (32 * 64 + 3) + 200) MacroCell_jbKt_createMacroCell_prog
      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 4)]) =
    some (.ext (.level4
      ((1 : UInt64) <<< 0)
      ((1 : UInt64) <<< 3)
      ((1 : UInt64) <<< 12)
      (((1 : UInt64) <<< 0) ||| ((1 : UInt64) <<< 63))
      5)) := by
  dsimp only
  rw [macroCell_createMacroCell_level4_equiv]
  rfl

private theorem hl_cellNode_invoke_step (pc : Nat) (lv : UInt32)
    (szNw szNe szSw szSe : UInt64) (nw ne sw se : Nat)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) :
    Jvm.stepInstr hlBridgeHooks
      (.invokevirtual "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" "invoke"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;")
      ({ pc := pc,
         stack := [
           .ext (.macroCell lv szSe se), .ext (.macroCell lv szSw sw),
           .ext (.macroCell lv szNe ne), .ext (.macroCell lv szNw nw),
           .ext .cellNodeCompanion],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
    .inl (some
      ({ pc := pc + 1,
         stack := [.ext (.cellNode (lv + 1) (szNw + szNe + szSw + szSe) nw ne sw se)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState)) := by
  have h0 : Jvm.stepInstr hlBridgeHooks
      (.invokevirtual "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" "invoke"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;")
      ({ pc := pc,
         stack := [
           .ext (.macroCell lv szSe se), .ext (.macroCell lv szSw sw),
           .ext (.macroCell lv szNe ne), .ext (.macroCell lv szNw nw),
           .ext .cellNodeCompanion],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      hlBridgeHooks.stepInvokeVirtual
        ({ pc := pc,
           stack := [
             .ext (.macroCell lv szSe se), .ext (.macroCell lv szSw sw),
             .ext (.macroCell lv szNe ne), .ext (.macroCell lv szNw nw),
             .ext .cellNodeCompanion],
           locals := locs, jvmHeap := jh, heap := hp } : HLState)
        "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" "invoke"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;" := rfl
  rw [h0]; unfold hlBridgeHooks
  apply mkSimpleHooks_stepInvokeVirtual_some
    (args := [
      .ext HLBridgeExt.cellNodeCompanion,
      .ext (.macroCell lv szNw nw), .ext (.macroCell lv szNe ne),
      .ext (.macroCell lv szSw sw), .ext (.macroCell lv szSe se)])
    (rest := [])
    (ret := .ext (HLBridgeExt.cellNode (lv + 1) (szNw + szNe + szSw + szSe) nw ne sw se))
  · rfl
  · change hlCellNodeInvokeStep jh hp lv lv lv lv szNw szNe szSw szSe nw ne sw se = _
    unfold hlCellNodeInvokeStep
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

theorem macroCell_createMacroCell_gt4_equiv
    (cells : List UInt64) (off : UInt64) (lv : UInt32) (hlv : 4 < lv) (hp : HLBridgeHeap) :
    let diff := (1 : UInt32) <<< (lv - 1)
    let nwOff := off
    let neOff := addIntOffset off (packIntOffset diff 0)
    let swOff := addIntOffset off (packIntOffset 0 diff)
    let seOff := addIntOffset off (packIntOffset diff diff)
    let expectedSz :=
      hp.createNodeSize cells nwOff (lv - 1) +
      hp.createNodeSize cells neOff (lv - 1) +
      hp.createNodeSize cells swOff (lv - 1) +
      hp.createNodeSize cells seOff (lv - 1)
    Jvm.runJvm hlBridgeHooks 150 MacroCell_jbKt_createMacroCell_prog
      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 lv)] hp) =
    some (.ext (.cellNode lv expectedSz
      (hp.createNodeTag cells nwOff (lv - 1))
      (hp.createNodeTag cells neOff (lv - 1))
      (hp.createNodeTag cells swOff (lv - 1))
      (hp.createNodeTag cells seOff (lv - 1)))) := by
  dsimp only
  have hbeq4 : (lv == 4) = false := by
    have hne : lv ≠ 4 := by
      intro h; subst h; exact Nat.lt_irrefl _ hlv
    exact Jvm.beq_false_of_ne' hne
  have hlvAdd : lv - 1 + 1 = lv := by
    apply UInt32.eq_of_toBitVec_eq
    simp
  let d' : UInt32 := (1 : UInt32) <<< ((lv - 1) &&& 31)
  have hd' : d' = (1 : UInt32) <<< (lv - 1) := u32_shl_and31 1 (lv - 1)
  let initLocs := (initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 lv)] hp).locals
  have h0_11 :
      Jvm.runJvm hlBridgeHooks 150 MacroCell_jbKt_createMacroCell_prog
        (initHLState [(0, .ext (.cellState cells)), (1, .i64 off), (3, .i32 lv)] hp) =
      Jvm.runJvm hlBridgeHooks 139 MacroCell_jbKt_createMacroCell_prog
        { pc := 11, stack := [.i32 4, .i32 lv],
          locals := Jvm.setLocal initLocs 4 (.i32 d'), jvmHeap := {}, heap := hp } := rfl
  rw [h0_11, Jvm.runJvm]
  dsimp only [MacroCell_jbKt_createMacroCell_prog, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Jvm.JvmVal.asI32?]
  rw [hbeq4]
  simp only [Bool.not_false, ↓reduceIte]
  let mkOff (x y : UInt32) : UInt64 :=
    UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32 |||
      (UInt64.ofBitVec (y.toBitVec.signExtend 64) &&& 4294967295)
  have hmkOff : ∀ x y, mkOff x y = packIntOffset x y := by
    intro x y
    unfold mkOff packIntOffset
    rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]
  let neOff' := addIntOffset off (mkOff d' 0)
  let swOff' := addIntOffset off (mkOff 0 d')
  let seOff' := addIntOffset off (mkOff d' d')
  let locsAfter :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal initLocs 4 (.i32 d'))
          5 (.i32 d')) 6 (.i32 0)) 7 (.i32 0)) 8 (.i32 d')) 9 (.i32 0)) 10 (.i32 0))
        5 (.i32 0)) 6 (.i32 d')) 7 (.i32 0)) 8 (.i32 0)) 9 (.i32 d')) 10 (.i32 0))
      5 (.i32 d')) 6 (.i32 d')) 7 (.i32 0)) 8 (.i32 d')) 9 (.i32 d')) 10 (.i32 0)
  let stk383 : List HLVal :=
    [ .ext (.macroCell (lv - 1) (hp.createNodeSize cells seOff' (lv - 1)) (hp.createNodeTag cells seOff' (lv - 1))),
      .ext (.macroCell (lv - 1) (hp.createNodeSize cells swOff' (lv - 1)) (hp.createNodeTag cells swOff' (lv - 1))),
      .ext (.macroCell (lv - 1) (hp.createNodeSize cells neOff' (lv - 1)) (hp.createNodeTag cells neOff' (lv - 1))),
      .ext (.macroCell (lv - 1) (hp.createNodeSize cells off (lv - 1)) (hp.createNodeTag cells off (lv - 1))),
      .ext .cellNodeCompanion ]
  have h289_383 :
      Jvm.runJvm hlBridgeHooks 138 MacroCell_jbKt_createMacroCell_prog
        { pc := 289, stack := [], locals := Jvm.setLocal initLocs 4 (.i32 d'), jvmHeap := {}, heap := hp } =
      Jvm.runJvm hlBridgeHooks 44 MacroCell_jbKt_createMacroCell_prog
        { pc := 383, stack := stk383, locals := locsAfter, jvmHeap := {}, heap := hp } := rfl
  have h383_fin :
      Jvm.runJvm hlBridgeHooks 44 MacroCell_jbKt_createMacroCell_prog
        { pc := 383, stack := stk383, locals := locsAfter, jvmHeap := {}, heap := hp } =
      some (.ext (.cellNode (lv - 1 + 1)
        (hp.createNodeSize cells off (lv - 1) + hp.createNodeSize cells neOff' (lv - 1) +
         hp.createNodeSize cells swOff' (lv - 1) + hp.createNodeSize cells seOff' (lv - 1))
        (hp.createNodeTag cells off (lv - 1)) (hp.createNodeTag cells neOff' (lv - 1))
        (hp.createNodeTag cells swOff' (lv - 1)) (hp.createNodeTag cells seOff' (lv - 1)))) := by
    rw [Jvm.runJvm_nonbranch hlBridgeHooks 43 MacroCell_jbKt_createMacroCell_prog _ _ rfl rfl]
    rw [hl_cellNode_invoke_step 383 (lv - 1)
      (hp.createNodeSize cells off (lv - 1)) (hp.createNodeSize cells neOff' (lv - 1))
      (hp.createNodeSize cells swOff' (lv - 1)) (hp.createNodeSize cells seOff' (lv - 1))
      (hp.createNodeTag cells off (lv - 1)) (hp.createNodeTag cells neOff' (lv - 1))
      (hp.createNodeTag cells swOff' (lv - 1)) (hp.createNodeTag cells seOff' (lv - 1)) locsAfter {} hp]
    rfl
  exact (h289_383.trans h383_fin).trans (by
    dsimp only [neOff', swOff', seOff']
    rw [hlvAdd, hmkOff, hmkOff, hmkOff, hd'])

/-- Pure specification of `yieldLeafNode`'s 64-bit Morton loop from index `64 - k` to `63`. -/
def yieldLeafNodeFrom (leaf off : UInt64) (l t r b : UInt32) (acc : List UInt64) : Nat → List UInt64
  | 0 => acc
  | k + 1 =>
    let idx := UInt32.ofNat (64 - (k + 1))
    let bitSet := (leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0
    let p := intOffsetFromBitPacked idx
    let x := unpackIntOffsetX p
    let y := unpackIntOffsetY p
    let inWin := !x.toBitVec.slt l.toBitVec && x.toBitVec.slt r.toBitVec &&
      !y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec
    let acc' := if bitSet && inWin then acc ++ [addIntOffset off p] else acc
    yieldLeafNodeFrom leaf off l t r b acc' k

/-- Pure specification of `MacroCell.jb.kt`'s `yieldLeafNode(leaf, offset, cellWindow)`. -/
def yieldLeafNodeSpec (leaf off : UInt64) (l t r b : UInt32) : List UInt64 :=
  yieldLeafNodeFrom leaf off l t r b [] 64

private theorem yieldLeafNodeFrom_zero (off : UInt64) (l t r b : UInt32) (acc : List UInt64) :
    ∀ k, yieldLeafNodeFrom 0 off l t r b acc k = acc
  | 0 => rfl
  | k + 1 => by
    unfold yieldLeafNodeFrom
    have h0 : ((0 : UInt64) &&& ((1 : UInt64) <<< (UInt32.ofNat (64 - (k + 1))).toUInt64)) = 0 := by
      apply UInt64.eq_of_toBitVec_eq; simp
    simp only [h0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact yieldLeafNodeFrom_zero off l t r b acc k

private theorem hl_runRes_nonbranch_step {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : HLState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hlBridgeHooks instr st = .inl (some st')) :
    Jvm.runJvmRes hlBridgeHooks (fuel + 1) prog st = Jvm.runJvmRes hlBridgeHooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hlBridgeHooks fuel prog st instr hget hnbr, hstep]

theorem hl_step_aload {pc slot : Nat} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap} {v : HLVal} (hv : locs slot = v) :
    Jvm.stepInstr hlBridgeHooks (.aload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

theorem hl_step_lload {pc slot : Nat} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap} {v : HLVal} (hv : locs slot = v) :
    Jvm.stepInstr hlBridgeHooks (.lload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

theorem hl_step_iload {pc slot : Nat} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap} {v : HLVal} (hv : locs slot = v) :
    Jvm.stepInstr hlBridgeHooks (.iload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

private theorem hl_runRes_ifeq_zero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : HLState}
    {v : HLVal} {rest : List HLVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hz : hlBridgeHooks.isZero? v = some true) :
    Jvm.runJvmRes hlBridgeHooks (fuel + 1) prog st =
      Jvm.runJvmRes hlBridgeHooks fuel prog { st with pc := target, stack := rest } := by
  rw [Jvm.runJvmRes, hget, hstk]; dsimp only
  change (match hlBridgeHooks.isZero? v with | some true => _ | some false => _ | none => none) = _
  rw [hz]

private theorem hl_runRes_ifeq_nonzero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : HLState}
    {v : HLVal} {rest : List HLVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hnz : hlBridgeHooks.isZero? v = some false) :
    Jvm.runJvmRes hlBridgeHooks (fuel + 1) prog st =
      Jvm.runJvmRes hlBridgeHooks fuel prog { st with pc := st.pc + 1, stack := rest } := by
  rw [Jvm.runJvmRes, hget, hstk]; dsimp only
  change (match hlBridgeHooks.isZero? v with | some true => _ | some false => _ | none => none) = _
  rw [hnz]

private theorem hl_run_ifeq_nonzero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : HLState}
    {v : HLVal} {rest : List HLVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hnz : hlBridgeHooks.isZero? v = some false) :
    Jvm.runJvm hlBridgeHooks (fuel + 1) prog st =
      Jvm.runJvm hlBridgeHooks fuel prog { st with pc := st.pc + 1, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [hl_iteZero, hnz]

private theorem hl_list_get_step_empty (pc : Nat) (idx : UInt32)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (hlt : idx.toNat < 64) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
      ({ pc := pc, stack := [.i32 idx, .ext .intOffsetList],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      .inl (some ({ pc := pc + 1,
                    stack := [.ext (.boxedOffset (intOffsetFromBitPacked idx))],
                    locals := locs, jvmHeap := jh, heap := hp } : HLState)) := by
  have h0 : Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
      ({ pc := pc, stack := [.i32 idx, .ext .intOffsetList],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      hlBridgeHooks.stepInvokeInterface
        ({ pc := pc, stack := [.i32 idx, .ext .intOffsetList],
           locals := locs, jvmHeap := jh, heap := hp } : HLState)
        "java/util/List" "get" "(I)Ljava/lang/Object;" := rfl
  rw [h0]; unfold hlBridgeHooks
  apply mkSimpleHooks_stepInvokeInterface_some
    (args := [.ext HLBridgeExt.intOffsetList, .i32 idx])
    (rest := [])
    (ret := .ext (HLBridgeExt.boxedOffset (intOffsetFromBitPacked idx)))
  · rfl
  · change hlListGetStep jh hp idx = _
    unfold hlListGetStep
    simp only [hlt, ↓reduceIte]

private theorem yieldLeafNode_loop :
    ∀ (k : Nat), k ≤ 64 →
      ∀ (extra : Nat) (sId : Nat) (leaf off : UInt64) (l t r b : UInt32)
        (locs : Nat → HLVal) (fields : List (String × HLVal)) (hp : HLBridgeHeap),
        hp.suspendOnYield = false →
        locs 0 = .ext (.seqScope sId) →
        locs 1 = .i64 leaf →
        locs 3 = .i64 off →
        locs 5 = .ext (.intRect l t r b) →
        locs 8 = .i32 (UInt32.ofNat (64 - k)) →
        locs 15 = .heapRef 0 →
        locs 16 = .ext .suspended →
        ∃ endSt,
          Jvm.runJvmRes hlBridgeHooks (95 * k + 10 + extra) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 37, stack := [], locals := locs,
              jvmHeap := ⟨#[.instance hlYieldCls fields], []⟩, heap := hp } =
            some (.ext .unitObj, endSt) ∧
          endSt.heap.yielded = yieldLeafNodeFrom leaf off l t r b hp.yielded k
  | 0, _, extra, _, _, _, _, _, _, _, locs, fields, hp, _, _, _, _, _, h8, _, _ => by
    have h0fuel : 95 * 0 + 10 + extra = (extra + 5) + 5 := by omega
    rw [h0fuel, Jvm.runJvmRes]
    dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h8]
    exact ⟨_, rfl, rfl⟩
  | k + 1, hk, extra, sId, leaf, off, l, t, r, b, locs, fields, hp, hsusp, h0, h1, h3, h5, h8, h15, h16 => by
    let idx : UInt32 := UInt32.ofNat (64 - (k + 1))
    let jh0 : Jvm.JvmHeap HLBridgeExt := ⟨#[.instance hlYieldCls fields], []⟩
    have hidxLt : idx.toNat < 64 := by
      change (64 - (k + 1)) % 4294967296 < 64; omega
    have hsle : ((64 : UInt32).toBitVec.sle idx.toBitVec) = false := by
      change BitVec.sle (BitVec.ofNat 32 64) (BitVec.ofNat 32 (64 - (k + 1))) = false
      rw [BitVec.sle_eq_decide]
      have h1' : (BitVec.ofNat 32 64).toInt = 64 := rfl
      have h2' : (BitVec.ofNat 32 (64 - (k + 1))).toInt = (64 - (k + 1) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
      rw [h1', h2']; exact decide_eq_false (by omega)
    have hinc : idx + 1 = UInt32.ofNat (64 - k) := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((64 - (k + 1)) % 4294967296 + 1) % 4294967296 = (64 - k) % 4294967296; omega
    have hJump151 : ∀ (f : Nat) (locs' : Nat → HLVal) (fields' : List (String × HLVal)) (hp' : HLBridgeHeap),
        locs' 8 = .i32 idx →
        Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
          { pc := 151, stack := [], locals := locs',
            jvmHeap := ⟨#[.instance hlYieldCls fields'], []⟩, heap := hp' } =
        Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
          { pc := 37, stack := [], locals := Jvm.setLocal locs' 8 (.i32 (UInt32.ofNat (64 - k))),
            jvmHeap := ⟨#[.instance hlYieldCls fields'], []⟩, heap := hp' } := by
      intro f locs' fields' hp' hl8
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [hl8]; dsimp only [Jvm.JvmVal.asI32?]
      have h1u : Int32.toUInt32 1 = 1 := rfl
      rw [h1u, hinc]
      rfl
    let masked : UInt64 := leaf &&& ((1 : UInt64) <<< idx.toUInt64)
    let cmpRes : UInt32 :=
      if masked == 0 then 0 else if masked.toBitVec.slt 0#64 then 4294967295 else 1
    have hPre49 : ∀ (f : Nat),
        Jvm.runJvmRes hlBridgeHooks (f + 12) MacroCell_jbKt_yieldLeafNode_prog
          { pc := 37, stack := [], locals := locs, jvmHeap := jh0, heap := hp } =
        Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
          { pc := 49, stack := [.i32 cmpRes], locals := locs, jvmHeap := jh0, heap := hp } := by
      intro f
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h8]
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
      rw [hsle]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h1]
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [h8]
      rw [Jvm.runJvmRes]
      dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI64?, Jvm.JvmVal.asI32?]
      rw [u64_shl_and63]
      rfl
    unfold yieldLeafNodeFrom
    dsimp only [idx]
    by_cases hbit : masked == 0
    · have hbitFalse : ((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0) = false := by
        change (!(masked == 0)) = false; rw [hbit]; rfl
      have hspecF : (if (((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0) &&
          (!((unpackIntOffsetX (intOffsetFromBitPacked idx)).toBitVec.slt l.toBitVec) &&
            (unpackIntOffsetX (intOffsetFromBitPacked idx)).toBitVec.slt r.toBitVec &&
            !((unpackIntOffsetY (intOffsetFromBitPacked idx)).toBitVec.slt t.toBitVec) &&
            (unpackIntOffsetY (intOffsetFromBitPacked idx)).toBitVec.slt b.toBitVec)) = true
          then hp.yielded ++ [addIntOffset off (intOffsetFromBitPacked idx)] else hp.yielded) = hp.yielded := by
        rw [hbitFalse]; rfl
      have hcmp0 : cmpRes = 0 := by simp [cmpRes, hbit]
      obtain ⟨endSt, hrun, hy⟩ := yieldLeafNode_loop k (by omega) (extra + 80) sId leaf off l t r b
        (Jvm.setLocal locs 8 (.i32 (UInt32.ofNat (64 - k)))) fields hp hsusp
        (by simp [Jvm.setLocal, h0]) (by simp [Jvm.setLocal, h1]) (by simp [Jvm.setLocal, h3])
        (by simp [Jvm.setLocal, h5]) rfl (by simp [Jvm.setLocal, h15]) (by simp [Jvm.setLocal, h16])
      refine ⟨endSt, ?_, ?_⟩
      · rw [show 95 * (k + 1) + 10 + extra = (95 * k + 10 + (extra + 80) + 3) + 12 by omega, hPre49, hcmp0]
        rw [hl_runRes_ifeq_zero (by rfl) rfl rfl]
        rw [hJump151 (95 * k + 10 + (extra + 80)) locs fields hp h8]
        exact hrun
      · rw [hy]; exact congrArg (yieldLeafNodeFrom leaf off l t r b · k) hspecF.symm
    · have hbitEqF : (masked == 0) = false := Bool.eq_false_iff.mpr hbit
      have hbitTrue : ((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0) = true := by
        change (!(masked == 0)) = true; rw [hbitEqF]; rfl
      have hcmpNz : hlBridgeHooks.isZero? (.i32 cmpRes) = some false := by
        dsimp only [cmpRes]; rw [hbitEqF]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases masked.toBitVec.slt 0#64 <;> rfl
      let p := intOffsetFromBitPacked idx
      let x := unpackIntOffsetX p
      let y := unpackIntOffsetY p
      let locs59 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 11 (.i32 idx)) 12 (.i32 0)) 9 (.i64 p)
      let locs69 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs59 11 (.i32 l)) 12 (.i32 r)) 13 (.i32 x)
      have h50_71 : ∀ (f : Nat),
          Jvm.runJvmRes hlBridgeHooks (f + 21) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 50, stack := [], locals := locs, jvmHeap := jh0, heap := hp } =
          Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
            { pc := 71, stack := [.i32 x, .i32 l], locals := locs69, jvmHeap := jh0, heap := hp } := by
        intro f
        have h50_56 :
            Jvm.runJvmRes hlBridgeHooks (f + 21) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 50, stack := [], locals := locs, jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks (f + 15) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 56, stack := [.i32 idx, .ext .intOffsetList],
                locals := Jvm.setLocal (Jvm.setLocal locs 11 (.i32 idx)) 12 (.i32 0),
                jvmHeap := jh0, heap := hp } := by
          rw [Jvm.runJvmRes]
          dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [h8]; rfl
        have h56_57 :
            Jvm.runJvmRes hlBridgeHooks (f + 15) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 56, stack := [.i32 idx, .ext .intOffsetList],
                locals := Jvm.setLocal (Jvm.setLocal locs 11 (.i32 idx)) 12 (.i32 0),
                jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks (f + 14) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 57, stack := [.ext (.boxedOffset p)],
                locals := Jvm.setLocal (Jvm.setLocal locs 11 (.i32 idx)) 12 (.i32 0),
                jvmHeap := jh0, heap := hp } := by
          rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_list_get_step_empty 56 idx _ jh0 hp hidxLt)]
        have h57_60 :
            Jvm.runJvmRes hlBridgeHooks (f + 14) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 57, stack := [.ext (.boxedOffset p)],
                locals := Jvm.setLocal (Jvm.setLocal locs 11 (.i32 idx)) 12 (.i32 0),
                jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks (f + 11) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 60, stack := [], locals := locs59, jvmHeap := jh0, heap := hp } := rfl
        have h60_71 :
            Jvm.runJvmRes hlBridgeHooks (f + 11) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 60, stack := [], locals := locs59, jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
              { pc := 71, stack := [.i32 x, .i32 l], locals := locs69, jvmHeap := jh0, heap := hp } := by
          have hl5_59 : locs59 5 = .ext (.intRect l t r b) := by simp [locs59, Jvm.setLocal, h5]
          rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl5_59)]
          have h61_63 :
              Jvm.runJvmRes hlBridgeHooks (f + 10) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 61, stack := [.ext (.intRect l t r b)], locals := locs59, jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks (f + 8) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 63, stack := [], locals := Jvm.setLocal locs59 11 (.i32 l), jvmHeap := jh0, heap := hp } := rfl
          rw [h61_63]
          rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload (v := .ext (.intRect l t r b)) (by simp [Jvm.setLocal, hl5_59]))]
          rfl
        rw [h50_56, h56_57, h57_60, h60_71]
      cases hXin : (!x.toBitVec.slt l.toBitVec && x.toBitVec.slt r.toBitVec)
      · have hXout : ∀ (f : Nat),
            Jvm.runJvmRes hlBridgeHooks (f + 4) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 71, stack := [.i32 x, .i32 l], locals := locs69, jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks
              (if x.toBitVec.slt l.toBitVec then f + 3 else f)
              MacroCell_jbKt_yieldLeafNode_prog
              { pc := 151, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } := by
          intro f
          rw [Jvm.runJvmRes]
          dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
          cases hxlt : x.toBitVec.slt l.toBitVec
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hxrF : x.toBitVec.slt r.toBitVec = false := by
              rw [hxlt] at hXin; simpa using hXin
            change Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 72, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } = _
            have h72_74 :
                Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 72, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } =
                Jvm.runJvmRes hlBridgeHooks (f + 1) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 74, stack := [.i32 r, .i32 x], locals := locs69, jvmHeap := jh0, heap := hp } := rfl
            rw [h72_74, Jvm.runJvmRes]
            dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
            have hsleXr : r.toBitVec.sle x.toBitVec = true := by
              rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at hxrF
              simp only [decide_eq_false_iff_not] at hxrF
              exact decide_eq_true (by omega)
            rw [hsleXr]; rfl
          · simp only [↓reduceIte]
        let remFuel := 95 * k + 10 + (extra + 55)
        obtain ⟨endSt, hrun, hy⟩ := yieldLeafNode_loop k (by omega)
          (extra + 55 + (if x.toBitVec.slt l.toBitVec then 3 else 0))
          sId leaf off l t r b
          (Jvm.setLocal locs69 8 (.i32 (UInt32.ofNat (64 - k)))) fields hp hsusp
          (by simp [locs69, locs59, Jvm.setLocal, h0]) (by simp [locs69, locs59, Jvm.setLocal, h1])
          (by simp [locs69, locs59, Jvm.setLocal, h3]) (by simp [locs69, locs59, Jvm.setLocal, h5])
          rfl (by simp [locs69, locs59, Jvm.setLocal, h15]) (by simp [locs69, locs59, Jvm.setLocal, h16])
        refine ⟨endSt, ?_, ?_⟩
        · rw [show 95 * (k + 1) + 10 + extra = (remFuel + 28) + 12 by omega, hPre49]
          rw [hl_runRes_ifeq_nonzero (by rfl) rfl hcmpNz]
          rw [show remFuel + 27 = (remFuel + 6) + 21 by omega, h50_71]
          rw [show remFuel + 6 = (remFuel + 2) + 4 by omega, hXout]
          have hf151 : (if x.toBitVec.slt l.toBitVec then remFuel + 2 + 3 else remFuel + 2) =
              95 * k + 10 + (extra + 55 + (if x.toBitVec.slt l.toBitVec then 3 else 0)) + 2 := by
            dsimp only [remFuel]; cases x.toBitVec.slt l.toBitVec <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          rw [hf151, hJump151 _ locs69 fields hp (by simp [locs69, locs59, Jvm.setLocal, h8, idx])]
          exact hrun
        · rw [hy]; simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · have hxnl : x.toBitVec.slt l.toBitVec = false := by
          cases h1' : x.toBitVec.slt l.toBitVec <;> simp_all
        have hxr : x.toBitVec.slt r.toBitVec = true := by
          cases h2' : x.toBitVec.slt r.toBitVec <;> simp_all
        have hXinStep : ∀ (f : Nat),
            Jvm.runJvmRes hlBridgeHooks (f + 5) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 71, stack := [.i32 x, .i32 l], locals := locs69, jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
              { pc := 76, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } := by
          intro f
          rw [Jvm.runJvmRes]
          dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
          rw [hxnl]; simp only [Bool.false_eq_true, ↓reduceIte]
          change Jvm.runJvmRes hlBridgeHooks (f + 4) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 72, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } = _
          have h72_74 :
              Jvm.runJvmRes hlBridgeHooks (f + 4) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 72, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 74, stack := [.i32 r, .i32 x], locals := locs69, jvmHeap := jh0, heap := hp } := rfl
          rw [h72_74, Jvm.runJvmRes]
          dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
          have hsleXr : r.toBitVec.sle x.toBitVec = false := by
            rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at hxr
            simp only [decide_eq_true_eq] at hxr
            exact decide_eq_false (by omega)
          rw [hsleXr]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        let locs90 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs69 11 (.i32 t)) 12 (.i32 b)) 13 (.i32 y)
        have h76_87 : ∀ (f : Nat),
            Jvm.runJvmRes hlBridgeHooks (f + 11) MacroCell_jbKt_yieldLeafNode_prog
              { pc := 76, stack := [], locals := locs69, jvmHeap := jh0, heap := hp } =
            Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
              { pc := 87, stack := [.i32 y, .i32 t], locals := locs90, jvmHeap := jh0, heap := hp } := by
          intro f
          have hl5_69 : locs69 5 = .ext (.intRect l t r b) := by simp [locs69, locs59, Jvm.setLocal, h5]
          have hl9_69 : locs69 9 = .i64 p := by simp [locs69, locs59, Jvm.setLocal]
          rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl5_69)]
          have h77_79 :
              Jvm.runJvmRes hlBridgeHooks (f + 10) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 77, stack := [.ext (.intRect l t r b)], locals := locs69, jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks (f + 8) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 79, stack := [], locals := Jvm.setLocal locs69 11 (.i32 t), jvmHeap := jh0, heap := hp } := rfl
          rw [h77_79]
          rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload (v := .ext (.intRect l t r b)) (by simp [Jvm.setLocal, hl5_69]))]
          have h80_82 :
              Jvm.runJvmRes hlBridgeHooks (f + 7) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 80, stack := [.ext (.intRect l t r b)],
                  locals := Jvm.setLocal locs69 11 (.i32 t), jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks (f + 5) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 82, stack := [],
                  locals := Jvm.setLocal (Jvm.setLocal locs69 11 (.i32 t)) 12 (.i32 b),
                  jvmHeap := jh0, heap := hp } := rfl
          rw [h80_82]
          rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_lload (v := .i64 p) (by simp [Jvm.setLocal, hl9_69]))]
          rfl
        cases hYin : (!y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec)
        · have hYout : ∀ (f : Nat),
              Jvm.runJvmRes hlBridgeHooks (f + 4) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 87, stack := [.i32 y, .i32 t], locals := locs90, jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks
                (if y.toBitVec.slt t.toBitVec then f + 3 else f)
                MacroCell_jbKt_yieldLeafNode_prog
                { pc := 151, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } := by
            intro f
            rw [Jvm.runJvmRes]
            dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
            cases hylt : y.toBitVec.slt t.toBitVec
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hybF : y.toBitVec.slt b.toBitVec = false := by
                rw [hylt] at hYin; simpa using hYin
              change Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 88, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } = _
              have h88_90 :
                  Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
                    { pc := 88, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } =
                  Jvm.runJvmRes hlBridgeHooks (f + 1) MacroCell_jbKt_yieldLeafNode_prog
                    { pc := 90, stack := [.i32 b, .i32 y], locals := locs90, jvmHeap := jh0, heap := hp } := rfl
              rw [h88_90, Jvm.runJvmRes]
              dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
              have hsleYb : b.toBitVec.sle y.toBitVec = true := by
                rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at hybF
                simp only [decide_eq_false_iff_not] at hybF
                exact decide_eq_true (by omega)
              rw [hsleYb]; rfl
            · simp only [↓reduceIte]
          let remFuel := 95 * k + 10 + (extra + 39)
          obtain ⟨endSt, hrun, hy⟩ := yieldLeafNode_loop k (by omega)
            (extra + 39 + (if y.toBitVec.slt t.toBitVec then 3 else 0))
            sId leaf off l t r b
            (Jvm.setLocal locs90 8 (.i32 (UInt32.ofNat (64 - k)))) fields hp hsusp
            (by simp [locs90, locs69, locs59, Jvm.setLocal, h0]) (by simp [locs90, locs69, locs59, Jvm.setLocal, h1])
            (by simp [locs90, locs69, locs59, Jvm.setLocal, h3]) (by simp [locs90, locs69, locs59, Jvm.setLocal, h5])
            rfl (by simp [locs90, locs69, locs59, Jvm.setLocal, h15]) (by simp [locs90, locs69, locs59, Jvm.setLocal, h16])
          refine ⟨endSt, ?_, ?_⟩
          · rw [show 95 * (k + 1) + 10 + extra = (remFuel + 44) + 12 by omega, hPre49]
            rw [hl_runRes_ifeq_nonzero (by rfl) rfl hcmpNz]
            rw [show remFuel + 43 = (remFuel + 22) + 21 by omega, h50_71]
            rw [show remFuel + 22 = (remFuel + 17) + 5 by omega, hXinStep]
            rw [show remFuel + 17 = (remFuel + 6) + 11 by omega, h76_87]
            rw [show remFuel + 6 = (remFuel + 2) + 4 by omega, hYout]
            have hf151 : (if y.toBitVec.slt t.toBitVec then remFuel + 2 + 3 else remFuel + 2) =
                95 * k + 10 + (extra + 39 + (if y.toBitVec.slt t.toBitVec then 3 else 0)) + 2 := by
              dsimp only [remFuel]; cases y.toBitVec.slt t.toBitVec <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
            rw [hf151, hJump151 _ locs90 fields hp (by simp [locs90, locs69, locs59, Jvm.setLocal, h8, idx])]
            exact hrun
          · rw [hy]
            have hconjF : (true && !y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec) = false := by
              rw [Bool.true_and, hYin]
            have hcondF : ((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0 &&
                (true && !y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec)) = false := by
              rw [hconjF, Bool.and_false]
            change yieldLeafNodeFrom leaf off l t r b hp.yielded k =
              yieldLeafNodeFrom leaf off l t r b
                (if ((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0 &&
                    (true && !y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec)) = true
                 then hp.yielded ++ [addIntOffset off p] else hp.yielded) k
            rw [hcondF]; rfl
        · have hynt : y.toBitVec.slt t.toBitVec = false := by
            cases h1' : y.toBitVec.slt t.toBitVec <;> simp_all
          have hyb : y.toBitVec.slt b.toBitVec = true := by
            cases h2' : y.toBitVec.slt b.toBitVec <;> simp_all
          have hYinStep : ∀ (f : Nat),
              Jvm.runJvmRes hlBridgeHooks (f + 5) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 87, stack := [.i32 y, .i32 t], locals := locs90, jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
                { pc := 92, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } := by
            intro f
            rw [Jvm.runJvmRes]
            dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
            rw [hynt]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Jvm.runJvmRes hlBridgeHooks (f + 4) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 88, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } = _
            have h88_90 :
                Jvm.runJvmRes hlBridgeHooks (f + 4) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 88, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } =
                Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 90, stack := [.i32 b, .i32 y], locals := locs90, jvmHeap := jh0, heap := hp } := rfl
            rw [h88_90, Jvm.runJvmRes]
            dsimp only [MacroCell_jbKt_yieldLeafNode_prog, Jvm.stepInstr,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
            have hsleYb : b.toBitVec.sle y.toBitVec = false := by
              rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at hyb
              simp only [decide_eq_true_eq] at hyb
              exact decide_eq_false (by omega)
            rw [hsleYb]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          let fields' : List (String × HLVal) :=
            ("label", .i32 1) ::
            (("J$2", .i64 p) ::
              (("I$0", .i32 idx) ::
                (("J$1", .i64 off) ::
                  (("J$0", .i64 leaf) ::
                    (("L$1", .ext (.intRect l t r b)) ::
                      (("L$0", .ext (.seqScope sId)) ::
                        fields.filter (·.1 != "L$0")).filter (·.1 != "L$1")).filter (·.1 != "J$0")).filter
                      (·.1 != "J$1")).filter (·.1 != "I$0")).filter (·.1 != "J$2")).filter (·.1 != "label")
          let hp' : HLBridgeHeap := { hp with yielded := hp.yielded ++ [addIntOffset off p] }
          have h92_151 : ∀ (f : Nat),
              Jvm.runJvmRes hlBridgeHooks (f + 32) MacroCell_jbKt_yieldLeafNode_prog
                { pc := 92, stack := [], locals := locs90, jvmHeap := jh0, heap := hp } =
              Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
                { pc := 151, stack := [], locals := locs90,
                  jvmHeap := ⟨#[.instance hlYieldCls fields'], []⟩, heap := hp' } := by
            intro f
            have hl0_90 : locs90 0 = .ext (.seqScope sId) := by simp [locs90, locs69, locs59, Jvm.setLocal, h0]
            have hl1_90 : locs90 1 = .i64 leaf := by simp [locs90, locs69, locs59, Jvm.setLocal, h1]
            have hl3_90 : locs90 3 = .i64 off := by simp [locs90, locs69, locs59, Jvm.setLocal, h3]
            have hl5_90 : locs90 5 = .ext (.intRect l t r b) := by simp [locs90, locs69, locs59, Jvm.setLocal, h5]
            have hl8_90 : locs90 8 = .i32 idx := by simp [locs90, locs69, locs59, Jvm.setLocal, h8, idx]
            have hl9_90 : locs90 9 = .i64 p := by simp [locs90, locs69, locs59, Jvm.setLocal]
            have hl15_90 : locs90 15 = .heapRef 0 := by simp [locs90, locs69, locs59, Jvm.setLocal, h15]
            have hl16_90 : locs90 16 = .ext .suspended := by simp [locs90, locs69, locs59, Jvm.setLocal, h16]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl0_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_lload hl3_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_lload hl9_90)]
            have h95_97 :
                Jvm.runJvmRes hlBridgeHooks (f + 29) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 95, stack := [.i64 p, .i64 off, .ext (.seqScope sId)],
                    locals := locs90, jvmHeap := jh0, heap := hp } =
                Jvm.runJvmRes hlBridgeHooks (f + 27) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 97, stack := [.ext (.boxedOffset (addIntOffset off p)), .ext (.seqScope sId)],
                    locals := locs90, jvmHeap := jh0, heap := hp } := rfl
            rw [h95_97]
            have hpf : ∀ (pc : Nat) (fld dsc : String) (v : HLVal) (stk : List HLVal) (fs : List (String × HLVal)),
                Jvm.narrowForFieldDesc dsc v = v →
                Jvm.stepInstr hlBridgeHooks (.putfield hlYieldCls fld dsc)
                  ⟨pc, v :: .heapRef 0 :: stk, locs90, ⟨#[.instance hlYieldCls fs], []⟩, hp⟩ =
                Sum.inl (some ⟨pc + 1, stk, locs90,
                  ⟨#[.instance hlYieldCls ((fld, v) :: fs.filter (·.1 != fld))], []⟩, hp⟩) := by
              intro pc fld dsc v stk fs hn
              have h0 : Jvm.stepInstr hlBridgeHooks (.putfield hlYieldCls fld dsc)
                  ⟨pc, v :: .heapRef 0 :: stk, locs90, ⟨#[.instance hlYieldCls fs], []⟩, hp⟩ =
                Sum.inl (some ⟨pc + 1, stk, locs90,
                  ⟨#[.instance hlYieldCls ((fld, Jvm.narrowForFieldDesc dsc v) :: fs.filter (·.1 != fld))], []⟩, hp⟩) := rfl
              rw [h0, hn]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl0_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hpf _ _ _ _ _ _ rfl)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl5_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hpf _ _ _ _ _ _ rfl)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_lload hl1_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hpf _ _ _ _ _ _ rfl)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_lload hl3_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hpf _ _ _ _ _ _ rfl)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_iload hl8_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hpf _ _ _ _ _ _ rfl)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_lload hl9_90)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hpf _ _ _ _ _ _ rfl)]
            rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl15_90)]
            have h117_121 :
                Jvm.runJvmRes hlBridgeHooks (f + 7) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 117,
                    stack := [.heapRef 0, .heapRef 0, .ext (.boxedOffset (addIntOffset off p)), .ext (.seqScope sId)],
                    locals := locs90,
                    jvmHeap := ⟨#[.instance hlYieldCls
                      (("J$2", .i64 p) ::
                        (("I$0", .i32 idx) ::
                          (("J$1", .i64 off) ::
                            (("J$0", .i64 leaf) ::
                              (("L$1", .ext (.intRect l t r b)) ::
                                (("L$0", .ext (.seqScope sId)) ::
                                  fields.filter (·.1 != "L$0")).filter (·.1 != "L$1")).filter (·.1 != "J$0")).filter
                                (·.1 != "J$1")).filter (·.1 != "I$0")).filter (·.1 != "J$2"))], []⟩,
                    heap := hp } =
                Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
                  { pc := 121,
                    stack := [.ext .unitObj, .ext .unitObj],
                    locals := locs90,
                    jvmHeap := ⟨#[.instance hlYieldCls fields'], []⟩,
                    heap := hp' } := by
              cases hp with
              | mk _ _ _ _ _ _ _ _ _ _ _ susp =>
                cases hsusp
                rfl
            exact h117_121.trans (by
              rw [hl_runRes_nonbranch_step (by rfl) rfl (hl_step_aload hl16_90)]
              rfl)
          let remFuel := 95 * k + 10 + (extra + 6)
          obtain ⟨endSt, hrun, hy⟩ := yieldLeafNode_loop k (by omega) (extra + 6) sId leaf off l t r b
            (Jvm.setLocal locs90 8 (.i32 (UInt32.ofNat (64 - k)))) fields' hp' hsusp
            (by simp [locs90, locs69, locs59, Jvm.setLocal, h0]) (by simp [locs90, locs69, locs59, Jvm.setLocal, h1])
            (by simp [locs90, locs69, locs59, Jvm.setLocal, h3]) (by simp [locs90, locs69, locs59, Jvm.setLocal, h5])
            rfl (by simp [locs90, locs69, locs59, Jvm.setLocal, h15]) (by simp [locs90, locs69, locs59, Jvm.setLocal, h16])
          refine ⟨endSt, ?_, ?_⟩
          · rw [show 95 * (k + 1) + 10 + extra = (remFuel + 77) + 12 by omega, hPre49]
            rw [hl_runRes_ifeq_nonzero (by rfl) rfl hcmpNz]
            rw [show remFuel + 76 = (remFuel + 55) + 21 by omega, h50_71]
            rw [show remFuel + 55 = (remFuel + 50) + 5 by omega, hXinStep]
            rw [show remFuel + 50 = (remFuel + 39) + 11 by omega, h76_87]
            rw [show remFuel + 39 = (remFuel + 34) + 5 by omega, hYinStep]
            rw [show remFuel + 34 = (remFuel + 2) + 32 by omega, h92_151]
            rw [hJump151 _ locs90 fields' hp' (by simp [locs90, locs69, locs59, Jvm.setLocal, h8, idx])]
            exact hrun
          · rw [hy]
            have hcondT : ((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0 &&
                (true && !y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec)) = true := by
              rw [hbitTrue, hynt, hyb]; rfl
            change yieldLeafNodeFrom leaf off l t r b (hp.yielded ++ [addIntOffset off p]) k =
              yieldLeafNodeFrom leaf off l t r b
                (if ((leaf &&& ((1 : UInt64) <<< idx.toUInt64)) != 0 &&
                    (true && !y.toBitVec.slt t.toBitVec && y.toBitVec.slt b.toBitVec)) = true
                 then hp.yielded ++ [addIntOffset off p] else hp.yielded) k
            rw [hcondT]; rfl

theorem macroCell_yieldLeafNode_equiv (sId cId : Nat) (leaf off : UInt64) (l t r b : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks (95 * 64 + 10 + 30) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
          (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = yieldLeafNodeSpec leaf off l t r b := by
  have hinit : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 22) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
          (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]) =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 37, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
              (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]).locals
            15 (.heapRef 0)) 14 (.ext .unitObj)) 16 (.ext .suspended)) 7 (.i32 0)) 8 (.i32 0),
          jvmHeap := ⟨#[.instance hlYieldCls [("label", .i32 0), ("result", .ext .unitObj), ("cont", .ext (.cont cId))]], []⟩,
          heap := {} } := fun _ => rfl
  rw [show 95 * 64 + 10 + 30 = (95 * 64 + 10 + 8) + 22 by omega, hinit]
  exact yieldLeafNode_loop 64 (by omega) 8 sId leaf off l t r b _ _ {} rfl rfl rfl rfl rfl rfl rfl rfl

/-- When `SequenceScope.yield` returns `COROUTINE_SUSPENDED` (`suspendOnYield = true`) on a live
in-window bit, `yieldLeafNode` spills `label = 1` and all coroutine state fields (`L$0`, `L$1`,
`J$0`, `J$1`, `I$0`, `J$2`) into the `MacroCell_jbKt$yieldLeafNode$1` continuation object, records
the yielded cell, and returns `COROUTINE_SUSPENDED`. -/
theorem macroCell_yieldLeafNode_suspends_equiv (sId cId : Nat) (leaf off : UInt64) (l t r b : UInt32)
    (hbit : (leaf &&& 1) ≠ 0)
    (hxl : ((0 : UInt32).toBitVec.slt l.toBitVec) = false)
    (hxr : ((0 : UInt32).toBitVec.slt r.toBitVec) = true)
    (hyt : ((0 : UInt32).toBitVec.slt t.toBitVec) = false)
    (hyb : ((0 : UInt32).toBitVec.slt b.toBitVec) = true) :
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 160 MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
          (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))] { suspendOnYield := true }) =
        some (.ext .suspended, endSt) ∧
      endSt.heap.yielded = [addIntOffset off 0] ∧
      hlGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      hlGetField? endSt.jvmHeap 0 "L$0" = some (.ext (.seqScope sId)) ∧
      hlGetField? endSt.jvmHeap 0 "L$1" = some (.ext (.intRect l t r b)) ∧
      hlGetField? endSt.jvmHeap 0 "J$0" = some (.i64 leaf) ∧
      hlGetField? endSt.jvmHeap 0 "J$1" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap 0 "I$0" = some (.i32 0) ∧
      hlGetField? endSt.jvmHeap 0 "J$2" = some (.i64 0) := by
  have hbitEqF : ((leaf &&& 1) == 0) = false := beq_false_of_ne hbit
  let cmpRes : UInt32 :=
    if (leaf &&& 1) == 0 then 0 else if (leaf &&& 1).toBitVec.slt 0#64 then 4294967295 else 1
  have hcmpNz : hlBridgeHooks.isZero? (.i32 cmpRes) = some false := by
    change some (cmpRes == 0) = some false
    simp only [cmpRes, hbitEqF, Bool.false_eq_true, ↓reduceIte]
    split <;> decide
  have hpre49 : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 34) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
          (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))] { suspendOnYield := true }) =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 49, stack := [.i32 cmpRes],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
              (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]).locals
            15 (.heapRef 0)) 14 (.ext .unitObj)) 16 (.ext .suspended)) 7 (.i32 0)) 8 (.i32 0),
          jvmHeap := ⟨#[.instance hlYieldCls [("label", .i32 0), ("result", .ext .unitObj), ("cont", .ext (.cont cId))]], []⟩,
          heap := { suspendOnYield := true } } := fun _ => rfl
  let locs49 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
      (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]).locals
    15 (.heapRef 0)) 14 (.ext .unitObj)) 16 (.ext .suspended)) 7 (.i32 0)) 8 (.i32 0)
  let jh0 : Jvm.JvmHeap HLBridgeExt :=
    ⟨#[.instance hlYieldCls [("label", .i32 0), ("result", .ext .unitObj), ("cont", .ext (.cont cId))]], []⟩
  have h50_71 : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 21) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 50, stack := [], locals := locs49, jvmHeap := jh0, heap := { suspendOnYield := true } } =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 71, stack := [.i32 0, .i32 l],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs49
            11 (.i32 0)) 12 (.i32 0)) 9 (.i64 0)) 11 (.i32 l)) 12 (.i32 r)) 13 (.i32 0),
          jvmHeap := jh0, heap := { suspendOnYield := true } } := fun _ => rfl
  let locs71 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs49
    11 (.i32 0)) 12 (.i32 0)) 9 (.i64 0)) 11 (.i32 l)) 12 (.i32 r)) 13 (.i32 0)
  have h71_74 : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 71, stack := [.i32 0, .i32 l], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } } =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 74, stack := [.i32 r, .i32 0], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } } := by
    intro f
    have hstep71 : Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 71, stack := [.i32 0, .i32 l], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } } =
        (if (0 : UInt32).toBitVec.slt l.toBitVec = true then
          Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 151, stack := [], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } }
         else
          Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 72, stack := [], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } }) := rfl
    rw [hstep71, hxl]; rfl
  have h74_87 : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 13) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 74, stack := [.i32 r, .i32 0], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } } =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 87, stack := [.i32 0, .i32 t],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs71
            11 (.i32 t)) 12 (.i32 b)) 13 (.i32 0),
          jvmHeap := jh0, heap := { suspendOnYield := true } } := by
    intro f
    have hsle : r.toBitVec.sle (0 : UInt32).toBitVec = false := by
      rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at hxr; simp only [decide_eq_true_eq] at hxr
      exact decide_eq_false (by omega)
    have hstep74 : Jvm.runJvmRes hlBridgeHooks (f + 13) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 74, stack := [.i32 r, .i32 0], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } } =
        (if r.toBitVec.sle (0 : UInt32).toBitVec = true then
          Jvm.runJvmRes hlBridgeHooks (f + 12) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 151, stack := [], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } }
         else
          Jvm.runJvmRes hlBridgeHooks (f + 12) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 75, stack := [], locals := locs71, jvmHeap := jh0, heap := { suspendOnYield := true } }) := rfl
    rw [hstep74, hsle]; rfl
  let locs87 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs71 11 (.i32 t)) 12 (.i32 b)) 13 (.i32 0)
  have h87_90 : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 87, stack := [.i32 0, .i32 t], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } } =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 90, stack := [.i32 b, .i32 0], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } } := by
    intro f
    have hstep87 : Jvm.runJvmRes hlBridgeHooks (f + 3) MacroCell_jbKt_yieldLeafNode_prog
        { pc := 87, stack := [.i32 0, .i32 t], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } } =
        (if (0 : UInt32).toBitVec.slt t.toBitVec = true then
          Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 151, stack := [], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } }
         else
          Jvm.runJvmRes hlBridgeHooks (f + 2) MacroCell_jbKt_yieldLeafNode_prog
            { pc := 88, stack := [], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } }) := rfl
    rw [hstep87, hyt]; rfl
  have h90_end :
      ∃ endSt,
        Jvm.runJvmRes hlBridgeHooks 85 MacroCell_jbKt_yieldLeafNode_prog
          { pc := 90, stack := [.i32 b, .i32 0], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } } =
          some (.ext .suspended, endSt) ∧
        endSt.heap.yielded = [addIntOffset off 0] ∧
        hlGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
        hlGetField? endSt.jvmHeap 0 "L$0" = some (.ext (.seqScope sId)) ∧
        hlGetField? endSt.jvmHeap 0 "L$1" = some (.ext (.intRect l t r b)) ∧
        hlGetField? endSt.jvmHeap 0 "J$0" = some (.i64 leaf) ∧
        hlGetField? endSt.jvmHeap 0 "J$1" = some (.i64 off) ∧
        hlGetField? endSt.jvmHeap 0 "I$0" = some (.i32 0) ∧
        hlGetField? endSt.jvmHeap 0 "J$2" = some (.i64 0) := by
    have hsle : b.toBitVec.sle (0 : UInt32).toBitVec = false := by
      rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at hyb; simp only [decide_eq_true_eq] at hyb
      exact decide_eq_false (by omega)
    have hstep90 : Jvm.runJvmRes hlBridgeHooks 85 MacroCell_jbKt_yieldLeafNode_prog
        { pc := 90, stack := [.i32 b, .i32 0], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } } =
        (if b.toBitVec.sle (0 : UInt32).toBitVec = true then
          Jvm.runJvmRes hlBridgeHooks 84 MacroCell_jbKt_yieldLeafNode_prog
            { pc := 151, stack := [], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } }
         else
          Jvm.runJvmRes hlBridgeHooks 84 MacroCell_jbKt_yieldLeafNode_prog
            { pc := 91, stack := [], locals := locs87, jvmHeap := jh0, heap := { suspendOnYield := true } }) := rfl
    rw [hstep90, hsle]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hrun, hy, hl, hl0, hl1, hj0, hj1, hi0, hj2⟩ := h90_end
  refine ⟨endSt, ?_, hy, hl, hl0, hl1, hj0, hj1, hi0, hj2⟩
  rw [show (160 : Nat) = 126 + 34 by omega, hpre49]
  rw [show (126 : Nat) = 125 + 1 by omega, hl_runRes_ifeq_nonzero (by rfl) rfl hcmpNz]
  rw [show (125 : Nat) = 104 + 21 by omega, h50_71]
  rw [show (104 : Nat) = 101 + 3 by omega, h71_74]
  rw [show (101 : Nat) = 88 + 13 by omega, h74_87]
  rw [show (88 : Nat) = 85 + 3 by omega, h87_90]
  exact hrun

/-- Resuming a suspended `MacroCell_jbKt$yieldLeafNode$1` continuation at `label = 1`
(with `Int.MIN_VALUE` bit set as passed by `invokeSuspend`) restores all spilled locals
(`L$0`, `L$1`, `J$0`, `J$1`, `I$0`, `J$2`), checks `ResultKt.throwOnFailure`, increments the loop
index `idx`, and runs the remaining `63 - idx.toNat` Morton-order iterations to completion. -/
theorem macroCell_yieldLeafNode_resume_equiv (sId : Nat) (leaf off savedP : UInt64)
    (l t r b idx : UInt32) (hidx : idx.toNat < 64) (prevYielded : List UInt64) :
    let contFields : List (String × HLVal) := [
      ("label", .i32 2147483649),
      ("result", .ext .unitObj),
      ("L$0", .ext (.seqScope sId)),
      ("L$1", .ext (.intRect l t r b)),
      ("J$0", .i64 leaf),
      ("J$1", .i64 off),
      ("I$0", .i32 idx),
      ("J$2", .i64 savedP)
    ]
    let jh : Jvm.JvmHeap HLBridgeExt := ⟨#[.instance hlYieldCls contFields], []⟩
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks (95 * (63 - idx.toNat) + 10 + 60) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(6, .heapRef 0)] { yielded := prevYielded } jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = yieldLeafNodeFrom leaf off l t r b prevYielded (63 - idx.toNat) := by
  dsimp only
  let contFields : List (String × HLVal) := [
    ("label", .i32 2147483649),
    ("result", .ext .unitObj),
    ("L$0", .ext (.seqScope sId)),
    ("L$1", .ext (.intRect l t r b)),
    ("J$0", .i64 leaf),
    ("J$1", .i64 off),
    ("I$0", .i32 idx),
    ("J$2", .i64 savedP)
  ]
  let jh : Jvm.JvmHeap HLBridgeExt := ⟨#[.instance hlYieldCls contFields], []⟩
  have hinc : idx + 1 = UInt32.ofNat (64 - (63 - idx.toNat)) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hlt : idx.toNat < 64 := hidx
    change (idx.toNat + 1) % 4294967296 = (64 - (63 - idx.toNat)) % 4294967296
    omega
  have hresume : ∀ f,
      Jvm.runJvmRes hlBridgeHooks (f + 54) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(6, .heapRef 0)] { yielded := prevYielded } jh) =
      Jvm.runJvmRes hlBridgeHooks f MacroCell_jbKt_yieldLeafNode_prog
        { pc := 37, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (initHLState [(6, .heapRef 0)]).locals
              15 (.heapRef 0)) 14 (.ext .unitObj)) 16 (.ext .suspended)) 7 (.i32 0))
              9 (.i64 savedP)) 8 (.i32 idx)) 3 (.i64 off)) 1 (.i64 leaf))
              5 (.ext (.intRect l t r b))) 0 (.ext (.seqScope sId))) 8 (.i32 (idx + 1)),
          jvmHeap := ⟨#[.instance hlYieldCls
            (("label", .i32 1) :: contFields.filter (·.1 != "label"))], []⟩,
          heap := { yielded := prevYielded } } := fun _ => rfl
  rw [show 95 * (63 - idx.toNat) + 10 + 60 = (95 * (63 - idx.toNat) + 10 + 6) + 54 by omega, hresume]
  exact yieldLeafNode_loop (63 - idx.toNat) (by omega) 6 sId leaf off l t r b _ _
    { yielded := prevYielded } rfl rfl rfl rfl rfl (by simp [Jvm.setLocal, hinc]) rfl rfl

/-- `yieldLeafNode` propagates `Result$Failure` via `ResultKt.throwOnFailure` (trapping `none`)
at both `label = 0` and `label = 1`, and throws `IllegalStateException` on any invalid label. -/
theorem macroCell_yieldLeafNode_throwOnFailure_and_invalidLabel_equiv
    (sId : Nat) (leaf off savedP : UInt64) (l t r b idx : UInt32) :
    let jh0 : Jvm.JvmHeap HLBridgeExt :=
      ⟨#[.instance hlYieldCls [("label", .i32 2147483648), ("result", .ext .resultFailure)]], []⟩
    let jh1 : Jvm.JvmHeap HLBridgeExt :=
      ⟨#[.instance hlYieldCls [
        ("label", .i32 2147483649), ("result", .ext .resultFailure),
        ("L$0", .ext (.seqScope sId)), ("L$1", .ext (.intRect l t r b)),
        ("J$0", .i64 leaf), ("J$1", .i64 off), ("I$0", .i32 idx), ("J$2", .i64 savedP)]], []⟩
    let jhBad : Jvm.JvmHeap HLBridgeExt :=
      ⟨#[.instance hlYieldCls [("label", .i32 2147483650), ("result", .ext .unitObj)]], []⟩
    Jvm.runJvmRes hlBridgeHooks 60 MacroCell_jbKt_yieldLeafNode_prog (initHLState [(6, .heapRef 0)] {} jh0) = none ∧
    Jvm.runJvmRes hlBridgeHooks 60 MacroCell_jbKt_yieldLeafNode_prog (initHLState [(6, .heapRef 0)] {} jh1) = none ∧
    Jvm.runJvmRes hlBridgeHooks 60 MacroCell_jbKt_yieldLeafNode_prog (initHLState [(6, .heapRef 0)] {} jhBad) = none :=
  ⟨rfl, rfl, rfl⟩

theorem macroCell_yieldLeafNode_zero_equiv (sId cId : Nat) (off : UInt64) (l t r b : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks (95 * 64 + 10 + 30) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope sId)), (1, .i64 0), (3, .i64 off),
          (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = [] := by
  obtain ⟨endSt, hrun, hy⟩ := macroCell_yieldLeafNode_equiv sId cId 0 off l t r b
  refine ⟨endSt, hrun, ?_⟩
  rw [hy]; exact yieldLeafNodeFrom_zero off l t r b [] 64

theorem macroCell_yieldLeafNode_nonZero_equiv :
    let leaf := ((1 : UInt64) <<< 0) ||| ((1 : UInt64) <<< 13) ||| ((1 : UInt64) <<< 63)
    let off := packIntOffset 10 20
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks (95 * 64 + 10 + 30) MacroCell_jbKt_yieldLeafNode_prog
        (initHLState [(0, .ext (.seqScope 0)), (1, .i64 leaf), (3, .i64 off),
          (5, .ext (.intRect 0 0 8 7)), (6, .ext (.cont 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = [packIntOffset 10 20, packIntOffset 13 22] := by
  dsimp only
  obtain ⟨endSt, hrun, hy⟩ := macroCell_yieldLeafNode_equiv 0 0
    (((1 : UInt64) <<< 0) ||| ((1 : UInt64) <<< 13) ||| ((1 : UInt64) <<< 63))
    (packIntOffset 10 20) 0 0 8 7
  exact ⟨endSt, hrun, hy.trans rfl⟩

set_option maxHeartbeats 1500000 in
theorem macroCell_yieldLeafNode_forInline_zero_equiv :
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 1800 MacroCell_jbKt_yieldLeafNode_wTtEPe8__forInline_prog
        (initHLState [(0, .ext (.seqScope 0)), (1, .i64 0), (3, .i64 0),
          (5, .ext (.intRect 0 0 8 8)), (6, .ext (.cont 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = [] :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl rfl, rfl⟩

set_option maxHeartbeats 1800000 in
theorem macroCell_yieldLeafNode_forInline_nonZero_equiv :
    let leaf := ((1 : UInt64) <<< 0) ||| ((1 : UInt64) <<< 13) ||| ((1 : UInt64) <<< 63)
    let off := packIntOffset 10 20
    ∃ endSt,
      Jvm.runJvmRes hlBridgeHooks 2200 MacroCell_jbKt_yieldLeafNode_wTtEPe8__forInline_prog
        (initHLState [(0, .ext (.seqScope 0)), (1, .i64 leaf), (3, .i64 off),
          (5, .ext (.intRect 0 0 8 7)), (6, .ext (.cont 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yielded = [packIntOffset 10 20, packIntOffset 13 22] :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl rfl, rfl⟩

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

/-- Pure Morton-indexed specification of `MacroCell.jb.kt`'s `LeafNode.containsAll(targets)`. -/
def leafContainsAllSpec (leaf : UInt64) : List UInt64 → Bool
  | [] => true
  | p :: rest =>
    let x := unpackIntOffsetX p
    let y := unpackIntOffsetY p
    let mask : UInt64 := (1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex x.toNat y.toNat)
    if (leaf &&& mask) != 0 then leafContainsAllSpec leaf rest else false

private theorem u32_lt8_slt_bounds (v : UInt32) (hv : v.toNat < 8) :
    v.toBitVec.slt (0 : UInt32).toBitVec = false ∧ (8 : UInt32).toBitVec.sle v.toBitVec = false := by
  have hvInt : v.toBitVec.toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : 2 * v.toBitVec.toNat < 2 ^ 32 := by
      change 2 * v.toNat < 4294967296; omega
    split
    · rfl
    · omega
  constructor
  · rw [BitVec.slt_eq_decide]
    have h0 : ((0 : UInt32).toBitVec).toInt = 0 := rfl
    rw [h0, hvInt]; exact decide_eq_false (by omega)
  · rw [BitVec.sle_eq_decide]
    have h8 : ((8 : UInt32).toBitVec).toInt = 8 := rfl
    rw [h8, hvInt]; exact decide_eq_false (by omega)

private theorem hl_mask_get_step (pc : Nat) (x y : UInt32) (hx : x.toNat < 8) (hy : y.toNat < 8)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) :
    Jvm.stepInstr hlBridgeHooks (.invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J")
      ({ pc := pc, stack := [.i32 (y * 8 + x), .ext .maskArr],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      .inl (some ({ pc := pc + 1,
                    stack := [.i64 ((1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex x.toNat y.toNat))],
                    locals := locs, jvmHeap := jh, heap := hp } : HLState)) := by
  have hidx : (y * 8 + x).toNat = y.toNat * 8 + x.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_mul]
    have h8 : (8 : UInt32).toNat = 8 := rfl
    rw [h8]; omega
  have hlt : (y * 8 + x).toNat < 64 := by omega
  have hmod : (y * 8 + x).toNat % 8 = x.toNat := by rw [hidx]; omega
  have hdiv : (y * 8 + x).toNat / 8 = y.toNat := by rw [hidx]; omega
  have h0 : Jvm.stepInstr hlBridgeHooks (.invokestatic "kotlin/ULongArray" "get-s-VKNKU" "([JI)J")
      ({ pc := pc, stack := [.i32 (y * 8 + x), .ext .maskArr],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      hlBridgeHooks.stepInvokeStatic
        ({ pc := pc, stack := [.i32 (y * 8 + x), .ext .maskArr],
           locals := locs, jvmHeap := jh, heap := hp } : HLState)
        "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" := rfl
  rw [h0]; unfold hlBridgeHooks
  apply mkSimpleHooks_stepInvokeStatic_some
    (args := [.ext HLBridgeExt.maskArr, .i32 (y * 8 + x)])
    (rest := [])
    (ret := .i64 ((1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex x.toNat y.toNat)))
  · rfl
  · change hlMaskGetStep jh hp (y * 8 + x) = _
    unfold hlMaskGetStep
    simp only [hlt, hmod, hdiv, ↓reduceIte]

private theorem hl_iter_hasNext_step (pc : Nat) (id : Nat) (xs : List HLVal)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap)
    (hiter : hlGetIter hp id = xs) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
      ({ pc := pc, stack := [.ext (.iterRef id)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      .inl (some ({ pc := pc + 1,
                    stack := [.i32 (if xs.isEmpty then 0 else 1)],
                    locals := locs, jvmHeap := jh, heap := hp } : HLState)) := by
  have h0 : Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
      ({ pc := pc, stack := [.ext (.iterRef id)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      hlBridgeHooks.stepInvokeInterface
        ({ pc := pc, stack := [.ext (.iterRef id)],
           locals := locs, jvmHeap := jh, heap := hp } : HLState)
        "java/util/Iterator" "hasNext" "()Z" := rfl
  rw [h0]; unfold hlBridgeHooks
  apply mkSimpleHooks_stepInvokeInterface_some
    (args := [.ext (HLBridgeExt.iterRef id)])
    (rest := [])
    (ret := .i32 (if xs.isEmpty then 0 else 1))
  · rfl
  · change hlIterHasNextStep jh hp id = _
    unfold hlIterHasNextStep
    rw [hiter]

private theorem hl_iter_next_step (pc : Nat) (id : Nat) (x : HLVal) (rest : List HLVal)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap)
    (hiter : hlGetIter hp id = x :: rest) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
      ({ pc := pc, stack := [.ext (.iterRef id)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      .inl (some ({ pc := pc + 1,
                    stack := [x],
                    locals := locs, jvmHeap := jh, heap := hlSetIter hp id rest } : HLState)) := by
  have h0 : Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
      ({ pc := pc, stack := [.ext (.iterRef id)],
         locals := locs, jvmHeap := jh, heap := hp } : HLState) =
      hlBridgeHooks.stepInvokeInterface
        ({ pc := pc, stack := [.ext (.iterRef id)],
           locals := locs, jvmHeap := jh, heap := hp } : HLState)
        "java/util/Iterator" "next" "()Ljava/lang/Object;" := rfl
  rw [h0]; unfold hlBridgeHooks
  apply mkSimpleHooks_stepInvokeInterface_some
    (args := [.ext (HLBridgeExt.iterRef id)])
    (rest := [])
    (ret := x)
  · rfl
  · change hlIterNextStep jh hp id = _
    unfold hlIterNextStep
    rw [hiter]

private theorem leafContainsAll_loop :
    ∀ (targets : List UInt64) (extra : Nat) (leaf : UInt64)
      (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap),
      locs 0 = .i64 leaf →
      locs 4 = .ext (.iterRef 0) →
      hlGetIter hp 0 = targets.map (fun p => .ext (.boxedOffset p)) →
      (∀ p ∈ targets, (unpackIntOffsetX p).toNat < 8 ∧ (unpackIntOffsetY p).toNat < 8) →
      Jvm.runJvm hlBridgeHooks (60 * targets.length + 10 + extra) MacroCell_jbKt_containsAll_prog
        { pc := 5, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
      some (.i32 (if leafContainsAllSpec leaf targets then 1 else 0))
  | [], extra, _, locs, jh, hp, _, h4, hiter, _ => by
    dsimp only [List.length]
    have hf : 60 * 0 + 10 + extra = (extra + 5) + 5 := by omega
    rw [hf]
    rw [hl_run_nonbranch_step (by rfl) rfl (hl_step_aload h4)]
    rw [hl_run_nonbranch_step (by rfl) rfl (hl_iter_hasNext_step 6 0 [] locs jh hp hiter)]
    rw [Jvm.runJvm]; dsimp only [MacroCell_jbKt_containsAll_prog,
      List.getElem?_cons_zero, List.getElem?_cons_succ]; rw [hl_iteZero]
    rfl
  | p :: rest, extra, leaf, locs, jh, hp, h0, h4, hiter, hbounds => by
    have ⟨hx, hy⟩ := hbounds p (by simp)
    have hrestBounds : ∀ q ∈ rest, (unpackIntOffsetX q).toNat < 8 ∧ (unpackIntOffsetY q).toNat < 8 :=
      fun q hq => hbounds q (by simp [hq])
    let x := unpackIntOffsetX p
    let y := unpackIntOffsetY p
    have ⟨hxSlt0, hxSle8⟩ := u32_lt8_slt_bounds x hx
    have ⟨hySlt0, hySle8⟩ := u32_lt8_slt_bounds y hy
    let hp' := hlSetIter hp 0 (rest.map (fun q => .ext (.boxedOffset q)))
    let locs25' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal locs 5 (.i64 p)) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 x))
      11 (.i32 y)) 12 (.i32 0)
    have h5_25 : ∀ (f : Nat),
        Jvm.runJvm hlBridgeHooks (f + 20) MacroCell_jbKt_containsAll_prog
          { pc := 5, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_containsAll_prog
          { pc := 25, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } := by
      intro f
      rw [hl_run_nonbranch_step (by rfl) rfl (hl_step_aload h4)]
      rw [hl_run_nonbranch_step (by rfl) rfl (hl_iter_hasNext_step 6 0 _ locs jh hp hiter)]
      dsimp only [List.map, List.isEmpty, Bool.false_eq_true, ↓reduceIte]
      rw [hl_run_ifeq_nonzero (by rfl) rfl rfl]
      rw [hl_run_nonbranch_step (by rfl) rfl (hl_step_aload h4)]
      rw [hl_run_nonbranch_step (by rfl) rfl (hl_iter_next_step 9 0 _ _ locs jh hp hiter)]
      rfl
    have h25_53 : ∀ (f : Nat),
        Jvm.runJvm hlBridgeHooks (f + 20) MacroCell_jbKt_containsAll_prog
          { pc := 25, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_containsAll_prog
          { pc := 53, stack := [.i32 (y * 8 + x), .ext .maskArr], locals := locs25', jvmHeap := jh, heap := hp' } := by
      intro f
      have h25_27 :
          Jvm.runJvm hlBridgeHooks (f + 20) MacroCell_jbKt_containsAll_prog
            { pc := 25, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } =
          Jvm.runJvm hlBridgeHooks (f + 18) MacroCell_jbKt_containsAll_prog
            { pc := 27, stack := [.i32 x, .i32 0], locals := locs25', jvmHeap := jh, heap := hp' } := rfl
      rw [h25_27, Jvm.runJvm]
      dsimp only [MacroCell_jbKt_containsAll_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
      rw [hxSlt0]; simp only [Bool.false_eq_true, ↓reduceIte]
      change Jvm.runJvm hlBridgeHooks (f + 17) MacroCell_jbKt_containsAll_prog
          { pc := 28, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } = _
      have h28_30 :
          Jvm.runJvm hlBridgeHooks (f + 17) MacroCell_jbKt_containsAll_prog
            { pc := 28, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } =
          Jvm.runJvm hlBridgeHooks (f + 15) MacroCell_jbKt_containsAll_prog
            { pc := 30, stack := [.i32 8, .i32 x], locals := locs25', jvmHeap := jh, heap := hp' } := rfl
      rw [h28_30, Jvm.runJvm]
      dsimp only [MacroCell_jbKt_containsAll_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
      rw [hxSle8]; simp only [Bool.false_eq_true, ↓reduceIte]
      change Jvm.runJvm hlBridgeHooks (f + 14) MacroCell_jbKt_containsAll_prog
          { pc := 31, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } = _
      have h31_34 :
          Jvm.runJvm hlBridgeHooks (f + 14) MacroCell_jbKt_containsAll_prog
            { pc := 31, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } =
          Jvm.runJvm hlBridgeHooks (f + 11) MacroCell_jbKt_containsAll_prog
            { pc := 34, stack := [.i32 y, .i32 0], locals := locs25', jvmHeap := jh, heap := hp' } := rfl
      rw [h31_34, Jvm.runJvm]
      dsimp only [MacroCell_jbKt_containsAll_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
      rw [hySlt0]; simp only [Bool.false_eq_true, ↓reduceIte]
      change Jvm.runJvm hlBridgeHooks (f + 10) MacroCell_jbKt_containsAll_prog
          { pc := 35, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } = _
      have h35_37 :
          Jvm.runJvm hlBridgeHooks (f + 10) MacroCell_jbKt_containsAll_prog
            { pc := 35, stack := [], locals := locs25', jvmHeap := jh, heap := hp' } =
          Jvm.runJvm hlBridgeHooks (f + 8) MacroCell_jbKt_containsAll_prog
            { pc := 37, stack := [.i32 8, .i32 y], locals := locs25', jvmHeap := jh, heap := hp' } := rfl
      rw [h35_37, Jvm.runJvm]
      dsimp only [MacroCell_jbKt_containsAll_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
      rw [hySle8]; simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    let mask : UInt64 := (1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex x.toNat y.toNat)
    let masked : UInt64 := leaf &&& mask
    let cmpRes : UInt32 :=
      if masked == 0 then 0 else if masked.toBitVec.slt 0#64 then 4294967295 else 1
    let locs69 := Jvm.setLocal locs25' 7 (.i64 mask)
    have h53_62 : ∀ (f : Nat),
        Jvm.runJvm hlBridgeHooks (f + 9) MacroCell_jbKt_containsAll_prog
          { pc := 53, stack := [.i32 (y * 8 + x), .ext .maskArr], locals := locs25', jvmHeap := jh, heap := hp' } =
        Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_containsAll_prog
          { pc := 62, stack := [.i32 cmpRes], locals := locs69, jvmHeap := jh, heap := hp' } := by
      intro f
      rw [hl_run_nonbranch_step (by rfl) rfl (hl_mask_get_step 53 x y hx hy locs25' jh hp')]
      have h54_56 :
          Jvm.runJvm hlBridgeHooks (f + 8) MacroCell_jbKt_containsAll_prog
            { pc := 54, stack := [.i64 mask], locals := locs25', jvmHeap := jh, heap := hp' } =
          Jvm.runJvm hlBridgeHooks (f + 6) MacroCell_jbKt_containsAll_prog
            { pc := 56, stack := [], locals := locs69, jvmHeap := jh, heap := hp' } := rfl
      rw [h54_56]
      have hl0' : locs69 0 = .i64 leaf := by simp [locs69, locs25', Jvm.setLocal, h0]
      rw [hl_run_nonbranch_step (by rfl) rfl (hl_step_lload hl0')]
      rfl
    unfold leafContainsAllSpec
    have hFuel : 60 * (p :: rest).length + 10 + extra =
        (60 * rest.length + 10 + (extra + 10) + 1) + 49 := by
      simp [List.length]; omega
    rw [hFuel]
    rw [show 60 * rest.length + 10 + (extra + 10) + 1 + 49 =
          (60 * rest.length + 10 + (extra + 10) + 30) + 20 by omega, h5_25]
    rw [show 60 * rest.length + 10 + (extra + 10) + 30 =
          (60 * rest.length + 10 + (extra + 10) + 10) + 20 by omega, h25_53]
    rw [show 60 * rest.length + 10 + (extra + 10) + 10 =
          (60 * rest.length + 10 + (extra + 10) + 1) + 9 by omega, h53_62]
    by_cases hzero : masked == 0
    · have hbitFalse : ((leaf &&& mask) != 0) = false := by
        change (!(masked == 0)) = false; rw [hzero]; rfl
      have hspecFalse : (if ((leaf &&& mask) != 0) = true then leafContainsAllSpec leaf rest else false) = false := by
        rw [hbitFalse]; rfl
      change _ = some (Jvm.JvmVal.i32 (if (if ((leaf &&& mask) != 0) = true then leafContainsAllSpec leaf rest else false) = true then 1 else 0))
      rw [hspecFalse]
      have hcmp0 : cmpRes = 0 := by simp [cmpRes, hzero]
      rw [hcmp0, Jvm.runJvm]
      dsimp only [MacroCell_jbKt_containsAll_prog, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [hl_iteNonZero]
      have hz : hlBridgeHooks.isZero? (.i32 0) = some true := rfl
      rw [hz]; dsimp only
      have hf2 : 60 * rest.length + 10 + (extra + 10) = (60 * rest.length + 18 + extra) + 2 := by omega
      rw [hf2]; rfl
    · have hzeroF : (masked == 0) = false := Bool.eq_false_iff.mpr hzero
      have hbitTrue : ((leaf &&& mask) != 0) = true := by
        change (!(masked == 0)) = true; rw [hzeroF]; rfl
      have hspecTrue : (if ((leaf &&& mask) != 0) = true then leafContainsAllSpec leaf rest else false) =
          leafContainsAllSpec leaf rest := by
        rw [hbitTrue]; rfl
      change _ = some (Jvm.JvmVal.i32 (if (if ((leaf &&& mask) != 0) = true then leafContainsAllSpec leaf rest else false) = true then 1 else 0))
      rw [hspecTrue]
      have hcmpNz : hlBridgeHooks.isZero? (.i32 cmpRes) = some false := by
        dsimp only [cmpRes]; rw [hzeroF]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases masked.toBitVec.slt 0#64 <;> rfl
      rw [Jvm.runJvm]
      dsimp only [MacroCell_jbKt_containsAll_prog, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [hl_iteNonZero, hcmpNz]; dsimp only
      exact leafContainsAll_loop rest (extra + 10) leaf locs69 jh hp'
        (by simp [locs69, locs25', Jvm.setLocal, h0])
        (by simp [locs69, locs25', Jvm.setLocal, h4])
        (by simp [hp', hlGetIter, hlSetIter])
        hrestBounds

theorem macroCell_leafContainsAll_equiv (leaf : UInt64) (targets : List UInt64)
    (hbounds : ∀ p ∈ targets, (unpackIntOffsetX p).toNat < 8 ∧ (unpackIntOffsetY p).toNat < 8) :
    Jvm.runJvm hlBridgeHooks (60 * targets.length + 15) MacroCell_jbKt_containsAll_prog
      (initHLState [(0, .i64 leaf), (2, .ext (.offsetList targets))]) =
    some (.i32 (if leafContainsAllSpec leaf targets then 1 else 0)) := by
  have hinit : ∀ f,
      Jvm.runJvm hlBridgeHooks (f + 5) MacroCell_jbKt_containsAll_prog
        (initHLState [(0, .i64 leaf), (2, .ext (.offsetList targets))]) =
      Jvm.runJvm hlBridgeHooks f MacroCell_jbKt_containsAll_prog
        { pc := 5, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal
            (initHLState [(0, .i64 leaf), (2, .ext (.offsetList targets))]).locals
            3 (.i32 0)) 4 (.ext (.iterRef 0)),
          jvmHeap := {},
          heap := { iters := [(0, targets.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 } } :=
    fun _ => rfl
  rw [show 60 * targets.length + 15 = (60 * targets.length + 10 + 0) + 5 by omega, hinit]
  exact leafContainsAll_loop targets 0 leaf _ {} _ rfl rfl (by simp [hlGetIter]) hbounds

theorem macroCell_leafContainsAll_nil_equiv (leaf : UInt64) :
    Jvm.runJvm hlBridgeHooks 30 MacroCell_jbKt_containsAll_prog
      (initHLState [(0, .i64 leaf), (2, .ext (.offsetList []))]) =
    some (.i32 1) := rfl

theorem macroCell_leafContainsAll_single_equiv (leaf : UInt64) (x y : Nat) (hx : x < 8) (hy : y < 8) :
    let t := packIntOffset (UInt32.ofNat x) (UInt32.ofNat y)
    let mask : UInt64 := (1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex x y)
    Jvm.runJvm hlBridgeHooks 75 MacroCell_jbKt_containsAll_prog
      (initHLState [(0, .i64 leaf), (2, .ext (.offsetList [t]))]) =
    some (.i32 (if (leaf &&& mask) != 0 then 1 else 0)) := by
  dsimp only
  have hux : (unpackIntOffsetX (packIntOffset (UInt32.ofNat x) (UInt32.ofNat y))).toNat = x := by
    have hall : ∀ (a b : Fin 8),
        (unpackIntOffsetX (packIntOffset (UInt32.ofNat a.val) (UInt32.ofNat b.val))).toNat = a.val := by decide
    exact hall ⟨x, hx⟩ ⟨y, hy⟩
  have huy : (unpackIntOffsetY (packIntOffset (UInt32.ofNat x) (UInt32.ofNat y))).toNat = y := by
    have hall : ∀ (a b : Fin 8),
        (unpackIntOffsetY (packIntOffset (UInt32.ofNat a.val) (UInt32.ofNat b.val))).toNat = b.val := by decide
    exact hall ⟨x, hx⟩ ⟨y, hy⟩
  have hb : ∀ p ∈ [packIntOffset (UInt32.ofNat x) (UInt32.ofNat y)],
      (unpackIntOffsetX p).toNat < 8 ∧ (unpackIntOffsetY p).toNat < 8 := by
    intro p hp; simp at hp; subst hp; omega
  have h := macroCell_leafContainsAll_equiv leaf [packIntOffset (UInt32.ofNat x) (UInt32.ofNat y)] hb
  simp only [List.length_singleton, leafContainsAllSpec, hux, huy] at h
  cases hcond : ((leaf &&& ((1 : UInt64) <<< UInt64.ofNat (Algorithm.mortonIndex x y))) != 0)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  · simp only [hcond, ↓reduceIte] at h ⊢; exact h

theorem macroCell_containsAll_empty_targets_equiv (lv : UInt32) (sz : UInt64) (tag : Nat) :
    Jvm.runJvm hlBridgeHooks 12 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext (.macroCell lv sz tag)), (1, .ext (.offsetList []))]) =
    some (.i32 1) := rfl

set_option maxHeartbeats 1500000 in
theorem macroCell_containsAll_level4_nonEmpty_equiv :
    let cell := HLBridgeExt.level4
      ((1 : UInt64) <<< 0)   -- NW (0,0) -> Morton bit 0
      ((1 : UInt64) <<< 3)   -- NE (1,1) -> global (9,1), Morton bit 3
      ((1 : UInt64) <<< 12)  -- SW (2,2) -> global (2,10), Morton bit 12
      ((1 : UInt64) <<< 63)  -- SE (7,7) -> global (15,15), Morton bit 63
      4
    let allPresent := [packIntOffset 0 0, packIntOffset 9 1, packIntOffset 2 10, packIntOffset 15 15]
    let withMissing := [packIntOffset 0 0, packIntOffset 14 15]
    let outOfBounds := [packIntOffset 16 0]
    let tooMany := [packIntOffset 0 0, packIntOffset 9 1, packIntOffset 2 10, packIntOffset 15 15, packIntOffset 1 1]
    Jvm.runJvm hlBridgeHooks 2500 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext cell), (1, .ext (.offsetList allPresent))]) = some (.i32 1) ∧
    Jvm.runJvm hlBridgeHooks 2500 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext cell), (1, .ext (.offsetList withMissing))]) = some (.i32 0) ∧
    Jvm.runJvm hlBridgeHooks 400 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext cell), (1, .ext (.offsetList outOfBounds))]) = some (.i32 0) ∧
    Jvm.runJvm hlBridgeHooks 60 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext cell), (1, .ext (.offsetList tooMany))]) = some (.i32 0) :=
  ⟨ Jvm.runJvm_of_runJvmValFast0 hlBridgeHooks hl_iteZero hl_iteNonZero _ _ _ _ rfl rfl,
    Jvm.runJvm_of_runJvmValFast0 hlBridgeHooks hl_iteZero hl_iteNonZero _ _ _ _ rfl rfl,
    Jvm.runJvm_of_runJvmValFast0 hlBridgeHooks hl_iteZero hl_iteNonZero _ _ _ _ rfl rfl,
    Jvm.runJvm_of_runJvmValFast0 hlBridgeHooks hl_iteZero hl_iteNonZero _ _ _ _ rfl rfl ⟩


theorem hashLifeCellState_toHashLife_shortCircuit_equiv (off : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) :
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    Jvm.runJvm hlBridgeHooks 20 HashLifeCellStateKt_toHashLifeCellState_prog
      (initHLState [(0, .heapRef addr)] {} jh) =
    some (.heapRef addr) := rfl

set_option maxHeartbeats 800000 in
theorem hashLifeCellState_toHashLife_empty_equiv
    (minLevelFn : UInt32 → UInt32)
    (sizeFn : List UInt64 → UInt64 → UInt32 → UInt64)
    (tagFn : List UInt64 → UInt64 → UInt32 → Nat) :
    let hp : HLBridgeHeap := { minMacroLevel := minLevelFn, createNodeSize := sizeFn, createNodeTag := tagFn }
    let lv := minLevelFn 1
    let off := packIntOffset 0 0
    ∃ addr endSt,
      Jvm.runJvmRes hlBridgeHooks 250 HashLifeCellStateKt_toHashLifeCellState_prog
        (initHLState [(0, .ext (.cellState []))] hp {}) =
        some (.heapRef addr, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap addr "macroCell" =
        some (.ext (.macroCell lv (sizeFn [] off lv) (tagFn [] off lv))) :=
  ⟨4, _, rfl, rfl, rfl⟩

private def toHashLifeNonEmptyCells : List UInt64 :=
  [packIntOffset 5 4294967293, packIntOffset 4294967294 21, packIntOffset 1 4]

def toHashLifeIterX (l : Nat → HLVal) (p : UInt64) : Nat → HLVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l
    8 (.ext (.boxedOffset p))) 9 (.i64 p)) 17 (.heapRef 0)) 11 (.i32 0)

def toHashLifeIterY (l : Nat → HLVal) (p : UInt64) : Nat → HLVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l
    9 (.ext (.boxedOffset p))) 10 (.i64 p)) 17 (.heapRef 2)) 12 (.i32 0)

private def toHashLifeLoc52 : Nat → HLVal :=
  let s0 := (initHLState [(0, .ext (.cellState toHashLifeNonEmptyCells))]).locals
  let loc30 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal s0
    2 (.ext (.offsetSet toHashLifeNonEmptyCells))) 3 (.i32 0))
    4 (.ext (.offsetSet toHashLifeNonEmptyCells))) 5 (.heapRef 0)) 6 (.i32 0)) 7 (.ext (.iterRef 0))
  toHashLifeIterX (toHashLifeIterX (toHashLifeIterX loc30
    (packIntOffset 5 4294967293)) (packIntOffset 4294967294 21)) (packIntOffset 1 4)

private def toHashLifeLoc99 : Nat → HLVal :=
  let loc77 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal toHashLifeLoc52 1 (.heapRef 0))
    3 (.ext (.offsetSet toHashLifeNonEmptyCells))) 4 (.i32 0))
    5 (.ext (.offsetSet toHashLifeNonEmptyCells))) 6 (.heapRef 2)) 7 (.i32 0)) 8 (.ext (.iterRef 1))
  toHashLifeIterY (toHashLifeIterY (toHashLifeIterY loc77
    (packIntOffset 5 4294967293)) (packIntOffset 4294967294 21)) (packIntOffset 1 4)

private def toHashLifeJh52 : Jvm.JvmHeap HLBridgeExt :=
  { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                 .objArray "java/lang/Object" #[.boxedInt 5, .boxedInt 4294967294, .boxedInt 1]] }

private def toHashLifeJh99 : Jvm.JvmHeap HLBridgeExt :=
  { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                 .objArray "java/lang/Object" #[.boxedInt 5, .boxedInt 4294967294, .boxedInt 1],
                 .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                 .objArray "java/lang/Object" #[.boxedInt 4294967293, .boxedInt 21, .boxedInt 4]] }

private theorem toHashLife_nonEmpty_xLoop (hp : HLBridgeHeap)
    (hIt : hp.iters = []) (hNext : hp.nextIterId = 0) :
    ∀ g, Jvm.runJvmRes hlBridgeHooks (g + 96) HashLifeCellStateKt_toHashLifeCellState_prog
        (initHLState [(0, .ext (.cellState toHashLifeNonEmptyCells))] hp {}) =
      Jvm.runJvmRes hlBridgeHooks g HashLifeCellStateKt_toHashLifeCellState_prog
        { pc := 52, stack := [], locals := toHashLifeLoc52, jvmHeap := toHashLifeJh52,
          heap := { hp with iters := [(0, [])], nextIterId := 1 } } := by
  cases hp with | mk iters lists nextIterId nextListId yielded expandTag withCellTag createNodeTag createNodeSize containsAllFn minMacroLevel suspendOnYield =>
  dsimp only at hIt hNext; subst hIt; subst hNext
  let hp : HLBridgeHeap :=
    { iters := [], lists := lists, nextIterId := 0, nextListId := nextListId, yielded := yielded,
      expandTag := expandTag, withCellTag := withCellTag, createNodeTag := createNodeTag,
      createNodeSize := createNodeSize, containsAllFn := containsAllFn, minMacroLevel := minMacroLevel,
      suspendOnYield := suspendOnYield }
  let p0 := packIntOffset 5 4294967293
  let p1 := packIntOffset 4294967294 21
  let p2 := packIntOffset 1 4
  let s0 := (initHLState [(0, .ext (.cellState toHashLifeNonEmptyCells))] hp {}).locals
  let loc30 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal s0
    2 (.ext (.offsetSet toHashLifeNonEmptyCells))) 3 (.i32 0))
    4 (.ext (.offsetSet toHashLifeNonEmptyCells))) 5 (.heapRef 0)) 6 (.i32 0)) 7 (.ext (.iterRef 0))
  let mkSt (pc : Nat) (l : Nat → HLVal) (xs : Array HLVal) (rem : List HLVal) : HLState :=
    { pc := pc, stack := [], locals := l,
      jvmHeap := { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                                .objArray "java/lang/Object" xs] },
      heap := { hp with iters := [(0, rem)], nextIterId := 1 } }
  let x0 := unpackIntOffsetX p0
  let x1 := unpackIntOffsetX p1
  let x2 := unpackIntOffsetX p2
  let st30 := mkSt 30 loc30 #[] [.ext (.boxedOffset p0), .ext (.boxedOffset p1), .ext (.boxedOffset p2)]
  let st30_1 := mkSt 30 (toHashLifeIterX loc30 p0) #[.boxedInt x0] [.ext (.boxedOffset p1), .ext (.boxedOffset p2)]
  let st30_2 := mkSt 30 (toHashLifeIterX (toHashLifeIterX loc30 p0) p1) #[.boxedInt x0, .boxedInt x1] [.ext (.boxedOffset p2)]
  let st30_3 := mkSt 30 toHashLifeLoc52 #[.boxedInt x0, .boxedInt x1, .boxedInt x2] []
  let st52 := mkSt 52 toHashLifeLoc52 #[.boxedInt x0, .boxedInt x1, .boxedInt x2] []
  have hx0 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 27) HashLifeCellStateKt_toHashLifeCellState_prog
      (initHLState [(0, .ext (.cellState toHashLifeNonEmptyCells))] hp {}) =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st30 := fun _ => rfl
  have hx1 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 22) HashLifeCellStateKt_toHashLifeCellState_prog st30 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st30_1 := fun _ => rfl
  have hx2 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 22) HashLifeCellStateKt_toHashLifeCellState_prog st30_1 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st30_2 := fun _ => rfl
  have hx3 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 22) HashLifeCellStateKt_toHashLifeCellState_prog st30_2 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st30_3 := fun _ => rfl
  have hx4 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 3) HashLifeCellStateKt_toHashLifeCellState_prog st30_3 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st52 := fun _ => rfl
  have hst52 : st52 =
      { pc := 52, stack := [], locals := toHashLifeLoc52, jvmHeap := toHashLifeJh52,
        heap := { hp with iters := [(0, [])], nextIterId := 1 } } := by
    dsimp only [st52, mkSt, toHashLifeJh52, x0, x1, x2, p0, p1, p2]
    rw [unpackIntOffsetX_pack, unpackIntOffsetX_pack, unpackIntOffsetX_pack]
  intro g
  rw [show g + 96 = ((((g + 3) + 22) + 22) + 22) + 27 by omega, hx0, hx1, hx2, hx3, hx4, hst52]

private theorem toHashLife_nonEmpty_yLoop (hp : HLBridgeHeap) :
    ∀ g, Jvm.runJvmRes hlBridgeHooks (g + 94) HashLifeCellStateKt_toHashLifeCellState_prog
        { pc := 52, stack := [], locals := toHashLifeLoc52, jvmHeap := toHashLifeJh52,
          heap := { hp with iters := [(0, [])], nextIterId := 1 } } =
      Jvm.runJvmRes hlBridgeHooks g HashLifeCellStateKt_toHashLifeCellState_prog
        { pc := 99, stack := [], locals := toHashLifeLoc99, jvmHeap := toHashLifeJh99,
          heap := { hp with iters := [(1, []), (0, [])], nextIterId := 2 } } := by
  let p0 := packIntOffset 5 4294967293
  let p1 := packIntOffset 4294967294 21
  let p2 := packIntOffset 1 4
  let loc77 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal toHashLifeLoc52 1 (.heapRef 0))
    3 (.ext (.offsetSet toHashLifeNonEmptyCells))) 4 (.i32 0))
    5 (.ext (.offsetSet toHashLifeNonEmptyCells))) 6 (.heapRef 2)) 7 (.i32 0)) 8 (.ext (.iterRef 1))
  let mkSt (pc : Nat) (l : Nat → HLVal) (ys : Array HLVal) (rem : List HLVal) : HLState :=
    { pc := pc, stack := [], locals := l,
      jvmHeap := { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                                .objArray "java/lang/Object" #[.boxedInt 5, .boxedInt 4294967294, .boxedInt 1],
                                .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                                .objArray "java/lang/Object" ys] },
      heap := { hp with iters := [(1, rem), (0, [])], nextIterId := 2 } }
  let y0 := unpackIntOffsetY p0
  let y1 := unpackIntOffsetY p1
  let y2 := unpackIntOffsetY p2
  let st52 : HLState :=
    { pc := 52, stack := [], locals := toHashLifeLoc52, jvmHeap := toHashLifeJh52,
      heap := { hp with iters := [(0, [])], nextIterId := 1 } }
  let st77 := mkSt 77 loc77 #[] [.ext (.boxedOffset p0), .ext (.boxedOffset p1), .ext (.boxedOffset p2)]
  let st77_1 := mkSt 77 (toHashLifeIterY loc77 p0) #[.boxedInt y0] [.ext (.boxedOffset p1), .ext (.boxedOffset p2)]
  let st77_2 := mkSt 77 (toHashLifeIterY (toHashLifeIterY loc77 p0) p1) #[.boxedInt y0, .boxedInt y1] [.ext (.boxedOffset p2)]
  let st77_3 := mkSt 77 toHashLifeLoc99 #[.boxedInt y0, .boxedInt y1, .boxedInt y2] []
  let st99 := mkSt 99 toHashLifeLoc99 #[.boxedInt y0, .boxedInt y1, .boxedInt y2] []
  have hy0 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 25) HashLifeCellStateKt_toHashLifeCellState_prog st52 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st77 := fun _ => rfl
  have hy1 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 22) HashLifeCellStateKt_toHashLifeCellState_prog st77 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st77_1 := fun _ => rfl
  have hy2 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 22) HashLifeCellStateKt_toHashLifeCellState_prog st77_1 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st77_2 := fun _ => rfl
  have hy3 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 22) HashLifeCellStateKt_toHashLifeCellState_prog st77_2 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st77_3 := fun _ => rfl
  have hy4 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 3) HashLifeCellStateKt_toHashLifeCellState_prog st77_3 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog st99 := fun _ => rfl
  have hst99 : st99 =
      { pc := 99, stack := [], locals := toHashLifeLoc99, jvmHeap := toHashLifeJh99,
        heap := { hp with iters := [(1, []), (0, [])], nextIterId := 2 } } := by
    dsimp only [st99, mkSt, toHashLifeJh99, y0, y1, y2, p0, p1, p2]
    rw [unpackIntOffsetY_pack, unpackIntOffsetY_pack, unpackIntOffsetY_pack]
  intro g
  rw [show g + 94 = ((((g + 3) + 22) + 22) + 22) + 25 by omega, hy0, hy1, hy2, hy3, hy4, hst99]

private def toHashLifeLoc147 : Nat → HLVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal toHashLifeLoc99
    2 (.heapRef 2)) 3 (.i32 4294967294)) 4 (.i32 5)) 5 (.i32 4294967293)) 6 (.i32 21)

private def toHashLifeLoc186 (lv : UInt32) (off : UInt64) : Nat → HLVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal toHashLifeLoc147 7 (.i32 25)) 8 (.i32 lv))
    11 (.i32 4294967294)) 12 (.i32 4294967293)) 13 (.i32 0)) 14 (.i32 4294967294))
    15 (.i32 4294967293)) 16 (.i32 0)) 9 (.i64 off)

private theorem toHashLife_nonEmpty_bounds (hp : HLBridgeHeap) :
    let hp99 := { hp with iters := [(1, []), (0, [])], nextIterId := 2 }
    ∀ g, Jvm.runJvmRes hlBridgeHooks (g + 79) HashLifeCellStateKt_toHashLifeCellState_prog
        { pc := 99, stack := [], locals := toHashLifeLoc99, jvmHeap := toHashLifeJh99, heap := hp99 } =
      Jvm.runJvmRes hlBridgeHooks g HashLifeCellStateKt_toHashLifeCellState_prog
        { pc := 186, stack := [],
          locals := toHashLifeLoc186 (hp.minMacroLevel 25) (packIntOffset 4294967294 4294967293),
          jvmHeap := toHashLifeJh99, heap := hp99 } := by
  dsimp only
  let hp99 := { hp with iters := [(1, []), (0, [])], nextIterId := 2 }
  let st99 : HLState := { pc := 99, stack := [], locals := toHashLifeLoc99, jvmHeap := toHashLifeJh99, heap := hp99 }
  let loc103 := Jvm.setLocal toHashLifeLoc99 2 (.heapRef 2)
  let loc114 := Jvm.setLocal loc103 3 (.i32 4294967294)
  let loc125 := Jvm.setLocal loc114 4 (.i32 5)
  let loc136 := Jvm.setLocal loc125 5 (.i32 4294967293)
  have h103 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 4) HashLifeCellStateKt_toHashLifeCellState_prog st99 =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 103, locals := loc103 } := fun _ => rfl
  have h114 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 9) HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 103, locals := loc103 } =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 114, locals := loc114 } := fun _ => rfl
  have h125 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 9) HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 114, locals := loc114 } =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 125, locals := loc125 } := fun _ => rfl
  have h136 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 9) HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 125, locals := loc125 } =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 136, locals := loc136 } := fun _ => rfl
  have h147 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 9) HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 136, locals := loc136 } =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 147, locals := toHashLifeLoc147 } := fun _ => rfl
  let rawOff : UInt64 :=
    (UInt64.ofBitVec ((4294967294 : UInt32).toBitVec.signExtend 64) <<< 32) |||
    (UInt64.ofBitVec ((4294967293 : UInt32).toBitVec.signExtend 64) &&& 4294967295)
  have hrawOff : rawOff = packIntOffset 4294967294 4294967293 := by
    dsimp only [rawOff, packIntOffset]
    rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]
  have h186 : ∀ f, Jvm.runJvmRes hlBridgeHooks (f + 39) HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 147, locals := toHashLifeLoc147 } =
      Jvm.runJvmRes hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog
        { st99 with pc := 186, locals := toHashLifeLoc186 (hp.minMacroLevel 25) rawOff } := fun _ => rfl
  intro g
  rw [show g + 79 = (((((g + 39) + 9) + 9) + 9) + 9) + 4 by omega,
      h103, h114, h125, h136, h147, h186, hrawOff]

theorem hashLifeCellState_toHashLife_nonEmpty_equiv
    (minLevelFn : UInt32 → UInt32)
    (sizeFn : List UInt64 → UInt64 → UInt32 → UInt64)
    (tagFn : List UInt64 → UInt64 → UInt32 → Nat) :
    -- Cells at (5, -3), (-2, 21), (1, 4):
    -- minX = -2 (0xFFFFFFFE), maxX = 5  => spanX = 5 + 1 - (-2) = 8
    -- minY = -3 (0xFFFFFFFD), maxY = 21 => spanY = 21 + 1 - (-3) = 25
    -- span = max(8, 25) = 25; offset = (-2, -3).
    let neg2 : UInt32 := 4294967294
    let neg3 : UInt32 := 4294967293
    let cells := [packIntOffset 5 neg3, packIntOffset neg2 21, packIntOffset 1 4]
    let hp : HLBridgeHeap := { minMacroLevel := minLevelFn, createNodeSize := sizeFn, createNodeTag := tagFn }
    let lv := minLevelFn 25
    let off := packIntOffset neg2 neg3
    ∃ addr endSt,
      Jvm.runJvmRes hlBridgeHooks 600 HashLifeCellStateKt_toHashLifeCellState_prog
        (initHLState [(0, .ext (.cellState cells))] hp {}) =
        some (.heapRef addr, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap addr "macroCell" =
        some (.ext (.macroCell lv (sizeFn cells off lv) (tagFn cells off lv))) := by
  dsimp only
  let hp : HLBridgeHeap := { minMacroLevel := minLevelFn, createNodeSize := sizeFn, createNodeTag := tagFn }
  let lv := minLevelFn 25
  let off := packIntOffset 4294967294 4294967293
  let mc := HLBridgeExt.macroCell lv (sizeFn toHashLifeNonEmptyCells off lv) (tagFn toHashLifeNonEmptyCells off lv)
  let hp99 := { hp with iters := [(1, []), (0, [])], nextIterId := 2 }
  let endSt : HLState :=
    { pc := 197, stack := [.heapRef 4],
      locals := Jvm.setLocal (toHashLifeLoc186 lv off) 11 (.ext mc),
      jvmHeap := { objects := toHashLifeJh99.objects.push (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext mc)]) },
      heap := hp99 }
  have h197 : Jvm.runJvmRes hlBridgeHooks 331 HashLifeCellStateKt_toHashLifeCellState_prog
        { pc := 186, stack := [], locals := toHashLifeLoc186 lv off, jvmHeap := toHashLifeJh99, heap := hp99 } =
      some (.heapRef 4, endSt) := rfl
  refine ⟨4, endSt, ?_, rfl, rfl⟩
  change Jvm.runJvmRes hlBridgeHooks (((331 + 79) + 94) + 96) HashLifeCellStateKt_toHashLifeCellState_prog
    (initHLState [(0, .ext (.cellState toHashLifeNonEmptyCells))] hp {}) = _
  rw [toHashLife_nonEmpty_xLoop hp rfl rfl, toHashLife_nonEmpty_yLoop hp, toHashLife_nonEmpty_bounds hp, h197]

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
        some (.ext (.macroCell (lv + 2) sz (hp.expandTag tag))) := by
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

theorem hashLifeCellState_withCell_expandOnce_equiv
    (sz : UInt64) (tag : Nat) (isAlive : Bool) (hp : HLBridgeHeap) :
    -- Initial box: [10, 26) x [20, 36) (level 4).
    -- Target (0, 5) has rel (-10, -15) < 0, triggering 1 expandCentered to
    -- offset (-14, -4), level 6 (size 64, box [-14, 50) x [-4, 60)), rel (14, 9).
    let off0 := packIntOffset 10 20
    let target := packIntOffset 0 5
    let off1 := hashLifeExpandOffset off0 4
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off0), ("macroCell", .ext (.macroCell 4 sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 200 HashLifeCellState_withCell_prog
        (initHLState [(0, .heapRef addr), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 off1) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell 6 sz (hp.withCellTag (hp.expandTag tag) 14 9 isAlive))) := by
  cases isAlive <;>
    exact ⟨2, _, Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl rfl, rfl, rfl⟩

theorem hashLifeCellState_withCell_expandTwice_equiv
    (sz : UInt64) (tag : Nat) (isAlive : Bool) (hp : HLBridgeHeap) :
    -- Initial box: [10, 26) x [20, 36) (level 4).
    -- Target (60, 25) is outside [10, 26) and outside [-14, 50) (level 6),
    -- triggering 2 expandCentered iterations to offset (-110, -100), level 8 (size 256), rel (170, 125).
    let off0 := packIntOffset 10 20
    let target := packIntOffset 60 25
    let off2 := hashLifeExpandOffset (hashLifeExpandOffset off0 4) 6
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off0), ("macroCell", .ext (.macroCell 4 sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 300 HashLifeCellState_withCell_prog
        (initHLState [(0, .heapRef addr), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 off2) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell 8 sz (hp.withCellTag (hp.expandTag (hp.expandTag tag)) 170 125 isAlive))) := by
  cases isAlive <;>
    exact ⟨3, _, Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl rfl, rfl, rfl⟩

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
      (initHLState [(0, .heapRef addr)] {} jh) =
      some (.str ("HashLifeCellState(" ++ formatOffsetSet cells ++ ")")) := rfl

theorem hashLifeCellState_clinit_equiv :
    Jvm.runJvm hlBridgeHooks 5 HashLifeCellState_clinit_prog (initHLState []) = some .unit := rfl

end Algorithm.KotlinJvmVerification
