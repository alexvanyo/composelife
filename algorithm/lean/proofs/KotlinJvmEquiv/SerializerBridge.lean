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
import models.SerializerBridgeModel
import theorems.SerializerBridgeModelTheorems
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 8000

/-- Structured model of `PlaintextWarning` values returned by `f_Algorithm_deserializePlaintext`. -/
inductive PlaintextWarningVal where
  | blankLine (lineIndex : UInt32)
  | shortLine (lineIndex : UInt32)
  | unexpectedChar (codePoint lineIndex columnIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `Life106Status` values returned by `f_Algorithm_deserializeLife106`. -/
inductive Life106StatusVal where
  | ok
  | emptyFile
  | invalidHeader (line : String)
  | invalidLine (line : String) (lineIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `Life105Warning` values returned by `f_Algorithm_deserializeLife105`. -/
inductive Life105WarningVal where
  | emptyFile
  | unexpectedInput (line : String) (lineIndex columnIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `Life105Status` values returned by `f_Algorithm_deserializeLife105`. -/
inductive Life105StatusVal where
  | ok
  | invalidHeader (line : String)
  | ruleNotSupported
  | unexpectedInput (line : String) (lineIndex columnIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `RLEWarning` values returned by `f_Algorithm_deserializeRLE`. -/
inductive RLEWarningVal where
  | emptyFile
  | duplicateOffset (x y : UInt32)
  | unexpectedChar (codePoint lineIndex columnIndex : UInt32)
  | unexpectedInput (input : String) (lineIndex columnIndex : UInt32)
  | charAfterEnd (codePoint lineIndex columnIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `RLEStatus` values returned by `f_Algorithm_deserializeRLE`. -/
inductive RLEStatusVal where
  | ok
  | emptyFile
  | invalidHeader (line : String)
  | ruleNotSupported
  | unexpectedInput (input : String) (lineIndex columnIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `MacrocellWarning` values returned by `f_Algorithm_deserializeMacrocell`. -/
inductive MacrocellWarningVal where
  | emptyFile
  | blankLine (lineIndex : UInt32)
  | unexpectedInput (input : String) (lineIndex columnIndex : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `MacrocellStatus` values returned by `f_Algorithm_deserializeMacrocell`. -/
inductive MacrocellStatusVal where
  | ok
  | emptyFile
  | invalidHeader (line : String)
  | unexpectedInput (line : String) (lineIndex : UInt32)
  | unexpectedNodeId (lineIndex rangeStart rangeEnd : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Structured model of `MacroCell` nodes (`Level4Node` and `CellNode`). -/
inductive MacroCellVal where
  | level4 (id : Nat)
  | cellNode (id : Nat) (nw ne sw se : MacroCellVal)
  deriving DecidableEq, Repr, Inhabited

def MacroCellVal.nodeId : MacroCellVal → Nat
  | .level4 id => id
  | .cellNode id _ _ _ _ => id

/-- Structured model of `ParameterizedString` messages created by serializer bridges. -/
inductive ParamMsgVal where
  | emptyFile
  | ruleNotSupported
  | blankLine (lineIndex : UInt32)
  | shortLine (lineIndex : UInt32)
  | unexpectedChar (ch lineIndex colIndex : UInt32)
  | unexpectedInput (input : String) (lineIndex colIndex : UInt32)
  | unexpectedHeader (line : String)
  | duplicateTopLeft (packedOffset : UInt64)
  | unexpectedNodeId (lineIndex rangeStart rangeEnd : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Result structures for the 5 Lean deserializers. -/
structure PlaintextResultVal where
  warnings : List PlaintextWarningVal := []
  cells : List UInt64 := []
  deriving DecidableEq, Repr, Inhabited

structure Life106ResultVal where
  status : Life106StatusVal := .ok
  cells : List UInt64 := []
  deriving DecidableEq, Repr, Inhabited

structure Life105ResultVal where
  warnings : List Life105WarningVal := []
  status : Life105StatusVal := .ok
  cells : List UInt64 := []
  deriving DecidableEq, Repr, Inhabited

structure RLEResultVal where
  warnings : List RLEWarningVal := []
  status : RLEStatusVal := .ok
  cells : List UInt64 := []
  deriving DecidableEq, Repr, Inhabited

structure MacrocellResultVal where
  warnings : List MacrocellWarningVal := []
  status : MacrocellStatusVal := .ok
  macroCell : MacroCellVal := .level4 0
  deriving DecidableEq, Repr, Inhabited

/-- Parameterized environment supplying all 10 Lean serializer/deserializer functions and
`CellState.toHashLifeCellState` so hooks never ignore inputs or hardcode empty results. -/
structure SerBridgeEnv where
  deserializePlaintext : List String → PlaintextResultVal := fun _ => {}
  serializePlaintextCells : List UInt64 → List String := fun _ => []
  deserializeLife106 : List String → Life106ResultVal := fun _ => {}
  serializeLife106 : List UInt64 → List String := fun _ => []
  deserializeLife105 : List String → Life105ResultVal := fun _ => {}
  serializeLife105 : List UInt64 → List String := fun _ => []
  deserializeRLE : List String → RLEResultVal := fun _ => {}
  serializeRLECells : List UInt64 → List String := fun _ => []
  deserializeMacrocell : List String → MacrocellResultVal := fun _ => {}
  serializeMacrocellDag : List MacroCellVal → List UInt32 → List String := fun _ _ => []
  toHashLifeMacroCell : List UInt64 → MacroCellVal := fun _ => .level4 0
  deriving Inhabited

/-- Pure model of `RunLengthEncodedCellStateSerializer.mapRLEWarning` (partial on lone UTF-16 surrogates). -/
def mapRLEWarningModel? : RLEWarningVal → Option ParamMsgVal
  | .emptyFile => some .emptyFile
  | .duplicateOffset x y => some (.duplicateTopLeft (packIntOffset x y))
  | .unexpectedChar cp li ci => some (.unexpectedChar (codePointToCharModel cp) li ci)
  | .unexpectedInput inp li ci => some (.unexpectedInput inp li ci)
  | .charAfterEnd cp li ci =>
    (Jvm.utf16UnitToChar? (codePointToCharModel cp)).map fun ch =>
      .unexpectedInput
        ("IndexedValue(index=" ++ Nat.repr (ci - 1).toNat ++ ", value=" ++ String.singleton ch ++ ")")
        li ci

/-- Pure model of `MacrocellCellStateSerializer.mapMacrocellWarning`. -/
def mapMacrocellWarningModel : MacrocellWarningVal → ParamMsgVal
  | .emptyFile => .emptyFile
  | .blankLine li => .blankLine li
  | .unexpectedInput inp li ci => .unexpectedInput inp li ci

/-- Extension values for Fixed-Format CellState Serializer bridges and `MacrocellDag`. -/
inductive SerBridgeExt where
  | cellState (cells : List UInt64)
  | offsetSet (cells : List UInt64)
  | boxedOffset (packed : UInt64)
  | lineSeq (lines : List String)
  | lineList (lines : List String)
  | objSeq (elems : List (Option String))
  | formatObj (name : String)
  | serializerObj (cls : String)
  | ptResult (res : PlaintextResultVal)
  | ptWarning (w : PlaintextWarningVal)
  | l106Result (res : Life106ResultVal)
  | l106Status (s : Life106StatusVal)
  | l105Result (res : Life105ResultVal)
  | l105Warning (w : Life105WarningVal)
  | l105Status (s : Life105StatusVal)
  | rleResult (res : RLEResultVal)
  | rleWarning (w : RLEWarningVal)
  | rleStatus (s : RLEStatusVal)
  | mcResult (res : MacrocellResultVal)
  | mcWarning (w : MacrocellWarningVal)
  | mcStatus (s : MacrocellStatusVal)
  | paramMsg (msg : ParamMsgVal)
  | fn1 (target : String)
  | mappedSeq (elems : List (Option String)) (target : String)
  | macroCell (mc : MacroCellVal)
  | hashLifeState (mc : MacroCellVal)
  | intOffsetCompanion
  | boxedUInt (v : UInt32)
  | iterRef (id : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev SBVal := Jvm.JvmVal SerBridgeExt

/-- Per-instance auxiliary heap state for Serializer bridge proofs, keyed by JVM heap address. -/
structure SerBridgeHeap where
  iters : List (Nat × List UInt64) := []
  nextIterId : Nat := 0
  hashSets : List (Nat × List UInt64) := []
  lists : List (Nat × Array SBVal) := []
  maps : List (Nat × List (SBVal × SBVal)) := []
  deriving Inhabited

abbrev SBState := Jvm.JvmState SerBridgeExt SerBridgeHeap

def initSBState (slots : List (Nat × SBVal)) (hp : SerBridgeHeap := {})
    (jh : Jvm.JvmHeap SerBridgeExt := {}) : SBState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def dagCls : String := "com/alexvanyo/composelife/model/MacrocellDag"
private def dagCompCls : String := "com/alexvanyo/composelife/model/MacrocellDag$Companion"
private def dagIdKeyCls : String := "com/alexvanyo/composelife/model/MacrocellDag$IdentityKey"
private def deserSuccCls : String := "com/alexvanyo/composelife/model/DeserializationResult$Successful"
private def deserFailCls : String := "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
private def hashLifeStateCls : String := "com/alexvanyo/composelife/model/HashLifeCellState"
private def ptSerCls : String := "com/alexvanyo/composelife/model/PlaintextCellStateSerializer"
private def l106SerCls : String := "com/alexvanyo/composelife/model/Life106CellStateSerializer"
private def l105SerCls : String := "com/alexvanyo/composelife/model/Life105CellStateSerializer"
private def rleSerCls : String := "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer"
private def mcSerCls : String := "com/alexvanyo/composelife/model/MacrocellCellStateSerializer"
private def emptyListCls : String := "java/util/Collections$EmptyList"
private def singletonListCls : String := "java/util/Collections$SingletonList"

private def sbIsSubtype (sub sup : String) : Bool :=
  bridgeStdIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful",
    "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
    "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/HashLifeCellState",
    "com/alexvanyo/composelife/model/CellState"
  | "java/util/HashSet", "java/util/Set"
  | "java/util/HashSet", "java/util/Collection"
  | "java/util/HashSet", "java/lang/Iterable"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "java/util/Collections$EmptyList", "java/util/List"
  | "java/util/Collections$EmptyList", "java/util/Collection"
  | "java/util/Collections$EmptyList", "java/lang/Iterable"
  | "java/util/Collections$SingletonList", "java/util/List"
  | "java/util/Collections$SingletonList", "java/util/Collection"
  | "java/util/Collections$SingletonList", "java/lang/Iterable"
  | "java/util/LinkedHashMap", "java/util/Map" => true
  | _, _ => false

private def sbIsListCls (cls : String) : Bool :=
  cls == "java/util/ArrayList" || cls == emptyListCls || cls == singletonListCls

private def sbGetField? (jh : Jvm.JvmHeap SerBridgeExt) (addr : Nat) (field : String) : Option SBVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def sbGetClsField? (jh : Jvm.JvmHeap SerBridgeExt) (addr : Nat) (cls field : String) : Option SBVal :=
  match jh.get? addr with
  | some (.instance objCls fields) =>
    if objCls == cls then (fields.find? (fun (f, _) => f == field)).map Prod.snd else none
  | _ => none

private def sbGetRefField? (jh : Jvm.JvmHeap SerBridgeExt) (addr : Nat) (cls field : String) : Option Nat :=
  match sbGetClsField? jh addr cls field with
  | some (.heapRef r) => some r
  | _ => none

private def sbSetClsField? (jh : Jvm.JvmHeap SerBridgeExt) (addr : Nat) (cls field : String) (v : SBVal) :
    Option (Jvm.JvmHeap SerBridgeExt) :=
  match jh.get? addr with
  | some (.instance objCls fields) =>
    if objCls == cls then
      some (jh.set addr (.instance objCls ((field, v) :: fields.filter (fun (f, _) => f != field))))
    else none
  | _ => none

private def sbGetIter? (hp : SerBridgeHeap) (id : Nat) : Option (List UInt64) :=
  (hp.iters.find? (fun p => p.1 == id)).map Prod.snd

private def sbSetIter (hp : SerBridgeHeap) (id : Nat) (xs : List UInt64) : SerBridgeHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

def sbGetHashSet? (hp : SerBridgeHeap) (addr : Nat) : Option (List UInt64) :=
  (hp.hashSets.find? (fun p => p.1 == addr)).map Prod.snd

private def sbSetHashSet (hp : SerBridgeHeap) (addr : Nat) (xs : List UInt64) : SerBridgeHeap :=
  { hp with hashSets := (addr, xs) :: hp.hashSets.filter (fun p => p.1 != addr) }

def sbGetList? (hp : SerBridgeHeap) (addr : Nat) : Option (Array SBVal) :=
  (hp.lists.find? (fun p => p.1 == addr)).map Prod.snd

private def sbSetList (hp : SerBridgeHeap) (addr : Nat) (xs : Array SBVal) : SerBridgeHeap :=
  { hp with lists := (addr, xs) :: hp.lists.filter (fun p => p.1 != addr) }

def sbGetMap? (hp : SerBridgeHeap) (addr : Nat) : Option (List (SBVal × SBVal)) :=
  (hp.maps.find? (fun p => p.1 == addr)).map Prod.snd

private def sbSetMap (hp : SerBridgeHeap) (addr : Nat) (entries : List (SBVal × SBVal)) : SerBridgeHeap :=
  { hp with maps := (addr, entries) :: hp.maps.filter (fun p => p.1 != addr) }

private def sbIsListVal (jh : Jvm.JvmHeap SerBridgeExt) (hp : SerBridgeHeap) (v : SBVal) : Bool :=
  match v with
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) => sbIsListCls cls && (sbGetList? hp addr).isSome
    | _ => false
  | _ => false

private def sbIsCellStateVal (jh : Jvm.JvmHeap SerBridgeExt) (v : SBVal) : Bool :=
  match v with
  | .ext (.cellState _) | .ext (.hashLifeState _) => true
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) => cls == hashLifeStateCls
    | _ => false
  | _ => false

private def sbIsFormatVal (v : SBVal) : Bool :=
  match v with
  | .ext (.formatObj _) => true
  | _ => false

private def sbIsSerializerVal (jh : Jvm.JvmHeap SerBridgeExt) (cls : String) (v : SBVal) : Bool :=
  match v with
  | .ext (.serializerObj c) => c == cls
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def sbExtractStringsList : List SBVal → Option (List String)
  | [] => some []
  | .str s :: rest => (sbExtractStringsList rest).map (s :: ·)
  | _ :: _ => none

private theorem sbExtractStringsList_map_str (lines : List String) :
    sbExtractStringsList (lines.map Jvm.JvmVal.str) = some lines := by
  induction lines with
  | nil => rfl
  | cons l ls ih => simp [sbExtractStringsList, ih]

private def sbExtractMacroCellsList : List SBVal → Option (List MacroCellVal)
  | [] => some []
  | .ext (.macroCell mc) :: rest => (sbExtractMacroCellsList rest).map (mc :: ·)
  | _ :: _ => none

private def sbToOptStrList : List SBVal → List (Option String)
  | [] => []
  | .str s :: rest => some s :: sbToOptStrList rest
  | _ :: rest => none :: sbToOptStrList rest

private theorem sbToOptStrList_map_str (lines : List String) :
    sbToOptStrList (lines.map Jvm.JvmVal.str) = lines.map some := by
  induction lines with
  | nil => rfl
  | cons l ls ih => simp [sbToOptStrList, ih]

private def copyUInt32ListAux (src : List UInt32) : Nat → List UInt32
  | 0 => []
  | n + 1 =>
    match src with
    | [] => 0 :: copyUInt32ListAux [] n
    | x :: xs => x :: copyUInt32ListAux xs n

private def copyUInt32Array (src : Array UInt32) (n : Nat) : Array UInt32 :=
  (copyUInt32ListAux src.toList n).toArray

private def copyIntoUInt32List (src : List UInt32) (dstOff : Nat) : List UInt32 → List UInt32
  | [] => []
  | d :: ds =>
    match dstOff with
    | 0 =>
      match src with
      | [] => d :: ds
      | s :: ss => s :: copyIntoUInt32List ss 0 ds
    | k + 1 => d :: copyIntoUInt32List src k ds

private def copyIntoUInt32Array (src dst : Array UInt32) (dstOff startIdx count : Nat) : Array UInt32 :=
  let slice := (src.toList.drop startIdx).take count
  (copyIntoUInt32List slice dstOff dst.toList).toArray

private def macroCellValRefEq? (a b : MacroCellVal) : Option Bool :=
  match a, b with
  | .level4 id1, .level4 id2 => some (id1 == id2)
  | .cellNode id1 nw1 ne1 sw1 se1, .cellNode id2 nw2 ne2 sw2 se2 =>
    if id1 != id2 then some false
    else if nw1 == nw2 && ne1 == ne2 && sw1 == sw2 && se1 == se2 then some true
    else none
  | .level4 _, .cellNode _ _ _ _ _ | .cellNode _ _ _ _ _, .level4 _ => some false

private def sbBeqRefExt (a b : SerBridgeExt) : Option Bool :=
  match a, b with
  | .macroCell m1, .macroCell m2 => macroCellValRefEq? m1 m2
  | .formatObj f1, .formatObj f2 => some (f1 == f2)
  | .serializerObj s1, .serializerObj s2 => some (s1 == s2)
  | _, _ => none

/-- Key equality for `LinkedHashMap` modeling `IdentityKey.equals` (`other is IdentityKey && other.node === node`). -/
private def sbMapKeyEq? (jh : Jvm.JvmHeap SerBridgeExt) (k1 k2 : SBVal) : Option Bool :=
  match k1, k2 with
  | .heapRef a1, .heapRef a2 =>
    match jh.get? a1, jh.get? a2 with
    | some (.instance c1 f1), some (.instance c2 f2) =>
      if c1 == dagIdKeyCls && c2 == dagIdKeyCls then
        match (f1.find? (·.1 == "node")).map Prod.snd,
              (f2.find? (·.1 == "node")).map Prod.snd with
        | some n1, some n2 => Jvm.JvmVal.refEq? sbBeqRefExt n1 n2
        | _, _ => none
      else if c1 == dagIdKeyCls || c2 == dagIdKeyCls then
        some false
      else
        none
    | _, _ => none
  | .heapRef a1, .null =>
    match jh.get? a1 with
    | some (.instance c1 _) => if c1 == dagIdKeyCls then some false else none
    | _ => none
  | .null, .heapRef a2 =>
    match jh.get? a2 with
    | some (.instance c2 _) => if c2 == dagIdKeyCls then some false else none
    | _ => none
  | _, _ => none

private def sbMapLookup? (jh : Jvm.JvmHeap SerBridgeExt) (key : SBVal) :
    List (SBVal × SBVal) → Option (Option SBVal)
  | [] => some none
  | (k, v) :: rest =>
    match sbMapKeyEq? jh k key with
    | some true => some (some v)
    | some false => sbMapLookup? jh key rest
    | none => none

private def sbMapInsert? (jh : Jvm.JvmHeap SerBridgeExt) (key val : SBVal) :
    List (SBVal × SBVal) → Option (Option SBVal × List (SBVal × SBVal))
  | [] => some (none, [(key, val)])
  | (k, v) :: rest =>
    match sbMapKeyEq? jh k key with
    | some true => some (some v, (key, val) :: rest)
    | some false =>
      match sbMapInsert? jh key val rest with
      | some (prev, rest') => some (prev, (k, v) :: rest')
      | none => none
    | none => none

private def sbFindNodeInMap? (jh : Jvm.JvmHeap SerBridgeExt) (mc : MacroCellVal) :
    List (SBVal × SBVal) → Option (Option SBVal)
  | [] => some none
  | (k, v) :: rest =>
    match k with
    | .heapRef ka =>
      match sbGetClsField? jh ka dagIdKeyCls "node" with
      | some (.ext (.macroCell mc')) =>
        match macroCellValRefEq? mc' mc with
        | some true => some (some v)
        | some false => sbFindNodeInMap? jh mc rest
        | none => none
      | _ => none
    | _ => none

/-- Finish inserting a node into a `MacrocellDag` instance given its 4 child IDs. -/
private def sbDagAddFinish (jh : Jvm.JvmHeap SerBridgeExt) (hp : SerBridgeHeap)
    (dagAddr : Nat) (mc : MacroCellVal) (c0 c1 c2 c3 : UInt32) :
    Option (UInt32 × Jvm.JvmHeap SerBridgeExt × SerBridgeHeap) := do
  let entriesAddr ← sbGetRefField? jh dagAddr dagCls "entries"
  let kidsAddr ← sbGetRefField? jh dagAddr dagCls "kids"
  let entries ← sbGetList? hp entriesAddr
  let idNat := entries.size
  let idU32 := UInt32.ofNat idNat
  let entries' := entries.push (.ext (.macroCell mc))
  let hp1 := sbSetList hp entriesAddr entries'
  let kidsArr ← match jh.get? kidsAddr with | some (.intArray a) => some a | _ => none
  let (kidsAddr', kidsArr', jh1) ←
    if kidsArr.size < 4 * entries'.size then
      let grown := copyUInt32Array kidsArr (2 * kidsArr.size)
      let (newKidsAddr, jhTmp) := jh.alloc (.intArray grown)
      let jhTmp2 ← sbSetClsField? jhTmp dagAddr dagCls "kids" (.heapRef newKidsAddr)
      pure (newKidsAddr, grown, jhTmp2)
    else
      pure (kidsAddr, kidsArr, jh)
  let dstOff := 4 * idNat
  if dstOff + 4 ≤ kidsArr'.size then
    let kidsArr'' := copyIntoUInt32Array #[c0, c1, c2, c3] kidsArr' dstOff 0 4
    let jh2 := jh1.set kidsAddr' (.intArray kidsArr'')
    pure (idU32, jh2, hp1)
  else
    none

/-- Per-instance `MacrocellDag.add` operating on the DAG's actual `entries`, `kids`, and `entryIds`. -/
private def sbDagAdd (dagAddr : Nat) :
    MacroCellVal → Jvm.JvmHeap SerBridgeExt → SerBridgeHeap →
    Option (UInt32 × Jvm.JvmHeap SerBridgeExt × SerBridgeHeap)
  | .level4 id, jh, hp => do
    let mc := MacroCellVal.level4 id
    let entryIdsAddr ← sbGetRefField? jh dagAddr dagCls "entryIds"
    let mapEntries ← sbGetMap? hp entryIdsAddr
    match ← sbFindNodeInMap? jh mc mapEntries with
    | some (.boxedUInt cached) | some (.ext (.boxedUInt cached)) => pure (cached, jh, hp)
    | some _ => none
    | none => do
      let (newId, jh1, hp1) ← sbDagAddFinish jh hp dagAddr mc 0 0 0 0
      let (keyAddr, jh2) := jh1.alloc (.instance dagIdKeyCls [("node", .ext (.macroCell mc))])
      let entryIdsAddr2 ← sbGetRefField? jh2 dagAddr dagCls "entryIds"
      let mapEntries2 ← sbGetMap? hp1 entryIdsAddr2
      let (_, mapEntries3) ← sbMapInsert? jh2 (.heapRef keyAddr) (.ext (.boxedUInt newId)) mapEntries2
      let hp2 := sbSetMap hp1 entryIdsAddr2 mapEntries3
      pure (newId, jh2, hp2)
  | .cellNode id nw ne sw se, jh, hp => do
    let mc := MacroCellVal.cellNode id nw ne sw se
    let entryIdsAddr ← sbGetRefField? jh dagAddr dagCls "entryIds"
    let mapEntries ← sbGetMap? hp entryIdsAddr
    match ← sbFindNodeInMap? jh mc mapEntries with
    | some (.boxedUInt cached) | some (.ext (.boxedUInt cached)) => pure (cached, jh, hp)
    | some _ => none
    | none => do
      let (id0, jh1, hp1) ← sbDagAdd dagAddr nw jh hp
      let (id1, jh2, hp2) ← sbDagAdd dagAddr ne jh1 hp1
      let (id2, jh3, hp3) ← sbDagAdd dagAddr sw jh2 hp2
      let (id3, jh4, hp4) ← sbDagAdd dagAddr se jh3 hp3
      let (newId, jh5, hp5) ← sbDagAddFinish jh4 hp4 dagAddr mc id0 id1 id2 id3
      let (keyAddr, jh6) := jh5.alloc (.instance dagIdKeyCls [("node", .ext (.macroCell mc))])
      let entryIdsAddr2 ← sbGetRefField? jh6 dagAddr dagCls "entryIds"
      let mapEntries2 ← sbGetMap? hp5 entryIdsAddr2
      let (_, mapEntries3) ← sbMapInsert? jh6 (.heapRef keyAddr) (.ext (.boxedUInt newId)) mapEntries2
      let hp6 := sbSetMap hp5 entryIdsAddr2 mapEntries3
      pure (newId, jh6, hp6)

/-- Per-instance `MacrocellDag.addNew` operating on the DAG's actual `entries`, `kids`, and `entryIds`. -/
private def sbDagAddNew (jh : Jvm.JvmHeap SerBridgeExt) (hp : SerBridgeHeap)
    (dagAddr : Nat) (mc : MacroCellVal) :
    Option (UInt32 × Jvm.JvmHeap SerBridgeExt × SerBridgeHeap) :=
  match mc with
  | .level4 _ => sbDagAddFinish jh hp dagAddr mc 0 0 0 0
  | .cellNode _ nw ne sw se => do
    let (id0, jh1, hp1) ← sbDagAdd dagAddr nw jh hp
    let (id1, jh2, hp2) ← sbDagAdd dagAddr ne jh1 hp1
    let (id2, jh3, hp3) ← sbDagAdd dagAddr sw jh2 hp2
    let (id3, jh4, hp4) ← sbDagAdd dagAddr se jh3 hp3
    sbDagAddFinish jh4 hp4 dagAddr mc id0 id1 id2 id3

private def sbDagAddStep (dagAddr : Nat) (mc : MacroCellVal)
    (jh : Jvm.JvmHeap SerBridgeExt) (hp : SerBridgeHeap) :
    Option (Option SBVal × Jvm.JvmHeap SerBridgeExt × SerBridgeHeap) :=
  match sbDagAdd dagAddr mc jh hp with
  | some (id, jh', hp') => some (some (.i32 id), jh', hp')
  | none => none

private def sbMapLookupStep (jh : Jvm.JvmHeap SerBridgeExt) (hp : SerBridgeHeap)
    (key : SBVal) (entries : List (SBVal × SBVal)) :
    Option (Option SBVal × Jvm.JvmHeap SerBridgeExt × SerBridgeHeap) :=
  match sbMapLookup? jh key entries with
  | some (some v) => some (some v, jh, hp)
  | some none => some (some .null, jh, hp)
  | none => none

private def sbMapGetStep (jh : Jvm.JvmHeap SerBridgeExt) (hp : SerBridgeHeap)
    (addr : Nat) (key : SBVal) :
    Option (Option SBVal × Jvm.JvmHeap SerBridgeExt × SerBridgeHeap) :=
  match jh.get? addr, sbGetMap? hp addr with
  | some (.instance "java/util/LinkedHashMap" _), some entries =>
    sbMapLookupStep jh hp key entries
  | _, _ => none

/-- Pure model of the HashSet deduplication accumulator in `leanCellsToOffsets`. -/
def sbHashSetAcc (acc : List UInt64) : List UInt64 → List UInt64
  | [] => acc
  | k :: ks =>
    let p := offsetFromLeanCellKey k
    sbHashSetAcc (if acc.contains p then acc else acc ++ [p]) ks

def sbHooks (env : SerBridgeEnv := {}) : Jvm.JvmHooks SerBridgeExt SerBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := sbIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .ptWarning (.blankLine _), "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine"
      | .ptWarning (.shortLine _), "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine"
      | .ptWarning (.unexpectedChar _ _ _), "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar"
      | .ptWarning _, "com/alexvanyo/composelife/model/PlaintextWarning"
      | .l106Status .ok, "com/alexvanyo/composelife/model/Life106Status$Ok"
      | .l106Status .emptyFile, "com/alexvanyo/composelife/model/Life106Status$EmptyFile"
      | .l106Status (.invalidHeader _), "com/alexvanyo/composelife/model/Life106Status$InvalidHeader"
      | .l106Status (.invalidLine _ _), "com/alexvanyo/composelife/model/Life106Status$InvalidLine"
      | .l106Status _, "com/alexvanyo/composelife/model/Life106Status"
      | .l105Warning .emptyFile, "com/alexvanyo/composelife/model/Life105Warning$EmptyFile"
      | .l105Warning (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput"
      | .l105Warning _, "com/alexvanyo/composelife/model/Life105Warning"
      | .l105Status .ok, "com/alexvanyo/composelife/model/Life105Status$Ok"
      | .l105Status (.invalidHeader _), "com/alexvanyo/composelife/model/Life105Status$InvalidHeader"
      | .l105Status .ruleNotSupported, "com/alexvanyo/composelife/model/Life105Status$RuleNotSupported"
      | .l105Status (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput"
      | .l105Status _, "com/alexvanyo/composelife/model/Life105Status"
      | .rleWarning .emptyFile, "com/alexvanyo/composelife/model/RLEWarning$EmptyFile"
      | .rleWarning (.duplicateOffset _ _), "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset"
      | .rleWarning (.unexpectedChar _ _ _), "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar"
      | .rleWarning (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput"
      | .rleWarning (.charAfterEnd _ _ _), "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd"
      | .rleWarning _, "com/alexvanyo/composelife/model/RLEWarning"
      | .rleStatus .ok, "com/alexvanyo/composelife/model/RLEStatus$Ok"
      | .rleStatus .emptyFile, "com/alexvanyo/composelife/model/RLEStatus$EmptyFile"
      | .rleStatus (.invalidHeader _), "com/alexvanyo/composelife/model/RLEStatus$InvalidHeader"
      | .rleStatus .ruleNotSupported, "com/alexvanyo/composelife/model/RLEStatus$RuleNotSupported"
      | .rleStatus (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput"
      | .rleStatus _, "com/alexvanyo/composelife/model/RLEStatus"
      | .mcWarning .emptyFile, "com/alexvanyo/composelife/model/MacrocellWarning$EmptyFile"
      | .mcWarning (.blankLine _), "com/alexvanyo/composelife/model/MacrocellWarning$BlankLine"
      | .mcWarning (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput"
      | .mcWarning _, "com/alexvanyo/composelife/model/MacrocellWarning"
      | .mcStatus .ok, "com/alexvanyo/composelife/model/MacrocellStatus$Ok"
      | .mcStatus .emptyFile, "com/alexvanyo/composelife/model/MacrocellStatus$EmptyFile"
      | .mcStatus (.invalidHeader _), "com/alexvanyo/composelife/model/MacrocellStatus$InvalidHeader"
      | .mcStatus (.unexpectedInput _ _), "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput"
      | .mcStatus (.unexpectedNodeId _ _ _), "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId"
      | .mcStatus _, "com/alexvanyo/composelife/model/MacrocellStatus"
      | .macroCell (.level4 _), "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .macroCell (.cellNode _ _ _ _ _), "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .macroCell _, "com/alexvanyo/composelife/model/MacroCell" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .ptWarning (.blankLine _), "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine"
      | .ptWarning (.shortLine _), "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine"
      | .ptWarning (.unexpectedChar _ _ _), "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar"
      | .ptWarning _, "com/alexvanyo/composelife/model/PlaintextWarning"
      | .l106Status .ok, "com/alexvanyo/composelife/model/Life106Status$Ok"
      | .l106Status .emptyFile, "com/alexvanyo/composelife/model/Life106Status$EmptyFile"
      | .l106Status (.invalidHeader _), "com/alexvanyo/composelife/model/Life106Status$InvalidHeader"
      | .l106Status (.invalidLine _ _), "com/alexvanyo/composelife/model/Life106Status$InvalidLine"
      | .l106Status _, "com/alexvanyo/composelife/model/Life106Status"
      | .l105Warning .emptyFile, "com/alexvanyo/composelife/model/Life105Warning$EmptyFile"
      | .l105Warning (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput"
      | .l105Warning _, "com/alexvanyo/composelife/model/Life105Warning"
      | .l105Status .ok, "com/alexvanyo/composelife/model/Life105Status$Ok"
      | .l105Status (.invalidHeader _), "com/alexvanyo/composelife/model/Life105Status$InvalidHeader"
      | .l105Status .ruleNotSupported, "com/alexvanyo/composelife/model/Life105Status$RuleNotSupported"
      | .l105Status (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput"
      | .l105Status _, "com/alexvanyo/composelife/model/Life105Status"
      | .rleWarning .emptyFile, "com/alexvanyo/composelife/model/RLEWarning$EmptyFile"
      | .rleWarning (.duplicateOffset _ _), "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset"
      | .rleWarning (.unexpectedChar _ _ _), "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar"
      | .rleWarning (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput"
      | .rleWarning (.charAfterEnd _ _ _), "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd"
      | .rleWarning _, "com/alexvanyo/composelife/model/RLEWarning"
      | .rleStatus .ok, "com/alexvanyo/composelife/model/RLEStatus$Ok"
      | .rleStatus .emptyFile, "com/alexvanyo/composelife/model/RLEStatus$EmptyFile"
      | .rleStatus (.invalidHeader _), "com/alexvanyo/composelife/model/RLEStatus$InvalidHeader"
      | .rleStatus .ruleNotSupported, "com/alexvanyo/composelife/model/RLEStatus$RuleNotSupported"
      | .rleStatus (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput"
      | .rleStatus _, "com/alexvanyo/composelife/model/RLEStatus"
      | .mcWarning .emptyFile, "com/alexvanyo/composelife/model/MacrocellWarning$EmptyFile"
      | .mcWarning (.blankLine _), "com/alexvanyo/composelife/model/MacrocellWarning$BlankLine"
      | .mcWarning (.unexpectedInput _ _ _), "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput"
      | .mcWarning _, "com/alexvanyo/composelife/model/MacrocellWarning"
      | .mcStatus .ok, "com/alexvanyo/composelife/model/MacrocellStatus$Ok"
      | .mcStatus .emptyFile, "com/alexvanyo/composelife/model/MacrocellStatus$EmptyFile"
      | .mcStatus (.invalidHeader _), "com/alexvanyo/composelife/model/MacrocellStatus$InvalidHeader"
      | .mcStatus (.unexpectedInput _ _), "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput"
      | .mcStatus (.unexpectedNodeId _ _ _), "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId"
      | .mcStatus _, "com/alexvanyo/composelife/model/MacrocellStatus"
      | .macroCell (.level4 _), "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .macroCell (.cellNode _ _ _ _ _), "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .macroCell _, "com/alexvanyo/composelife/model/MacroCell"
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset"
      | .boxedUInt _, "kotlin/UInt"
      | .offsetSet _, "java/lang/Iterable"
      | .offsetSet _, "java/util/Set"
      | .offsetSet _, "java/util/Collection"
      | .lineList _, "java/util/Collection"
      | .lineList _, "java/util/List"
      | .formatObj _, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
      | .formatObj _, "com/alexvanyo/composelife/model/CellStateFormat"
      | .cellState _, "com/alexvanyo/composelife/model/CellState"
      | .hashLifeState _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | _, _ => none)
    (beqRefExt := sbBeqRefExt)
    (getStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext", "INSTANCE" =>
        some (.ext (.formatObj "Plaintext"))
      | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106", "INSTANCE" =>
        some (.ext (.formatObj "Life106"))
      | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105", "INSTANCE" =>
        some (.ext (.formatObj "Life105"))
      | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding", "INSTANCE" =>
        some (.ext (.formatObj "RLE"))
      | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell", "INSTANCE" =>
        some (.ext (.formatObj "Macrocell"))
      | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer", "format" =>
        some (.ext (.formatObj "Plaintext"))
      | "com/alexvanyo/composelife/model/Life106CellStateSerializer", "format" =>
        some (.ext (.formatObj "Life106"))
      | "com/alexvanyo/composelife/model/Life105CellStateSerializer", "format" =>
        some (.ext (.formatObj "Life105"))
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "format" =>
        some (.ext (.formatObj "RLE"))
      | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer", "format" =>
        some (.ext (.formatObj "Macrocell"))
      | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer", "INSTANCE" =>
        some (.ext (.serializerObj ptSerCls))
      | "com/alexvanyo/composelife/model/Life106CellStateSerializer", "INSTANCE" =>
        some (.ext (.serializerObj l106SerCls))
      | "com/alexvanyo/composelife/model/Life105CellStateSerializer", "INSTANCE" =>
        some (.ext (.serializerObj l105SerCls))
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "INSTANCE" =>
        some (.ext (.serializerObj rleSerCls))
      | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer", "INSTANCE" =>
        some (.ext (.serializerObj mcSerCls))
      | "androidx/compose/ui/unit/IntOffset", "Companion" =>
        some (.ext .intOffsetCompanion)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (invokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", "()Ljava/util/Set;",
          [.ext (.cellState cells)] =>
        some (some (.ext (.offsetSet cells)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", [.ext (.boxedOffset p)] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset$Companion", "getZero-nOcc-ac", "()J",
          [.ext .intOffsetCompanion] =>
        some (some (.i64 0), st.jvmHeap, st.heap)
      | "java/util/HashSet", "add", "(Ljava/lang/Object;)Z", [.heapRef addr, .ext (.boxedOffset p)] =>
        match st.jvmHeap.get? addr, sbGetHashSet? st.heap addr with
        | some (.instance "java/util/HashSet" _), some items =>
          if items.contains p then
            some (some (.i32 0), st.jvmHeap, st.heap)
          else
            some (some (.i32 1), st.jvmHeap, sbSetHashSet st.heap addr (items ++ [p]))
        | _, _ => none
      -- PlaintextResult and PlaintextWarning getters
      | "com/alexvanyo/composelife/model/PlaintextResult", "getWarnings", "()[Ljava/lang/Object;",
          [.ext (.ptResult res)] =>
        let ws : Array SBVal := (res.warnings.map (fun w => .ext (.ptWarning w))).toArray
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" ws)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/PlaintextResult", "getCells-Y2RjT0g", "()[J",
          [.ext (.ptResult res)] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.longArray res.cells.toArray)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine", "getLineIndex-pVg5ArA", "()I",
          [.ext (.ptWarning (.blankLine li))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine", "getLineIndex-pVg5ArA", "()I",
          [.ext (.ptWarning (.shortLine li))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar", "getCodePoint-pVg5ArA", "()I",
          [.ext (.ptWarning (.unexpectedChar cp _ _))] =>
        some (some (.i32 cp), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar", "getLineIndex-pVg5ArA", "()I",
          [.ext (.ptWarning (.unexpectedChar _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.ptWarning (.unexpectedChar _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      -- Life106Result and Life106Status getters
      | "com/alexvanyo/composelife/model/Life106Result", "getStatus",
          "()Lcom/alexvanyo/composelife/model/Life106Status;", [.ext (.l106Result res)] =>
        some (some (.ext (.l106Status res.status)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106Result", "getCells-Y2RjT0g", "()[J",
          [.ext (.l106Result res)] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.longArray res.cells.toArray)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/Life106Status$InvalidHeader", "getLine", "()Ljava/lang/String;",
          [.ext (.l106Status (.invalidHeader line))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106Status$InvalidLine", "getLine", "()Ljava/lang/String;",
          [.ext (.l106Status (.invalidLine line _))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106Status$InvalidLine", "getLineIndex-pVg5ArA", "()I",
          [.ext (.l106Status (.invalidLine _ li))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      -- Life105Result, Life105Warning, and Life105Status getters
      | "com/alexvanyo/composelife/model/Life105Result", "getWarnings", "()[Ljava/lang/Object;",
          [.ext (.l105Result res)] =>
        let ws : Array SBVal := (res.warnings.map (fun w => .ext (.l105Warning w))).toArray
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" ws)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/Life105Result", "getStatus",
          "()Lcom/alexvanyo/composelife/model/Life105Status;", [.ext (.l105Result res)] =>
        some (some (.ext (.l105Status res.status)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Result", "getCells-Y2RjT0g", "()[J",
          [.ext (.l105Result res)] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.longArray res.cells.toArray)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput", "getLine", "()Ljava/lang/String;",
          [.ext (.l105Warning (.unexpectedInput line _ _))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput", "getLineIndex-pVg5ArA", "()I",
          [.ext (.l105Warning (.unexpectedInput _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.l105Warning (.unexpectedInput _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Status$InvalidHeader", "getLine", "()Ljava/lang/String;",
          [.ext (.l105Status (.invalidHeader line))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput", "getLine", "()Ljava/lang/String;",
          [.ext (.l105Status (.unexpectedInput line _ _))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput", "getLineIndex-pVg5ArA", "()I",
          [.ext (.l105Status (.unexpectedInput _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.l105Status (.unexpectedInput _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      -- RLEResult, RLEWarning, and RLEStatus getters
      | "com/alexvanyo/composelife/model/RLEResult", "getWarnings", "()[Ljava/lang/Object;",
          [.ext (.rleResult res)] =>
        let ws : Array SBVal := (res.warnings.map (fun w => .ext (.rleWarning w))).toArray
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" ws)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/RLEResult", "getStatus",
          "()Lcom/alexvanyo/composelife/model/RLEStatus;", [.ext (.rleResult res)] =>
        some (some (.ext (.rleStatus res.status)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEResult", "getCells-Y2RjT0g", "()[J",
          [.ext (.rleResult res)] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.longArray res.cells.toArray)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset", "getX", "()I",
          [.ext (.rleWarning (.duplicateOffset x _))] =>
        some (some (.i32 x), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset", "getY", "()I",
          [.ext (.rleWarning (.duplicateOffset _ y))] =>
        some (some (.i32 y), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar", "getCodePoint-pVg5ArA", "()I",
          [.ext (.rleWarning (.unexpectedChar cp _ _))] =>
        some (some (.i32 cp), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar", "getLineIndex-pVg5ArA", "()I",
          [.ext (.rleWarning (.unexpectedChar _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.rleWarning (.unexpectedChar _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput", "getInput", "()Ljava/lang/String;",
          [.ext (.rleWarning (.unexpectedInput inp _ _))] =>
        some (some (.str inp), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput", "getLineIndex-pVg5ArA", "()I",
          [.ext (.rleWarning (.unexpectedInput _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.rleWarning (.unexpectedInput _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd", "getCodePoint-pVg5ArA", "()I",
          [.ext (.rleWarning (.charAfterEnd cp _ _))] =>
        some (some (.i32 cp), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd", "getLineIndex-pVg5ArA", "()I",
          [.ext (.rleWarning (.charAfterEnd _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.rleWarning (.charAfterEnd _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEStatus$InvalidHeader", "getLine", "()Ljava/lang/String;",
          [.ext (.rleStatus (.invalidHeader line))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput", "getInput", "()Ljava/lang/String;",
          [.ext (.rleStatus (.unexpectedInput inp _ _))] =>
        some (some (.str inp), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput", "getLineIndex-pVg5ArA", "()I",
          [.ext (.rleStatus (.unexpectedInput _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.rleStatus (.unexpectedInput _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      -- MacrocellResult, MacrocellWarning, and MacrocellStatus getters
      | "com/alexvanyo/composelife/model/MacrocellResult", "getWarnings", "()[Ljava/lang/Object;",
          [.ext (.mcResult res)] =>
        let ws : Array SBVal := (res.warnings.map (fun w => .ext (.mcWarning w))).toArray
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" ws)
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/MacrocellResult", "getStatus",
          "()Lcom/alexvanyo/composelife/model/MacrocellStatus;", [.ext (.mcResult res)] =>
        some (some (.ext (.mcStatus res.status)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellResult", "getMacroCell",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.mcResult res)] =>
        some (some (.ext (.macroCell res.macroCell)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellWarning$BlankLine", "getLineIndex-pVg5ArA", "()I",
          [.ext (.mcWarning (.blankLine li))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput", "getInput", "()Ljava/lang/String;",
          [.ext (.mcWarning (.unexpectedInput inp _ _))] =>
        some (some (.str inp), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput", "getLineIndex-pVg5ArA", "()I",
          [.ext (.mcWarning (.unexpectedInput _ li _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput", "getColumnIndex-pVg5ArA", "()I",
          [.ext (.mcWarning (.unexpectedInput _ _ ci))] =>
        some (some (.i32 ci), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellStatus$InvalidHeader", "getLine", "()Ljava/lang/String;",
          [.ext (.mcStatus (.invalidHeader line))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput", "getLine", "()Ljava/lang/String;",
          [.ext (.mcStatus (.unexpectedInput line _))] =>
        some (some (.str line), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput", "getLineIndex-pVg5ArA", "()I",
          [.ext (.mcStatus (.unexpectedInput _ li))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId", "getLineIndex-pVg5ArA", "()I",
          [.ext (.mcStatus (.unexpectedNodeId li _ _))] =>
        some (some (.i32 li), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId", "getRangeStart-pVg5ArA", "()I",
          [.ext (.mcStatus (.unexpectedNodeId _ rs _))] =>
        some (some (.i32 rs), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId", "getRangeEnd-pVg5ArA", "()I",
          [.ext (.mcStatus (.unexpectedNodeId _ _ re))] =>
        some (some (.i32 re), st.jvmHeap, st.heap)
      -- HashLifeCellState, MacroCell, and MacrocellDag methods
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.hashLifeState mc)] =>
        some (some (.ext (.macroCell mc)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.heapRef addr] =>
        match sbGetClsField? st.jvmHeap addr hashLifeStateCls "macroCell" with
        | some (.ext (.macroCell mc)) => some (some (.ext (.macroCell mc)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNw",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.macroCell (.cellNode _ nw _ _ _))] =>
        some (some (.ext (.macroCell nw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNe",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.macroCell (.cellNode _ _ ne _ _))] =>
        some (some (.ext (.macroCell ne)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSw",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.macroCell (.cellNode _ _ _ sw _))] =>
        some (some (.ext (.macroCell sw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSe",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.macroCell (.cellNode _ _ _ _ se))] =>
        some (some (.ext (.macroCell se)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "hashCode", "()I", [.ext (.macroCell mc)] =>
        some (some (.i32 (UInt32.ofNat mc.nodeId)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag", "add-OGnWXxg",
          "(Lcom/alexvanyo/composelife/model/MacroCell;)I", [.heapRef dagAddr, .ext (.macroCell mc)] =>
        sbDagAddStep dagAddr mc st.jvmHeap st.heap
      | "com/alexvanyo/composelife/model/MacrocellDag", "entries", "()[Ljava/lang/Object;",
          [.heapRef dagAddr] =>
        match sbGetRefField? st.jvmHeap dagAddr dagCls "entries" with
        | some entriesAddr =>
          match sbGetList? st.heap entriesAddr with
          | some elems =>
            let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" elems)
            some (some (.heapRef arrAddr), jh', st.heap)
          | none => none
        | none => none
      | "com/alexvanyo/composelife/model/MacrocellDag", "kids--hP7Qyg", "()[I", [.heapRef dagAddr] =>
        match sbGetRefField? st.jvmHeap dagAddr dagCls "entries",
              sbGetRefField? st.jvmHeap dagAddr dagCls "kids" with
        | some entriesAddr, some kidsAddr =>
          match sbGetList? st.heap entriesAddr, st.jvmHeap.get? kidsAddr with
          | some elems, some (.intArray kidsArr) =>
            let copied := copyUInt32Array kidsArr (4 * elems.size)
            let (outAddr, jh') := st.jvmHeap.alloc (.intArray copied)
            some (some (.heapRef outAddr), jh', st.heap)
          | _, _ => none
        | _, _ => none
      | "kotlin/UInt", "unbox-impl", "()I", [.ext (.boxedUInt v)] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (invokeInterface := fun st cls method desc args =>
      match cls, method, desc, args with
      | "java/util/Collection", "size", "()I", [.ext (.offsetSet cells)] =>
        some (some (.i32 (UInt32.ofNat cells.length)), st.jvmHeap, st.heap)
      | "java/util/Collection", "size", "()I", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance "java/util/HashSet" _) =>
          match sbGetHashSet? st.heap addr with
          | some items => some (some (.i32 (UInt32.ofNat items.length)), st.jvmHeap, st.heap)
          | none => none
        | some (.instance objCls _) =>
          if sbIsListCls objCls then
            match sbGetList? st.heap addr with
            | some elems => some (some (.i32 (UInt32.ofNat elems.size)), st.jvmHeap, st.heap)
            | none => none
          else none
        | _ => none
      | "java/util/Collection", "toArray", "([Ljava/lang/Object;)[Ljava/lang/Object;",
          [.ext (.lineList lines), .heapRef dstArrAddr] =>
        match st.jvmHeap.get? dstArrAddr with
        | some (.objArray "java/lang/String" _) =>
          some (some (.strArr lines.toArray), st.jvmHeap, st.heap)
        | _ => none
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", [.ext (.offsetSet cells)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with iters := (id, cells) :: st.heap.iters, nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", [.heapRef addr] =>
        match st.jvmHeap.get? addr, sbGetHashSet? st.heap addr with
        | some (.instance "java/util/HashSet" _), some cells =>
          let id := st.heap.nextIterId
          let hp' := { st.heap with iters := (id, cells) :: st.heap.iters, nextIterId := id + 1 }
          some (some (.ext (.iterRef id)), st.jvmHeap, hp')
        | _, _ => none
      | "java/util/Iterator", "hasNext", "()Z", [.ext (.iterRef id)] =>
        match sbGetIter? st.heap id with
        | some xs => some (some (.i32 (if xs.isEmpty then 0 else 1)), st.jvmHeap, st.heap)
        | none => none
      | "java/util/Iterator", "next", "()Ljava/lang/Object;", [.ext (.iterRef id)] =>
        match sbGetIter? st.heap id with
        | some (x :: rest) => some (some (.ext (.boxedOffset x)), st.jvmHeap, sbSetIter st.heap id rest)
        | _ => none
      | "java/util/List", "size", "()I", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if sbIsListCls objCls then
            match sbGetList? st.heap addr with
            | some elems => some (some (.i32 (UInt32.ofNat elems.size)), st.jvmHeap, st.heap)
            | none => none
          else none
        | _ => none
      | "java/util/List", "add", "(Ljava/lang/Object;)Z", [.heapRef addr, elem]
      | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", [.heapRef addr, elem] =>
        match st.jvmHeap.get? addr, sbGetList? st.heap addr with
        | some (.instance "java/util/ArrayList" _), some elems =>
          some (some (.i32 1), st.jvmHeap, sbSetList st.heap addr (elems.push elem))
        | _, _ => none
      | "java/util/List", "get", "(I)Ljava/lang/Object;", [.heapRef addr, .i32 idx] =>
        if idx.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? addr with
          | some (.instance objCls _) =>
            if sbIsListCls objCls then
              match sbGetList? st.heap addr with
              | some elems =>
                if h : idx.toNat < elems.size then
                  some (some elems[idx.toNat], st.jvmHeap, st.heap)
                else none
              | none => none
            else none
          | _ => none
      | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;", [.heapRef addr, key] =>
        sbMapGetStep st.jvmHeap st.heap addr key
      | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          [.heapRef addr, key, val] =>
        match st.jvmHeap.get? addr, sbGetMap? st.heap addr with
        | some (.instance "java/util/LinkedHashMap" _), some entries =>
          match sbMapInsert? st.jvmHeap key val entries with
          | some (prev?, entries') =>
            let retVal := prev?.getD .null
            some (some retVal, st.jvmHeap, sbSetMap st.heap addr entries')
          | none => none
        | _, _ => none
      | _, _, _, _ => none)
    (invokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "java/util/HashSet", "<init>", "(I)V", [.heapRef addr, .i32 cap] =>
        if cap.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? addr with
          | some (.instance "java/util/HashSet" _) =>
            let jh' := st.jvmHeap.set addr (.instance "java/util/HashSet" [])
            some (none, jh', sbSetHashSet st.heap addr [])
          | _ => none
      | "java/util/ArrayList", "<init>", "(I)V", [.heapRef addr, .i32 cap] =>
        if cap.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? addr with
          | some (.instance "java/util/ArrayList" _) =>
            let jh' := st.jvmHeap.set addr (.instance "java/util/ArrayList" [])
            some (none, jh', sbSetList st.heap addr #[])
          | _ => none
      | "java/util/ArrayList", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance "java/util/ArrayList" _) =>
          let jh' := st.jvmHeap.set addr (.instance "java/util/ArrayList" [])
          some (none, jh', sbSetList st.heap addr #[])
        | _ => none
      | "java/util/LinkedHashMap", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance "java/util/LinkedHashMap" _) =>
          let jh' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [])
          some (none, jh', sbSetMap st.heap addr [])
        | _ => none
      | "kotlin/ranges/IntRange", "<init>", "(II)V", [.heapRef addr, .i32 rStart, .i32 rEnd] =>
        match st.jvmHeap.get? addr with
        | some (.instance "kotlin/ranges/IntRange" _) =>
          let jh' := st.jvmHeap.set addr (.instance "kotlin/ranges/IntRange"
            [("start", .i32 rStart), ("endInclusive", .i32 rEnd)])
          some (none, jh', st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "<init>",
          "(Ljava/util/List;Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;)V",
          [.heapRef addr, warns, cs, fmt] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == deserSuccCls && sbIsListVal st.jvmHeap st.heap warns &&
              sbIsCellStateVal st.jvmHeap cs && sbIsFormatVal fmt then
            let jh' := st.jvmHeap.set addr
              (.instance deserSuccCls [("warnings", warns), ("cellState", cs), ("format", fmt)])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", "<init>",
          "(Ljava/util/List;Ljava/util/List;)V", [.heapRef addr, warns, errs] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == deserFailCls && sbIsListVal st.jvmHeap st.heap warns &&
              sbIsListVal st.jvmHeap st.heap errs then
            let jh' := st.jvmHeap.set addr
              (.instance deserFailCls [("warnings", warns), ("errors", errs)])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>",
          "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          [.heapRef addr, .i64 off, .ext (.macroCell mc), .null] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == hashLifeStateCls then
            let jh' := st.jvmHeap.set addr
              (.instance hashLifeStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell mc))])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) => if objCls == ptSerCls then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/Life106CellStateSerializer", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) => if objCls == l106SerCls then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/Life105CellStateSerializer", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) => if objCls == l105SerCls then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) => if objCls == rleSerCls then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) => if objCls == mcSerCls then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "mapRLEWarning",
          "(Lcom/alexvanyo/composelife/model/RLEWarning;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
          [recv, .ext (.rleWarning w)] =>
        if sbIsSerializerVal st.jvmHeap rleSerCls recv then
          match mapRLEWarningModel? w with
          | some msg => some (some (.ext (.paramMsg msg)), st.jvmHeap, st.heap)
          | none => none
        else none
      | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer", "mapMacrocellWarning",
          "(Lcom/alexvanyo/composelife/model/MacrocellWarning;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
          [recv, .ext (.mcWarning w)] =>
        if sbIsSerializerVal st.jvmHeap mcSerCls recv then
          some (some (.ext (.paramMsg (mapMacrocellWarningModel w))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/model/MacrocellDag", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == dagCls then
            let (entriesAddr, jh1) := st.jvmHeap.alloc (.instance "java/util/ArrayList" [])
            let (kidsAddr, jh2) := jh1.alloc (.intArray (Array.replicate 64 0))
            let (entryIdsAddr, jh3) := jh2.alloc (.instance "java/util/LinkedHashMap" [])
            let jh4 := jh3.set addr (.instance dagCls
              [("entries", .heapRef entriesAddr), ("kids", .heapRef kidsAddr), ("entryIds", .heapRef entryIdsAddr)])
            let hp1 := sbSetList st.heap entriesAddr #[]
            let hp2 := sbSetMap hp1 entryIdsAddr []
            some (none, jh4, hp2)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/MacrocellDag", "addNew-OGnWXxg",
          "(Lcom/alexvanyo/composelife/model/MacroCell;)I", [.heapRef dagAddr, .ext (.macroCell mc)] =>
        match sbDagAddNew st.jvmHeap st.heap dagAddr mc with
        | some (id, jh', hp') => some (some (.i32 id), jh', hp')
        | none => none
      | "com/alexvanyo/composelife/model/MacrocellDag$Companion", "<init>",
          "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", [.heapRef addr, .null] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) => if objCls == dagCompCls then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/MacrocellDag$IdentityKey", "<init>",
          "(Lcom/alexvanyo/composelife/model/MacroCell;)V", [.heapRef addr, .ext (.macroCell mc)] =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == dagIdKeyCls then
            let jh' := st.jvmHeap.set addr (.instance dagIdKeyCls [("node", .ext (.macroCell mc))])
            some (none, jh', st.heap)
          else none
        | _ => none
      | _, _, _, _ => none)
    (invokeStatic := fun st cls method desc args =>
      match cls, method, desc, args with
      | "kotlin/UInt", "constructor-impl", "(I)I", [.i32 v] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "toString-impl", "(I)Ljava/lang/String;", [.i32 v] =>
        some (some (.str (Nat.repr v.toNat)), st.jvmHeap, st.heap)
      | "kotlin/ULong", "constructor-impl", "(J)J", [.i64 v] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      -- Per-instance, bounds-checked ULongArray backed by JVM HeapObj.longArray
      | "kotlin/ULongArray", "constructor-impl", "(I)[J", [.i32 n] =>
        if n.toBitVec.slt 0#32 then none
        else
          let (addr, jh') := st.jvmHeap.alloc (.longArray (Array.replicate n.toNat 0))
          some (some (.heapRef addr), jh', st.heap)
      | "kotlin/ULongArray", "getSize-impl", "([J)I", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.longArray elems) => some (some (.i32 (UInt32.ofNat elems.size)), st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/ULongArray", "get-s-VKNKU", "([JI)J", [.heapRef addr, .i32 idx] =>
        if idx.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? addr with
          | some (.longArray elems) =>
            if h : idx.toNat < elems.size then
              some (some (.i64 elems[idx.toNat]), st.jvmHeap, st.heap)
            else none
          | _ => none
      | "kotlin/ULongArray", "set-k8EXiF4", "([JIJ)V", [.heapRef addr, .i32 idx, .i64 k] =>
        if idx.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? addr with
          | some (.longArray elems) =>
            if h : idx.toNat < elems.size then
              let jh' := st.jvmHeap.set addr (.longArray (elems.set idx.toNat k h))
              some (none, jh', st.heap)
            else none
          | _ => none
      -- Per-instance, bounds-checked UIntArray backed by JVM HeapObj.intArray
      | "kotlin/UIntArray", "constructor-impl", "(I)[I", [.i32 n] =>
        if n.toBitVec.slt 0#32 then none
        else
          let (addr, jh') := st.jvmHeap.alloc (.intArray (Array.replicate n.toNat 0))
          some (some (.heapRef addr), jh', st.heap)
      | "kotlin/UIntArray", "constructor-impl", "([I)[I", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.intArray _) => some (some (.heapRef addr), st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/UIntArray", "getSize-impl", "([I)I", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.intArray elems) => some (some (.i32 (UInt32.ofNat elems.size)), st.jvmHeap, st.heap)
        | _ => none
      | "java/util/Arrays", "copyOf", "([II)[I", [.heapRef srcAddr, .i32 newLen] =>
        if newLen.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? srcAddr with
          | some (.intArray srcElems) =>
            let copied := copyUInt32Array srcElems newLen.toNat
            let (outAddr, jh') := st.jvmHeap.alloc (.intArray copied)
            some (some (.heapRef outAddr), jh', st.heap)
          | _ => none
      | "kotlin/collections/ArraysKt", "copyInto", "([I[IIII)[I",
          [.heapRef srcAddr, .heapRef dstAddr, .i32 dstOff, .i32 startIdx, .i32 endIdx] =>
        if dstOff.toBitVec.slt 0#32 || startIdx.toBitVec.slt 0#32 || endIdx.toBitVec.slt 0#32 then none
        else
          match st.jvmHeap.get? srcAddr, st.jvmHeap.get? dstAddr with
          | some (.intArray srcArr), some (.intArray dstArr) =>
            let sNat := startIdx.toNat
            let eNat := endIdx.toNat
            let dNat := dstOff.toNat
            if sNat ≤ eNat && eNat ≤ srcArr.size && dNat + (eNat - sNat) ≤ dstArr.size then
              let dstArr' := copyIntoUInt32Array srcArr dstArr dNat sNat (eNat - sNat)
              let jh' := st.jvmHeap.set dstAddr (.intArray dstArr')
              some (some (.heapRef dstAddr), jh', st.heap)
            else none
          | _, _ => none
      | "kotlin/collections/ArraysKt", "asSequence", "([Ljava/lang/Object;)Lkotlin/sequences/Sequence;",
          [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          some (some (.ext (.objSeq (sbToOptStrList elems.toList))), st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/collections/CollectionsKt", "emptyList", "()Ljava/util/List;", [] =>
        let (addr, jh') := st.jvmHeap.alloc (.instance emptyListCls [])
        some (some (.heapRef addr), jh', sbSetList st.heap addr #[])
      | "kotlin/collections/CollectionsKt", "listOf", "(Ljava/lang/Object;)Ljava/util/List;", [elem] =>
        let (addr, jh') := st.jvmHeap.alloc (.instance singletonListCls [])
        some (some (.heapRef addr), jh', sbSetList st.heap addr #[elem])
      | "kotlin/sequences/SequencesKt", "toList", "(Lkotlin/sequences/Sequence;)Ljava/util/List;",
          [.ext (.lineSeq ls)] =>
        some (some (.ext (.lineList ls)), st.jvmHeap, st.heap)
      | "kotlin/sequences/SequencesKt", "map",
          "(Lkotlin/sequences/Sequence;Lkotlin/jvm/functions/Function1;)Lkotlin/sequences/Sequence;",
          [.ext (.objSeq elems), .ext (.fn1 t)] =>
        some (some (.ext (.mappedSeq elems t)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", [.i64 v] =>
        some (some (.i64 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", [.i64 v] =>
        some (some (.ext (.boxedOffset v)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", [.i64 p] =>
        some (some (.i32 (unpackIntOffsetX p)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", [.i64 p] =>
        some (some (.i32 (unpackIntOffsetY p)), st.jvmHeap, st.heap)
      -- Serializer helper bridges
      | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt", "codePointToChar-WZ4Q5Ns", "(I)C",
          [.i32 cp] =>
        some (some (.i32 (codePointToCharModel cp)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt", "toLeanCells",
          "(Ljava/util/Collection;)[J", [.ext (.offsetSet cells)] =>
        let (addr, jh') := st.jvmHeap.alloc (.longArray (cells.map leanCellKeyFromOffset).toArray)
        some (some (.heapRef addr), jh', st.heap)
      | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt", "leanCellsToOffsets-QwZRm1k",
          "([J)Ljava/util/Set;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.longArray ks) =>
          some (some (.ext (.offsetSet (sbHashSetAcc [] ks.toList))), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/CellStateKt", "CellState",
          "(Ljava/util/Set;)Lcom/alexvanyo/composelife/model/CellState;", [.ext (.offsetSet cells)] =>
        some (some (.ext (.cellState cells)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellStateKt", "emptyCellState",
          "()Lcom/alexvanyo/composelife/model/CellState;", [] =>
        some (some (.ext (.cellState [])), st.jvmHeap, st.heap)
      -- All 10 parameterized Lean serializer/deserializer hooks
      | "com/alexvanyo/composelife/model/PlaintextLeanKt", "f_Algorithm_deserializePlaintext",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/PlaintextResult;", [.strArr xs] =>
        some (some (.ext (.ptResult (env.deserializePlaintext xs.toList))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextLeanKt", "f_Algorithm_deserializePlaintext",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/PlaintextResult;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray "java/lang/String" elems) =>
          match sbExtractStringsList elems.toList with
          | some lines => some (some (.ext (.ptResult (env.deserializePlaintext lines))), st.jvmHeap, st.heap)
          | none => none
        | _ => none
      | "com/alexvanyo/composelife/model/PlaintextLeanKt", "f_Algorithm_serializePlaintextCells-QwZRm1k",
          "([J)[Ljava/lang/Object;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.longArray ks) =>
          let outLines := env.serializePlaintextCells ks.toList
          let (outAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" (outLines.map Jvm.JvmVal.str).toArray)
          some (some (.heapRef outAddr), jh', st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/Life106LeanKt", "f_Algorithm_deserializeLife106",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/Life106Result;", [.strArr xs] =>
        some (some (.ext (.l106Result (env.deserializeLife106 xs.toList))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106LeanKt", "f_Algorithm_deserializeLife106",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/Life106Result;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray "java/lang/String" elems) =>
          match sbExtractStringsList elems.toList with
          | some lines => some (some (.ext (.l106Result (env.deserializeLife106 lines))), st.jvmHeap, st.heap)
          | none => none
        | _ => none
      | "com/alexvanyo/composelife/model/Life106LeanKt", "f_Algorithm_serializeLife106-QwZRm1k",
          "([J)[Ljava/lang/Object;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.longArray ks) =>
          let outLines := env.serializeLife106 ks.toList
          let (outAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" (outLines.map Jvm.JvmVal.str).toArray)
          some (some (.heapRef outAddr), jh', st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/Life105LeanKt", "f_Algorithm_deserializeLife105",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/Life105Result;", [.strArr xs] =>
        some (some (.ext (.l105Result (env.deserializeLife105 xs.toList))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105LeanKt", "f_Algorithm_deserializeLife105",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/Life105Result;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray "java/lang/String" elems) =>
          match sbExtractStringsList elems.toList with
          | some lines => some (some (.ext (.l105Result (env.deserializeLife105 lines))), st.jvmHeap, st.heap)
          | none => none
        | _ => none
      | "com/alexvanyo/composelife/model/Life105LeanKt", "f_Algorithm_serializeLife105-QwZRm1k",
          "([J)[Ljava/lang/Object;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.longArray ks) =>
          let outLines := env.serializeLife105 ks.toList
          let (outAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" (outLines.map Jvm.JvmVal.str).toArray)
          some (some (.heapRef outAddr), jh', st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/RleLeanKt", "f_Algorithm_deserializeRLE",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/RLEResult;", [.strArr xs] =>
        some (some (.ext (.rleResult (env.deserializeRLE xs.toList))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RleLeanKt", "f_Algorithm_deserializeRLE",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/RLEResult;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray "java/lang/String" elems) =>
          match sbExtractStringsList elems.toList with
          | some lines => some (some (.ext (.rleResult (env.deserializeRLE lines))), st.jvmHeap, st.heap)
          | none => none
        | _ => none
      | "com/alexvanyo/composelife/model/RleLeanKt", "f_Algorithm_serializeRLECells-QwZRm1k",
          "([J)[Ljava/lang/Object;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.longArray ks) =>
          let outLines := env.serializeRLECells ks.toList
          let (outAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" (outLines.map Jvm.JvmVal.str).toArray)
          some (some (.heapRef outAddr), jh', st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_deserializeMacrocell",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/MacrocellResult;", [.strArr xs] =>
        some (some (.ext (.mcResult (env.deserializeMacrocell xs.toList))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_deserializeMacrocell",
          "([Ljava/lang/String;)Lcom/alexvanyo/composelife/model/MacrocellResult;", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray "java/lang/String" elems) =>
          match sbExtractStringsList elems.toList with
          | some lines => some (some (.ext (.mcResult (env.deserializeMacrocell lines))), st.jvmHeap, st.heap)
          | none => none
        | _ => none
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_serializeMacrocellDag-wZx4R44",
          "([Ljava/lang/Object;[I)[Ljava/lang/Object;", [.heapRef entriesAddr, .heapRef kidsAddr] =>
        match st.jvmHeap.get? entriesAddr, st.jvmHeap.get? kidsAddr with
        | some (.objArray _ entryVals), some (.intArray kidsArr) =>
          match sbExtractMacroCellsList entryVals.toList with
          | some entries =>
            let outLines := env.serializeMacrocellDag entries kidsArr.toList
            let (outAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" (outLines.map Jvm.JvmVal.str).toArray)
            some (some (.heapRef outAddr), jh', st.heap)
          | none => none
        | _, _ => none
      | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "toHashLifeCellState",
          "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
          [.ext (.cellState cells)] =>
        some (some (.ext (.hashLifeState (env.toHashLifeMacroCell cells))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "toHashLifeCellState",
          "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
          [.ext (.hashLifeState mc)] =>
        some (some (.ext (.hashLifeState mc)), st.jvmHeap, st.heap)
      -- Serialization message constructors
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "getUnexpectedEmptyFileMessage",
          "()Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;", [] =>
        some (some (.ext (.paramMsg .emptyFile)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "getRuleNotSupportedMessage",
          "()Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;", [] =>
        some (some (.ext (.paramMsg .ruleNotSupported)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "UnexpectedBlankLineMessage",
          "(I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;", [.i32 li] =>
        some (some (.ext (.paramMsg (.blankLine li))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "UnexpectedShortLineMessage",
          "(I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;", [.i32 li] =>
        some (some (.ext (.paramMsg (.shortLine li))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "UnexpectedCharacterMessage",
          "(CII)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
          [.i32 ch, .i32 li, .i32 ci] =>
        some (some (.ext (.paramMsg (.unexpectedChar ch li ci))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "UnexpectedInputMessage",
          "(Ljava/lang/String;II)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
          [.str inp, .i32 li, .i32 ci] =>
        some (some (.ext (.paramMsg (.unexpectedInput inp li ci))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "UnexpectedHeaderMessage",
          "(Ljava/lang/String;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
          [.str line] =>
        some (some (.ext (.paramMsg (.unexpectedHeader line))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "DuplicateTopLeftCoordinateMessage--gyyYBs",
          "(J)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;", [.i64 packed] =>
        some (some (.ext (.paramMsg (.duplicateTopLeft packed))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "UnexpectedNodeIdMessage",
          "(ILkotlin/ranges/IntRange;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
          [.i32 li, .heapRef rangeAddr] =>
        match st.jvmHeap.get? rangeAddr with
        | some (.instance "kotlin/ranges/IntRange" fields) =>
          match (fields.find? (·.1 == "start")).map Prod.snd,
                (fields.find? (·.1 == "endInclusive")).map Prod.snd with
          | some (.i32 rStart), some (.i32 rEnd) =>
            some (some (.ext (.paramMsg (.unexpectedNodeId li rStart rEnd))), st.jvmHeap, st.heap)
          | _, _ => none
        | _ => none
      | _, _, _, _ => none)
    (invokeDynamic := fun st bsmKind bsmArg _ _ =>
      match bsmKind with
      | "LambdaMetafactory" => some (some (.ext (.fn1 bsmArg)), st.jvmHeap, st.heap)
      | _ => none)

/-- Helper to inspect the list stored in a field (e.g. `"warnings"` or `"errors"`) of a heap object. -/
private def sbGetListField? (endSt : SBState) (addr : Nat) (field : String) : Option (Array SBVal) :=
  match sbGetField? endSt.jvmHeap addr field with
  | some (.heapRef listAddr) => sbGetList? endSt.heap listAddr
  | _ => none

/-- Helper to allocate an empty initialized `MacrocellDag` with custom initial `kids` capacity. -/
private def initEmptyDagState (kidsCap : Nat) : Nat × Nat × Nat × Nat × SerBridgeHeap × Jvm.JvmHeap SerBridgeExt :=
  let (entriesAddr, jh1) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.instance "java/util/ArrayList" [])
  let (kidsAddr, jh2) := jh1.alloc (.intArray (Array.replicate kidsCap 0))
  let (entryIdsAddr, jh3) := jh2.alloc (.instance "java/util/LinkedHashMap" [])
  let (dagAddr, jh4) := jh3.alloc (.instance dagCls
    [("entries", .heapRef entriesAddr), ("kids", .heapRef kidsAddr), ("entryIds", .heapRef entryIdsAddr)])
  let hp := sbSetMap (sbSetList {} entriesAddr #[]) entryIdsAddr []
  (dagAddr, entriesAddr, kidsAddr, entryIdsAddr, hp, jh4)

theorem serializer_codePointToChar_equiv (env : SerBridgeEnv) (cp : UInt32) :
    Jvm.runJvm (sbHooks env) 20 FixedFormatCellStateSerializerKt_codePointToChar_prog
      (initSBState [(0, .i32 cp)]) = some (.i32 (codePointToCharModel cp)) := by
  have hstep :
      Jvm.runJvm (sbHooks env) 20 FixedFormatCellStateSerializerKt_codePointToChar_prog
        (initSBState [(0, .i32 cp)]) =
      Jvm.runJvm (sbHooks env) 17 FixedFormatCellStateSerializerKt_codePointToChar_prog
        { initSBState [(0, .i32 cp)] with
          pc := 3,
          stack := [.i32 (if cp == 65535 then 0 else if cp < 65535 then 4294967295 else 1)] } := rfl
  rw [hstep]
  unfold codePointToCharModel
  by_cases heq : cp = 65535
  · subst heq; rfl
  · by_cases hlt : cp < 65535
    · have hle : cp ≤ 65535 := UInt32.le_of_lt hlt
      have hne : (cp == 65535) = false := beq_false_of_ne heq
      simp only [hne, hlt, hle, ↓reduceIte, Bool.false_eq_true]
      rfl
    · have hnotle : ¬ (cp ≤ 65535) := by
        intro hle
        exact hlt (UInt32.lt_of_le_of_ne hle heq)
      have hne : (cp == 65535) = false := beq_false_of_ne heq
      simp only [hne, hlt, hnotle, ↓reduceIte, Bool.false_eq_true]
      rfl

theorem serializer_toLeanCells_single_equiv (env : SerBridgeEnv) (off : UInt64) :
    ∃ arrAddr endSt,
      Jvm.runJvmRes (sbHooks env) 120 FixedFormatCellStateSerializerKt_toLeanCells_prog
        (initSBState [(0, .ext (.offsetSet [off]))]) =
        some (.heapRef arrAddr, endSt) ∧
      endSt.jvmHeap.get? arrAddr = some (.longArray #[leanCellKeyFromOffset off]) := by
  refine ⟨0, _, rfl, ?_⟩
  change some (Jvm.HeapObj.longArray #[
    (UInt64.ofBitVec ((unpackIntOffsetX off).toBitVec.signExtend 64) &&& 4294967295) <<< 32 |||
    (UInt64.ofBitVec ((unpackIntOffsetY off).toBitVec.signExtend 64) &&& 4294967295)
  ]) = some (Jvm.HeapObj.longArray #[leanCellKeyFromOffset off])
  rw [i2l_and_low32, i2l_and_low32]
  rfl

theorem serializer_leanCellsToOffsets_single_equiv (env : SerBridgeEnv) (key : UInt64) :
    let (arrAddr, jh0) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.longArray #[key])
    ∃ setAddr endSt,
      Jvm.runJvmRes (sbHooks env) 120 FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog
        (initSBState [(0, .heapRef arrAddr)] {} jh0) =
        some (.heapRef setAddr, endSt) ∧
      sbGetHashSet? endSt.heap setAddr = some [offsetFromLeanCellKey key] := by
  refine ⟨1, _, rfl, ?_⟩
  change some [(UInt64.ofBitVec ((key >>> 32).toUInt32.toBitVec.signExtend 64) <<< 32 |||
    (UInt64.ofBitVec (key.toUInt32.toBitVec.signExtend 64) &&& 4294967295))] =
    some [offsetFromLeanCellKey key]
  unfold offsetFromLeanCellKey packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

private instance (env : SerBridgeEnv) : Jvm.HasDefaultIsZero (sbHooks env) where
  isZero?_eq := rfl

private theorem sb_u32_slt_zero_of_lt (n : Nat) (hn : n < 2 ^ 31) :
    (UInt32.ofNat n).toBitVec.slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  have h0 : (0#32).toInt = 0 := rfl
  have hn' : (UInt32.ofNat n).toBitVec.toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat n).toBitVec.toNat = n := by change n % 4294967296 = n; omega
    rw [hto]
    split
    · rfl
    · omega
  rw [h0, hn']; exact decide_eq_false (by omega)

private theorem sb_u32_sle_of_lt (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hab : a < b) :
    (UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec = false := by
  rw [BitVec.sle_eq_decide]
  have ha' : (UInt32.ofNat a).toBitVec.toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat a).toBitVec.toNat = a := by change a % 4294967296 = a; omega
    rw [hto]
    split
    · rfl
    · omega
  have hb' : (UInt32.ofNat b).toBitVec.toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat b).toBitVec.toNat = b := by change b % 4294967296 = b; omega
    rw [hto]
    split
    · rfl
    · omega
  rw [ha', hb']; exact decide_eq_false (by omega)

private theorem sb_fast_step (env : SerBridgeEnv) {f pc : Nat}
    {prog : List Jvm.JvmInstr} {instr : Jvm.JvmInstr} {rest : List Jvm.JvmInstr}
    {stk stk' : List SBVal} {ls ls' : Nat → SBVal}
    {jh jh' : Jvm.JvmHeap SerBridgeExt} {hp hp' : SerBridgeHeap}
    (hnb : Jvm.isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr (sbHooks env) instr ⟨pc, stk, ls, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk', ls', jh', hp'⟩)) :
    Jvm.runJvmResFast (sbHooks env) (f + 1) prog pc (instr :: rest) ⟨pc, stk, ls, jh, hp⟩ =
    Jvm.runJvmResFast (sbHooks env) f prog (pc + 1) rest ⟨pc + 1, stk', ls', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch (sbHooks env) f prog pc instr rest ⟨pc, stk, ls, jh, hp⟩ hnb hno]
  rw [hstep]
  simp only [↓reduceIte]

private theorem sb_fast_aload (env : SerBridgeEnv) {f pc slot : Nat} {prog rest : List Jvm.JvmInstr}
    {v : SBVal} {stk : List SBVal} {ls : Nat → SBVal}
    {jh : Jvm.JvmHeap SerBridgeExt} {hp : SerBridgeHeap} (hv : ls slot = v) :
    Jvm.runJvmResFast (sbHooks env) (f + 1) prog pc (.aload slot :: rest) ⟨pc, stk, ls, jh, hp⟩ =
    Jvm.runJvmResFast (sbHooks env) f prog (pc + 1) rest ⟨pc + 1, v :: stk, ls, jh, hp⟩ :=
  sb_fast_step env rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [hv])

private theorem sb_fast_iload (env : SerBridgeEnv) {f pc slot : Nat} {prog rest : List Jvm.JvmInstr}
    {v : UInt32} {stk : List SBVal} {ls : Nat → SBVal}
    {jh : Jvm.JvmHeap SerBridgeExt} {hp : SerBridgeHeap} (hv : ls slot = .i32 v) :
    Jvm.runJvmResFast (sbHooks env) (f + 1) prog pc (.iload slot :: rest) ⟨pc, stk, ls, jh, hp⟩ =
    Jvm.runJvmResFast (sbHooks env) f prog (pc + 1) rest ⟨pc + 1, .i32 v :: stk, ls, jh, hp⟩ :=
  sb_fast_step env rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [hv])

private theorem sb_mkSimpleHooks_invokeInterface_some {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {ret : Jvm.JvmVal Ext}
    {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hcall : invokeInterface st cls method desc args = some (some ret, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeInterface
        st cls method desc =
      Sum.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]; rw [hpop]; dsimp only; rw [hcall]

private theorem sb_mkSimpleHooks_invokeStatic_void {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc) st.stack = some (args, rest))
    (hcall : invokeStatic st cls method desc args = some (none, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeStatic
        st cls method desc =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]; rw [hpop]; dsimp only; rw [hcall]

private theorem sb_mkSimpleHooks_invokeSpecial_void {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hcall : invokeSpecial st cls method desc args = some (none, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt resolveStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt).stepInvokeSpecial
        st cls method desc =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]; rw [hpop]; dsimp only; rw [hcall]

private theorem sb_array_set_pref (pref : List UInt64) (n : Nat) (v : UInt64) :
    (Array.mk (pref ++ List.replicate (n + 1) (0 : UInt64))).set pref.length v (by simp) =
      Array.mk ((pref ++ [v]) ++ List.replicate n (0 : UInt64)) := by
  apply Array.toList_inj.mp
  simp only [Array.toList_set, List.replicate_succ]
  rw [List.set_append]
  simp [List.append_assoc]

private theorem sb_toLeanCells_loop (env : SerBridgeEnv) :
    ∀ (rem pref : List UInt64), pref.length + rem.length < 2 ^ 31 →
      ∀ (locs : Nat → SBVal) (extra : Nat),
        locs 1 = .heapRef 0 →
        locs 4 = .i32 (UInt32.ofNat pref.length) →
        locs 5 = .ext (.iterRef 0) →
        ∃ endSt,
          Jvm.runJvmResFast (sbHooks env) (46 * rem.length + 6 + extra)
            FixedFormatCellStateSerializerKt_toLeanCells_prog 17
            (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 17)
            ⟨17, [], locs,
             { objects := #[.longArray (Array.mk (pref ++ List.replicate rem.length 0))] },
             { iters := [(0, rem)], nextIterId := 1 }⟩ =
            some (.heapRef 0, endSt) ∧
          endSt.jvmHeap.get? 0 = some (.longArray (Array.mk (pref ++ rem.map leanCellKeyFromOffset)))
  | [], pref, _, locs, extra, h1, _, h5 => by
    let jh : Jvm.JvmHeap SerBridgeExt := { objects := #[.longArray (Array.mk (pref ++ List.replicate 0 0))] }
    let hp : SerBridgeHeap := { iters := [(0, [])], nextIterId := 1 }
    have hrun :
        Jvm.runJvmResFast (sbHooks env) (46 * 0 + 6 + extra)
          FixedFormatCellStateSerializerKt_toLeanCells_prog 17
          (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 17)
          ⟨17, [], locs, jh, hp⟩ =
        some (.heapRef 0, ⟨66, [.heapRef 0], locs, jh, hp⟩) := by
      rw [show 46 * 0 + 6 + extra = (extra + 5) + 1 by omega]
      conv => lhs; arg 5; whnf
      rw [sb_fast_aload env h5]
      rw [show extra + 5 = (extra + 4) + 1 from rfl]
      rw [sb_fast_step env rfl (by simp) (by
        change (sbHooks env).stepInvokeInterface ⟨18, [.ext (.iterRef 0)], locs, jh, hp⟩
          "java/util/Iterator" "hasNext" "()Z" = _
        unfold sbHooks
        exact sb_mkSimpleHooks_invokeInterface_some (args := [.ext (.iterRef 0)]) (rest := []) (ret := .i32 0) rfl rfl)]
      rw [show extra + 4 = (extra + 3) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch (sbHooks env) rfl]
      conv => lhs; arg 5; whnf
      rw [show extra + 3 = (extra + 2) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      rw [show extra + 2 = (extra + 1) + 1 from rfl, sb_fast_aload env h1]
      rfl
    refine ⟨_, hrun, ?_⟩
    simp [jh]; rfl
  | x :: xs, pref, hlen, locs, extra, h1, h4, h5 => by
    let idx := UInt32.ofNat pref.length
    have hidxToNat : idx.toNat = pref.length := Nat.mod_eq_of_lt (by omega : pref.length < 4294967296)
    have hidxSlt0 : idx.toBitVec.slt 0#32 = false := sb_u32_slt_zero_of_lt pref.length (by omega)
    have hidxGe0 : (0#32).sle idx.toBitVec = true := by
      rw [BitVec.sle_eq_decide]
      rw [BitVec.slt_eq_decide] at hidxSlt0
      have hnot : ¬ (idx.toBitVec.toInt < (0#32).toInt) := of_decide_eq_false hidxSlt0
      exact decide_eq_true (by omega)
    have hinc : idx + 1 = UInt32.ofNat (pref.length + 1) := by simp [idx, UInt32.ofNat_add]
    let jh0 : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[.longArray (Array.mk (pref ++ List.replicate (xs.length + 1) 0))] }
    let jh1 : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[.longArray (Array.mk ((pref ++ [leanCellKeyFromOffset x]) ++ List.replicate xs.length 0))] }
    let hp0 : SerBridgeHeap := { iters := [(0, x :: xs)], nextIterId := 1 }
    let hp1 : SerBridgeHeap := { iters := [(0, xs)], nextIterId := 1 }
    let locs27 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 6 (.ext (.boxedOffset x)))
      4 (.i32 (UInt32.ofNat (pref.length + 1)))) 7 (.i32 idx)
    let locs60 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs27 8 (.i64 x)) 10 (.i32 idx)) 11 (.i32 0)
    let f := 46 * xs.length + 6 + extra
    have hstep1 :
        Jvm.runJvmResFast (sbHooks env) (f + 46)
          FixedFormatCellStateSerializerKt_toLeanCells_prog 17
          (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 17)
          ⟨17, [], locs, jh0, hp0⟩ =
        Jvm.runJvmResFast (sbHooks env) f
          FixedFormatCellStateSerializerKt_toLeanCells_prog 17
          (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 17)
          ⟨17, [], locs60, jh1, hp1⟩ := by
      conv => lhs; arg 5; whnf
      -- PC 17: aload 5
      rw [show f + 46 = (f + 45) + 1 from rfl, sb_fast_aload env h5]
      -- PC 18: hasNext -> 1
      rw [show f + 45 = (f + 44) + 1 from rfl]
      rw [sb_fast_step env rfl (by simp) (by
        change (sbHooks env).stepInvokeInterface ⟨18, [.ext (.iterRef 0)], locs, jh0, hp0⟩
          "java/util/Iterator" "hasNext" "()Z" = _
        unfold sbHooks
        exact sb_mkSimpleHooks_invokeInterface_some (args := [.ext (.iterRef 0)]) (rest := []) (ret := .i32 1) rfl rfl)]
      -- PC 19: ifeq 64 -> fallthrough
      rw [show f + 44 = (f + 43) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough (sbHooks env) (by decide)]
      -- PC 20: aload 5
      rw [show f + 43 = (f + 42) + 1 from rfl, sb_fast_aload env h5]
      -- PC 21: next -> .ext (.boxedOffset x), hp1
      rw [show f + 42 = (f + 41) + 1 from rfl]
      rw [sb_fast_step env rfl (by simp) (by
        change (sbHooks env).stepInvokeInterface ⟨21, [.ext (.iterRef 0)], locs, jh0, hp0⟩
          "java/util/Iterator" "next" "()Ljava/lang/Object;" = _
        unfold sbHooks
        exact sb_mkSimpleHooks_invokeInterface_some (args := [.ext (.iterRef 0)]) (rest := [])
          (ret := .ext (.boxedOffset x)) (jh' := jh0) (hp' := hp1) rfl rfl)]
      -- PC 22: astore 6
      rw [show f + 41 = (f + 40) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      -- PC 23: iload 4
      rw [show f + 40 = (f + 39) + 1 from rfl, sb_fast_iload env (v := idx) (by simp [Jvm.setLocal, h4, idx])]
      -- PC 24: iinc 4 1
      rw [show f + 39 = (f + 38) + 1 from rfl, sb_fast_step env
        (stk' := [.i32 idx])
        (ls' := Jvm.setLocal (Jvm.setLocal locs 6 (.ext (.boxedOffset x))) 4 (.i32 (UInt32.ofNat (pref.length + 1))))
        (jh' := jh0) (hp' := hp1) rfl (by simp) (by
        have hl4' : Jvm.setLocal locs 6 (.ext (.boxedOffset x)) 4 = .i32 idx := by simp [Jvm.setLocal, h4, idx]
        dsimp only [Jvm.stepInstr]; rw [hl4']; dsimp only [Jvm.JvmVal.asI32?]
        have h1u : Int32.toUInt32 1 = 1 := rfl
        rw [h1u, hinc])]
      -- PC 25..26: istore 7, iload 7
      rw [show f + 38 = (f + 37) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      rw [show f + 37 = (f + 36) + 1 from rfl, sb_fast_iload env (v := idx) (by simp [Jvm.setLocal])]
      -- PC 27: ifge 29 -> branches to 29 since idx >= 0
      rw [show f + 36 = (f + 35) + 1 from rfl]
      rw [Jvm.runJvmResFast_at_branch_cons (sbHooks env) (f + 35) _ _ (.ifge 29) _ _ rfl]
      dsimp only [Jvm.isBranchInstr, Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
      rw [hidxGe0]; simp only [↓reduceIte]
      -- PC 29..36: iload 7, aload 6, checkcast, unbox-impl, lstore 8, istore 10, iconst 0, istore 11
      rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 8 (f + 35)]
      change Jvm.runJvmResFast (sbHooks env) (f + 27) FixedFormatCellStateSerializerKt_toLeanCells_prog 37
        (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 37) ⟨37, [], locs60, jh0, hp1⟩ = _
      conv => lhs; arg 5; whnf
      -- PC 37: aload 1
      rw [show f + 27 = (f + 26) + 1 from rfl, sb_fast_aload env (v := .heapRef 0) (by simp [locs60, locs27, Jvm.setLocal, h1])]
      -- PC 38..59 (18 steps with 2 peepholes = 22 fuel): pushes idx and leanCellKeyFromOffset x
      rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 18 (f + 26)]
      change Jvm.runJvmResFast (sbHooks env) (f + 4) FixedFormatCellStateSerializerKt_toLeanCells_prog 60
        (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 60)
        ⟨60, [.i64 (leanCellKeyFromOffset x), .i32 idx, .heapRef 0], locs60, jh0, hp1⟩ = _
      conv => lhs; arg 5; whnf
      -- PC 60: ULongArray.set-k8EXiF4
      rw [show f + 4 = (f + 3) + 1 from rfl]
      rw [sb_fast_step env rfl (by simp) (by
        change (sbHooks env).stepInvokeStatic
          ⟨60, [.i64 (leanCellKeyFromOffset x), .i32 idx, .heapRef 0], locs60, jh0, hp1⟩
          "kotlin/ULongArray" "set-k8EXiF4" "([JIJ)V" = _
        unfold sbHooks
        apply sb_mkSimpleHooks_invokeStatic_void
          (args := [.heapRef 0, .i32 idx, .i64 (leanCellKeyFromOffset x)]) (rest := []) (jh' := jh1) (hp' := hp1) rfl
        change (if idx.toBitVec.slt 0#32 then none
          else match jh0.get? 0 with
            | some (.longArray arr) =>
              if h : idx.toNat < arr.size then
                some (none, jh0.set 0 (.longArray (arr.set idx.toNat (leanCellKeyFromOffset x) h)), hp1)
              else none
            | _ => none) = _
        rw [hidxSlt0]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if h : idx.toNat < (Array.mk (pref ++ List.replicate (xs.length + 1) 0)).size then
            some (none, jh0.set 0 (.longArray ((Array.mk (pref ++ List.replicate (xs.length + 1) 0)).set idx.toNat (leanCellKeyFromOffset x) h)), hp1)
          else none) = _
        have hlt : idx.toNat < (Array.mk (pref ++ List.replicate (xs.length + 1) 0)).size := by simp [hidxToNat]
        simp only [hlt, ↓reduceDIte]
        congr 2
        have hset : (Array.mk (pref ++ List.replicate (xs.length + 1) 0)).set idx.toNat (leanCellKeyFromOffset x) hlt =
            Array.mk ((pref ++ [leanCellKeyFromOffset x]) ++ List.replicate xs.length 0) := by
          simp only [hidxToNat]; exact sb_array_set_pref pref xs.length (leanCellKeyFromOffset x)
        rw [hset]; rfl)]
      -- PC 61..62: nop, nop
      rw [show f + 3 = (f + 2) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      rw [show f + 2 = (f + 1) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      -- PC 63: goto 17
      rw [Jvm.runJvmResFast_goto (sbHooks env)]
    obtain ⟨endSt, hrec, hget⟩ := sb_toLeanCells_loop env xs (pref ++ [leanCellKeyFromOffset x])
      (by simp at hlen ⊢; omega) locs60 extra
      (by simp [locs60, locs27, Jvm.setLocal, h1])
      (by simp [locs60, locs27, Jvm.setLocal])
      (by simp [locs60, locs27, Jvm.setLocal, h5])
    refine ⟨endSt, ?_, ?_⟩
    · rw [show 46 * (x :: xs).length + 6 + extra = f + 46 by simp [f]; omega]
      exact hstep1.trans hrec
    · simpa [List.append_assoc] using hget

theorem serializer_toLeanCells_equiv (env : SerBridgeEnv) (cells : List UInt64)
    (hlen : cells.length < 2 ^ 31) :
    ∃ arrAddr endSt,
      Jvm.runJvmRes (sbHooks env) (46 * cells.length + 23)
        FixedFormatCellStateSerializerKt_toLeanCells_prog
        (initSBState [(0, .ext (.offsetSet cells))]) =
        some (.heapRef arrAddr, endSt) ∧
      endSt.jvmHeap.get? arrAddr = some (.longArray (cells.map leanCellKeyFromOffset).toArray) := by
  let st0 := initSBState [(0, .ext (.offsetSet cells))]
  let jh17 : Jvm.JvmHeap SerBridgeExt :=
    { objects := #[.longArray (Array.mk ([] ++ List.replicate cells.length 0))] }
  let hp17 : SerBridgeHeap := { iters := [(0, cells)], nextIterId := 1 }
  let locs17 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    1 (.heapRef 0)) 2 (.ext (.offsetSet cells))) 3 (.i32 0)) 4 (.i32 0)) 5 (.ext (.iterRef 0))
  have hpre :
      Jvm.runJvmResFast (sbHooks env) (46 * cells.length + 23)
        FixedFormatCellStateSerializerKt_toLeanCells_prog 0
        FixedFormatCellStateSerializerKt_toLeanCells_prog st0 =
      Jvm.runJvmResFast (sbHooks env) (46 * cells.length + 6 + 0)
        FixedFormatCellStateSerializerKt_toLeanCells_prog 17
        (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 17)
        ⟨17, [], locs17, jh17, hp17⟩ := by
    let f := 46 * cells.length + 6
    rw [show 46 * cells.length + 23 = f + 17 by omega, show 46 * cells.length + 6 + 0 = f by omega]
    rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 5 (f + 17)]
    change Jvm.runJvmResFast (sbHooks env) (f + 12) FixedFormatCellStateSerializerKt_toLeanCells_prog 5
      (FixedFormatCellStateSerializerKt_toLeanCells_prog.drop 5)
      ⟨5, [.i32 (UInt32.ofNat cells.length)], st0.locals, {}, {}⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 5: ULongArray.constructor-impl(I)[J
    rw [show f + 12 = (f + 11) + 1 from rfl]
    rw [sb_fast_step env rfl (by simp) (by
      change (sbHooks env).stepInvokeStatic ⟨5, [.i32 (UInt32.ofNat cells.length)], st0.locals, {}, {}⟩
        "kotlin/ULongArray" "constructor-impl" "(I)[J" = _
      unfold sbHooks
      apply mkSimpleHooks_stepInvokeStatic_some (args := [.i32 (UInt32.ofNat cells.length)])
        (rest := []) (ret := .heapRef 0) (jh' := jh17) (hp' := {}) rfl
      change (if (UInt32.ofNat cells.length).toBitVec.slt 0#32 then none
        else
          let (addr, h1) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.longArray (Array.replicate (UInt32.ofNat cells.length).toNat 0))
          some (some (Jvm.JvmVal.heapRef addr), h1, ({} : SerBridgeHeap))) = _
      rw [sb_u32_slt_zero_of_lt cells.length hlen]
      have htn : (UInt32.ofNat cells.length).toNat = cells.length :=
        Nat.mod_eq_of_lt (by omega : cells.length < 4294967296)
      simp [htn, jh17, Jvm.JvmHeap.alloc])]
    rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 11 (f + 11)]
    rfl
  obtain ⟨endSt, hloop, hget⟩ := sb_toLeanCells_loop env cells [] (by simpa using hlen) locs17 0
    (by simp [locs17, Jvm.setLocal]) (by simp [locs17, Jvm.setLocal]) (by simp [locs17, Jvm.setLocal])
  refine ⟨0, endSt, Jvm.runJvmRes_of_runJvmResFast0 (sbHooks env) _ _ _ _ rfl (hpre.trans hloop), ?_⟩
  simpa using hget

private theorem sb_offsetFromLeanCellKey_eq (key : UInt64) :
    offsetFromLeanCellKey key = key := by
  unfold offsetFromLeanCellKey packIntOffset
  rw [u32_toUInt64_and_low32]
  cases key with | ofBitVec kb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change (((kb.ushiftRight 32).setWidth 32 |>.setWidth 64) <<< (32 : Nat) |||
    (kb.setWidth 32).setWidth 64)[i] = kb[i]
  by_cases hlt : i < 32
  · simp [hlt, hi, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem]
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hlt, hi, hsub, hadd, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem]

private theorem sbHashSetAcc_of_nodup (acc keys : List UInt64) (hnd : keys.Nodup)
    (hdisj : ∀ k ∈ keys, acc.contains (offsetFromLeanCellKey k) = false) :
    sbHashSetAcc acc keys = acc ++ keys.map offsetFromLeanCellKey := by
  induction keys generalizing acc with
  | nil => simp [sbHashSetAcc]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [sbHashSetAcc, hdisj k (by simp), Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ y ∈ ks, (acc ++ [offsetFromLeanCellKey k]).contains (offsetFromLeanCellKey y) = false := by
      intro y hy
      have h1 : acc.contains (offsetFromLeanCellKey y) = false := hdisj y (by simp [hy])
      have hne : offsetFromLeanCellKey y ≠ offsetFromLeanCellKey k := by
        rw [sb_offsetFromLeanCellKey_eq, sb_offsetFromLeanCellKey_eq]
        exact fun h => hnd.1 (h ▸ hy)
      simp only [List.contains_append, h1, Bool.false_or, List.contains_cons, List.contains_nil, Bool.or_false]
      exact beq_eq_false_iff_ne.mpr hne
    rw [ih (acc ++ [offsetFromLeanCellKey k]) hnd.2 hdisj']
    simp [List.append_assoc]

private theorem sb_leanCellsToOffsets_loop (env : SerBridgeEnv) (keys : List UInt64)
    (hlen : keys.length < 2 ^ 31) :
    let jh : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[.longArray (Array.mk keys), .instance "java/util/HashSet" []] }
    ∀ (k : Nat), k ≤ keys.length → ∀ (acc : List UInt64) (locs : Nat → SBVal) (extra : Nat),
      locs 0 = .heapRef 0 →
      locs 1 = .heapRef 1 →
      locs 2 = .i32 (UInt32.ofNat k) →
      locs 3 = .i32 (UInt32.ofNat keys.length) →
      ∃ endSt,
        Jvm.runJvmResFast (sbHooks env) (45 * (keys.length - k) + 6 + extra)
          FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 14
          (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 14)
          ⟨14, [], locs, jh, { hashSets := [(1, acc)] }⟩ =
          some (.heapRef 1, endSt) ∧
        sbGetHashSet? endSt.heap 1 = some (sbHashSetAcc acc (keys.drop k)) := by
  dsimp only
  let jh : Jvm.JvmHeap SerBridgeExt :=
    { objects := #[.longArray (Array.mk keys), .instance "java/util/HashSet" []] }
  intro k _hk
  induction hrem : keys.length - k generalizing k with
  | zero =>
    intro acc locs extra _h0 h1 h2 h3
    have hkeq : k = keys.length := by omega
    subst hkeq
    have hsle : (UInt32.ofNat keys.length).toBitVec.sle (UInt32.ofNat keys.length).toBitVec = true := by
      rw [BitVec.sle_eq_decide]; exact decide_eq_true (Int.le_refl _)
    have hrun :
        Jvm.runJvmResFast (sbHooks env) (45 * 0 + 6 + extra)
          FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 14
          (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 14)
          ⟨14, [], locs, jh, { hashSets := [(1, acc)] }⟩ =
        some (.heapRef 1, ⟨61, [.heapRef 1], locs, jh, { hashSets := [(1, acc)] }⟩) := by
      rw [show 45 * 0 + 6 + extra = (extra + 5) + 1 by omega]
      conv => lhs; arg 5; whnf
      rw [sb_fast_iload env h2]
      rw [show extra + 5 = (extra + 4) + 1 from rfl, sb_fast_iload env h3]
      rw [show extra + 4 = (extra + 3) + 1 from rfl]
      rw [Jvm.runJvmResFast_at_branch_cons (sbHooks env) (extra + 3) _ _ (.if_icmpge 59) _ _ rfl]
      dsimp only [Jvm.isBranchInstr, Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
      rw [hsle]; simp only [↓reduceIte]
      conv => lhs; arg 5; whnf
      rw [show extra + 3 = (extra + 2) + 1 from rfl, sb_fast_aload env h1]
      rw [show extra + 2 = (extra + 1) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      rfl
    refine ⟨_, hrun, ?_⟩
    simp [sbGetHashSet?, List.drop_eq_nil_of_le (Nat.le_refl _), sbHashSetAcc]
  | succ m ih =>
    intro acc locs extra h0 h1 h2 h3
    have hklt : k < keys.length := by omega
    have htn : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega : k < 4294967296)
    have hslt0 : (UInt32.ofNat k).toBitVec.slt 0#32 = false := sb_u32_slt_zero_of_lt k (by omega)
    have hsleF : (UInt32.ofNat keys.length).toBitVec.sle (UInt32.ofNat k).toBitVec = false :=
      sb_u32_sle_of_lt k keys.length (by omega) hlen hklt
    have hinc : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by simp [UInt32.ofNat_add]
    have hdrop : keys.drop k = keys[k] :: keys.drop (k + 1) := List.drop_eq_getElem_cons hklt
    let key := keys[k]
    let p := offsetFromLeanCellKey key
    let acc' := if acc.contains p then acc else acc ++ [p]
    let locs21 := Jvm.setLocal locs 4 (.i64 key)
    let locs55 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs21
      6 (.i32 (key >>> 32).toUInt32)) 7 (.i32 key.toUInt32)) 8 (.i32 0))
      9 (.i32 (key >>> 32).toUInt32)) 10 (.i32 key.toUInt32)) 11 (.i32 0)
    let locsNext := Jvm.setLocal locs55 2 (.i32 (UInt32.ofNat (k + 1)))
    let f := 45 * m + 6 + extra
    have hstep1 :
        Jvm.runJvmResFast (sbHooks env) (f + 45)
          FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 14
          (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 14)
          ⟨14, [], locs, jh, { hashSets := [(1, acc)] }⟩ =
        Jvm.runJvmResFast (sbHooks env) f
          FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 14
          (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 14)
          ⟨14, [], locsNext, jh, { hashSets := [(1, acc')] }⟩ := by
      conv => lhs; arg 5; whnf
      -- PC 14..15: iload 2, iload 3
      rw [show f + 45 = (f + 44) + 1 from rfl, sb_fast_iload env h2]
      rw [show f + 44 = (f + 43) + 1 from rfl, sb_fast_iload env h3]
      -- PC 16: if_icmpge 59 -> fallthrough
      rw [show f + 43 = (f + 42) + 1 from rfl]
      rw [Jvm.runJvmResFast_at_branch_cons (sbHooks env) (f + 42) _ _ (.if_icmpge 59) _ _ rfl]
      dsimp only [Jvm.isBranchInstr, Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
      rw [hsleF]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- PC 17..18: aload 0, iload 2
      rw [show f + 42 = (f + 41) + 1 from rfl, sb_fast_aload env h0]
      rw [show f + 41 = (f + 40) + 1 from rfl, sb_fast_iload env h2]
      -- PC 19: ULongArray.get-s-VKNKU
      rw [show f + 40 = (f + 39) + 1 from rfl]
      rw [sb_fast_step env rfl (by simp) (by
        change (sbHooks env).stepInvokeStatic
          ⟨19, [.i32 (UInt32.ofNat k), .heapRef 0], locs, jh, { hashSets := [(1, acc)] }⟩
          "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" = _
        unfold sbHooks
        apply mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 0, .i32 (UInt32.ofNat k)])
          (rest := []) (ret := .i64 key) (jh' := jh) (hp' := { hashSets := [(1, acc)] }) rfl
        change (if (UInt32.ofNat k).toBitVec.slt 0#32 then none
          else match jh.get? 0 with
            | some (.longArray arr) =>
              if h : (UInt32.ofNat k).toNat < arr.size then
                some (some (Jvm.JvmVal.i64 arr[(UInt32.ofNat k).toNat]), jh, ({ hashSets := [(1, acc)] } : SerBridgeHeap))
              else none
            | _ => none) = _
        rw [hslt0]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if h : (UInt32.ofNat k).toNat < (Array.mk keys).size then
            some (some (Jvm.JvmVal.i64 (Array.mk keys)[(UInt32.ofNat k).toNat]), jh, ({ hashSets := [(1, acc)] } : SerBridgeHeap))
          else none) = _
        have hltA : k < (Array.mk keys).size := hklt
        simp only [htn, hltA, ↓reduceDIte]; rfl)]
      -- PC 20: lstore 4
      rw [show f + 39 = (f + 38) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      -- PC 21: aload 1
      rw [show f + 38 = (f + 37) + 1 from rfl, sb_fast_aload env (v := .heapRef 1) (by simp [Jvm.setLocal, h1])]
      -- PC 22..54 (31 steps with 1 peephole = 33 fuel): unpacks p and boxes it
      rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 31 (f + 37)]
      have hpack : (UInt64.ofBitVec ((key >>> 32).toUInt32.toBitVec.signExtend 64) <<< 32 ||| key.toUInt32.toUInt64) = p := by
        unfold p offsetFromLeanCellKey packIntOffset
        rw [i2l_shl32, u32_toUInt64_and_low32]
      change Jvm.runJvmResFast (sbHooks env) (f + 4) FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 55
        (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 55)
        ⟨55, [.ext (.boxedOffset (UInt64.ofBitVec ((key >>> 32).toUInt32.toBitVec.signExtend 64) <<< 32 ||| key.toUInt32.toUInt64)),
              .heapRef 1], locs55, jh, { hashSets := [(1, acc)] }⟩ = _
      rw [hpack]
      conv => lhs; arg 5; whnf
      -- PC 55: HashSet.add
      rw [show f + 4 = (f + 3) + 1 from rfl]
      rw [sb_fast_step env rfl (by simp) (by
        change (sbHooks env).stepInvokeVirtual
          ⟨55, [.ext (.boxedOffset p), .heapRef 1], locs55, jh, { hashSets := [(1, acc)] }⟩
          "java/util/HashSet" "add" "(Ljava/lang/Object;)Z" = _
        unfold sbHooks
        apply mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef 1, .ext (.boxedOffset p)])
          (rest := []) (ret := .i32 (if acc.contains p then 0 else 1)) (jh' := jh)
          (hp' := { hashSets := [(1, acc')] }) rfl
        change (match jh.get? 1 with
          | some (.instance "java/util/HashSet" _) =>
            let cur := (sbGetHashSet? ({ hashSets := [(1, acc)] } : SerBridgeHeap) 1).getD []
            if cur.contains p then
              some (some (Jvm.JvmVal.i32 0), jh, ({ hashSets := [(1, acc)] } : SerBridgeHeap))
            else
              some (some (Jvm.JvmVal.i32 1), jh, sbSetHashSet ({ hashSets := [(1, acc)] } : SerBridgeHeap) 1 (cur ++ [p]))
          | _ => none) = _
        have hget1 : jh.get? 1 = some (.instance "java/util/HashSet" []) := rfl
        have hhs : (sbGetHashSet? ({ hashSets := [(1, acc)] } : SerBridgeHeap) 1).getD [] = acc := rfl
        rw [hget1]; dsimp only; rw [hhs]
        cases hc : acc.contains p
        · simp only [acc', hc, Bool.false_eq_true, ↓reduceIte, sbSetHashSet]; rfl
        · simp only [acc', hc, ↓reduceIte])]
      -- PC 56: pop
      rw [show f + 3 = (f + 2) + 1 from rfl, sb_fast_step env rfl (by simp) rfl]
      -- PC 57: iinc 2 1
      rw [show f + 2 = (f + 1) + 1 from rfl, sb_fast_step env
        (stk' := []) (ls' := locsNext) (jh' := jh) (hp' := { hashSets := [(1, acc')] }) rfl (by simp) (by
        have hl2' : locs55 2 = .i32 (UInt32.ofNat k) := by simp [locs55, locs21, Jvm.setLocal, h2]
        dsimp only [Jvm.stepInstr]; rw [hl2']; dsimp only [Jvm.JvmVal.asI32?]
        have h1u : Int32.toUInt32 1 = 1 := rfl
        rw [h1u, hinc])]
      -- PC 58: goto 14
      rw [Jvm.runJvmResFast_goto (sbHooks env)]
    obtain ⟨endSt, hrec, hget⟩ := ih (k + 1) (by omega) (by omega) acc' locsNext extra
      (by simp [locsNext, locs55, locs21, Jvm.setLocal, h0])
      (by simp [locsNext, locs55, locs21, Jvm.setLocal, h1])
      (by simp [locsNext, Jvm.setLocal])
      (by simp [locsNext, locs55, locs21, Jvm.setLocal, h3])
    refine ⟨endSt, ?_, ?_⟩
    · rw [show 45 * (m + 1) + 6 + extra = f + 45 by omega]
      exact hstep1.trans hrec
    · rw [hdrop, sbHashSetAcc]; exact hget

theorem serializer_leanCellsToOffsets_equiv (env : SerBridgeEnv) (keys : List UInt64)
    (hnd : keys.Nodup) (hlen : keys.length < 2 ^ 31) :
    let (arrAddr, jh0) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.longArray (Array.mk keys))
    ∃ setAddr endSt,
      Jvm.runJvmRes (sbHooks env) (45 * keys.length + 20)
        FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog
        (initSBState [(0, .heapRef arrAddr)] {} jh0) =
        some (.heapRef setAddr, endSt) ∧
      sbGetHashSet? endSt.heap setAddr = some (keys.map offsetFromLeanCellKey) := by
  dsimp only
  let jh0 : Jvm.JvmHeap SerBridgeExt := { objects := #[.longArray (Array.mk keys)] }
  let jh14 : Jvm.JvmHeap SerBridgeExt := { objects := #[.longArray (Array.mk keys), .instance "java/util/HashSet" []] }
  let st0 := initSBState [(0, .heapRef 0)] {} jh0
  let locs14 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    1 (.heapRef 1)) 2 (.i32 0)) 3 (.i32 (UInt32.ofNat keys.length))
  have hpre :
      Jvm.runJvmResFast (sbHooks env) (45 * keys.length + 20)
        FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 0
        FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog st0 =
      Jvm.runJvmResFast (sbHooks env) (45 * (keys.length - 0) + 6 + 0)
        FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 14
        (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 14)
        ⟨14, [], locs14, jh14, { hashSets := [(1, [])] }⟩ := by
    let f := 45 * keys.length + 6
    rw [show 45 * keys.length + 20 = f + 14 by omega, show 45 * (keys.length - 0) + 6 + 0 = f by omega]
    rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 7 (f + 14)]
    change Jvm.runJvmResFast (sbHooks env) (f + 7) FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog 7
      (FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog.drop 7)
      ⟨7, [.i32 (UInt32.ofNat keys.length), .heapRef 1, .heapRef 1], st0.locals, jh14, {}⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 7: HashSet.<init>(I)V
    rw [show f + 7 = (f + 6) + 1 from rfl]
    rw [sb_fast_step env rfl (by simp) (by
      change (sbHooks env).stepInvokeSpecial
        ⟨7, [.i32 (UInt32.ofNat keys.length), .heapRef 1, .heapRef 1], st0.locals, jh14, {}⟩
        "java/util/HashSet" "<init>" "(I)V" = _
      unfold sbHooks
      apply sb_mkSimpleHooks_invokeSpecial_void
        (args := [.heapRef 1, .i32 (UInt32.ofNat keys.length)]) (rest := [.heapRef 1])
        (jh' := jh14) (hp' := { hashSets := [(1, [])] }) rfl
      change (if (UInt32.ofNat keys.length).toBitVec.slt 0#32 then none
        else match jh14.get? 1 with
          | some (.instance "java/util/HashSet" _) =>
            some (none, jh14, sbSetHashSet ({} : SerBridgeHeap) 1 [])
          | _ => none) = _
      rw [sb_u32_slt_zero_of_lt keys.length hlen]
      rfl)]
    rw [Jvm.runJvmResFast_stepBlockChunk (sbHooks env) 6 (f + 6)]
    rfl
  obtain ⟨endSt, hloop, hget⟩ := sb_leanCellsToOffsets_loop env keys hlen 0 (Nat.zero_le _) [] locs14 0
    (by simp [locs14, st0, initSBState, Jvm.initJvmState, Jvm.setLocal])
    (by simp [locs14, Jvm.setLocal])
    (by simp [locs14, Jvm.setLocal])
    (by simp [locs14, Jvm.setLocal])
  refine ⟨1, endSt, Jvm.runJvmRes_of_runJvmResFast0 (sbHooks env) _ _ _ _ rfl (hpre.trans hloop), ?_⟩
  simp only [List.drop_zero] at hget
  rw [sbHashSetAcc_of_nodup [] keys hnd (fun _ _ => rfl), List.nil_append] at hget
  exact hget

/-- Helper to allocate a single serializer object at address 0. -/
private def allocSer (cls : String) : Jvm.JvmHeap SerBridgeExt :=
  { objects := #[.instance cls []] }

theorem serializer_plaintext_equiv (env : SerBridgeEnv) (s : String) (lines : List String)
    (cells keys : List UInt64) (li1 li2 cp ui uc : UInt32) :
    Jvm.runJvm (sbHooks env) 10 PlaintextCellStateSerializer_init_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer ptSerCls)) = some .unit ∧
    Jvm.runJvm (sbHooks env) 10 PlaintextCellStateSerializer_getFormat_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer ptSerCls)) = some (.ext (.formatObj "Plaintext")) ∧
    Jvm.runJvm (sbHooks env) 30 PlaintextCellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState cells))] {} (allocSer ptSerCls)) =
      some (.ext (.mappedSeq ((env.serializePlaintextCells (cells.map leanCellKeyFromOffset)).map some)
        "REF_invokeStatic com/alexvanyo/composelife/model/PlaintextCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    (let ptEnv : SerBridgeEnv := { env with
       deserializePlaintext := fun ls =>
         if ls == lines then
           { warnings := [.blankLine li1, .shortLine li2, .unexpectedChar cp ui uc], cells := keys }
         else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks ptEnv) 320 PlaintextCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer ptSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Plaintext")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" =
         some (.ext (.cellState (sbHashSetAcc [] keys))) ∧
       sbGetListField? endSt addr "warnings" = some #[
         .ext (.paramMsg (.blankLine li1)),
         .ext (.paramMsg (.shortLine li2)),
         .ext (.paramMsg (.unexpectedChar (codePointToCharModel cp) ui uc))
       ]) ∧
    Jvm.runJvm (sbHooks env) 15 PlaintextCellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbHooks env) 20 PlaintextCellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ptSerCls "format" = some (.ext (.formatObj "Plaintext"))) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, ⟨_, rfl, rfl⟩⟩
  · change some (Jvm.JvmVal.ext (SerBridgeExt.mappedSeq
      (sbToOptStrList ((env.serializePlaintextCells (cells.map leanCellKeyFromOffset)).map Jvm.JvmVal.str)) _)) = _
    rw [sbToOptStrList_map_str]
  · dsimp only
    have h17 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks { env with
          deserializePlaintext := fun ls =>
            if ls == lines then
              { warnings := [.blankLine li1, .shortLine li2, .unexpectedChar cp ui uc], cells := keys }
            else {} }) (fuel + 17) PlaintextCellStateSerializer_deserializeToCellState_prog
          (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer ptSerCls)) =
        Jvm.runJvmRes (sbHooks { env with
          deserializePlaintext := fun ls =>
            if ls == lines then
              { warnings := [.blankLine li1, .shortLine li2, .unexpectedChar cp ui uc], cells := keys }
            else {} }) fuel PlaintextCellStateSerializer_deserializeToCellState_prog
          { initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer ptSerCls) with
            pc := 17
            stack := [.ext (.ptResult (if lines == lines then
              { warnings := [.blankLine li1, .shortLine li2, .unexpectedChar cp ui uc], cells := keys }
            else {}))]
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer ptSerCls)).locals
              3 (.ext (.lineList lines))) 4 (.i32 0)) 5 (.ext (.lineList lines))
            jvmHeap := { objects := #[.instance ptSerCls [], .objArray "java/lang/String" #[]] } } := fun _ => rfl
    rw [show (320 : Nat) = 303 + 17 from rfl, h17 303]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨5, _, rfl, rfl, rfl, rfl⟩

theorem serializer_life106_equiv (env : SerBridgeEnv) (s hdrLine badLine : String)
    (lines : List String) (cells keys : List UInt64) (lineIdx : UInt32) :
    Jvm.runJvm (sbHooks env) 10 Life106CellStateSerializer_init_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer l106SerCls)) = some .unit ∧
    Jvm.runJvm (sbHooks env) 10 Life106CellStateSerializer_getFormat_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer l106SerCls)) = some (.ext (.formatObj "Life106")) ∧
    Jvm.runJvm (sbHooks env) 30 Life106CellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState cells))] {} (allocSer l106SerCls)) =
      some (.ext (.mappedSeq ((env.serializeLife106 (cells.map leanCellKeyFromOffset)).map some)
        "REF_invokeStatic com/alexvanyo/composelife/model/Life106CellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    -- Status.Ok -> Successful with cellState and empty warnings
    (let okEnv : SerBridgeEnv := { env with
       deserializeLife106 := fun ls => if ls == lines then { status := .ok, cells := keys } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks okEnv) 120 Life106CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Life106")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState (sbHashSetAcc [] keys))) ∧
       sbGetListField? endSt addr "warnings" = some #[]) ∧
    -- Status.EmptyFile -> Successful with empty cellState and emptyFile warning
    (let empEnv : SerBridgeEnv := { env with
       deserializeLife106 := fun ls => if ls == lines then { status := .emptyFile, cells := [] } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks empEnv) 120 Life106CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Life106")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState [])) ∧
       sbGetListField? endSt addr "warnings" = some #[.ext (.paramMsg .emptyFile)]) ∧
    -- Status.InvalidHeader -> Unsuccessful with header error
    (let hdrEnv : SerBridgeEnv := { env with
       deserializeLife106 := fun ls => if ls == lines then { status := .invalidHeader hdrLine } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks hdrEnv) 120 Life106CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedHeader hdrLine))]) ∧
    -- Status.InvalidLine -> Unsuccessful with input error
    (let lineEnv : SerBridgeEnv := { env with
       deserializeLife106 := fun ls => if ls == lines then { status := .invalidLine badLine lineIdx } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks lineEnv) 120 Life106CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedInput badLine lineIdx 0))]) ∧
    Jvm.runJvm (sbHooks env) 15 Life106CellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbHooks env) 20 Life106CellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? l106SerCls "format" = some (.ext (.formatObj "Life106"))) := by
  have stepDeser : ∀ (e : SerBridgeEnv) (fuel : Nat),
      Jvm.runJvmRes (sbHooks e) (fuel + 17) Life106CellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls)) =
      Jvm.runJvmRes (sbHooks e) fuel Life106CellStateSerializer_deserializeToCellState_prog
        { initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls) with
          pc := 17
          stack := [.ext (.l106Result (e.deserializeLife106 lines))]
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l106SerCls)).locals
            3 (.ext (.lineList lines))) 4 (.i32 0)) 5 (.ext (.lineList lines))
          jvmHeap := { objects := #[.instance l106SerCls [], .objArray "java/lang/String" #[]] } } := fun _ _ => rfl
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ⟨_, rfl, rfl⟩⟩
  · change some (Jvm.JvmVal.ext (SerBridgeExt.mappedSeq
      (sbToOptStrList ((env.serializeLife106 (cells.map leanCellKeyFromOffset)).map Jvm.JvmVal.str)) _)) = _
    rw [sbToOptStrList_map_str]
  · dsimp only
    rw [show (120 : Nat) = 103 + 17 from rfl, stepDeser _ 103]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨2, _, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (120 : Nat) = 103 + 17 from rfl, stepDeser _ 103]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨2, _, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (120 : Nat) = 103 + 17 from rfl, stepDeser _ 103]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨2, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (120 : Nat) = 103 + 17 from rfl, stepDeser _ 103]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨2, _, rfl, rfl, rfl⟩

theorem serializer_life105_equiv (env : SerBridgeEnv) (s wLine hdrLine errLine : String)
    (lines : List String) (cells keys : List UInt64) (wLi wCi errLi errCi : UInt32) :
    Jvm.runJvm (sbHooks env) 10 Life105CellStateSerializer_init_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer l105SerCls)) = some .unit ∧
    Jvm.runJvm (sbHooks env) 10 Life105CellStateSerializer_getFormat_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer l105SerCls)) = some (.ext (.formatObj "Life105")) ∧
    Jvm.runJvm (sbHooks env) 30 Life105CellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState cells))] {} (allocSer l105SerCls)) =
      some (.ext (.mappedSeq ((env.serializeLife105 (cells.map leanCellKeyFromOffset)).map some)
        "REF_invokeStatic com/alexvanyo/composelife/model/Life105CellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    -- Status.Ok with both Life105Warning variants -> Successful with cellState and mapped warnings
    (let okEnv : SerBridgeEnv := { env with
       deserializeLife105 := fun ls =>
         if ls == lines then
           { warnings := [.emptyFile, .unexpectedInput wLine wLi wCi], status := .ok, cells := keys }
         else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks okEnv) 260 Life105CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Life105")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState (sbHashSetAcc [] keys))) ∧
       sbGetListField? endSt addr "warnings" = some #[
         .ext (.paramMsg .emptyFile),
         .ext (.paramMsg (.unexpectedInput wLine wLi wCi))
       ]) ∧
    -- Status.InvalidHeader -> Unsuccessful propagating warnings + header error
    (let hdrEnv : SerBridgeEnv := { env with
       deserializeLife105 := fun ls =>
         if ls == lines then { warnings := [.emptyFile], status := .invalidHeader hdrLine } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks hdrEnv) 200 Life105CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[.ext (.paramMsg .emptyFile)] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedHeader hdrLine))]) ∧
    -- Status.RuleNotSupported -> Unsuccessful with ruleNotSupported error
    (let ruleEnv : SerBridgeEnv := { env with
       deserializeLife105 := fun ls =>
         if ls == lines then { warnings := [], status := .ruleNotSupported } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks ruleEnv) 160 Life105CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg .ruleNotSupported)]) ∧
    -- Status.UnexpectedInput -> Unsuccessful with input error
    (let inpEnv : SerBridgeEnv := { env with
       deserializeLife105 := fun ls =>
         if ls == lines then { warnings := [], status := .unexpectedInput errLine errLi errCi } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks inpEnv) 160 Life105CellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedInput errLine errLi errCi))]) ∧
    Jvm.runJvm (sbHooks env) 15 Life105CellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbHooks env) 20 Life105CellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? l105SerCls "format" = some (.ext (.formatObj "Life105"))) := by
  have stepDeser : ∀ (e : SerBridgeEnv) (fuel : Nat),
      Jvm.runJvmRes (sbHooks e) (fuel + 17) Life105CellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls)) =
      Jvm.runJvmRes (sbHooks e) fuel Life105CellStateSerializer_deserializeToCellState_prog
        { initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls) with
          pc := 17
          stack := [.ext (.l105Result (e.deserializeLife105 lines))]
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer l105SerCls)).locals
            3 (.ext (.lineList lines))) 4 (.i32 0)) 5 (.ext (.lineList lines))
          jvmHeap := { objects := #[.instance l105SerCls [], .objArray "java/lang/String" #[]] } } := fun _ _ => rfl
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ⟨_, rfl, rfl⟩⟩
  · change some (Jvm.JvmVal.ext (SerBridgeExt.mappedSeq
      (sbToOptStrList ((env.serializeLife105 (cells.map leanCellKeyFromOffset)).map Jvm.JvmVal.str)) _)) = _
    rw [sbToOptStrList_map_str]
  · dsimp only
    rw [show (260 : Nat) = 243 + 17 from rfl, stepDeser _ 243]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (200 : Nat) = 183 + 17 from rfl, stepDeser _ 183]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (160 : Nat) = 143 + 17 from rfl, stepDeser _ 143]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (160 : Nat) = 143 + 17 from rfl, stepDeser _ 143]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩

private theorem sbHooks_iteZ (env : SerBridgeEnv) (v : SBVal) (t e : Option SBVal) :
    (sbHooks env).iteZero? v t e =
      match (sbHooks env).isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [sbHooks, mkSimpleHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem sbHooks_iteNZ (env : SerBridgeEnv) (v : SBVal) (t e : Option SBVal) :
    (sbHooks env).iteNonZero? v t e =
      match (sbHooks env).isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [sbHooks, mkSimpleHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

set_option maxHeartbeats 600000 in
/-- `RunLengthEncodedCellStateSerializer.mapRLEWarning` matches `mapRLEWarningModel?` on all 5 warning branches. -/
theorem serializer_mapRLEWarning_equiv (env : SerBridgeEnv)
    (x y cp li ci : UInt32) (inp : String) (ch : Char)
    (hch : Jvm.utf16UnitToChar? (codePointToCharModel cp) = some ch) :
    Jvm.runJvm (sbHooks env) 25 RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning .emptyFile))] {} (allocSer rleSerCls)) =
      some (.ext (.paramMsg .emptyFile)) ∧
    Jvm.runJvm (sbHooks env) 45 RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.duplicateOffset x y)))] {} (allocSer rleSerCls)) =
      some (.ext (.paramMsg (.duplicateTopLeft (packIntOffset x y)))) ∧
    Jvm.runJvm (sbHooks env) 45 RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.unexpectedChar cp li ci)))] {} (allocSer rleSerCls)) =
      some (.ext (.paramMsg (.unexpectedChar (codePointToCharModel cp) li ci))) ∧
    Jvm.runJvm (sbHooks env) 45 RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.unexpectedInput inp li ci)))] {} (allocSer rleSerCls)) =
      some (.ext (.paramMsg (.unexpectedInput inp li ci))) ∧
    Jvm.runJvm (sbHooks env) 60 RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)) =
      some (.ext (.paramMsg (.unexpectedInput
        ("IndexedValue(index=" ++ Nat.repr (ci - 1).toNat ++ ", value=" ++ String.singleton ch ++ ")") li ci))) := by
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · change some (Jvm.JvmVal.ext (SerBridgeExt.paramMsg (.duplicateTopLeft
      (UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32 |||
       (UInt64.ofBitVec (y.toBitVec.signExtend 64) &&& 4294967295))))) = _
    unfold packIntOffset
    rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]
  · have hpre : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 28) RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
          (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)) =
        Jvm.runJvmRes (sbHooks env) fuel RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
          { initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls) with
            pc := 81
            stack := [.i32 (codePointToCharModel cp), .str (Nat.repr (ci - 1).toNat)]
            locals := Jvm.setLocal
              (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)).locals
              2 (.ext (.rleWarning (.charAfterEnd cp li ci))) } := fun _ => rfl
    have hstep81 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
          { initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls) with
            pc := 81
            stack := [.i32 (codePointToCharModel cp), .str (Nat.repr (ci - 1).toNat)]
            locals := Jvm.setLocal
              (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)).locals
              2 (.ext (.rleWarning (.charAfterEnd cp li ci))) } =
        Jvm.runJvmRes (sbHooks env) fuel RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
          { initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls) with
            pc := 82
            stack := [.str ("IndexedValue(index=" ++ Nat.repr (ci - 1).toNat ++ ", value=" ++ String.singleton ch ++ ")")]
            locals := Jvm.setLocal
              (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)).locals
              2 (.ext (.rleWarning (.charAfterEnd cp li ci))) } := by
      intro fuel
      rw [Jvm.runJvmRes_nonbranch (sbHooks env) fuel RunLengthEncodedCellStateSerializer_mapRLEWarning_prog _ _ rfl rfl]
      have hsi : Jvm.stepInstr (sbHooks env)
          (.invokedynamic "makeConcatWithConstants" "IndexedValue(index=\x01, value=\x01)" "(Ljava/lang/String;C)Ljava/lang/String;")
          { initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls) with
            pc := 81
            stack := [.i32 (codePointToCharModel cp), .str (Nat.repr (ci - 1).toNat)]
            locals := Jvm.setLocal
              (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)).locals
              2 (.ext (.rleWarning (.charAfterEnd cp li ci))) } =
          .inl (some
            { initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls) with
              pc := 82
              stack := [.str ("IndexedValue(index=" ++ Nat.repr (ci - 1).toNat ++ ", value=" ++ String.singleton ch ++ ")")]
              locals := Jvm.setLocal
                (initSBState [(0, .heapRef 0), (1, .ext (.rleWarning (.charAfterEnd cp li ci)))] {} (allocSer rleSerCls)).locals
                2 (.ext (.rleWarning (.charAfterEnd cp li ci))) }) := by
        have heval : ∀ (fmt : SBVal → Option String),
            Jvm.evalMakeConcatWithConstants
              "IndexedValue(index=\x01, value=\x01)" "(Ljava/lang/String;C)Ljava/lang/String;"
              [.i32 (codePointToCharModel cp), .str (Nat.repr (ci - 1).toNat)] fmt =
            some ("IndexedValue(index=" ++ Nat.repr (ci - 1).toNat ++ ", value=" ++ String.singleton ch ++ ")", []) := by
          intro fmt
          let concatLit : List Char → Option String → Option String :=
            List.rec (fun o => o) (fun c _ ih o => match ih o with | some s => some (String.singleton c ++ s) | none => none)
          have hdef : Jvm.evalMakeConcatWithConstants
              "IndexedValue(index=\x01, value=\x01)" "(Ljava/lang/String;C)Ljava/lang/String;"
              [.i32 (codePointToCharModel cp), .str (Nat.repr (ci - 1).toNat)] fmt =
            match concatLit "IndexedValue(index=".toList
              (match some (Nat.repr (ci - 1).toNat),
                concatLit ", value=".toList
                  (match (Jvm.utf16UnitToChar? (codePointToCharModel cp)).map String.singleton,
                    concatLit ")".toList (some "") with
                   | some s1, some s2 => some (s1 ++ s2)
                   | _, _ => none) with
               | some s1, some s2 => some (s1 ++ s2)
               | _, _ => none) with
            | some s => some (s, [])
            | none => none := rfl
          rw [hdef, hch]
          simp only [Option.map_some, concatLit, String.append_assoc]
          have h1 : "I" ++ ("n" ++ ("d" ++ ("e" ++ ("x" ++ ("e" ++ ("d" ++ ("V" ++ ("a" ++ ("l" ++ ("u" ++
              ("e" ++ ("(" ++ ("i" ++ ("n" ++ ("d" ++ ("e" ++ ("x" ++ ("=" ++
              (Nat.repr (ci - 1).toNat ++ ("," ++ (" " ++ ("v" ++ ("a" ++ ("l" ++ ("u" ++ ("e" ++ ("=" ++
              (String.singleton ch ++ ")")))))))))))))))))))))))))))) =
            "IndexedValue(index=" ++ (Nat.repr (ci - 1).toNat ++ (", value=" ++ (String.singleton ch ++ ")"))) := by
            simp only [← String.append_assoc]
            have hpre' : "I" ++ "n" ++ "d" ++ "e" ++ "x" ++ "e" ++ "d" ++ "V" ++ "a" ++ "l" ++ "u" ++
                "e" ++ "(" ++ "i" ++ "n" ++ "d" ++ "e" ++ "x" ++ "=" = "IndexedValue(index=" := rfl
            have hmid' : "," ++ " " ++ "v" ++ "a" ++ "l" ++ "u" ++ "e" ++ "=" = ", value=" := rfl
            rw [hpre']
            simp only [String.append_assoc]
            rw [show "," ++ (" " ++ ("v" ++ ("a" ++ ("l" ++ ("u" ++ ("e" ++ ("=" ++ (String.singleton ch ++ ")")))))))) =
                ("," ++ " " ++ "v" ++ "a" ++ "l" ++ "u" ++ "e" ++ "=") ++ (String.singleton ch ++ ")") by
              simp only [String.append_assoc]]
            rw [hmid']
          exact congrArg (fun s => some (s, [])) h1
        dsimp only [Jvm.stepInstr]
        rw [heval]
        rfl
      rw [hsi]
    rw [Jvm.runJvm_eq_runJvmRes (sbHooks env) (sbHooks_iteZ env) (sbHooks_iteNZ env)]
    rw [show (60 : Nat) = 32 + 28 from rfl, hpre 32, show (32 : Nat) = 31 + 1 from rfl, hstep81 31]
    rfl

theorem serializer_rle_equiv (env : SerBridgeEnv) (s wInp hdrLine errInp : String)
    (lines : List String) (cells keys : List UInt64) (wLi wCi errLi errCi : UInt32) :
    Jvm.runJvm (sbHooks env) 10 RunLengthEncodedCellStateSerializer_init_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer rleSerCls)) = some .unit ∧
    Jvm.runJvm (sbHooks env) 10 RunLengthEncodedCellStateSerializer_getFormat_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer rleSerCls)) = some (.ext (.formatObj "RLE")) ∧
    Jvm.runJvm (sbHooks env) 30 RunLengthEncodedCellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState cells))] {} (allocSer rleSerCls)) =
      some (.ext (.mappedSeq ((env.serializeRLECells (cells.map leanCellKeyFromOffset)).map some)
        "REF_invokeStatic com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    -- Status.Ok with mapped warnings and cells
    (let okEnv : SerBridgeEnv := { env with
       deserializeRLE := fun ls =>
         if ls == lines then
           { warnings := [.emptyFile, .unexpectedInput wInp wLi wCi], status := .ok, cells := keys }
         else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks okEnv) 240 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "RLE")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState (sbHashSetAcc [] keys))) ∧
       sbGetListField? endSt addr "warnings" = some #[
         .ext (.paramMsg .emptyFile),
         .ext (.paramMsg (.unexpectedInput wInp wLi wCi))
       ]) ∧
    -- Status.EmptyFile -> Successful with empty cellState and warnings
    (let empEnv : SerBridgeEnv := { env with
       deserializeRLE := fun ls =>
         if ls == lines then { warnings := [.emptyFile], status := .emptyFile } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks empEnv) 200 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "RLE")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState [])) ∧
       sbGetListField? endSt addr "warnings" = some #[.ext (.paramMsg .emptyFile)]) ∧
    -- Status.InvalidHeader -> Unsuccessful
    (let hdrEnv : SerBridgeEnv := { env with
       deserializeRLE := fun ls =>
         if ls == lines then { warnings := [], status := .invalidHeader hdrLine } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks hdrEnv) 180 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedHeader hdrLine))]) ∧
    -- Status.RuleNotSupported -> Unsuccessful
    (let ruleEnv : SerBridgeEnv := { env with
       deserializeRLE := fun ls =>
         if ls == lines then { warnings := [], status := .ruleNotSupported } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks ruleEnv) 180 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg .ruleNotSupported)]) ∧
    -- Status.UnexpectedInput -> Unsuccessful
    (let inpEnv : SerBridgeEnv := { env with
       deserializeRLE := fun ls =>
         if ls == lines then { warnings := [], status := .unexpectedInput errInp errLi errCi } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks inpEnv) 180 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedInput errInp errLi errCi))]) ∧
    Jvm.runJvm (sbHooks env) 15 RunLengthEncodedCellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbHooks env) 20 RunLengthEncodedCellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rleSerCls "format" = some (.ext (.formatObj "RLE"))) := by
  have stepDeser : ∀ (e : SerBridgeEnv) (fuel : Nat),
      Jvm.runJvmRes (sbHooks e) (fuel + 17) RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)) =
      Jvm.runJvmRes (sbHooks e) fuel RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
        { initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls) with
          pc := 17
          stack := [.ext (.rleResult (e.deserializeRLE lines))]
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer rleSerCls)).locals
            3 (.ext (.lineList lines))) 4 (.i32 0)) 5 (.ext (.lineList lines))
          jvmHeap := { objects := #[.instance rleSerCls [], .objArray "java/lang/String" #[]] } } := fun _ _ => rfl
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ⟨_, rfl, rfl⟩⟩
  · change some (Jvm.JvmVal.ext (SerBridgeExt.mappedSeq
      (sbToOptStrList ((env.serializeRLECells (cells.map leanCellKeyFromOffset)).map Jvm.JvmVal.str)) _)) = _
    rw [sbToOptStrList_map_str]
  · dsimp only
    rw [show (240 : Nat) = 223 + 17 from rfl, stepDeser _ 223]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (200 : Nat) = 183 + 17 from rfl, stepDeser _ 183]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (180 : Nat) = 163 + 17 from rfl, stepDeser _ 163]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (180 : Nat) = 163 + 17 from rfl, stepDeser _ 163]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (180 : Nat) = 163 + 17 from rfl, stepDeser _ 163]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩

/-- `MacrocellCellStateSerializer.mapMacrocellWarning` matches `mapMacrocellWarningModel` on all 3 branches. -/
theorem serializer_mapMacrocellWarning_equiv (env : SerBridgeEnv)
    (li ci : UInt32) (inp : String) :
    Jvm.runJvm (sbHooks env) 25 MacrocellCellStateSerializer_mapMacrocellWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.mcWarning .emptyFile))] {} (allocSer mcSerCls)) =
      some (.ext (.paramMsg .emptyFile)) ∧
    Jvm.runJvm (sbHooks env) 30 MacrocellCellStateSerializer_mapMacrocellWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.mcWarning (.blankLine li)))] {} (allocSer mcSerCls)) =
      some (.ext (.paramMsg (.blankLine li))) ∧
    Jvm.runJvm (sbHooks env) 35 MacrocellCellStateSerializer_mapMacrocellWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.mcWarning (.unexpectedInput inp li ci)))] {} (allocSer mcSerCls)) =
      some (.ext (.paramMsg (.unexpectedInput inp li ci))) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem serializer_macrocell_equiv (env : SerBridgeEnv) (s hdrLine errLine : String)
    (lines : List String) (cells : List UInt64) (mc : MacroCellVal) (mcId : Nat)
    (wLi errLi rStart rEnd : UInt32) :
    Jvm.runJvm (sbHooks env) 10 MacrocellCellStateSerializer_init_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer mcSerCls)) = some .unit ∧
    Jvm.runJvm (sbHooks env) 10 MacrocellCellStateSerializer_getFormat_prog
      (initSBState [(0, .heapRef 0)] {} (allocSer mcSerCls)) = some (.ext (.formatObj "Macrocell")) ∧
    (let serEnv : SerBridgeEnv := { env with toHashLifeMacroCell := fun _ => .level4 mcId }
     Jvm.runJvm (sbHooks serEnv) 50 MacrocellCellStateSerializer_serializeToString_prog
       (initSBState [(0, .heapRef 0), (1, .ext (.cellState cells))] {} (allocSer mcSerCls)) =
       some (.ext (.mappedSeq ((serEnv.serializeMacrocellDag [.level4 mcId] [0, 0, 0, 0]).map some)
         "REF_invokeStatic com/alexvanyo/composelife/model/MacrocellCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;"))) ∧
    -- Status.Ok -> Successful with HashLifeCellState(0, mc) and mapped warnings
    (let okEnv : SerBridgeEnv := { env with
       deserializeMacrocell := fun ls =>
         if ls == lines then { warnings := [.blankLine wLi], status := .ok, macroCell := mc } else {} }
     ∃ addr csAddr endSt,
       Jvm.runJvmRes (sbHooks okEnv) 240 MacrocellCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Macrocell")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.heapRef csAddr) ∧
       sbGetField? endSt.jvmHeap csAddr "offset" = some (.i64 0) ∧
       sbGetField? endSt.jvmHeap csAddr "macroCell" = some (.ext (.macroCell mc)) ∧
       sbGetListField? endSt addr "warnings" = some #[.ext (.paramMsg (.blankLine wLi))]) ∧
    -- Status.EmptyFile -> Successful with emptyCellState and emptyFile warning
    (let empEnv : SerBridgeEnv := { env with
       deserializeMacrocell := fun ls =>
         if ls == lines then { warnings := [], status := .emptyFile } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks empEnv) 180 MacrocellCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Macrocell")) ∧
       sbGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState [])) ∧
       sbGetListField? endSt addr "warnings" = some #[.ext (.paramMsg .emptyFile)]) ∧
    -- Status.InvalidHeader -> Unsuccessful
    (let hdrEnv : SerBridgeEnv := { env with
       deserializeMacrocell := fun ls =>
         if ls == lines then { warnings := [.blankLine wLi], status := .invalidHeader hdrLine } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks hdrEnv) 200 MacrocellCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[.ext (.paramMsg (.blankLine wLi))] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedHeader hdrLine))]) ∧
    -- Status.UnexpectedInput -> Unsuccessful
    (let inpEnv : SerBridgeEnv := { env with
       deserializeMacrocell := fun ls =>
         if ls == lines then { warnings := [], status := .unexpectedInput errLine errLi } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks inpEnv) 180 MacrocellCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedInput errLine errLi 0))]) ∧
    -- Status.UnexpectedNodeId -> Unsuccessful with IntRange(rStart..rEnd)
    (let nodeEnv : SerBridgeEnv := { env with
       deserializeMacrocell := fun ls =>
         if ls == lines then { warnings := [], status := .unexpectedNodeId errLi rStart rEnd } else {} }
     ∃ addr endSt,
       Jvm.runJvmRes (sbHooks nodeEnv) 200 MacrocellCellStateSerializer_deserializeToCellState_prog
         (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)) =
         some (.heapRef addr, endSt) ∧
       sbGetListField? endSt addr "warnings" = some #[] ∧
       sbGetListField? endSt addr "errors" = some #[.ext (.paramMsg (.unexpectedNodeId errLi rStart rEnd))]) ∧
    Jvm.runJvm (sbHooks env) 15 MacrocellCellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbHooks env) 20 MacrocellCellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? mcSerCls "format" = some (.ext (.formatObj "Macrocell"))) := by
  have stepDeser : ∀ (e : SerBridgeEnv) (fuel : Nat),
      Jvm.runJvmRes (sbHooks e) (fuel + 17) MacrocellCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)) =
      Jvm.runJvmRes (sbHooks e) fuel MacrocellCellStateSerializer_deserializeToCellState_prog
        { initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls) with
          pc := 17
          stack := [.ext (.mcResult (e.deserializeMacrocell lines))]
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} (allocSer mcSerCls)).locals
            3 (.ext (.lineList lines))) 4 (.i32 0)) 5 (.ext (.lineList lines))
          jvmHeap := { objects := #[.instance mcSerCls [], .objArray "java/lang/String" #[]] } } := fun _ _ => rfl
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ⟨_, rfl, rfl⟩⟩
  · change some (Jvm.JvmVal.ext (SerBridgeExt.mappedSeq
      (sbToOptStrList ((env.serializeMacrocellDag [.level4 mcId] [0, 0, 0, 0]).map Jvm.JvmVal.str)) _)) = _
    rw [sbToOptStrList_map_str]
  · dsimp only
    rw [show (240 : Nat) = 223 + 17 from rfl, stepDeser _ 223]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, 5, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (180 : Nat) = 163 + 17 from rfl, stepDeser _ 163]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (200 : Nat) = 183 + 17 from rfl, stepDeser _ 183]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (180 : Nat) = 163 + 17 from rfl, stepDeser _ 163]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩
  · dsimp only
    rw [show (200 : Nat) = 183 + 17 from rfl, stepDeser _ 183]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨4, _, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
theorem serializer_macrocellDag_equiv (env : SerBridgeEnv) (cached : UInt32) (nId1 nId2 : Nat)
    (hne : nId1 ≠ nId2) :
    -- MacrocellDag.<init> initializes per-instance entries, kids (64), and entryIds
    (let (a0, jh0) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.instance dagCls [])
     ∃ endSt entriesAddr kidsAddr entryIdsAddr,
       Jvm.runJvmRes (sbHooks env) 35 MacrocellDag_init_prog (initSBState [(0, .heapRef a0)] {} jh0) =
         some (.unit, endSt) ∧
       sbGetField? endSt.jvmHeap a0 "entries" = some (.heapRef entriesAddr) ∧
       sbGetList? endSt.heap entriesAddr = some #[] ∧
       sbGetField? endSt.jvmHeap a0 "kids" = some (.heapRef kidsAddr) ∧
       endSt.jvmHeap.get? kidsAddr = some (.intArray (Array.replicate 64 0)) ∧
       sbGetField? endSt.jvmHeap a0 "entryIds" = some (.heapRef entryIdsAddr) ∧
       sbGetMap? endSt.heap entryIdsAddr = some []) ∧
    -- MacrocellDag.add: memo HIT (per-instance entryIds map contains IdentityKey(level4 nId1) -> cached)
    (let (dagAddr, _entriesAddr, _kidsAddr, entryIdsAddr, hp0, jh0) := initEmptyDagState 16
     let (kCached, jh1) := jh0.alloc (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))])
     let hp1 := sbSetMap hp0 entryIdsAddr [(.heapRef kCached, .ext (.boxedUInt cached))]
     Jvm.runJvm (sbHooks env) 40 MacrocellDag_add_prog
       (initSBState [(0, .heapRef dagAddr), (1, .ext (.macroCell (.level4 nId1)))] hp1 jh1) =
       some (.i32 cached)) ∧
    -- MacrocellDag.add: memo MISS -> invokes addNew, stores in entries and entryIds
    (let (dagAddr, entriesAddr, _kidsAddr, entryIdsAddr, hp0, jh0) := initEmptyDagState 16
     ∃ endSt,
       Jvm.runJvmRes (sbHooks env) 60 MacrocellDag_add_prog
         (initSBState [(0, .heapRef dagAddr), (1, .ext (.macroCell (.level4 nId1)))] hp0 jh0) =
         some (.i32 0, endSt) ∧
       sbGetList? endSt.heap entriesAddr = some #[.ext (.macroCell (.level4 nId1))] ∧
       (sbGetMap? endSt.heap entryIdsAddr).map List.length = some 1) ∧
    -- MacrocellDag.addNew on Level4Node with kids resize (initial capacity 4, 1 existing entry -> doubles to 8)
    (let (dagAddr, entriesAddr, kidsAddr, _entryIdsAddr, hp0, jh0) := initEmptyDagState 4
     let hp1 := sbSetList hp0 entriesAddr #[.ext (.macroCell (.level4 nId2))]
     let jh1 := jh0.set kidsAddr (.intArray #[7, 8, 9, 10])
     ∃ endSt newKidsAddr,
       Jvm.runJvmRes (sbHooks env) 140 MacrocellDag_addNew_prog
         (initSBState [(0, .heapRef dagAddr), (1, .ext (.macroCell (.level4 nId1)))] hp1 jh1) =
         some (.i32 1, endSt) ∧
       sbGetList? endSt.heap entriesAddr =
         some #[.ext (.macroCell (.level4 nId2)), .ext (.macroCell (.level4 nId1))] ∧
       sbGetField? endSt.jvmHeap dagAddr "kids" = some (.heapRef newKidsAddr) ∧
       endSt.jvmHeap.get? newKidsAddr = some (.intArray #[7, 8, 9, 10, 0, 0, 0, 0])) ∧
    -- MacrocellDag.addNew on CellNode with shared children (nw=sw=leafA, ne=se=leafB)
    (let (dagAddr, entriesAddr, kidsAddr, _entryIdsAddr, hp0, jh0) := initEmptyDagState 16
     let leafA : MacroCellVal := .level4 nId1
     let leafB : MacroCellVal := .level4 nId2
     let parent : MacroCellVal := .cellNode (nId1 + nId2 + 1) leafA leafB leafA leafB
     ∃ endSt,
       Jvm.runJvmRes (sbHooks env) 180 MacrocellDag_addNew_prog
         (initSBState [(0, .heapRef dagAddr), (1, .ext (.macroCell parent))] hp0 jh0) =
         some (.i32 2, endSt) ∧
       sbGetList? endSt.heap entriesAddr =
         some #[.ext (.macroCell leafA), .ext (.macroCell leafB), .ext (.macroCell parent)] ∧
       endSt.jvmHeap.get? kidsAddr =
         some (.intArray #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0])) ∧
    -- MacrocellDag.entries copies all entries into a fresh Object[]
    (let (dagAddr, entriesAddr, _kidsAddr, _entryIdsAddr, hp0, jh0) := initEmptyDagState 16
     let hp1 := sbSetList hp0 entriesAddr
       #[.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId2))]
     ∃ arrAddr endSt,
       Jvm.runJvmRes (sbHooks env) 80 MacrocellDag_entries_prog
         (initSBState [(0, .heapRef dagAddr)] hp1 jh0) = some (.heapRef arrAddr, endSt) ∧
       endSt.jvmHeap.get? arrAddr =
         some (.objArray "java/lang/Object" #[.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId2))])) ∧
    -- MacrocellDag.kids returns copyOf(kids, 4 * entries.size)
    (let (dagAddr, entriesAddr, kidsAddr, _entryIdsAddr, hp0, jh0) := initEmptyDagState 16
     let hp1 := sbSetList hp0 entriesAddr
       #[.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId2))]
     let jh1 := jh0.set kidsAddr (.intArray #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])
     ∃ outKidsAddr endSt,
       Jvm.runJvmRes (sbHooks env) 40 MacrocellDag_kids_prog
         (initSBState [(0, .heapRef dagAddr)] hp1 jh1) = some (.heapRef outKidsAddr, endSt) ∧
       endSt.jvmHeap.get? outKidsAddr = some (.intArray #[1, 2, 3, 4, 5, 6, 7, 8])) ∧
    -- MacrocellDag.<clinit>
    (∃ endSt,
      Jvm.runJvmRes (sbHooks env) 20 MacrocellDag_clinit_prog (initSBState []) = some (.unit, endSt)) ∧
    -- IdentityKey.<init>, getNode, hashCode, equals (equal non-null, distinct non-null, non-IdentityKey, null)
    (let (k0, jhk) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.instance dagIdKeyCls [])
     ∃ endSt,
       Jvm.runJvmRes (sbHooks env) 15 MacrocellDag_IdentityKey_init_prog
         (initSBState [(0, .heapRef k0), (1, .ext (.macroCell (.level4 nId1)))] {} jhk) = some (.unit, endSt) ∧
       sbGetField? endSt.jvmHeap k0 "node" = some (.ext (.macroCell (.level4 nId1)))) ∧
    (let jh := ({ objects := #[
        .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))],
        .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))],
        .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId2)))],
        .instance dagCls []
      ] } : Jvm.JvmHeap SerBridgeExt)
     Jvm.runJvm (sbHooks env) 10 MacrocellDag_IdentityKey_getNode_prog (initSBState [(0, .heapRef 0)] {} jh) =
       some (.ext (.macroCell (.level4 nId1))) ∧
     Jvm.runJvm (sbHooks env) 10 MacrocellDag_IdentityKey_hashCode_prog (initSBState [(0, .heapRef 0)] {} jh) =
       some (.i32 (UInt32.ofNat nId1)) ∧
     -- Equal non-null IdentityKey instances (distinct heap addrs, same node) -> 1
     Jvm.runJvm (sbHooks env) 25 MacrocellDag_IdentityKey_equals_prog
       (initSBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh) = some (.i32 1) ∧
     -- Distinct non-null IdentityKey instances (different nodes) -> 0
     Jvm.runJvm (sbHooks env) 25 MacrocellDag_IdentityKey_equals_prog
       (initSBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh) = some (.i32 0) ∧
     -- Non-IdentityKey non-null object -> 0
     Jvm.runJvm (sbHooks env) 25 MacrocellDag_IdentityKey_equals_prog
       (initSBState [(0, .heapRef 0), (1, .heapRef 3)] {} jh) = some (.i32 0) ∧
     -- Null -> 0
     Jvm.runJvm (sbHooks env) 25 MacrocellDag_IdentityKey_equals_prog
       (initSBState [(0, .heapRef 0), (1, .null)] {} jh) = some (.i32 0)) := by
  have hneq : (MacroCellVal.level4 nId1 == MacroCellVal.level4 nId2) = false := by
    apply beq_false_of_ne
    intro h
    exact hne (MacroCellVal.level4.inj h)
  have hneq' : (MacroCellVal.level4 nId2 == MacroCellVal.level4 nId1) = false := by
    apply beq_false_of_ne
    intro h
    exact hne (MacroCellVal.level4.inj h).symm
  have heq : (MacroCellVal.level4 nId1 == MacroCellVal.level4 nId1) = true := beq_self_eq_true _
  have heq2 : (MacroCellVal.level4 nId2 == MacroCellVal.level4 nId2) = true := beq_self_eq_true _
  refine ⟨⟨_, 1, 2, 3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ⟨_, rfl, rfl, rfl⟩,
    ⟨_, 5, rfl, rfl, rfl, rfl⟩, ?_, ⟨4, _, rfl, rfl⟩, ⟨4, _, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩⟩
  · -- MacrocellDag.add memo HIT
    dsimp only [initEmptyDagState]
    let jh1 : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[
          .instance "java/util/ArrayList" [],
          .intArray (Array.replicate 16 0),
          .instance "java/util/LinkedHashMap" [],
          .instance dagCls [("entries", .heapRef 0), ("kids", .heapRef 1), ("entryIds", .heapRef 2)],
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]
        ] }
    let hp1 : SerBridgeHeap := sbSetMap (sbSetList {} 0 #[]) 2 [(.heapRef 4, .ext (.boxedUInt cached))]
    let st0 : SBState := initSBState [(0, .heapRef 3), (1, .ext (.macroCell (.level4 nId1)))] hp1 jh1
    have hpre : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 11) MacrocellDag_add_prog st0 =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_add_prog
          { st0 with
            pc := 11
            stack := [.heapRef 5, .heapRef 2]
            locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
            jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } } :=
      fun _ => rfl
    have hget : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) MacrocellDag_add_prog
          { st0 with
            pc := 11
            stack := [.heapRef 5, .heapRef 2]
            locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
            jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_add_prog
          { st0 with
            pc := 12
            stack := [.ext (.boxedUInt cached)]
            locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
            jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } } := by
      intro fuel
      rw [Jvm.runJvmRes_nonbranch (sbHooks env) fuel MacrocellDag_add_prog _ _ rfl rfl]
      have hsi : Jvm.stepInstr (sbHooks env)
          (.invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { st0 with
            pc := 11
            stack := [.heapRef 5, .heapRef 2]
            locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
            jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } } =
          .inl (some
            { st0 with
              pc := 12
              stack := [.ext (.boxedUInt cached)]
              locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
              jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } }) := by
        have hlu : sbMapLookup?
            { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) }
            (.heapRef 5) [(.heapRef 4, .ext (.boxedUInt cached))] =
            some (some (.ext (.boxedUInt cached))) := by
          have hkeq : sbMapKeyEq?
              { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) }
              (.heapRef 4) (.heapRef 5) = some true := by
            change some (nId1 == nId1) = some true
            simp
          unfold sbMapLookup?
          rw [hkeq]
        have h0 : Jvm.stepInstr (sbHooks env)
            (.invokeinterface "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;")
            { st0 with
              pc := 11
              stack := [.heapRef 5, .heapRef 2]
              locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
              jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } } =
            (sbHooks env).stepInvokeInterface
              { st0 with
                pc := 11
                stack := [.heapRef 5, .heapRef 2]
                locals := Jvm.setLocal st0.locals 2 (.heapRef 5)
                jvmHeap := { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) } }
              "java/util/Map" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" := rfl
        rw [h0]; unfold sbHooks
        apply mkSimpleHooks_stepInvokeInterface_some
          (args := [.heapRef 2, .heapRef 5]) (rest := []) (ret := .ext (SerBridgeExt.boxedUInt cached))
        · rfl
        · change sbMapLookupStep
              { objects := jh1.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))]) }
              hp1 (.heapRef 5) [(.heapRef 4, .ext (.boxedUInt cached))] = _
          unfold sbMapLookupStep
          rw [hlu]; rfl
      rw [hsi]
    rw [Jvm.runJvm_eq_runJvmRes (sbHooks env) (sbHooks_iteZ env) (sbHooks_iteNZ env)]
    change (Jvm.runJvmRes (sbHooks env) (29 + 11) MacrocellDag_add_prog st0).map Prod.fst = _
    rw [hpre 29, show (29 : Nat) = 28 + 1 from rfl, hget 28]
    rfl
  · -- MacrocellDag.addNew on CellNode with shared children
    dsimp only [initEmptyDagState]
    let leafA : MacroCellVal := .level4 nId1
    let leafB : MacroCellVal := .level4 nId2
    let parent : MacroCellVal := .cellNode (nId1 + nId2 + 1) leafA leafB leafA leafB
    let jh0 : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[
          .instance "java/util/ArrayList" [],
          .intArray (Array.replicate 16 0),
          .instance "java/util/LinkedHashMap" [],
          .instance dagCls [("entries", .heapRef 0), ("kids", .heapRef 1), ("entryIds", .heapRef 2)]
        ] }
    let hp0 : SerBridgeHeap := sbSetMap (sbSetList {} 0 #[]) 2 []
    let st0 : SBState := initSBState [(0, .heapRef 3), (1, .ext (.macroCell parent))] hp0 jh0
    let jhA : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[
          .instance "java/util/ArrayList" [],
          .intArray (Array.replicate 16 0),
          .instance "java/util/LinkedHashMap" [],
          .instance dagCls [("entries", .heapRef 0), ("kids", .heapRef 1), ("entryIds", .heapRef 2)],
          .intArray #[0, 0, 0, 0],
          .instance dagIdKeyCls [("node", .ext (.macroCell leafA))]
        ] }
    let hpA : SerBridgeHeap :=
      sbSetMap (sbSetList hp0 0 #[.ext (.macroCell leafA)]) 2 [(.heapRef 5, .ext (.boxedUInt 0))]
    let locA := Jvm.setLocal (Jvm.setLocal st0.locals 3 (.ext (.macroCell parent))) 4 (.heapRef 4)
    have h46 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 25) MacrocellDag_addNew_prog st0 =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_addNew_prog
          { pc := 46, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 1, .heapRef 4],
            locals := locA, jvmHeap := jhA, heap := hpA } := fun _ => rfl
    let jhB : Jvm.JvmHeap SerBridgeExt :=
      { objects := jhA.objects.push (.instance dagIdKeyCls [("node", .ext (.macroCell leafB))]) }
    let hpB : SerBridgeHeap :=
      sbSetMap (sbSetList hpA 0 #[.ext (.macroCell leafA), .ext (.macroCell leafB)]) 2
        [(.heapRef 5, .ext (.boxedUInt 0)), (.heapRef 6, .ext (.boxedUInt 1))]
    have hstep46 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) MacrocellDag_addNew_prog
          { pc := 46, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 1, .heapRef 4],
            locals := locA, jvmHeap := jhA, heap := hpA } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_addNew_prog
          { pc := 47, stack := [.i32 1, .i32 1, .heapRef 4],
            locals := locA, jvmHeap := jhB, heap := hpB } := by
      intro fuel
      rw [Jvm.runJvmRes_nonbranch (sbHooks env) fuel MacrocellDag_addNew_prog _ _ rfl rfl]
      have hsi : Jvm.stepInstr (sbHooks env)
          (.invokevirtual "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I")
          { pc := 46, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 1, .heapRef 4],
            locals := locA, jvmHeap := jhA, heap := hpA } =
          .inl (some
            { pc := 47, stack := [.i32 1, .i32 1, .heapRef 4],
              locals := locA, jvmHeap := jhB, heap := hpB }) := by
        have hdag : sbDagAdd 3 leafB jhA hpA = some (1, jhB, hpB) := by
          have hfind : sbFindNodeInMap? jhA leafB [(.heapRef 5, .ext (.boxedUInt 0))] = some none := by
            change (match some (nId1 == nId2) with
              | some true => some (some (@Jvm.JvmVal.ext SerBridgeExt (.boxedUInt 0)))
              | some false => some none
              | none => none) = some none
            rw [beq_false_of_ne hne]
          have hins : sbMapInsert? jhB (.heapRef 6) (.ext (.boxedUInt 1))
              [(.heapRef 5, .ext (.boxedUInt 0))] =
              some (none, [(.heapRef 5, .ext (.boxedUInt 0)), (.heapRef 6, .ext (.boxedUInt 1))]) := by
            have hkeq : sbMapKeyEq? jhB (.heapRef 5) (.heapRef 6) = some false := by
              change some (nId1 == nId2) = some false
              simp [hne]
            unfold sbMapInsert?
            rw [hkeq]
            rfl
          have h1 : sbDagAdd 3 leafB jhA hpA =
              (sbFindNodeInMap? jhA leafB [(.heapRef 5, .ext (.boxedUInt 0))]).bind (fun
                | some (.boxedUInt cached) | some (.ext (.boxedUInt cached)) => some (cached, jhA, hpA)
                | some _ => none
                | none =>
                  (sbMapInsert? jhB (.heapRef 6) (.ext (.boxedUInt 1)) [(.heapRef 5, .ext (.boxedUInt 0))]).bind
                    (fun (_, m) => some (1, jhB, sbSetMap (sbSetList hpA 0 #[.ext (.macroCell leafA), .ext (.macroCell leafB)]) 2 m))) := rfl
          rw [h1, hfind]
          dsimp only [Option.bind]
          rw [hins]
        have h0 : Jvm.stepInstr (sbHooks env)
            (.invokevirtual "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I")
            { pc := 46, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 1, .heapRef 4],
              locals := locA, jvmHeap := jhA, heap := hpA } =
            (sbHooks env).stepInvokeVirtual
              { pc := 46, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 1, .heapRef 4],
                locals := locA, jvmHeap := jhA, heap := hpA }
              "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I" := rfl
        rw [h0]; unfold sbHooks
        apply mkSimpleHooks_stepInvokeVirtual_some
          (args := [.heapRef 3, .ext (SerBridgeExt.macroCell leafB)]) (rest := [.i32 1, .heapRef 4]) (ret := .i32 1)
        · rfl
        · change sbDagAddStep 3 leafB jhA hpA = _
          unfold sbDagAddStep
          rw [hdag]
      rw [hsi]
    let jhB1 : Jvm.JvmHeap SerBridgeExt := jhB.set 4 (.intArray #[0, 1, 0, 0])
    have h54 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 7) MacrocellDag_addNew_prog
          { pc := 47, stack := [.i32 1, .i32 1, .heapRef 4],
            locals := locA, jvmHeap := jhB, heap := hpB } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_addNew_prog
          { pc := 54, stack := [.ext (.macroCell leafA), .heapRef 3, .i32 2, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } := fun _ => rfl
    have hstep54 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) MacrocellDag_addNew_prog
          { pc := 54, stack := [.ext (.macroCell leafA), .heapRef 3, .i32 2, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_addNew_prog
          { pc := 55, stack := [.i32 0, .i32 2, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } := by
      intro fuel
      rw [Jvm.runJvmRes_nonbranch (sbHooks env) fuel MacrocellDag_addNew_prog _ _ rfl rfl]
      have hsi : Jvm.stepInstr (sbHooks env)
          (.invokevirtual "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I")
          { pc := 54, stack := [.ext (.macroCell leafA), .heapRef 3, .i32 2, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } =
          .inl (some
            { pc := 55, stack := [.i32 0, .i32 2, .heapRef 4],
              locals := locA, jvmHeap := jhB1, heap := hpB }) := by
        have hdag : sbDagAdd 3 leafA jhB1 hpB = some (0, jhB1, hpB) := by
          have hfind : sbFindNodeInMap? jhB1 leafA
              [(.heapRef 5, .ext (.boxedUInt 0)), (.heapRef 6, .ext (.boxedUInt 1))] =
              some (some (.ext (.boxedUInt 0))) := by
            change (match some (nId1 == nId1) with
              | some true => some (some (@Jvm.JvmVal.ext SerBridgeExt (.boxedUInt 0)))
              | some false =>
                match some (nId2 == nId1) with
                | some true => some (some (@Jvm.JvmVal.ext SerBridgeExt (.boxedUInt 1)))
                | some false => some none
                | none => none
              | none => none) = _
            simp
          have h1 : sbDagAdd 3 leafA jhB1 hpB =
              (sbFindNodeInMap? jhB1 leafA
                [(.heapRef 5, .ext (.boxedUInt 0)), (.heapRef 6, .ext (.boxedUInt 1))]).bind (fun
                | some (.boxedUInt cached) | some (.ext (.boxedUInt cached)) => some (cached, jhB1, hpB)
                | some _ => none
                | none =>
                  (sbDagAddFinish jhB1 hpB 3 leafA 0 0 0 0).bind (fun (newId, jh1, hp1) =>
                    let (keyAddr, jh2) := jh1.alloc (.instance dagIdKeyCls [("node", .ext (.macroCell leafA))])
                    (sbGetRefField? jh2 3 dagCls "entryIds").bind (fun entryIdsAddr2 =>
                      (sbGetMap? hp1 entryIdsAddr2).bind (fun mapEntries2 =>
                        (sbMapInsert? jh2 (.heapRef keyAddr) (.ext (.boxedUInt newId)) mapEntries2).bind (fun (_, mapEntries3) =>
                          some (newId, jh2, sbSetMap hp1 entryIdsAddr2 mapEntries3)))))) := rfl
          rw [h1, hfind]; rfl
        have h0 : Jvm.stepInstr (sbHooks env)
            (.invokevirtual "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I")
            { pc := 54, stack := [.ext (.macroCell leafA), .heapRef 3, .i32 2, .heapRef 4],
              locals := locA, jvmHeap := jhB1, heap := hpB } =
            (sbHooks env).stepInvokeVirtual
              { pc := 54, stack := [.ext (.macroCell leafA), .heapRef 3, .i32 2, .heapRef 4],
                locals := locA, jvmHeap := jhB1, heap := hpB }
              "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I" := rfl
        rw [h0]; unfold sbHooks
        apply mkSimpleHooks_stepInvokeVirtual_some
          (args := [.heapRef 3, .ext (SerBridgeExt.macroCell leafA)]) (rest := [.i32 2, .heapRef 4]) (ret := .i32 0)
        · rfl
        · change sbDagAddStep 3 leafA jhB1 hpB = _
          unfold sbDagAddStep
          rw [hdag]
      rw [hsi]
    have h62 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 7) MacrocellDag_addNew_prog
          { pc := 55, stack := [.i32 0, .i32 2, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_addNew_prog
          { pc := 62, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 3, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } := fun _ => rfl
    have hstep62 : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) MacrocellDag_addNew_prog
          { pc := 62, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 3, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_addNew_prog
          { pc := 63, stack := [.i32 1, .i32 3, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } := by
      intro fuel
      rw [Jvm.runJvmRes_nonbranch (sbHooks env) fuel MacrocellDag_addNew_prog _ _ rfl rfl]
      have hsi : Jvm.stepInstr (sbHooks env)
          (.invokevirtual "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I")
          { pc := 62, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 3, .heapRef 4],
            locals := locA, jvmHeap := jhB1, heap := hpB } =
          .inl (some
            { pc := 63, stack := [.i32 1, .i32 3, .heapRef 4],
              locals := locA, jvmHeap := jhB1, heap := hpB }) := by
        have hdag : sbDagAdd 3 leafB jhB1 hpB = some (1, jhB1, hpB) := by
          have hfind : sbFindNodeInMap? jhB1 leafB
              [(.heapRef 5, .ext (.boxedUInt 0)), (.heapRef 6, .ext (.boxedUInt 1))] =
              some (some (.ext (.boxedUInt 1))) := by
            change (match some (nId1 == nId2) with
              | some true => some (some (@Jvm.JvmVal.ext SerBridgeExt (.boxedUInt 0)))
              | some false =>
                match some (nId2 == nId2) with
                | some true => some (some (@Jvm.JvmVal.ext SerBridgeExt (.boxedUInt 1)))
                | some false => some none
                | none => none
              | none => none) = _
            rw [beq_false_of_ne hne, beq_self_eq_true]
          have h1 : sbDagAdd 3 leafB jhB1 hpB =
              (sbFindNodeInMap? jhB1 leafB
                [(.heapRef 5, .ext (.boxedUInt 0)), (.heapRef 6, .ext (.boxedUInt 1))]).bind (fun
                | some (.boxedUInt cached) | some (.ext (.boxedUInt cached)) => some (cached, jhB1, hpB)
                | some _ => none
                | none =>
                  (sbDagAddFinish jhB1 hpB 3 leafB 0 0 0 0).bind (fun (newId, jh1, hp1) =>
                    let (keyAddr, jh2) := jh1.alloc (.instance dagIdKeyCls [("node", .ext (.macroCell leafB))])
                    (sbGetRefField? jh2 3 dagCls "entryIds").bind (fun entryIdsAddr2 =>
                      (sbGetMap? hp1 entryIdsAddr2).bind (fun mapEntries2 =>
                        (sbMapInsert? jh2 (.heapRef keyAddr) (.ext (.boxedUInt newId)) mapEntries2).bind (fun (_, mapEntries3) =>
                          some (newId, jh2, sbSetMap hp1 entryIdsAddr2 mapEntries3)))))) := rfl
          rw [h1, hfind]; rfl
        have h0 : Jvm.stepInstr (sbHooks env)
            (.invokevirtual "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I")
            { pc := 62, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 3, .heapRef 4],
              locals := locA, jvmHeap := jhB1, heap := hpB } =
            (sbHooks env).stepInvokeVirtual
              { pc := 62, stack := [.ext (.macroCell leafB), .heapRef 3, .i32 3, .heapRef 4],
                locals := locA, jvmHeap := jhB1, heap := hpB }
              "com/alexvanyo/composelife/model/MacrocellDag" "add-OGnWXxg" "(Lcom/alexvanyo/composelife/model/MacroCell;)I" := rfl
        rw [h0]; unfold sbHooks
        apply mkSimpleHooks_stepInvokeVirtual_some
          (args := [.heapRef 3, .ext (SerBridgeExt.macroCell leafB)]) (rest := [.i32 3, .heapRef 4]) (ret := .i32 1)
        · rfl
        · change sbDagAddStep 3 leafB jhB1 hpB = _
          unfold sbDagAddStep
          rw [hdag]
      rw [hsi]
    change ∃ endSt, Jvm.runJvmRes (sbHooks env) (155 + 25) MacrocellDag_addNew_prog st0 = some (.i32 2, endSt) ∧ _
    rw [h46 155, show (155 : Nat) = 154 + 1 from rfl, hstep46 154,
        show (154 : Nat) = 147 + 7 from rfl, h54 147, show (147 : Nat) = 146 + 1 from rfl, hstep54 146,
        show (146 : Nat) = 139 + 7 from rfl, h62 139, show (139 : Nat) = 138 + 1 from rfl, hstep62 138]
    exact ⟨_, rfl, rfl, rfl⟩
  · -- IdentityKey.equals equal non-null
    let jh : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))],
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))],
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId2)))],
          .instance dagCls []
        ] }
    have hstep : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 8) MacrocellDag_IdentityKey_equals_prog
          (initSBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh) =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_IdentityKey_equals_prog
          { initSBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh with
            pc := 8
            stack := [.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId1))] } := fun _ => rfl
    have hp8 : MacrocellDag_IdentityKey_equals_prog[8]? = some (.if_acmpne 11) := rfl
    have href : Jvm.JvmVal.refEq? (sbHooks env).beqRefExt
        (.ext (.macroCell (.level4 nId1))) (.ext (.macroCell (.level4 nId1)))
        (sbHooks env).extDisjointFromHeap = some true := by
      conv => lhs; whnf
      simp
    have hcmp : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) MacrocellDag_IdentityKey_equals_prog
          { initSBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh with
            pc := 8
            stack := [.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId1))] } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_IdentityKey_equals_prog
          { initSBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh with
            pc := 9
            stack := [] } := by
      intro fuel
      rw [Jvm.runJvmRes, hp8]
      dsimp only
      rw [href]
    rw [Jvm.runJvm_eq_runJvmRes (sbHooks env) (sbHooks_iteZ env) (sbHooks_iteNZ env)]
    change (Jvm.runJvmRes (sbHooks env) (17 + 8) MacrocellDag_IdentityKey_equals_prog
      (initSBState [(0, .heapRef 0), (1, .heapRef 1)] {} jh)).map Prod.fst = _
    rw [hstep 17, show (17 : Nat) = 16 + 1 from rfl, hcmp 16]
    rfl
  · -- IdentityKey.equals distinct non-null
    let jh : Jvm.JvmHeap SerBridgeExt :=
      { objects := #[
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))],
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId1)))],
          .instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId2)))],
          .instance dagCls []
        ] }
    have hstep : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 8) MacrocellDag_IdentityKey_equals_prog
          (initSBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh) =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_IdentityKey_equals_prog
          { initSBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh with
            pc := 8
            stack := [.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId2))] } := fun _ => rfl
    have hp8 : MacrocellDag_IdentityKey_equals_prog[8]? = some (.if_acmpne 11) := rfl
    have href : Jvm.JvmVal.refEq? (sbHooks env).beqRefExt
        (.ext (.macroCell (.level4 nId2))) (.ext (.macroCell (.level4 nId1)))
        (sbHooks env).extDisjointFromHeap = some false := by
      conv => lhs; whnf
      simp [Ne.symm hne]
    have hcmp : ∀ (fuel : Nat),
        Jvm.runJvmRes (sbHooks env) (fuel + 1) MacrocellDag_IdentityKey_equals_prog
          { initSBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh with
            pc := 8
            stack := [.ext (.macroCell (.level4 nId1)), .ext (.macroCell (.level4 nId2))] } =
        Jvm.runJvmRes (sbHooks env) fuel MacrocellDag_IdentityKey_equals_prog
          { initSBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh with
            pc := 11
            stack := [] } := by
      intro fuel
      rw [Jvm.runJvmRes, hp8]
      dsimp only
      rw [href]
    rw [Jvm.runJvm_eq_runJvmRes (sbHooks env) (sbHooks_iteZ env) (sbHooks_iteNZ env)]
    change (Jvm.runJvmRes (sbHooks env) (17 + 8) MacrocellDag_IdentityKey_equals_prog
      (initSBState [(0, .heapRef 0), (1, .heapRef 2)] {} jh)).map Prod.fst = _
    rw [hstep 17, show (17 : Nat) = 16 + 1 from rfl, hcmp 16]
    rfl

theorem serializer_macrocellDag_add_hit_equiv (env : SerBridgeEnv) (cached : UInt32) (nId : Nat) :
    let (dagAddr, _entriesAddr, _kidsAddr, entryIdsAddr, hp0, jh0) := initEmptyDagState 16
    let (kCached, jh1) := jh0.alloc (.instance dagIdKeyCls [("node", .ext (.macroCell (.level4 nId)))])
    let hp1 := sbSetMap hp0 entryIdsAddr [(.heapRef kCached, .ext (.boxedUInt cached))]
    Jvm.runJvm (sbHooks env) 40 MacrocellDag_add_prog
      (initSBState [(0, .heapRef dagAddr), (1, .ext (.macroCell (.level4 nId)))] hp1 jh1) =
      some (.i32 cached) :=
  (serializer_macrocellDag_equiv env cached nId (nId + 1) (by omega)).2.1

end Algorithm.KotlinJvmVerification
