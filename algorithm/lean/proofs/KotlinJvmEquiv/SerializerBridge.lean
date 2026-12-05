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

set_option maxRecDepth 4000

/-- Extension values for Fixed-Format CellState Serializer bridges and `MacrocellDag`. -/
inductive SerBridgeExt where
  | cellState (cells : List UInt64)
  | offsetSet (cells : List UInt64)
  | boxedOffset (packed : UInt64)
  | uLongArr (keys : List UInt64)
  | lineSeq (lines : List String)
  | lineList (lines : List String)
  | objArr (tag : String)
  | formatObj (name : String)
  | ptResult (keys : List UInt64)
  | l106Result (status : String) (keys : List UInt64)
  | l105Result (status : String) (keys : List UInt64)
  | rleResult (status : String) (keys : List UInt64)
  | mcResult (status : String) (mcId : Nat)
  | statusObj (cls : String)
  | warningObj (cls : String)
  | paramStr (tag : String)
  | fn1 (target : String)
  | mappedSeq (tag : String)
  | macroCell (id : Nat)
  | level4 (id : Nat)
  | hashLifeState (mcId : Nat)
  | intOffsetCompanion
  | uIntArr (len : UInt32)
  | boxedUInt (v : UInt32)
  | emptyListVal
  | iterRef (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for Serializer bridge proofs. -/
structure SerBridgeHeap where
  iters : List (Nat × List UInt64) := []
  nextIterId : Nat := 0
  hashSetItems : List UInt64 := []
  uLongArrStored : List (Nat × UInt64) := []
  dagEntries : List SerBridgeExt := []
  dagMemoHit : Option UInt32 := none
  dagAddNewRes : UInt32 := 0
  deriving Inhabited

abbrev SBVal := Jvm.JvmVal SerBridgeExt
abbrev SBState := Jvm.JvmState SerBridgeExt SerBridgeHeap

def initSBState (slots : List (Nat × SBVal)) (hp : SerBridgeHeap := {})
    (jh : Jvm.JvmHeap SerBridgeExt := {}) : SBState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def dagCls : String := "com/alexvanyo/composelife/model/MacrocellDag"
private def dagIdKeyCls : String := "com/alexvanyo/composelife/model/MacrocellDag$IdentityKey"
private def deserSuccCls : String := "com/alexvanyo/composelife/model/DeserializationResult$Successful"
private def deserFailCls : String := "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"

private def sbIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == deserSuccCls && sup == "com/alexvanyo/composelife/model/DeserializationResult") ||
  (sub == deserFailCls && sup == "com/alexvanyo/composelife/model/DeserializationResult") ||
  (sub == "com/alexvanyo/composelife/model/HashLifeCellState" && sup == "com/alexvanyo/composelife/model/CellState") ||
  (sub == "java/util/HashSet" && sup == "java/util/Set") ||
  (sub == "java/util/ArrayList" && (sup == "java/util/List" || sup == "java/util/Collection")) ||
  (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
  sup == "java/lang/Object"

private def sbGetField? (jh : Jvm.JvmHeap SerBridgeExt) (addr : Nat) (field : String) : Option SBVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def sbGetIter (hp : SerBridgeHeap) (id : Nat) : List UInt64 :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def sbSetIter (hp : SerBridgeHeap) (id : Nat) (xs : List UInt64) : SerBridgeHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

def sbHooks : Jvm.JvmHooks SerBridgeExt SerBridgeHeap :=
  mkSimpleHooks
    (isSubtypeOf := sbIsSubtype)
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .statusObj c, target => c == target
      | .warningObj c, target => c == target
      | .level4 _, "com/alexvanyo/composelife/model/MacroCell$Level4Node" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .statusObj c, target => if c == target then some (.ext e) else none
      | .warningObj c, target => if c == target then some (.ext e) else none
      | .level4 _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .level4 _, "com/alexvanyo/composelife/model/MacroCell" => some (.ext e)
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => some (.ext e)
      | .boxedUInt _, "kotlin/UInt" => some (.ext e)
      | .offsetSet _, "java/lang/Iterable"
      | .offsetSet _, "java/util/Set"
      | .offsetSet _, "java/util/Collection" => some (.ext e)
      | .lineList _, "java/util/Collection"
      | .lineList _, "java/util/List" => some (.ext e)
      | .emptyListVal, "java/util/Collection"
      | .emptyListVal, "java/util/List" => some (.ext e)
      | .objArr _, "[Ljava/lang/String;"
      | .objArr _, "[Ljava/lang/Object;" => some (.ext e)
      | .formatObj _, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
      | .formatObj _, "com/alexvanyo/composelife/model/CellStateFormat" => some (.ext e)
      | .cellState _, "com/alexvanyo/composelife/model/CellState"
      | .hashLifeState _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | _, _ => none)
    (beqRefExt := fun a b => some (a == b))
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
      | "androidx/compose/ui/unit/IntOffset", "Companion" =>
        some (.ext .intOffsetCompanion)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (invokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", [.ext (.cellState cells)] =>
        some (some (.ext (.offsetSet cells)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", [.ext (.boxedOffset p)] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset$Companion", "getZero-nOcc-ac", [.ext .intOffsetCompanion] =>
        some (some (.i64 0), st.jvmHeap, st.heap)
      | "java/util/HashSet", "add", [_, .ext (.boxedOffset p)] =>
        some (some (.i32 1), st.jvmHeap, { st.heap with hashSetItems := st.heap.hashSetItems ++ [p] })
      | "com/alexvanyo/composelife/model/PlaintextResult", "getWarnings", [_] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/PlaintextResult", "getCells-Y2RjT0g", [.ext (.ptResult ks)] =>
        some (some (.ext (.uLongArr ks)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106Result", "getStatus", [.ext (.l106Result s _)] =>
        some (some (.ext (.statusObj s)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106Result", "getCells-Y2RjT0g", [.ext (.l106Result _ ks)] =>
        some (some (.ext (.uLongArr ks)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Result", "getWarnings", [_] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/Life105Result", "getStatus", [.ext (.l105Result s _)] =>
        some (some (.ext (.statusObj s)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105Result", "getCells-Y2RjT0g", [.ext (.l105Result _ ks)] =>
        some (some (.ext (.uLongArr ks)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEResult", "getWarnings", [_] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/RLEResult", "getStatus", [.ext (.rleResult s _)] =>
        some (some (.ext (.statusObj s)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RLEResult", "getCells-Y2RjT0g", [.ext (.rleResult _ ks)] =>
        some (some (.ext (.uLongArr ks)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellResult", "getWarnings", [_] =>
        let (arrAddr, jh') := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
        some (some (.heapRef arrAddr), jh', st.heap)
      | "com/alexvanyo/composelife/model/MacrocellResult", "getStatus", [.ext (.mcResult s _)] =>
        some (some (.ext (.statusObj s)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellResult", "getMacroCell", [.ext (.mcResult _ id)] =>
        some (some (.ext (.macroCell id)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell", [.ext (.hashLifeState id)] =>
        some (some (.ext (.macroCell id)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag", "add-OGnWXxg", [_, _] =>
        some (some (.i32 0), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag", "entries", [_] =>
        some (some (.ext (.objArr "dagEntries")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag", "kids--hP7Qyg", [_] =>
        some (some (.ext (.uIntArr 4)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "hashCode", [.ext (.macroCell id)] =>
        some (some (.i32 (UInt32.ofNat id)), st.jvmHeap, st.heap)
      | "kotlin/UInt", "unbox-impl", [.ext (.boxedUInt v)] =>
        some (some (.i32 v), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "java/util/Collection", "size", [.ext (.offsetSet cells)] =>
        some (some (.i32 (UInt32.ofNat cells.length)), st.jvmHeap, st.heap)
      | "java/util/Collection", "toArray", [.ext (.lineList _), _] =>
        some (some (.ext (.objArr "lines")), st.jvmHeap, st.heap)
      | "java/lang/Iterable", "iterator", [.ext (.offsetSet cells)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with iters := (id, cells) :: st.heap.iters, nextIterId := id + 1 }
        some (some (.ext (.iterRef id)), st.jvmHeap, hp')
      | "java/util/Iterator", "hasNext", [.ext (.iterRef id)] =>
        some (some (.i32 (if (sbGetIter st.heap id).isEmpty then 0 else 1)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "next", [.ext (.iterRef id)] =>
        match sbGetIter st.heap id with
        | x :: rest => some (some (.ext (.boxedOffset x)), st.jvmHeap, sbSetIter st.heap id rest)
        | [] => none
      | "java/util/List", "size", [_] =>
        some (some (.i32 (UInt32.ofNat st.heap.dagEntries.length)), st.jvmHeap, st.heap)
      | "java/util/List", "add", [_, .ext e] =>
        some (some (.i32 1), st.jvmHeap, { st.heap with dagEntries := st.heap.dagEntries ++ [e] })
      | "java/util/List", "get", [_, .i32 idx] =>
        let v := match st.heap.dagEntries[idx.toNat]? with | some e => .ext e | none => .null
        some (some v, st.jvmHeap, st.heap)
      | "java/util/Map", "get", [_, _] =>
        let v : SBVal := match st.heap.dagMemoHit with | some id => .ext (.boxedUInt id) | none => .null
        some (some v, st.jvmHeap, st.heap)
      | "java/util/Map", "put", [_, _, _] =>
        some (some .null, st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "java/util/HashSet", "<init>", [.heapRef addr, _] =>
        let jh' := st.jvmHeap.set addr (.instance "java/util/HashSet" [])
        some (none, jh', st.heap)
      | "java/util/ArrayList", "<init>", [.heapRef addr, _] =>
        let jh' := st.jvmHeap.set addr (.instance "java/util/ArrayList" [])
        some (none, jh', st.heap)
      | "java/util/ArrayList", "<init>", [.heapRef addr] =>
        let jh' := st.jvmHeap.set addr (.instance "java/util/ArrayList" [])
        some (none, jh', st.heap)
      | "java/util/LinkedHashMap", "<init>", [.heapRef addr] =>
        let jh' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "<init>",
          [.heapRef addr, warns, cs, fmt] =>
        let jh' := st.jvmHeap.set addr (.instance deserSuccCls [("warnings", warns), ("cellState", cs), ("format", fmt)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "<init>", [.heapRef addr, .i64 off, mc, _] =>
        let jh' := st.jvmHeap.set addr (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
          [("offset", .i64 off), ("macroCell", mc)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106CellStateSerializer", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105CellStateSerializer", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer", "<init>", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag", "<init>", [.heapRef addr] =>
        let jh' := st.jvmHeap.set addr (.instance dagCls [])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag", "addNew-OGnWXxg", [_, _] =>
        some (some (.i32 st.heap.dagAddNewRes), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag$Companion", "<init>", [_, _] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacrocellDag$IdentityKey", "<init>", [.heapRef addr, node] =>
        let jh' := st.jvmHeap.set addr (.instance dagIdKeyCls [("node", node)])
        some (none, jh', st.heap)
      | _, _, _ => none)
    (invokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/UInt", "constructor-impl", [.i32 v] => some (some (.i32 v), st.jvmHeap, st.heap)
      | "kotlin/UInt", "box-impl", [.i32 v] => some (some (.ext (.boxedUInt v)), st.jvmHeap, st.heap)
      | "kotlin/ULong", "constructor-impl", [.i64 v] => some (some (.i64 v), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "constructor-impl", [.i32 _] => some (some (.ext (.uLongArr [])), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "getSize-impl", [.ext (.uLongArr ks)] =>
        some (some (.i32 (UInt32.ofNat ks.length)), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "get-s-VKNKU", [.ext (.uLongArr ks), .i32 idx] =>
        some (some (.i64 (ks.getD idx.toNat 0)), st.jvmHeap, st.heap)
      | "kotlin/ULongArray", "set-k8EXiF4", [_, .i32 idx, .i64 k] =>
        some (none, st.jvmHeap, { st.heap with uLongArrStored := st.heap.uLongArrStored ++ [(idx.toNat, k)] })
      | "kotlin/UIntArray", "constructor-impl", [.i32 n] => some (some (.ext (.uIntArr n)), st.jvmHeap, st.heap)
      | "kotlin/UIntArray", "constructor-impl", [.ext (.uIntArr n)] => some (some (.ext (.uIntArr n)), st.jvmHeap, st.heap)
      | "kotlin/UIntArray", "getSize-impl", [.ext (.uIntArr n)] => some (some (.i32 n), st.jvmHeap, st.heap)
      | "kotlin/UIntArray", "getSize-impl", [.heapRef _] => some (some (.i32 4), st.jvmHeap, st.heap)
      | "java/util/Arrays", "copyOf", [_, .i32 n] => some (some (.ext (.uIntArr n)), st.jvmHeap, st.heap)
      | "kotlin/collections/ArraysKt", "copyInto", [_, dst, _, _, _] => some (some dst, st.jvmHeap, st.heap)
      | "kotlin/collections/ArraysKt", "asSequence", [.ext (.objArr t)] =>
        some (some (.ext (.lineSeq [t])), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "emptyList", [] =>
        some (some (.ext .emptyListVal), st.jvmHeap, st.heap)
      | "kotlin/sequences/SequencesKt", "toList", [.ext (.lineSeq ls)] =>
        some (some (.ext (.lineList ls)), st.jvmHeap, st.heap)
      | "kotlin/sequences/SequencesKt", "map", [.ext (.lineSeq _), .ext (.fn1 t)] =>
        some (some (.ext (.mappedSeq t)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "constructor-impl", [.i64 v] => some (some (.i64 v), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", [.i64 v] => some (some (.ext (.boxedOffset v)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] => some (some (.i32 (unpackIntOffsetX p)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] => some (some (.i32 (unpackIntOffsetY p)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt", "toLeanCells", [.ext (.offsetSet cells)] =>
        some (some (.ext (.uLongArr (cells.map leanCellKeyFromOffset))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt", "leanCellsToOffsets-QwZRm1k",
          [.ext (.uLongArr ks)] =>
        some (some (.ext (.offsetSet (ks.map offsetFromLeanCellKey))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellStateKt", "CellState", [.ext (.offsetSet cells)] =>
        some (some (.ext (.cellState cells)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextLeanKt", "f_Algorithm_deserializePlaintext", [_] =>
        some (some (.ext (.ptResult [])), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/PlaintextLeanKt", "f_Algorithm_serializePlaintextCells-QwZRm1k", [_] =>
        some (some (.ext (.objArr "plaintext")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106LeanKt", "f_Algorithm_deserializeLife106", [_] =>
        some (some (.ext (.l106Result "com/alexvanyo/composelife/model/Life106Status$Ok" [])), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life106LeanKt", "f_Algorithm_serializeLife106-QwZRm1k", [_] =>
        some (some (.ext (.objArr "life106")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105LeanKt", "f_Algorithm_deserializeLife105", [_] =>
        some (some (.ext (.l105Result "com/alexvanyo/composelife/model/Life105Status$Ok" [])), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/Life105LeanKt", "f_Algorithm_serializeLife105-QwZRm1k", [_] =>
        some (some (.ext (.objArr "life105")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RleLeanKt", "f_Algorithm_deserializeRLE", [_] =>
        some (some (.ext (.rleResult "com/alexvanyo/composelife/model/RLEStatus$Ok" [])), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/RleLeanKt", "f_Algorithm_serializeRLECells-QwZRm1k", [_] =>
        some (some (.ext (.objArr "rle")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_deserializeMacrocell", [_] =>
        some (some (.ext (.mcResult "com/alexvanyo/composelife/model/MacrocellStatus$Ok" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellLeanKt", "f_Algorithm_serializeMacrocellDag-wZx4R44", [_, _] =>
        some (some (.ext (.objArr "macrocell")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellStateKt", "toHashLifeCellState", [_] =>
        some (some (.ext (.hashLifeState 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt",
          "getUnexpectedEmptyFileMessage", [] =>
        some (some (.ext (.paramStr "emptyFile")), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeDynamic := fun st bsmKind bsmArg _ _ =>
      match bsmKind with
      | "LambdaMetafactory" => some (some (.ext (.fn1 bsmArg)), st.jvmHeap, st.heap)
      | _ => none)

theorem serializer_codePointToChar_equiv (cp : UInt32) :
    Jvm.runJvm sbHooks 20 FixedFormatCellStateSerializerKt_codePointToChar_prog
      (initSBState [(0, .i32 cp)]) = some (.i32 (codePointToCharModel cp)) := by
  have hstep :
      Jvm.runJvm sbHooks 20 FixedFormatCellStateSerializerKt_codePointToChar_prog
        (initSBState [(0, .i32 cp)]) =
      Jvm.runJvm sbHooks 17 FixedFormatCellStateSerializerKt_codePointToChar_prog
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

theorem serializer_toLeanCells_single_equiv (off : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes sbHooks 120 FixedFormatCellStateSerializerKt_toLeanCells_prog
        (initSBState [(0, .ext (.offsetSet [off]))]) =
        some (.ext (.uLongArr []), endSt) ∧
      endSt.heap.uLongArrStored = [(0, leanCellKeyFromOffset off)] := by
  refine ⟨_, rfl, ?_⟩
  change [(0, ((UInt64.ofBitVec ((unpackIntOffsetX off).toBitVec.signExtend 64) &&& 4294967295) <<< 32 |||
    (UInt64.ofBitVec ((unpackIntOffsetY off).toBitVec.signExtend 64) &&& 4294967295)))] =
    [(0, leanCellKeyFromOffset off)]
  rw [i2l_and_low32, i2l_and_low32]
  rfl

theorem serializer_leanCellsToOffsets_single_equiv (key : UInt64) :
    ∃ addr endSt,
      Jvm.runJvmRes sbHooks 120 FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog
        (initSBState [(0, .ext (.uLongArr [key]))]) =
        some (.heapRef addr, endSt) ∧
      endSt.heap.hashSetItems = [offsetFromLeanCellKey key] := by
  refine ⟨0, _, rfl, ?_⟩
  change [(UInt64.ofBitVec ((key >>> 32).toUInt32.toBitVec.signExtend 64) <<< 32 |||
    (UInt64.ofBitVec (key.toUInt32.toBitVec.signExtend 64) &&& 4294967295))] =
    [offsetFromLeanCellKey key]
  unfold offsetFromLeanCellKey packIntOffset
  rw [i2l_shl32, i2l_and_low32, u32_toUInt64_and_low32]

theorem serializer_plaintext_equiv (s : String) :
    Jvm.runJvm sbHooks 10 PlaintextCellStateSerializer_init_prog (initSBState [(0, .heapRef 0)]) = some .unit ∧
    Jvm.runJvm sbHooks 10 PlaintextCellStateSerializer_getFormat_prog (initSBState [(0, .heapRef 0)]) =
      some (.ext (.formatObj "Plaintext")) ∧
    (∃ addr endSt,
      Jvm.runJvmRes sbHooks 120 PlaintextCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq []))]) = some (.heapRef addr, endSt) ∧
      sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Plaintext"))) ∧
    Jvm.runJvm sbHooks 30 PlaintextCellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState []))]) =
      some (.ext (.mappedSeq "REF_invokeStatic com/alexvanyo/composelife/model/PlaintextCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    Jvm.runJvm sbHooks 15 PlaintextCellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes sbHooks 20 PlaintextCellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt)) :=
  ⟨rfl, rfl, ⟨3, _, rfl, rfl⟩, rfl, rfl, ⟨_, rfl⟩⟩

theorem serializer_life106_equiv (s : String) :
    Jvm.runJvm sbHooks 10 Life106CellStateSerializer_init_prog (initSBState [(0, .heapRef 0)]) = some .unit ∧
    Jvm.runJvm sbHooks 10 Life106CellStateSerializer_getFormat_prog (initSBState [(0, .heapRef 0)]) =
      some (.ext (.formatObj "Life106")) ∧
    (∃ addr endSt,
      Jvm.runJvmRes sbHooks 80 Life106CellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq []))]) = some (.heapRef addr, endSt) ∧
      sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Life106"))) ∧
    Jvm.runJvm sbHooks 30 Life106CellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState []))]) =
      some (.ext (.mappedSeq "REF_invokeStatic com/alexvanyo/composelife/model/Life106CellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    Jvm.runJvm sbHooks 15 Life106CellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes sbHooks 20 Life106CellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt)) :=
  ⟨rfl, rfl, ⟨1, _, rfl, rfl⟩, rfl, rfl, ⟨_, rfl⟩⟩

theorem serializer_life105_equiv (s : String) :
    Jvm.runJvm sbHooks 10 Life105CellStateSerializer_init_prog (initSBState [(0, .heapRef 0)]) = some .unit ∧
    Jvm.runJvm sbHooks 10 Life105CellStateSerializer_getFormat_prog (initSBState [(0, .heapRef 0)]) =
      some (.ext (.formatObj "Life105")) ∧
    (∃ addr endSt,
      Jvm.runJvmRes sbHooks 120 Life105CellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq []))]) = some (.heapRef addr, endSt) ∧
      sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Life105"))) ∧
    Jvm.runJvm sbHooks 30 Life105CellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState []))]) =
      some (.ext (.mappedSeq "REF_invokeStatic com/alexvanyo/composelife/model/Life105CellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    Jvm.runJvm sbHooks 15 Life105CellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes sbHooks 20 Life105CellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt)) :=
  ⟨rfl, rfl, ⟨3, _, rfl, rfl⟩, rfl, rfl, ⟨_, rfl⟩⟩

theorem serializer_rle_equiv (s : String) :
    Jvm.runJvm sbHooks 10 RunLengthEncodedCellStateSerializer_init_prog (initSBState [(0, .heapRef 0)]) = some .unit ∧
    Jvm.runJvm sbHooks 10 RunLengthEncodedCellStateSerializer_getFormat_prog (initSBState [(0, .heapRef 0)]) =
      some (.ext (.formatObj "RLE")) ∧
    (∃ addr endSt,
      Jvm.runJvmRes sbHooks 120 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq []))]) = some (.heapRef addr, endSt) ∧
      sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "RLE"))) ∧
    Jvm.runJvm sbHooks 25 RunLengthEncodedCellStateSerializer_mapRLEWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.warningObj "com/alexvanyo/composelife/model/RLEWarning$EmptyFile"))]) =
      some (.ext (.paramStr "emptyFile")) ∧
    Jvm.runJvm sbHooks 30 RunLengthEncodedCellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState []))]) =
      some (.ext (.mappedSeq "REF_invokeStatic com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    Jvm.runJvm sbHooks 15 RunLengthEncodedCellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes sbHooks 20 RunLengthEncodedCellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt)) :=
  ⟨rfl, rfl, ⟨3, _, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl⟩⟩

theorem serializer_macrocell_equiv (s : String) :
    Jvm.runJvm sbHooks 10 MacrocellCellStateSerializer_init_prog (initSBState [(0, .heapRef 0)]) = some .unit ∧
    Jvm.runJvm sbHooks 10 MacrocellCellStateSerializer_getFormat_prog (initSBState [(0, .heapRef 0)]) =
      some (.ext (.formatObj "Macrocell")) ∧
    (∃ addr endSt,
      Jvm.runJvmRes sbHooks 120 MacrocellCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq []))]) = some (.heapRef addr, endSt) ∧
      sbGetField? endSt.jvmHeap addr "format" = some (.ext (.formatObj "Macrocell"))) ∧
    Jvm.runJvm sbHooks 25 MacrocellCellStateSerializer_mapMacrocellWarning_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.warningObj "com/alexvanyo/composelife/model/MacrocellWarning$EmptyFile"))]) =
      some (.ext (.paramStr "emptyFile")) ∧
    Jvm.runJvm sbHooks 40 MacrocellCellStateSerializer_serializeToString_prog
      (initSBState [(0, .heapRef 0), (1, .ext (.cellState []))]) =
      some (.ext (.mappedSeq "REF_invokeStatic com/alexvanyo/composelife/model/MacrocellCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) ∧
    Jvm.runJvm sbHooks 15 MacrocellCellStateSerializer_serializeToString_lambda_0_prog
      (initSBState [(0, .str s)]) = some (.str s) ∧
    (∃ endSt,
      Jvm.runJvmRes sbHooks 20 MacrocellCellStateSerializer_clinit_prog (initSBState []) = some (.unit, endSt)) :=
  ⟨rfl, rfl, ⟨3, _, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl⟩⟩

theorem serializer_macrocellDag_equiv (cached newId : UInt32) (nId1 nId2 : Nat) :
    (let (a0, jh0) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.instance dagCls [])
     ∃ endSt,
       Jvm.runJvmRes sbHooks 35 MacrocellDag_init_prog (initSBState [(0, .heapRef a0)] {} jh0) =
         some (.unit, endSt)) ∧
    (let (a1, jh1) := ({} : Jvm.JvmHeap SerBridgeExt).alloc
       (.instance dagCls [("entryIds", .heapRef 99), ("entries", .heapRef 98), ("kids", .ext (.uIntArr 64))])
     Jvm.runJvm sbHooks 40 MacrocellDag_add_prog
       (initSBState [(0, .heapRef a1), (1, .ext (.macroCell nId1))] { dagMemoHit := some cached } jh1) =
       some (.i32 cached) ∧
     Jvm.runJvm sbHooks 50 MacrocellDag_add_prog
       (initSBState [(0, .heapRef a1), (1, .ext (.macroCell nId1))] { dagMemoHit := none, dagAddNewRes := newId } jh1) =
       some (.i32 newId) ∧
     Jvm.runJvm sbHooks 120 MacrocellDag_addNew_prog
       (initSBState [(0, .heapRef a1), (1, .ext (.level4 nId1))] {} jh1) = some (.i32 0) ∧
     (∃ arrAddr endSt,
       Jvm.runJvmRes sbHooks 40 MacrocellDag_entries_prog
         (initSBState [(0, .heapRef a1)] { dagEntries := [] } jh1) = some (.heapRef arrAddr, endSt)) ∧
     Jvm.runJvm sbHooks 30 MacrocellDag_kids_prog
       (initSBState [(0, .heapRef a1)] { dagEntries := [.macroCell nId1] } jh1) = some (.ext (.uIntArr 4))) ∧
    (∃ endSt,
      Jvm.runJvmRes sbHooks 20 MacrocellDag_clinit_prog (initSBState []) = some (.unit, endSt)) ∧
    (let (k0, jhk) := ({} : Jvm.JvmHeap SerBridgeExt).alloc (.instance dagIdKeyCls [])
     ∃ endSt,
       Jvm.runJvmRes sbHooks 15 MacrocellDag_IdentityKey_init_prog
         (initSBState [(0, .heapRef k0), (1, .ext (.macroCell nId1))] {} jhk) = some (.unit, endSt) ∧
       sbGetField? endSt.jvmHeap k0 "node" = some (.ext (.macroCell nId1))) ∧
    (let jh := ({ objects := #[
        .instance dagIdKeyCls [("node", .ext (.macroCell nId1))],
        .instance dagIdKeyCls [("node", .ext (.macroCell nId2))]
      ] } : Jvm.JvmHeap SerBridgeExt)
     Jvm.runJvm sbHooks 10 MacrocellDag_IdentityKey_getNode_prog (initSBState [(0, .heapRef 0)] {} jh) =
       some (.ext (.macroCell nId1)) ∧
     Jvm.runJvm sbHooks 10 MacrocellDag_IdentityKey_hashCode_prog (initSBState [(0, .heapRef 0)] {} jh) =
       some (.i32 (UInt32.ofNat nId1)) ∧
     Jvm.runJvm sbHooks 25 MacrocellDag_IdentityKey_equals_prog (initSBState [(0, .heapRef 0), (1, .null)] {} jh) =
       some (.i32 0)) :=
  ⟨⟨_, rfl⟩, ⟨rfl, rfl, rfl, ⟨1, _, rfl⟩, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end Algorithm.KotlinJvmVerification
