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

/-!
# JVM Bytecode Equivalence for Life105/Life106/Plaintext Result & Warning DTOs,
# `MacrocellDag.Companion`, `CellStateFormat.FixedFormat.Companion`, and `CellStateSerializationKt`

Verifies all 72 lifted JVM bytecode programs across:
- `Life105Result` (6), `Life105Status` (3), `Life105Status$InvalidHeader` (3),
  `Life105Status$UnexpectedInput` (6), `Life105Warning` (3), `Life105Warning$UnexpectedInput` (6)
- `Life106Result` (5), `Life106Status` (3), `Life106Status$InvalidHeader` (3),
  `Life106Status$InvalidLine` (5)
- `PlaintextResult` (5), `PlaintextWarning` (3), `PlaintextWarning$BlankLine` (4),
  `PlaintextWarning$ShortLine` (4), `PlaintextWarning$UnexpectedChar` (6)
- `MacrocellDag$Companion` (2), `CellStateFormat$FixedFormat$Companion` (3),
  `CellStateSerializationKt` (2)
-/

private inductive LprDeserResult where
  | successful (warnings : List String) (cellState : Nat)
  | unsuccessful (errors : List String)

private inductive LprExt where
  | kClass (cls : String)
  | fixedFormat (cls : String)
  | intOffsetCompanion
  | serializer (id : Nat)
  | strList (elems : List String)
  | strSeq (elems : List String)
  | deserResult (res : LprDeserResult)
  | cellState (id : Nat)

private structure LprHeap where
  trimMarginFn : String → String := id
  splitFn : String → String → List String := fun s _ => [s]
  deserializeFn : Nat → List String → LprDeserResult := fun _ _ => .successful [] 0
  offsetByFn : Nat → UInt64 → Nat := fun cs _ => cs
  toCellStateFn : String → UInt64 → Nat → Bool → Nat := fun _ _ _ _ => 0
  deriving Inhabited

private abbrev LprVal := Jvm.JvmVal LprExt
private abbrev LprState := Jvm.JvmState LprExt LprHeap

private def lprInitState (slots : List (Nat × LprVal)) (hp : LprHeap := {})
    (jh : Jvm.JvmHeap LprExt := {}) : LprState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def lprSingleObjHeap (cls : String) (fields : List (String × LprVal) := []) :
    Jvm.JvmHeap LprExt :=
  { objects := #[.instance cls fields] }

private def lprIsSubtype (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "com/alexvanyo/composelife/model/Life105Status$InvalidHeader",
      "com/alexvanyo/composelife/model/Life105Status"
  | "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput",
      "com/alexvanyo/composelife/model/Life105Status"
  | "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput",
      "com/alexvanyo/composelife/model/Life105Warning"
  | "com/alexvanyo/composelife/model/Life106Status$InvalidHeader",
      "com/alexvanyo/composelife/model/Life106Status"
  | "com/alexvanyo/composelife/model/Life106Status$InvalidLine",
      "com/alexvanyo/composelife/model/Life106Status"
  | "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine",
      "com/alexvanyo/composelife/model/PlaintextWarning"
  | "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine",
      "com/alexvanyo/composelife/model/PlaintextWarning"
  | "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar",
      "com/alexvanyo/composelife/model/PlaintextWarning"
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful",
      "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
      "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer",
      "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer"
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/KSerializer"
  | "java/lang/String", "java/lang/CharSequence"
  | "java/util/List", "java/lang/Iterable" => true
  | _, _ => false

private def lprInstanceOfExt (e : LprExt) (cls : String) : Bool :=
  match e, cls with
  | .kClass _, "kotlin/reflect/KClass" => true
  | .deserResult (.successful _ _), "com/alexvanyo/composelife/model/DeserializationResult$Successful" => true
  | .deserResult (.unsuccessful _), "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" => true
  | .deserResult _, "com/alexvanyo/composelife/model/DeserializationResult" => true
  | .serializer _, "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer" => true
  | .strList _, "java/util/List" => true
  | .strList _, "java/lang/Iterable" => true
  | .cellState _, "com/alexvanyo/composelife/model/CellState" => true
  | _, _ => false

private def lprCheckCastExt (cls : String) (e : LprExt) : Option LprVal :=
  match cls, e with
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .deserResult (.successful _ _) =>
    some (.ext e)
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", .deserResult (.unsuccessful _) =>
    some (.ext e)
  | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer", .serializer _ =>
    some (.ext e)
  | "java/lang/Iterable", .strList _ =>
    some (.ext e)
  | _, _ => none

private def lprResolveStatic (st : LprState) (cls field desc : String) : Option LprVal :=
  match cls, field, desc with
  | "androidx/compose/ui/unit/IntOffset", "Companion",
      "Landroidx/compose/ui/unit/IntOffset$Companion;" =>
    some (.ext .intOffsetCompanion)
  | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer", "INSTANCE",
      "Lcom/alexvanyo/composelife/model/PlaintextCellStateSerializer;" =>
    some (.ext (.serializer 0))
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105", "INSTANCE",
      "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105;" =>
    some (.ext (.fixedFormat "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105"))
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106", "INSTANCE",
      "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106;" =>
    some (.ext (.fixedFormat "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106"))
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell", "INSTANCE",
      "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell;" =>
    some (.ext (.fixedFormat "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell"))
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext", "INSTANCE",
      "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext;" =>
    some (.ext (.fixedFormat "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext"))
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding", "INSTANCE",
      "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding;" =>
    some (.ext (.fixedFormat "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding"))
  | _, _, _ => st.jvmHeap.getStatic? cls field

private def lprStepInvokeVirtual (st : LprState) (cls method desc : String) (args : List LprVal) :
    Option (Option LprVal × Jvm.JvmHeap LprExt × LprHeap) :=
  match cls, method, desc, args with
  | "androidx/compose/ui/unit/IntOffset$Companion", "getZero-nOcc-ac", "()J",
      [.ext .intOffsetCompanion] =>
    some (some (.i64 0), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/CellState", "offsetBy--gyyYBs",
      "(J)Lcom/alexvanyo/composelife/model/CellState;",
      [.ext (.cellState cs), .i64 offset] =>
    some (some (.ext (.cellState (st.heap.offsetByFn cs offset))), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "getCellState",
      "()Lcom/alexvanyo/composelife/model/CellState;",
      [.ext (.deserResult (.successful _ cs))] =>
    some (some (.ext (.cellState cs)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "getWarnings",
      "()Ljava/util/List;",
      [.ext (.deserResult (.successful warnings _))] =>
    some (some (.ext (.strList warnings)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", "getErrors",
      "()Ljava/util/List;",
      [.ext (.deserResult (.unsuccessful errors))] =>
    some (some (.ext (.strList errors)), st.jvmHeap, st.heap)
  | _, _, _, _ => none

private def lprStepInvokeInterface (st : LprState) (cls method desc : String) (args : List LprVal) :
    Option (Option LprVal × Jvm.JvmHeap LprExt × LprHeap) :=
  match cls, method, desc, args with
  | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer", "deserializeToCellState",
      "(Lkotlin/sequences/Sequence;)Lcom/alexvanyo/composelife/model/DeserializationResult;",
      [.ext (.serializer serId), .ext (.strSeq lines)] =>
    some (some (.ext (.deserResult (st.heap.deserializeFn serId lines))), st.jvmHeap, st.heap)
  | "java/util/List", "isEmpty", "()Z", [.ext (.strList xs)] =>
    some (some (.i32 (if xs.isEmpty then 1 else 0)), st.jvmHeap, st.heap)
  | _, _, _, _ => none

private def lprCheckObjClass (jh : Jvm.JvmHeap LprExt) (addr : Nat) (expected : String) : Bool :=
  match jh.objects.toList[addr]? with
  | some (.instance objCls _) => objCls == expected || lprIsSubtype objCls expected
  | _ => false

private def lprStepInvokeSpecial (st : LprState) (cls method desc : String) (args : List LprVal) :
    Option (Option LprVal × Jvm.JvmHeap LprExt × LprHeap) :=
  match cls, method, desc, args with
  | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
      [.heapRef addr, .str msg] =>
    if lprCheckObjClass st.jvmHeap addr "java/lang/IllegalStateException" then
      some (none, st.jvmHeap.writeField addr "message" (.str msg), st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Result", "<init>",
      "(Lcom/alexvanyo/composelife/model/Life105Status;[Ljava/lang/Object;[J)V",
      [.heapRef addr, status, warnings, cells] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life105Result" &&
        !status.isNull && !warnings.isNull && !cells.isNull then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/Life105Result"
          [("cells", cells), ("warnings", warnings), ("status", status)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Status", "<init>", "()V", [.heapRef addr] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life105Status" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Status", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", [.heapRef addr, _] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life105Status" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput", "<init>",
      "(Ljava/lang/String;II)V", [.heapRef addr, .str line, .i32 lineIdx, .i32 colIdx] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput"
          [("columnIndex", .i32 colIdx), ("lineIndex", .i32 lineIdx), ("line", .str line)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Warning", "<init>", "()V", [.heapRef addr] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life105Warning" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Warning", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", [.heapRef addr, _] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life105Warning" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput", "<init>",
      "(Ljava/lang/String;II)V", [.heapRef addr, .str line, .i32 lineIdx, .i32 colIdx] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput"
          [("columnIndex", .i32 colIdx), ("lineIndex", .i32 lineIdx), ("line", .str line)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life106Result", "<init>",
      "(Lcom/alexvanyo/composelife/model/Life106Status;[J)V",
      [.heapRef addr, status, cells] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life106Result" &&
        !status.isNull && !cells.isNull then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/Life106Result"
          [("cells", cells), ("status", status)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life106Status", "<init>", "()V", [.heapRef addr] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life106Status" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life106Status", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", [.heapRef addr, _] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/Life106Status" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/Life106Status$InvalidLine", "<init>",
      "(ILjava/lang/String;)V", [.heapRef addr, .i32 lineIdx, .str line] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/Life106Status$InvalidLine" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/Life106Status$InvalidLine"
          [("line", .str line), ("lineIndex", .i32 lineIdx)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/PlaintextResult", "<init>",
      "([Ljava/lang/Object;[J)V", [.heapRef addr, warnings, cells] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/PlaintextResult" &&
        !warnings.isNull && !cells.isNull then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/PlaintextResult"
          [("cells", cells), ("warnings", warnings)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/PlaintextWarning", "<init>", "()V", [.heapRef addr] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/PlaintextWarning" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/PlaintextWarning", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", [.heapRef addr, _] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/PlaintextWarning" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine", "<init>",
      "(I)V", [.heapRef addr, .i32 lineIdx] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine"
          [("lineIndex", .i32 lineIdx)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine", "<init>",
      "(I)V", [.heapRef addr, .i32 lineIdx] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine"
          [("lineIndex", .i32 lineIdx)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar", "<init>",
      "(III)V", [.heapRef addr, .i32 lineIdx, .i32 colIdx, .i32 cp] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar"
          [("codePoint", .i32 cp), ("columnIndex", .i32 colIdx), ("lineIndex", .i32 lineIdx)])
      some (none, jh', st.heap)
    else none
  | "com/alexvanyo/composelife/model/MacrocellDag$Companion", "<init>", "()V", [.heapRef addr] =>
    if lprCheckObjClass st.jvmHeap addr "com/alexvanyo/composelife/model/MacrocellDag$Companion" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion", "<init>", "()V",
      [.heapRef addr] =>
    if lprCheckObjClass st.jvmHeap addr
        "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion" then
      some (none, st.jvmHeap, st.heap)
    else none
  | "kotlinx/serialization/internal/ObjectSerializer", "<init>",
      "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
      [.heapRef addr, .str serialName, objInst, .heapRef annArr] =>
    if lprCheckObjClass st.jvmHeap addr "kotlinx/serialization/internal/ObjectSerializer" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "kotlinx/serialization/internal/ObjectSerializer"
          [("serialName", .str serialName), ("objectInstance", objInst),
           ("annotations", .heapRef annArr)])
      some (none, jh', st.heap)
    else none
  | "kotlinx/serialization/SealedClassSerializer", "<init>",
      "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V",
      [.heapRef addr, .str serialName, baseCls, .heapRef subClsArr,
       .heapRef subSerArr, .heapRef annArr] =>
    if lprCheckObjClass st.jvmHeap addr "kotlinx/serialization/SealedClassSerializer" then
      let jh' := st.jvmHeap.setFast addr
        (.instance "kotlinx/serialization/SealedClassSerializer"
          [("serialName", .str serialName), ("baseClass", baseCls),
           ("subclasses", .heapRef subClsArr), ("subclassSerializers", .heapRef subSerArr),
           ("annotations", .heapRef annArr)])
      some (none, jh', st.heap)
    else none
  | _, _, _, _ => none

private def lprStepInvokeStatic (st : LprState) (cls method desc : String) (args : List LprVal) :
    Option (Option LprVal × Jvm.JvmHeap LprExt × LprHeap) :=
  match cls, method, desc, args with
  | "kotlin/jvm/internal/Reflection", "getOrCreateKotlinClass",
      "(Ljava/lang/Class;)Lkotlin/reflect/KClass;", [.classRef c] =>
    some (some (.ext (.kClass c)), st.jvmHeap, st.heap)
  | "kotlin/text/StringsKt", "trimMargin$default",
      "(Ljava/lang/String;Ljava/lang/String;ILjava/lang/Object;)Ljava/lang/String;",
      [.str s, .null, .i32 1, .null] =>
    some (some (.str (st.heap.trimMarginFn s)), st.jvmHeap, st.heap)
  | "kotlin/text/StringsKt", "split$default",
      "(Ljava/lang/CharSequence;[Ljava/lang/String;ZIILjava/lang/Object;)Ljava/util/List;",
      [.str s, .heapRef arrAddr, .i32 0, .i32 0, .i32 6, .null] =>
    match st.jvmHeap.objects.toList[arrAddr]? with
    | some (.objArray "java/lang/String" elems) =>
      match elems.toList with
      | [.str delim] =>
        some (some (.ext (.strList (st.heap.splitFn s delim))), st.jvmHeap, st.heap)
      | _ => none
    | _ => none
  | "kotlin/collections/CollectionsKt", "asSequence",
      "(Ljava/lang/Iterable;)Lkotlin/sequences/Sequence;", [.ext (.strList xs)] =>
    some (some (.ext (.strSeq xs)), st.jvmHeap, st.heap)
  | "kotlin/collections/CollectionsKt", "joinToString$default",
      "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;",
      [.ext (.strList xs), .str sep, .null, .null, .i32 0, .null, .null, .i32 62, .null] =>
    some (some (.str (String.intercalate sep xs)), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/model/CellStateSerializationKt", "toCellState-aW-9-wM",
      "(Ljava/lang/String;JLcom/alexvanyo/composelife/model/FixedFormatCellStateSerializer;Z)Lcom/alexvanyo/composelife/model/CellState;",
      [.str src, .i64 offset, .ext (.serializer serId), .i32 throwFlag] =>
    some (some (.ext (.cellState (st.heap.toCellStateFn src offset serId (throwFlag != 0)))),
      st.jvmHeap, st.heap)
  | _, _, _, _ => none

private def lprHooks : Jvm.JvmHooks LprExt LprHeap :=
  mkSimpleHooks
    (isSubtypeOf := lprIsSubtype)
    (instanceOfExt := lprInstanceOfExt)
    (checkCastExt := lprCheckCastExt)
    (getStatic := lprResolveStatic)
    (invokeVirtual := lprStepInvokeVirtual)
    (invokeInterface := lprStepInvokeInterface)
    (invokeSpecial := lprStepInvokeSpecial)
    (invokeStatic := lprStepInvokeStatic)

/-! ## 1. `Life105Result` (6 programs) -/

theorem life105Result_init_equiv (statusAddr warningsAddr cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 25 Life105Result_init_prog
        (lprInitState
          [(0, .heapRef 0), (1, .heapRef statusAddr), (2, .heapRef warningsAddr), (3, .heapRef cellsAddr)]
          {} (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Result")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.heapRef statusAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.heapRef warningsAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.heapRef cellsAddr) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Result_getStatus_equiv (statusAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Result_getStatus_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Result"
            [("status", .heapRef statusAddr)])) =
        some (.heapRef statusAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Result_getWarnings_equiv (warningsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Result_getWarnings_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Result"
            [("warnings", .heapRef warningsAddr)])) =
        some (.heapRef warningsAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Result_getCells_equiv (cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Result_getCells_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Result"
            [("cells", .heapRef cellsAddr)])) =
        some (.heapRef cellsAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Result_init_1_equiv (statusAddr warningsAddr cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Result_init_1_prog
        (lprInitState
          [(0, .heapRef 0), (1, .heapRef statusAddr), (2, .heapRef warningsAddr),
           (3, .heapRef cellsAddr), (4, .null)]
          {} (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Result")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.heapRef statusAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.heapRef warningsAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.heapRef cellsAddr) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Result_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Result_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/Life105Result" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 2. `Life105Status` (3 programs) -/

theorem life105Status_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_init_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/Life105Status" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 3. `Life105Status$InvalidHeader` (3 programs) -/

theorem life105Status_InvalidHeader_init_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 15 Life105Status_InvalidHeader_init_prog
        (lprInitState [(0, .heapRef 0), (1, .str line)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$InvalidHeader")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_InvalidHeader_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_InvalidHeader_getLine_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$InvalidHeader"
            [("line", .str line)])) =
        some (.str line, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_InvalidHeader_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 Life105Status_InvalidHeader_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 4. `Life105Status$UnexpectedInput` (6 programs) -/

theorem life105Status_UnexpectedInput_init_equiv (line : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 20 Life105Status_UnexpectedInput_init_prog
        (lprInitState
          [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex), (3, .i32 columnIndex)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_UnexpectedInput_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_UnexpectedInput_getLine_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput"
            [("line", .str line)])) =
        some (.str line, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_UnexpectedInput_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_UnexpectedInput_getLineIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput"
            [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_UnexpectedInput_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_UnexpectedInput_getColumnIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput"
            [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_UnexpectedInput_init_1_equiv
    (line : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Status_UnexpectedInput_init_1_prog
        (lprInitState
          [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex),
           (3, .i32 columnIndex), (4, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Status$UnexpectedInput")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Status_UnexpectedInput_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 Life105Status_UnexpectedInput_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 5. `Life105Warning` (3 programs) -/

theorem life105Warning_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_init_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/Life105Warning" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 6. `Life105Warning$UnexpectedInput` (6 programs) -/

theorem life105Warning_UnexpectedInput_init_equiv
    (line : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 20 Life105Warning_UnexpectedInput_init_prog
        (lprInitState
          [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex), (3, .i32 columnIndex)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_UnexpectedInput_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_UnexpectedInput_getLine_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput"
            [("line", .str line)])) =
        some (.str line, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_UnexpectedInput_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_UnexpectedInput_getLineIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput"
            [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_UnexpectedInput_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_UnexpectedInput_getColumnIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput"
            [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_UnexpectedInput_init_1_equiv
    (line : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life105Warning_UnexpectedInput_init_1_prog
        (lprInitState
          [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex),
           (3, .i32 columnIndex), (4, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life105Warning$UnexpectedInput")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life105Warning_UnexpectedInput_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 Life105Warning_UnexpectedInput_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 7. `Life106Result` (5 programs) -/

theorem life106Result_init_equiv (statusAddr cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 20 Life106Result_init_prog
        (lprInitState [(0, .heapRef 0), (1, .heapRef statusAddr), (2, .heapRef cellsAddr)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Result")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.heapRef statusAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.heapRef cellsAddr) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Result_getStatus_equiv (statusAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Result_getStatus_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Result"
            [("status", .heapRef statusAddr)])) =
        some (.heapRef statusAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Result_getCells_equiv (cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Result_getCells_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Result"
            [("cells", .heapRef cellsAddr)])) =
        some (.heapRef cellsAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Result_init_1_equiv (statusAddr cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Result_init_1_prog
        (lprInitState
          [(0, .heapRef 0), (1, .heapRef statusAddr), (2, .heapRef cellsAddr), (3, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Result")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.heapRef statusAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.heapRef cellsAddr) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Result_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Result_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/Life106Result" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 8. `Life106Status` (3 programs) -/

theorem life106Status_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_init_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/Life106Status" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 9. `Life106Status$InvalidHeader` (3 programs) -/

theorem life106Status_InvalidHeader_init_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 15 Life106Status_InvalidHeader_init_prog
        (lprInitState [(0, .heapRef 0), (1, .str line)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status$InvalidHeader")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_InvalidHeader_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_InvalidHeader_getLine_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status$InvalidHeader"
            [("line", .str line)])) =
        some (.str line, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_InvalidHeader_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 Life106Status_InvalidHeader_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 10. `Life106Status$InvalidLine` (5 programs) -/

theorem life106Status_InvalidLine_init_equiv (lineIndex : UInt32) (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 20 Life106Status_InvalidLine_init_prog
        (lprInitState [(0, .heapRef 0), (1, .i32 lineIndex), (2, .str line)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status$InvalidLine")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_InvalidLine_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_InvalidLine_getLineIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status$InvalidLine"
            [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_InvalidLine_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_InvalidLine_getLine_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status$InvalidLine"
            [("line", .str line)])) =
        some (.str line, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_InvalidLine_init_1_equiv (lineIndex : UInt32) (line : String) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 Life106Status_InvalidLine_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .i32 lineIndex), (2, .str line), (3, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/Life106Status$InvalidLine")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem life106Status_InvalidLine_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 Life106Status_InvalidLine_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 11. `PlaintextResult` (5 programs) -/

theorem plaintextResult_init_equiv (warningsAddr cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 20 PlaintextResult_init_prog
        (lprInitState [(0, .heapRef 0), (1, .heapRef warningsAddr), (2, .heapRef cellsAddr)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextResult")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.heapRef warningsAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.heapRef cellsAddr) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextResult_getWarnings_equiv (warningsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextResult_getWarnings_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextResult"
            [("warnings", .heapRef warningsAddr)])) =
        some (.heapRef warningsAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextResult_getCells_equiv (cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextResult_getCells_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextResult"
            [("cells", .heapRef cellsAddr)])) =
        some (.heapRef cellsAddr, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextResult_init_1_equiv (warningsAddr cellsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextResult_init_1_prog
        (lprInitState
          [(0, .heapRef 0), (1, .heapRef warningsAddr), (2, .heapRef cellsAddr), (3, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextResult")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.heapRef warningsAddr) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.heapRef cellsAddr) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextResult_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextResult_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/PlaintextResult" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 12. `PlaintextWarning` (3 programs) -/

theorem plaintextWarning_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_init_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_clinit_prog (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/PlaintextWarning" "$stable" =
        some (.i32 8) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 13. `PlaintextWarning$BlankLine` (4 programs) -/

theorem plaintextWarning_BlankLine_init_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 15 PlaintextWarning_BlankLine_init_prog
        (lprInitState [(0, .heapRef 0), (1, .i32 lineIndex)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_BlankLine_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_BlankLine_getLineIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine"
            [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_BlankLine_init_1_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_BlankLine_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .i32 lineIndex), (2, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$BlankLine")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_BlankLine_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 PlaintextWarning_BlankLine_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 14. `PlaintextWarning$ShortLine` (4 programs) -/

theorem plaintextWarning_ShortLine_init_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 15 PlaintextWarning_ShortLine_init_prog
        (lprInitState [(0, .heapRef 0), (1, .i32 lineIndex)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_ShortLine_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_ShortLine_getLineIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine"
            [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_ShortLine_init_1_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_ShortLine_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .i32 lineIndex), (2, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$ShortLine")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_ShortLine_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 PlaintextWarning_ShortLine_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 15. `PlaintextWarning$UnexpectedChar` (6 programs) -/

theorem plaintextWarning_UnexpectedChar_init_equiv (lineIndex columnIndex codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 20 PlaintextWarning_UnexpectedChar_init_prog
        (lprInitState
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .i32 codePoint)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "codePoint" = some (.i32 codePoint) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_UnexpectedChar_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_UnexpectedChar_getLineIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar"
            [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_UnexpectedChar_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_UnexpectedChar_getColumnIndex_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar"
            [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_UnexpectedChar_getCodePoint_equiv (codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_UnexpectedChar_getCodePoint_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar"
            [("codePoint", .i32 codePoint)])) =
        some (.i32 codePoint, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_UnexpectedChar_init_1_equiv (lineIndex columnIndex codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 PlaintextWarning_UnexpectedChar_init_1_prog
        (lprInitState
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex),
           (3, .i32 codePoint), (4, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/PlaintextWarning$UnexpectedChar")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "codePoint" = some (.i32 codePoint) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem plaintextWarning_UnexpectedChar_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 5 PlaintextWarning_UnexpectedChar_clinit_prog (lprInitState []) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 16. `MacrocellDag$Companion` (2 programs) -/

theorem macrocellDag_Companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 MacrocellDag_Companion_init_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/MacrocellDag$Companion")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem macrocellDag_Companion_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 MacrocellDag_Companion_init_1_prog
        (lprInitState [(0, .heapRef 0), (1, .null)] {}
          (lprSingleObjHeap "com/alexvanyo/composelife/model/MacrocellDag$Companion")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 17. `CellStateFormat$FixedFormat$Companion` (3 programs) -/

theorem cellStateFormat_FixedFormat_Companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 10 CellStateFormat_FixedFormat_Companion_init_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap
            "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion")) =
        some (.unit, endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateFormat_FixedFormat_Companion_serializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 110 CellStateFormat_FixedFormat_Companion_serializer_prog
        (lprInitState [(0, .heapRef 0)] {}
          (lprSingleObjHeap
            "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion")) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "serialName" =
        some (.str "com.alexvanyo.composelife.model.CellStateFormat.FixedFormat") ∧
      endSt.jvmHeap.readField? (.heapRef 1) "baseClass" =
        some (.ext (.kClass "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat")) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateFormat_FixedFormat_Companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lprHooks 15 CellStateFormat_FixedFormat_Companion_clinit_prog
        (lprInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic?
          "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion" "$$INSTANCE" =
        some (.heapRef 0) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 18. `CellStateSerializationKt` (2 programs) -/

theorem cellStateSerializationKt_toCellState_clean_equiv
    (src : String) (offset : UInt64) (serId : Nat) (throwOnWarnings : Bool)
    (trimMarginFn : String → String) (splitFn : String → String → List String)
    (cellStateFn : Nat → List String → Nat) (offsetByFn : Nat → UInt64 → Nat) :
    let hp : LprHeap :=
      { trimMarginFn := trimMarginFn
        splitFn := splitFn
        deserializeFn := fun id ls => .successful [] (cellStateFn id ls)
        offsetByFn := offsetByFn }
    let expected := offsetByFn (cellStateFn serId (splitFn (trimMarginFn src) "\n")) offset
    ∃ endSt,
      Jvm.runJvmRes lprHooks 70 CellStateSerializationKt_toCellState_prog
        (lprInitState
          [(0, .str src), (1, .i64 offset), (3, .ext (.serializer serId)),
           (4, .i32 (if throwOnWarnings then 1 else 0))] hp) =
        some (.ext (.cellState expected), endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateSerializationKt_toCellState_warningsAllowed_equiv
    (src : String) (offset : UInt64) (serId : Nat)
    (trimMarginFn : String → String) (splitFn : String → String → List String)
    (warnHeadFn : Nat → List String → String) (warnTailFn : Nat → List String → List String)
    (cellStateFn : Nat → List String → Nat) (offsetByFn : Nat → UInt64 → Nat) :
    let hp : LprHeap :=
      { trimMarginFn := trimMarginFn
        splitFn := splitFn
        deserializeFn := fun id ls =>
          .successful (warnHeadFn id ls :: warnTailFn id ls) (cellStateFn id ls)
        offsetByFn := offsetByFn }
    let expected := offsetByFn (cellStateFn serId (splitFn (trimMarginFn src) "\n")) offset
    ∃ endSt,
      Jvm.runJvmRes lprHooks 70 CellStateSerializationKt_toCellState_prog
        (lprInitState
          [(0, .str src), (1, .i64 offset), (3, .ext (.serializer serId)), (4, .i32 0)] hp) =
        some (.ext (.cellState expected), endSt) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

private def lprConcatPrefix (pfx s : String) : String :=
  pfx.toList.foldr (fun c acc => String.singleton c ++ acc) (s ++ "")

private theorem lprConcatPrefix_aux (cs : List Char) (s : String) :
    cs.foldr (fun c acc => String.singleton c ++ acc) (s ++ "") = String.ofList cs ++ s := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldr_cons, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.ext
    simp only [String.toList_append, String.toList_ofList, String.toList_singleton,
      List.singleton_append]

private theorem lprConcatPrefix_eq (pfx s : String) :
    lprConcatPrefix pfx s = pfx ++ s := by
  unfold lprConcatPrefix
  rw [lprConcatPrefix_aux, String.ofList_toList]

theorem cellStateSerializationKt_toCellState_warningsThrow_equiv
    (src : String) (offset : UInt64) (serId : Nat)
    (trimMarginFn : String → String) (splitFn : String → String → List String)
    (warnHeadFn : Nat → List String → String) (warnTailFn : Nat → List String → List String)
    (cellStateFn : Nat → List String → Nat) (offsetByFn : Nat → UInt64 → Nat) :
    let hp : LprHeap :=
      { trimMarginFn := trimMarginFn
        splitFn := splitFn
        deserializeFn := fun id ls =>
          .successful (warnHeadFn id ls :: warnTailFn id ls) (cellStateFn id ls)
        offsetByFn := offsetByFn }
    let lines := splitFn (trimMarginFn src) "\n"
    let warnings := warnHeadFn serId lines :: warnTailFn serId lines
    ∃ endSt,
      Jvm.runJvmResWithHandlers lprHooks [] (fun _ _ => none) 90
        CellStateSerializationKt_toCellState_prog
        (lprInitState
          [(0, .str src), (1, .i64 offset), (3, .ext (.serializer serId)), (4, .i32 1)] hp) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str ("Warnings when parsing cell state!\n" ++ String.intercalate "\n" warnings)) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  rw [← lprConcatPrefix_eq]
  jvm_prove

theorem cellStateSerializationKt_toCellState_unsuccessful_equiv
    (src : String) (offset : UInt64) (serId : Nat) (throwOnWarnings : Bool)
    (trimMarginFn : String → String) (splitFn : String → String → List String)
    (errorsFn : Nat → List String → List String) :
    let hp : LprHeap :=
      { trimMarginFn := trimMarginFn
        splitFn := splitFn
        deserializeFn := fun id ls => .unsuccessful (errorsFn id ls) }
    let errors := errorsFn serId (splitFn (trimMarginFn src) "\n")
    ∃ endSt,
      Jvm.runJvmResWithHandlers lprHooks [] (fun _ _ => none) 90
        CellStateSerializationKt_toCellState_prog
        (lprInitState
          [(0, .str src), (1, .i64 offset), (3, .ext (.serializer serId)),
           (4, .i32 (if throwOnWarnings then 1 else 0))] hp) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str ("Could not parse cell state!\n" ++ String.intercalate "\n" errors)) := by
  dsimp only [lprInitState, Jvm.initJvmState, List.foldl]
  rw [← lprConcatPrefix_eq]
  jvm_prove

theorem cellStateSerializationKt_toCellState_default_equiv
    (src : String) (offset : UInt64) (serId : Nat) (throwOnWarnings b0 b1 b2 : Bool)
    (hp : LprHeap) :
    let mask : UInt32 :=
      (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0)
    let effOffset : UInt64 := if b0 then 0 else offset
    let effSerId : Nat := if b1 then 0 else serId
    let effThrow : Bool := if b2 then true else throwOnWarnings
    ∃ endSt,
      Jvm.runJvmRes lprHooks 40 CellStateSerializationKt_toCellState_aW_9_wM_default_prog
        (lprInitState
          [(0, .str src), (1, .i64 offset), (3, .ext (.serializer serId)),
           (4, .i32 (if throwOnWarnings then 1 else 0)), (5, .i32 mask), (6, .null)] hp) =
        some (.ext (.cellState (hp.toCellStateFn src effOffset effSerId effThrow)), endSt) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases throwOnWarnings <;>
    (dsimp only [lprInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

end Algorithm.KotlinJvmVerification
