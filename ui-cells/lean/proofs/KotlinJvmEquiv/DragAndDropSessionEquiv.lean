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

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `DragAndDropSession` & `CellStateDragAndDrop_desktopKt`

Covers all 35 lifted JVM programs across 3 classes:
1. `DragAndDropSession` (24 methods: `<init>`, `<clinit>`, all 6 `MutableState` delegate
   properties and public getters/setters, plus `updateWithOnStarted`, `updateWithOnEntered`,
   `updateWithOnMoved`, `updateWithOnExited`, `updateWithOnEnded`, `updateWithOnDrop`).
2. `CellStateDragAndDrop_desktopKt` (9 methods: `cellStateDragAndDropSource` + lambda,
   `cellStateShouldStartDragAndDrop`, `toOffset`, `getPositionInRoot`, `access$getPositionInRoot`,
   `getPositionInRoot$annotations`, `awaitAndParseCellState` + lambda).
3. `CellStateDragAndDrop_desktopKt$awaitAndParseCellState$1` (2 methods: `<init>`, `invokeSuspend`).
-/

private abbrev dndClsSession : String :=
  "com/alexvanyo/composelife/ui/cells/DragAndDropSession"
private abbrev dndClsDesktopKt : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt"
private abbrev dndClsAwaitCont : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt$awaitAndParseCellState$1"
private abbrev dndClsPoint : String :=
  "java/awt/Point"
private abbrev dndClsTransferData : String :=
  "androidx/compose/ui/draganddrop/DragAndDropTransferData"
private abbrev dndClsStringSelection : String :=
  "java/awt/datatransfer/StringSelection"

/-- Exact IEEE-754 `Float32` packing of an integer `(x, y)` AWT `Point` into a Compose `Offset`. -/
def dndPointToOffset (x y : UInt32) : UInt64 :=
  let fx := Jvm.i32ToFloat32 x
  let fy := Jvm.i32ToFloat32 y
  ((UInt64.ofBitVec (fx.toBits.toBitVec.signExtend 64)) <<< (32 : UInt64)) |||
    ((UInt64.ofBitVec (fy.toBits.toBitVec.signExtend 64)) &&& (4294967295 : UInt64))

inductive DndExt where
  | composer
  | composerCompanion
  | composerEmpty
  | offsetCompanion
  | rleSerializer
  | transferActionCompanion
  | modifier (tags : List String)
  | getCellStateFn (rle : String)
  | cellState (rle : String)
  | seqOfLines (joined : String)
  | transferable (text : String)
  | transferAction (code : UInt32)
  | listOfActions (n : Nat)
  | dndEvent (isText : Bool) (nativeKind : Nat) (px py : UInt32) (dataTag : String)
  | nativeDragEvent (px py : UInt32)
  | nativeDropEvent (px py : UInt32)
  | nativeOtherEvent
  | dragDataText (tag : String)
  | dragDataOther (tag : String)
  | deserResult (tag : String)
  | cellStateParser
  | boxedBool (b : Bool)
  | boxedOffset (off : UInt64)
  | mutState (slotId : Nat)
  | flowObj (tag : String)
  | lambda (tag : String)
  | continuation (tag : Nat)
  | coroSuspended
  deriving Repr, Inhabited

abbrev DndVal := Jvm.JvmVal DndExt

structure DndHeap where
  nextSlot : Nat := 0
  stateVals : List (Nat × DndVal) := []
  remembered : DndVal := .ext .composerEmpty
  rememberUpdated : Bool := false
  firstSuspends : Bool := true
  firstResult : DndVal := .ext (.dragDataText "glider")
  parseSuspends : Bool := true
  parseResult : DndVal := .ext (.deserResult "parsed-glider")
  deriving Inhabited

abbrev DndState := Jvm.JvmState DndExt DndHeap

def initDndState (slots : List (Nat × DndVal))
    (hp : DndHeap := {}) (jh : Jvm.JvmHeap DndExt := {}) : DndState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def dndReadSlot (hp : DndHeap) (slotId : Nat) : Option DndVal :=
  match hp.stateVals.find? (fun p => p.1 == slotId) with
  | some (_, v) => some v
  | none => none

private def dndWriteSlot (hp : DndHeap) (slotId : Nat) (v : DndVal) : DndHeap :=
  { hp with stateVals := (slotId, v) :: hp.stateVals }

private def dndBeqRefExt : DndExt → DndExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def dndIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "kotlin/coroutines/Continuation" => subCls == dndClsAwaitCont
  | "java/awt/datatransfer/Transferable" => subCls == dndClsStringSelection
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def dndCheckInstanceOf (cls : String) (e : DndExt) : Bool :=
  match cls, e with
  | "androidx/compose/ui/draganddrop/DragData$Text", .dragDataText _ => true
  | "androidx/compose/ui/draganddrop/DragAndDropTransferAction", .transferAction _ => true
  | "java/awt/dnd/DropTargetDragEvent", .nativeDragEvent _ _ => true
  | "java/awt/dnd/DropTargetDropEvent", .nativeDropEvent _ _ => true
  | _, _ => false

private def dndCheckCast (cls : String) (v : DndVal) : Option DndVal :=
  match cls, v with
  | "androidx/compose/runtime/State", .ext (.mutState _) => some v
  | "java/lang/Boolean", .ext (.boxedBool _) => some v
  | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
  | "androidx/compose/ui/draganddrop/DragData", .ext (.dragDataText _) => some v
  | "androidx/compose/ui/draganddrop/DragData", .ext (.dragDataOther _) => some v
  | "androidx/compose/ui/draganddrop/DragData", .null => some .null
  | "com/alexvanyo/composelife/model/DeserializationResult", .ext (.deserResult _) => some v
  | "com/alexvanyo/composelife/model/DeserializationResult", .null => some .null
  | "com/alexvanyo/composelife/model/CellState", .ext (.cellState _) => some v
  | "com/alexvanyo/composelife/model/CellStateParser", .ext .cellStateParser => some v
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .null => some .null
  | "java/awt/dnd/DropTargetDragEvent", .ext (.nativeDragEvent _ _) => some v
  | "java/awt/dnd/DropTargetDropEvent", .ext (.nativeDropEvent _ _) => some v
  | "java/lang/CharSequence", .str _ => some v
  | "java/lang/Iterable", .ext (.listOfActions _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.lambda _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def dndMkHooks
    (runInvokeStatic : DndState → String → String → String →
      Option (Option DndState ⊕ Option DndVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : DndState → String → String → String →
      Option (Option DndState ⊕ Option DndVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : DndState → String → String → String →
      Option (Option DndState ⊕ Option DndVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks DndExt DndHeap where
  beqRefExt := dndBeqRefExt
  isSubtypeOf := dndIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf dndCheckInstanceOf
  checkCast := dndCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "androidx/compose/ui/geometry/Offset" =>
      match field with | "Companion" => some (.ext .offsetCompanion) | _ => none
    | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer" =>
      match field with | "INSTANCE" => some (.ext .rleSerializer) | _ => none
    | "androidx/compose/ui/draganddrop/DragAndDropTransferAction" =>
      match field with | "Companion" => some (.ext .transferActionCompanion) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match st.stack with
      | _ :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match method with
      | "checkNotNullParameter" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "checkNotNullExpressionValue" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "isTraceInProgress" =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: st.stack })
      | "sourceInformationMarkerStart" =>
        match st.stack with
        | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformationMarkerEnd" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | _ =>
        match cls with
        | "java/lang/Boolean" =>
          match method, st.stack with
          | "valueOf", .i32 b :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedBool (b != 0)) :: rest })
          | _, _ => .inr none
        | "java/lang/Float" =>
          match method, st.stack with
          | "floatToRawIntBits", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 f.toBits :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset" =>
          match method, st.stack with
          | "constructor-impl", .i64 bits :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
          | "box-impl", .i64 bits :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset bits) :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/SnapshotStateKt" =>
          match method, st.stack with
          | "mutableStateOf$default", _ :: _ :: _ :: initVal :: rest =>
            let sid := st.heap.nextSlot
            let hp' := { st.heap with
              nextSlot := sid + 1,
              stateVals := (sid, initVal) :: st.heap.stateVals }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mutState sid) :: rest, heap := hp' })
          | "snapshotFlow", .ext (.lambda tag) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj ("snap:" ++ tag)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/draganddrop/DragAndDrop_desktopKt" =>
          match method, st.stack with
          | "dragData", .ext (.dndEvent isText _ _ _ tag) :: rest =>
            let dd := if isText then DndExt.dragDataText tag else DndExt.dragDataOther tag
            .inl (some { st with pc := st.pc + 1, stack := .ext dd :: rest })
          | "DragAndDropTransferable", .heapRef addr :: rest =>
            let txt := match st.jvmHeap.readField? (.heapRef addr) "text" with
              | some (.str s) => s
              | _ => ""
            .inl (some { st with pc := st.pc + 1, stack := .ext (.transferable txt) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/draganddrop/DragAndDropSourceKt" =>
          match method, st.stack with
          | "dragAndDropSource", .ext (.lambda _) :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["dragAndDropSource"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/draganddrop/DragAndDropTransferAction" =>
          match method, st.stack with
          | "box-impl", .i32 code :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.transferAction code) :: rest })
          | _, _ => .inr none
        | "kotlin/sequences/SequencesKt" =>
          match method, st.stack with
          | "joinToString$default",
            _ :: _ :: _ :: _ :: _ :: _ :: _ :: .str _sep :: .ext (.seqOfLines s) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
          | _, _ => .inr none
        | "kotlin/collections/CollectionsKt" =>
          match method, st.stack with
          | "listOf", .heapRef arrAddr :: rest =>
            let len := match st.jvmHeap.objects[arrAddr]? with
              | some (.objArray _ elems) => elems.size
              | _ => 0
            .inl (some { st with pc := st.pc + 1, stack := .ext (.listOfActions len) :: rest })
          | _, _ => .inr none
        | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
          match method with
          | "getCOROUTINE_SUSPENDED" =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .coroSuspended :: st.stack })
          | _ => .inr none
        | "kotlin/ResultKt" =>
          match method, st.stack with
          | "throwOnFailure", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "kotlin/coroutines/jvm/internal/SpillingKt" =>
          match method, st.stack with
          | "nullOutSpilledVariable", v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | _, _ => .inr none
        | "kotlinx/coroutines/flow/FlowKt" =>
          match method, st.stack with
          | "filterNotNull", .ext (.flowObj tag) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj ("nonNull:" ++ tag)) :: rest })
          | "first", _cont :: .ext (.flowObj _) :: rest =>
            let res := if st.heap.firstSuspends then .ext .coroSuspended else st.heap.firstResult
            .inl (some { st with pc := st.pc + 1, stack := res :: rest })
          | _, _ => .inr none
        | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
        match method, st.stack with
        | "<init>", cont :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "completion" cont
          let h2 := h1.writeField addr "label" (.i32 0)
          let h3 := h2.writeField addr "result" .null
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, st.stack with
        | "<init>", .str msg :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "java/awt/datatransfer/StringSelection" =>
        match method, st.stack with
        | "<init>", .str txt :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "text" (.str txt)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "androidx/compose/ui/draganddrop/DragAndDropTransferData" =>
        match method, st.stack with
        | "<init>", _marker :: _mask :: _onCompleted :: .i64 offset :: actions :: transferable :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "transferable" transferable
          let h2 := h1.writeField addr "supportedActions" actions
          let h3 := h2.writeField addr "dragDecorationOffset" (.i64 offset)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Boolean" =>
        match method, st.stack with
        | "booleanValue", .ext (.boxedBool b) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, st.stack with
        | "unbox-impl", .ext (.boxedOffset off) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset$Companion" =>
        match method, st.stack with
        | "getZero-F1C5BW0", .ext .offsetCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, st.stack with
        | "getEmpty", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/draganddrop/DragAndDropEvent" =>
        match method, st.stack with
        | "getNativeEvent", .ext (.dndEvent _ kind px py _) :: rest =>
          let ne := match kind with
            | 1 => DndExt.nativeDragEvent px py
            | 2 => DndExt.nativeDropEvent px py
            | _ => DndExt.nativeOtherEvent
          .inl (some { st with pc := st.pc + 1, stack := .ext ne :: rest })
        | _, _ => .inr none
      | "java/awt/dnd/DropTargetDragEvent" =>
        match method, st.stack with
        | "getLocation", .ext (.nativeDragEvent px py) :: rest =>
          let (addr, h1) := st.jvmHeap.allocFast (.instance dndClsPoint [("x", .i32 px), ("y", .i32 py)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "java/awt/dnd/DropTargetDropEvent" =>
        match method, st.stack with
        | "getLocation", .ext (.nativeDropEvent px py) :: rest =>
          let (addr, h1) := st.jvmHeap.allocFast (.instance dndClsPoint [("x", .i32 px), ("y", .i32 py)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer" =>
        match method, st.stack with
        | "serializeToString", .ext (.cellState rle) :: .ext .rleSerializer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.seqOfLines rle) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/draganddrop/DragAndDropTransferAction$Companion" =>
        match method, st.stack with
        | "getCopy-Ay4F2lQ", .ext .transferActionCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
        | "getMove-Ay4F2lQ", .ext .transferActionCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 2 :: rest })
        | "getLink-Ay4F2lQ", .ext .transferActionCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellStateParser" =>
        match method, st.stack with
        | "parseCellState", _cont :: _dd :: .ext .cellStateParser :: rest =>
          let res := if st.heap.parseSuspends then .ext .coroSuspended else st.heap.parseResult
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.mutState sid) :: rest =>
        match dndReadSlot st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "setValue", v :: .ext (.mutState sid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := dndWriteSlot st.heap sid v })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.remembered :: rest })
      | "updateRememberedValue", v :: .ext .composer :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with remembered := v, rememberUpdated := true } })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function0" =>
      match method, st.stack with
      | "invoke", .ext (.getCellStateFn rle) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState rle) :: rest })
      | _, _ => .inr none
    | _ => .inr none

private def dndBaseHooks : Jvm.JvmHooks DndExt DndHeap := dndMkHooks

private def dndL1Hooks : Jvm.JvmHooks DndExt DndHeap :=
  dndMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt", "toOffset", pt :: rest =>
        match Jvm.runJvmRes dndBaseHooks 35 CellStateDragAndDrop_desktopKt_toOffset_prog
            (initDndState [(0, pt)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt$awaitAndParseCellState$1",
        "<init>", cont :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 15 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_1_init_prog
            (initDndState [(0, self), (1, cont)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "get_isEntered", self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_isEntered_prog
            (initDndState [(0, self)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_isEntered", b :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isEntered_prog
            (initDndState [(0, self), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "get_isEnded", self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_isEnded_prog
            (initDndState [(0, self)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_isEnded", b :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isEnded_prog
            (initDndState [(0, self), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "get_isDropped", self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_isDropped_prog
            (initDndState [(0, self)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_isDropped", b :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isDropped_prog
            (initDndState [(0, self), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "get_rootOffset-F1C5BW0", self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_rootOffset_prog
            (initDndState [(0, self)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_rootOffset-k-4lQ0M", off :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_rootOffset_prog
            (initDndState [(0, self), (1, off)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "getDragData", self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_getDragData_prog
            (initDndState [(0, self)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "setDragData", dd :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_setDragData_prog
            (initDndState [(0, self), (1, dd)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def dndL2Hooks : Jvm.JvmHooks DndExt DndHeap :=
  dndMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt", "getPositionInRoot", ev :: rest =>
        match Jvm.runJvmRes dndL1Hooks 40 CellStateDragAndDrop_desktopKt_getPositionInRoot_prog
            (initDndState [(0, ev)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt", "awaitAndParseCellState",
        cont :: parser :: sess :: rest =>
        match Jvm.runJvmRes dndL1Hooks 120 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_prog
            (initDndState [(0, sess), (1, parser), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def dndL3Hooks : Jvm.JvmHooks DndExt DndHeap :=
  dndMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt", "access$getPositionInRoot", ev :: rest =>
        match Jvm.runJvmRes dndL2Hooks 15 CellStateDragAndDrop_desktopKt_access_getPositionInRoot_prog
            (initDndState [(0, ev)] st.heap st.jvmHeap) with
        | some (ret, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_isEntered", b :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isEntered_prog
            (initDndState [(0, self), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_isEnded", b :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isEnded_prog
            (initDndState [(0, self), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_isDropped", b :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isDropped_prog
            (initDndState [(0, self), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "set_rootOffset-k-4lQ0M", off :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_rootOffset_prog
            (initDndState [(0, self), (1, off)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", "setDragData", dd :: self :: rest =>
        match Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_setDragData_prog
            (initDndState [(0, self), (1, dd)] st.heap st.jvmHeap) with
        | some (_, s') =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

/-- Formal JVM bytecode equivalence for `DragAndDropSession`: `<clinit>`, `<init>`, all 6
    `MutableState` delegates, public getters/setters, and all 6 event update handlers (24 methods). -/
theorem dragAndDropSession_full_lifecycle_equiv (px py : UInt32) (dataTag deserTag : String) :
    let jhBlank : Jvm.JvmHeap DndExt := { objects := #[.instance dndClsSession []] }
    let jhInit : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsSession
          [("_isEntered$delegate", .ext (.mutState 0)),
           ("_isEnded$delegate", .ext (.mutState 1)),
           ("_isDropped$delegate", .ext (.mutState 2)),
           ("_rootOffset$delegate", .ext (.mutState 3)),
           ("dragData$delegate", .ext (.mutState 4)),
           ("deserializationResult$delegate", .ext (.mutState 5))]] }
    let hpInit : DndHeap :=
      { nextSlot := 6,
        stateVals := [(0, .ext (.boxedBool false)), (1, .ext (.boxedBool false)),
                      (2, .ext (.boxedBool false)), (3, .ext (.boxedOffset 0)),
                      (4, .null), (5, .null)] }
    let dragEv : DndVal := .ext (.dndEvent true 1 px py dataTag)
    let dropEv : DndVal := .ext (.dndEvent true 2 px py dataTag)
    -- <clinit> and <init>
    (∃ s, Jvm.runJvmRes dndBaseHooks 5 DragAndDropSession_clinit_prog
      (initDndState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 80 DragAndDropSession_init_prog
      (initDndState [(0, .heapRef 0)] {} jhBlank) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "_isEntered$delegate" = some (.ext (.mutState 0)) ∧
      s.jvmHeap.readField? (.heapRef 0) "_rootOffset$delegate" = some (.ext (.mutState 3)) ∧
      s.jvmHeap.readField? (.heapRef 0) "deserializationResult$delegate" = some (.ext (.mutState 5)) ∧
      dndReadSlot s.heap 0 = some (.boxedBool false) ∧
      dndReadSlot s.heap 3 = some (.ext (.boxedOffset 0)) ∧
      dndReadSlot s.heap 5 = some .null) ∧
    -- Public getters delegating to private property accessors
    (∃ s, Jvm.runJvmRes dndL1Hooks 15 DragAndDropSession_isEntered_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 15 DragAndDropSession_isEnded_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 15 DragAndDropSession_isDropped_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 15 DragAndDropSession_getRootOffset_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i64 0, s)) ∧
    -- deserializationResult setter & getter
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_setDeserializationResult_prog
      (initDndState [(0, .heapRef 0), (1, .ext (.deserResult deserTag))] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 5 = some (.ext (.deserResult deserTag))) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_getDeserializationResult_prog
      (initDndState [(0, .heapRef 0)] (dndWriteSlot hpInit 5 (.ext (.deserResult deserTag))) jhInit) =
      some (.ext (.deserResult deserTag), s)) ∧
    -- updateWithOnStarted: extracts dragData and stores in slot 4
    (∃ s, Jvm.runJvmRes dndL3Hooks 25 DragAndDropSession_updateWithOnStarted_prog
      (initDndState [(0, .heapRef 0), (1, dragEv)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 4 = some (.ext (.dragDataText dataTag))) ∧
    -- updateWithOnEntered: sets isEntered = true and rootOffset = toOffset(px, py)
    (∃ s, Jvm.runJvmRes dndL3Hooks 30 DragAndDropSession_updateWithOnEntered_prog
      (initDndState [(0, .heapRef 0), (1, dragEv)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 0 = some (.boxedBool true) ∧
      dndReadSlot s.heap 3 = some (.ext (.boxedOffset (dndPointToOffset px py)))) ∧
    -- updateWithOnMoved: updates rootOffset = toOffset(px, py)
    (∃ s, Jvm.runJvmRes dndL3Hooks 25 DragAndDropSession_updateWithOnMoved_prog
      (initDndState [(0, .heapRef 0), (1, dragEv)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 3 = some (.ext (.boxedOffset (dndPointToOffset px py)))) ∧
    -- updateWithOnExited: sets isEntered = false and updates rootOffset
    (∃ s, Jvm.runJvmRes dndL3Hooks 30 DragAndDropSession_updateWithOnExited_prog
      (initDndState [(0, .heapRef 0), (1, dragEv)] (dndWriteSlot hpInit 0 (.boxedBool true)) jhInit) =
      some (.unit, s) ∧
      dndReadSlot s.heap 0 = some (.boxedBool false) ∧
      dndReadSlot s.heap 3 = some (.ext (.boxedOffset (dndPointToOffset px py)))) ∧
    -- updateWithOnEnded: sets isEnded = true
    (∃ s, Jvm.runJvmRes dndL3Hooks 20 DragAndDropSession_updateWithOnEnded_prog
      (initDndState [(0, .heapRef 0), (1, dragEv)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 1 = some (.boxedBool true)) ∧
    -- updateWithOnDrop: sets isDropped = true and rootOffset = toOffset(px, py) from DropTargetDropEvent
    (∃ s, Jvm.runJvmRes dndL3Hooks 30 DragAndDropSession_updateWithOnDrop_prog
      (initDndState [(0, .heapRef 0), (1, dropEv)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 2 = some (.boxedBool true) ∧
      dndReadSlot s.heap 3 = some (.ext (.boxedOffset (dndPointToOffset px py)))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `CellStateDragAndDrop_desktopKt` and
    `$awaitAndParseCellState$1` (11 methods). -/
theorem cellStateDragAndDrop_desktop_equiv (px py : UInt32) (off : UInt64) (rle dataTag : String) :
    let jhSess : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsSession [("dragData$delegate", .ext (.mutState 4))]] }
    let hpSess : DndHeap := { stateVals := [(4, .ext (.dragDataText dataTag))] }
    let jhCont1 : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsAwaitCont
          [("label", .i32 0x80000001), ("result", .ext (.dragDataText dataTag)),
           ("L$0", .null), ("L$1", .ext .cellStateParser), ("L$2", .ext .cellStateParser)]] }
    let jhCont2 : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsAwaitCont
          [("label", .i32 0x80000002), ("result", .ext (.deserResult "done")),
           ("L$0", .null), ("L$1", .ext .cellStateParser)]] }
    let jhContBad : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsAwaitCont [("label", .i32 0x80000003), ("result", .null)]] }
    let jhInvokeSusp : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsAwaitCont [("label", .i32 2), ("L$0", .null), ("L$1", .ext .cellStateParser)]] }
    -- cellStateDragAndDropSource: fresh remember & cached hit
    (∃ s, Jvm.runJvmRes dndBaseHooks 90 CellStateDragAndDrop_desktopKt_cellStateDragAndDropSource_prog
      (initDndState [(0, .ext (.modifier ["base"])), (1, .ext (.getCellStateFn rle)),
                     (2, .ext .composer), (3, .i32 0)] {} {}) =
      some (.ext (.modifier ["base", "dragAndDropSource"]), s) ∧
      s.heap.rememberUpdated = true) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 90 CellStateDragAndDrop_desktopKt_cellStateDragAndDropSource_prog
      (initDndState [(0, .ext (.modifier ["base"])), (1, .ext (.getCellStateFn rle)),
                     (2, .ext .composer), (3, .i32 0)]
        { remembered := .ext (.lambda "cached") } {}) =
      some (.ext (.modifier ["base", "dragAndDropSource"]), s) ∧
      s.heap.rememberUpdated = false) ∧
    -- cellStateDragAndDropSource$lambda$0$0: RLE serialization + 3 actions (Copy, Move, Link)
    (∃ s, Jvm.runJvmRes dndBaseHooks 80 CellStateDragAndDrop_desktopKt_cellStateDragAndDropSource_lambda_0_0_prog
      (initDndState [(0, .ext (.getCellStateFn rle)), (1, .ext (.boxedOffset off))] {} {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "transferable" = some (.ext (.transferable rle)) ∧
      s.jvmHeap.readField? (.heapRef 0) "supportedActions" = some (.heapRef 3) ∧
      s.jvmHeap.readField? (.heapRef 0) "dragDecorationOffset" = some (.i64 off)) ∧
    -- cellStateShouldStartDragAndDrop: true iff DragData$Text
    (∃ s, Jvm.runJvmRes dndBaseHooks 15 CellStateDragAndDrop_desktopKt_cellStateShouldStartDragAndDrop_prog
      (initDndState [(0, .ext (.dndEvent true 1 px py dataTag))] {} {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 15 CellStateDragAndDrop_desktopKt_cellStateShouldStartDragAndDrop_prog
      (initDndState [(0, .ext (.dndEvent false 1 px py dataTag))] {} {}) = some (.i32 0, s)) ∧
    -- getPositionInRoot: DragEvent, DropEvent, and fallback Zero
    (∃ s, Jvm.runJvmRes dndL1Hooks 40 CellStateDragAndDrop_desktopKt_getPositionInRoot_prog
      (initDndState [(0, .ext (.dndEvent true 1 px py dataTag))] {} {}) =
      some (.i64 (dndPointToOffset px py), s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 40 CellStateDragAndDrop_desktopKt_getPositionInRoot_prog
      (initDndState [(0, .ext (.dndEvent true 2 px py dataTag))] {} {}) =
      some (.i64 (dndPointToOffset px py), s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 40 CellStateDragAndDrop_desktopKt_getPositionInRoot_prog
      (initDndState [(0, .ext (.dndEvent true 0 px py dataTag))] {} {}) =
      some (.i64 0, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 5 CellStateDragAndDrop_desktopKt_getPositionInRoot_annotations_prog
      (initDndState [] {} {}) = some (.unit, s)) ∧
    -- awaitAndParseCellState$lambda$0
    (∃ s, Jvm.runJvmRes dndL1Hooks 15 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_lambda_0_prog
      (initDndState [(0, .heapRef 0)] hpSess jhSess) = some (.ext (.dragDataText dataTag), s)) ∧
    -- awaitAndParseCellState: label 0 suspends at first(), immediate completion, resume labels 1/2, invalid label
    (∃ s, Jvm.runJvmRes dndL1Hooks 100 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_prog
      (initDndState [(0, .heapRef 0), (1, .ext .cellStateParser), (2, .ext (.continuation 0))]
        { firstSuspends := true } jhSess) = some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 120 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_prog
      (initDndState [(0, .heapRef 0), (1, .ext .cellStateParser), (2, .ext (.continuation 0))]
        { firstSuspends := false, parseSuspends := false } jhSess) =
      some (.ext (.deserResult "parsed-glider"), s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 100 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_prog
      (initDndState [(0, .null), (1, .null), (2, .heapRef 0)] { parseSuspends := true } jhCont1) =
      some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes dndL1Hooks 80 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_prog
      (initDndState [(0, .null), (1, .null), (2, .heapRef 0)] {} jhCont2) =
      some (.ext (.deserResult "done"), s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers dndL1Hooks [] (fun _ _ => none) 80
      CellStateDragAndDrop_desktopKt_awaitAndParseCellState_prog
      (initDndState [(0, .null), (1, .null), (2, .heapRef 0)] {} jhContBad) =
      some (.thrown (.heapRef 1), s) ∧
      s.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    -- $awaitAndParseCellState$1.invokeSuspend
    (∃ s, Jvm.runJvmRes dndL2Hooks 30 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_1_invokeSuspend_prog
      (initDndState [(0, .heapRef 0), (1, .ext (.deserResult "resumed"))] {} jhInvokeSusp) =
      some (.ext (.deserResult "resumed"), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Direct JVM bytecode equivalence for all 10 `DragAndDropSession` state-delegate accessors and
    the 3 helper/constructor methods in `CellStateDragAndDrop_desktopKt`. -/
theorem dragAndDropSession_direct_accessors_equiv (px py : UInt32) (off : UInt64) (dataTag : String) :
    let jhInit : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsSession
          [("_isEntered$delegate", .ext (.mutState 0)),
           ("_isEnded$delegate", .ext (.mutState 1)),
           ("_isDropped$delegate", .ext (.mutState 2)),
           ("_rootOffset$delegate", .ext (.mutState 3)),
           ("dragData$delegate", .ext (.mutState 4))]] }
    let hpInit : DndHeap :=
      { nextSlot := 5,
        stateVals := [(0, .boxedBool true), (1, .boxedBool true), (2, .boxedBool true),
                      (3, .ext (.boxedOffset off)), (4, .ext (.dragDataText dataTag))] }
    let jhContBlank : Jvm.JvmHeap DndExt := { objects := #[.instance dndClsAwaitCont []] }
    let jhPoint : Jvm.JvmHeap DndExt :=
      { objects := #[.instance dndClsPoint [("x", .i32 px), ("y", .i32 py)]] }
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_isEntered_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isEntered_prog
      (initDndState [(0, .heapRef 0), (1, .i32 0)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 0 = some (.boxedBool false)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_isEnded_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isEnded_prog
      (initDndState [(0, .heapRef 0), (1, .i32 0)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 1 = some (.boxedBool false)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_isDropped_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_isDropped_prog
      (initDndState [(0, .heapRef 0), (1, .i32 0)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 2 = some (.boxedBool false)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_get_rootOffset_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.i64 off, s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_set_rootOffset_prog
      (initDndState [(0, .heapRef 0), (1, .i64 off)] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 3 = some (.ext (.boxedOffset off))) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_getDragData_prog
      (initDndState [(0, .heapRef 0)] hpInit jhInit) = some (.ext (.dragDataText dataTag), s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 25 DragAndDropSession_setDragData_prog
      (initDndState [(0, .heapRef 0), (1, .ext (.dragDataText dataTag))] hpInit jhInit) = some (.unit, s) ∧
      dndReadSlot s.heap 4 = some (.ext (.dragDataText dataTag))) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 45 CellStateDragAndDrop_desktopKt_toOffset_prog
      (initDndState [(0, .heapRef 0)] {} jhPoint) = some (.i64 (dndPointToOffset px py), s)) ∧
    (∃ s, Jvm.runJvmRes dndL2Hooks 15 CellStateDragAndDrop_desktopKt_access_getPositionInRoot_prog
      (initDndState [(0, .ext (.dndEvent true 1 px py dataTag))] {} {}) =
      some (.i64 (dndPointToOffset px py), s)) ∧
    (∃ s, Jvm.runJvmRes dndBaseHooks 15 CellStateDragAndDrop_desktopKt_awaitAndParseCellState_1_init_prog
      (initDndState [(0, .heapRef 0), (1, .ext (.continuation 0))] {} jhContBlank) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end UiCells.KotlinJvmVerification
