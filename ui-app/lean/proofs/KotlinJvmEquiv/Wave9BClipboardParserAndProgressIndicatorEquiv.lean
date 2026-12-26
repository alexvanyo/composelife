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
import Jvm.Coroutines
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    PART 1 — `ClipboardCellStateParser_nonAndroidKt.parseCellState` (1 prog, 116 instrs)
    + End-to-End Composition with `$onPaste$1` and `$onCopy$1`
    ============================================================================ -/

private def w9bClsParseCellState1 : String :=
  "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt$parseCellState$1"

private def w9bClsOnCopy1 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1$onCopy$1"

private def w9bClsOnPaste1 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1$onPaste$1"

/-- Pure model of `DeserializationResult` for Wave 9B clipboard parser proofs. -/
inductive W9BDeserResult where
  | successful (cellStateId : Nat)
  | unsuccessful (error : String)
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of `CellStateParser.parseCellState(text: CharSequence?)`:
    returns `Unsuccessful("EmptyInput")` on `none` (`null`) or `some ""`,
    and delegates non-empty text to `parseNonEmpty`. -/
def w9bParseCellStateText (parseNonEmpty : String → W9BDeserResult) : Option String → W9BDeserResult
  | none => .unsuccessful "EmptyInput"
  | some s => if s == "" then .unsuccessful "EmptyInput" else parseNonEmpty s

private inductive W9BClipExt where
  | cellState (id : Nat)
  | clipboardRW (id : Nat)
  | cellStateParser (id : Nat)
  | editingStateOwner (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | charSeq (text : String)
  | rleSerializer
  | rleSequence (lines : List String)
  | deserResult (res : W9BDeserResult)
  | coroutineSuspended
  | unitObj
  | failureResult (ex : String)
  | thrownEx (ex : String)
  deriving Repr, Inhabited

private abbrev W9BClipVal := Jvm.JvmVal W9BClipExt

private structure W9BClipHeap where
  /-- Pure RLE serializer for `onCopy$1` round-trip tests. -/
  serializeRle : Nat → List String := fun _ => []
  /-- Current clipboard text returned by `ClipboardReader.getText()` (or written by `setText`). -/
  clipboardText : Option String := none
  /-- Whether `ClipboardReader.getText` suspends on entry. -/
  suspendOnGetText : Bool := false
  /-- Whether `CellStateParserKt.parseCellState(CharSequence?)` suspends on entry. -/
  suspendOnParseText : Bool := false
  /-- Whether `ClipboardReaderWriter.setText` suspends on entry. -/
  suspendOnSetText : Bool := false
  /-- Log of all `clipboardRWId` calls to `ClipboardReader.getText`. -/
  getTextCalls : List Nat := []
  /-- Log of all `(parserId, text?)` calls forwarded to `CellStateParserKt.parseCellState`. -/
  parseTextCalls : List (Nat × Option String) := []
  /-- Log of all `(clipboardRWId, text)` calls to `ClipboardReaderWriter.setText`. -/
  setTextCalls : List (Nat × String) := []
  /-- Log of all `(editingOwnerId, cellStateId)` calls to `setSelectionToCellState`. -/
  selectionUpdates : List (Nat × Nat) := []
  deriving Inhabited

private abbrev W9BClipState := Jvm.JvmState W9BClipExt W9BClipHeap

private def w9bClipInitState (slots : List (Nat × W9BClipVal))
    (hp : W9BClipHeap := {}) (jh : Jvm.JvmHeap W9BClipExt := {}) : W9BClipState :=
  Jvm.initJvmState slots .null hp jh

private def w9bClipBeqRefExt : W9BClipExt → W9BClipExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9bClipIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match subCls, supCls with
  | "java/lang/String", "java/lang/CharSequence" => true
  | "java/lang/IllegalStateException", "java/lang/RuntimeException" => true
  | "java/lang/IllegalStateException", "java/lang/Exception" => true
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | c, "kotlin/coroutines/Continuation" =>
    c == w9bClsParseCellState1 || c == w9bClsOnCopy1 || c == w9bClsOnPaste1
  | c, "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    c == w9bClsParseCellState1 || c == w9bClsOnCopy1 || c == w9bClsOnPaste1
  | c, "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    c == w9bClsOnCopy1 || c == w9bClsOnPaste1
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9bClipExtInstanceOf (cls : String) (e : W9BClipExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .clipboardRW _ =>
    cls == "com/alexvanyo/composelife/ui/util/ClipboardReader" ||
    cls == "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter"
  | .cellState _ => cls == "com/alexvanyo/composelife/model/CellState"
  | .cellStateParser _ => cls == "com/alexvanyo/composelife/model/CellStateParser"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ => cls == "kotlin/coroutines/Continuation"
  | .charSeq _ => cls == "java/lang/CharSequence" || cls == "java/lang/String"
  | .rleSequence _ => cls == "kotlin/sequences/Sequence"
  | .deserResult r =>
    if cls == "com/alexvanyo/composelife/model/DeserializationResult" then true
    else match r with
      | .successful _ => cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful"
      | .unsuccessful _ => cls == "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
  | _ => false

private def w9bClipExtCheckCast (cls : String) (e : W9BClipExt) : Option W9BClipVal :=
  if w9bClipExtInstanceOf cls e then some (.ext e) else none

private def w9bClipNewClassFields (cls : String) : List (String × W9BClipVal) :=
  if cls == w9bClsParseCellState1 then
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null),
     ("L$2", .null), ("completion", .null)]
  else if cls == w9bClsOnCopy1 then
    [("label", .i32 0), ("L$0", .null), ("$selectedCellState", .null),
     ("$clipboardReaderWriter", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == w9bClsOnPaste1 then
    [("label", .i32 0), ("$cellStateParser", .null), ("$clipboardReaderWriter", .null),
     ("this$0", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == "java/lang/IllegalStateException" then
    [("message", .null)]
  else []

private def w9bClipExtractFailure? : W9BClipVal → Option W9BClipVal
  | .ext (.failureResult ex) => some (.ext (.thrownEx ex))
  | _ => none

private def w9bClipCallVoid (hooks : Jvm.JvmHooks W9BClipExt W9BClipHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (slots : List (Nat × W9BClipVal))
    (st : W9BClipState) (rest : List W9BClipVal) :
    Option W9BClipState ⊕ Option W9BClipVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (w9bClipInitState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9bClipCallVal (hooks : Jvm.JvmHooks W9BClipExt W9BClipHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (slots : List (Nat × W9BClipVal))
    (st : W9BClipState) (rest : List W9BClipVal) :
    Option W9BClipState ⊕ Option W9BClipVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (w9bClipInitState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level-0 hooks for `ClipboardCellStateParser_nonAndroidKt.parseCellState`:
    models `ClipboardReader.getText`, `CellStateParserKt.parseCellState(CharSequence?)`,
    continuation allocation (`$parseCellState$1.<init>`), and `IllegalStateException`. -/
private def w9bClipHooks0 (parseNonNullResult : W9BDeserResult := .unsuccessful "EmptyInput") :
    Jvm.JvmHooks W9BClipExt W9BClipHeap where
  beqRefExt := w9bClipBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9bClipIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9bClipExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9bClipExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "INSTANCE" =>
      some (.ext .rleSerializer)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (w9bClipNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | c, "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      if c == w9bClsParseCellState1 then
        let h' := st.jvmHeap.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>",
        "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/KotlinNothingValueException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "kotlin/sequences/SequencesKt", "joinToString$default", _,
          _obj :: _mask :: _transform :: _truncated :: _limit :: _postfix :: _prefix :: .str sep :: .ext (.rleSequence lines) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (String.intercalate sep lines) :: rest })
      | "com/alexvanyo/composelife/model/CellStateParserKt", "parseCellState",
          "(Lcom/alexvanyo/composelife/model/CellStateParser;Ljava/lang/CharSequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: textVal :: .ext (.cellStateParser pId) :: rest =>
        let textOpt? : Option (Option String) :=
          match textVal with
          | .null => some none
          | .ext (.charSeq s) => some (some s)
          | .str s => some (some s)
          | _ => none
        match textOpt? with
        | some textOpt =>
          let hp' := { st.heap with parseTextCalls := st.heap.parseTextCalls ++ [(pId, textOpt)] }
          let ret :=
            if st.heap.suspendOnParseText then .ext .coroutineSuspended
            else match textOpt with
              | none => .ext (.deserResult (.unsuccessful "EmptyInput"))
              | some _ => .ext (.deserResult parseNonNullResult)
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | none => .inr none
      | _, _, _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "getText", _cont :: .ext (.clipboardRW rwId) :: rest =>
      let hp' := { st.heap with getTextCalls := st.heap.getTextCalls ++ [rwId] }
      let ret :=
        if st.heap.suspendOnGetText then .ext .coroutineSuspended
        else match st.heap.clipboardText with
          | some s => .ext (.charSeq s)
          | none => .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "setText", _cont :: .str text :: .ext (.clipboardRW rwId) :: rest =>
      let hp' := { st.heap with
        clipboardText := some text
        setTextCalls := st.heap.setTextCalls ++ [(rwId, text)] }
      let ret := if st.heap.suspendOnSetText then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "serializeToString", .ext (.cellState csId) :: .ext .rleSerializer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rleSequence (st.heap.serializeRle csId)) :: rest })
    | "getCellState", .ext (.deserResult (.successful csId)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId) :: rest })
    | "setSelectionToCellState", .ext (.cellState csId) :: .ext (.editingStateOwner ownerId) :: rest =>
      let hp' := { st.heap with selectionUpdates := st.heap.selectionUpdates ++ [(ownerId, csId)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _ => .inr none

/-- Level-1 hooks: dispatches `ClipboardCellStateParser_nonAndroidKt.parseCellState` directly to its
    real lifted bytecode (`ClipboardCellStateParser_nonAndroidKt_parseCellState_prog`), and dispatches
    `onCopy$1.<init>` and `onPaste$1.<init>` to their lifted bytecode. -/
private def w9bClipHooks1 (parseNonNullResult : W9BDeserResult := .unsuccessful "EmptyInput") :
    Jvm.JvmHooks W9BClipExt W9BClipHeap :=
  { w9bClipHooks0 parseNonNullResult with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        if cls == w9bClsOnCopy1 then
          match st.stack with
          | cont :: rw :: cs :: recv :: rest =>
            w9bClipCallVoid (w9bClipHooks0 parseNonNullResult) 20
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_init_prog
              [(0, recv), (1, cs), (2, rw), (3, cont)] st rest
          | _ => .inr none
        else if cls == w9bClsOnPaste1 then
          match st.stack with
          | cont :: owner :: rw :: parser :: recv :: rest =>
            w9bClipCallVoid (w9bClipHooks0 parseNonNullResult) 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_init_prog
              [(0, recv), (1, parser), (2, rw), (3, owner), (4, cont)] st rest
          | _ => .inr none
        else (w9bClipHooks0 parseNonNullResult).stepInvokeSpecial st cls method desc
      else (w9bClipHooks0 parseNonNullResult).stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt", "parseCellState",
          "(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/util/ClipboardReader;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: rw :: parser :: rest =>
        w9bClipCallVal (w9bClipHooks0 parseNonNullResult) 140
          ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
          [(0, parser), (1, rw), (2, cont)] st rest
      | _, _, _, _ => (w9bClipHooks0 parseNonNullResult).stepInvokeStatic st cls method desc }

/-- Level-2 hooks: dispatches `onCopy$1` and `onPaste$1` `create` / `invokeSuspend` to lifted bytecode
    (which in turn executes the real lifted `ClipboardCellStateParser_nonAndroidKt_parseCellState_prog`). -/
private def w9bClipHooks2 (parseNonNullResult : W9BDeserResult := .unsuccessful "EmptyInput") :
    Jvm.JvmHooks W9BClipExt W9BClipHeap :=
  { w9bClipHooks1 parseNonNullResult with
    stepInvokeVirtual := fun st cls method desc =>
      if cls == w9bClsOnCopy1 then
        match method, st.stack with
        | "create", cont :: val :: recv :: rest =>
          w9bClipCallVal (w9bClipHooks1 parseNonNullResult) 25
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_create_prog
            [(0, recv), (1, val), (2, cont)] st rest
        | "invokeSuspend", resArg :: recv :: rest =>
          w9bClipCallVal (w9bClipHooks1 parseNonNullResult) 70
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invokeSuspend_prog
            [(0, recv), (1, resArg)] st rest
        | _, _ => (w9bClipHooks1 parseNonNullResult).stepInvokeVirtual st cls method desc
      else if cls == w9bClsOnPaste1 then
        match method, st.stack with
        | "create", cont :: val :: recv :: rest =>
          w9bClipCallVal (w9bClipHooks1 parseNonNullResult) 30
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_create_prog
            [(0, recv), (1, val), (2, cont)] st rest
        | "invokeSuspend", resArg :: recv :: rest =>
          w9bClipCallVal (w9bClipHooks1 parseNonNullResult) 70
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
            [(0, recv), (1, resArg)] st rest
        | _, _ => (w9bClipHooks1 parseNonNullResult).stepInvokeVirtual st cls method desc
      else (w9bClipHooks1 parseNonNullResult).stepInvokeVirtual st cls method desc }

private def w9bMkParseContHeap (label : UInt32) (result : W9BClipVal)
    (l0 l1 l2 : W9BClipVal) (completion : W9BClipVal) : Jvm.JvmHeap W9BClipExt :=
  { objects := #[.instance w9bClsParseCellState1
      [("label", .i32 label), ("result", result), ("L$0", l0), ("L$1", l1),
       ("L$2", l2), ("completion", completion)]] }

private def w9bMkOnCopyHeap (csId rwId contId : Nat) (label : UInt32) : Jvm.JvmHeap W9BClipExt :=
  { objects := #[.instance w9bClsOnCopy1
      [("label", .i32 label), ("L$0", .null),
       ("$selectedCellState", .ext (.cellState csId)),
       ("$clipboardReaderWriter", .ext (.clipboardRW rwId)),
       ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }

private def w9bMkOnPasteHeap (parserId rwId ownerId contId : Nat) (label : UInt32) : Jvm.JvmHeap W9BClipExt :=
  { objects := #[.instance w9bClsOnPaste1
      [("label", .i32 label),
       ("$cellStateParser", .ext (.cellStateParser parserId)),
       ("$clipboardReaderWriter", .ext (.clipboardRW rwId)),
       ("this$0", .ext (.editingStateOwner ownerId)),
       ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }

/-- `ClipboardCellStateParser_nonAndroidKt.parseCellState` on null or empty clipboard text:
    allocates `$parseCellState$1`, reads `ClipboardReader.getText()`, forwards `none` or `some ""`
    to `CellStateParserKt.parseCellState`, advances `label` to `2` with spilled fields cleared,
    and returns `DeserializationResult.Unsuccessful("EmptyInput")`. -/
theorem clipboardCellStateParser_parseCellState_nullOrEmpty_equiv
    (parserId rwId contId : Nat) (isEmptyStr : Bool)
    (parseNonEmpty : String → W9BDeserResult) :
    let clipText : Option String := if isEmptyStr then some "" else none
    let hp0 : W9BClipHeap := { clipboardText := clipText }
    let st0 := w9bClipInitState
      [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardRW rwId)), (2, .ext (.continuation contId))]
      hp0
    ∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 (w9bParseCellStateText parseNonEmpty clipText)) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        st0 = some (.ext (.deserResult (.unsuccessful "EmptyInput")), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) ∧
      endSt.heap.getTextCalls = [rwId] ∧
      endSt.heap.parseTextCalls = [(parserId, clipText)] := by
  cases isEmptyStr <;> jvm_prove

/-- `ClipboardCellStateParser_nonAndroidKt.parseCellState` on valid non-empty clipboard text:
    reads `ClipboardReader.getText()`, forwards `(parserId, some text)` to `CellStateParserKt.parseCellState`,
    clears spilled references (`L$0`, `L$1`, `L$2` := `null`), advances `label` to `2`, and returns
    `parseNonEmpty text`. -/
theorem clipboardCellStateParser_parseCellState_validText_equiv
    (parserId rwId contId : Nat) (text : String) (hNonEmpty : (text == "") = false)
    (parseNonEmpty : String → W9BDeserResult) :
    let hp0 : W9BClipHeap := { clipboardText := some text }
    let st0 := w9bClipInitState
      [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardRW rwId)), (2, .ext (.continuation contId))]
      hp0
    ∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 (w9bParseCellStateText parseNonEmpty (some text))) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        st0 = some (.ext (.deserResult (parseNonEmpty text)), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$1" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some .null ∧
      endSt.heap.getTextCalls = [rwId] ∧
      endSt.heap.parseTextCalls = [(parserId, some text)] := by
  dsimp only
  simp only [w9bParseCellStateText, hNonEmpty]
  jvm_prove

/-- `ClipboardCellStateParser_nonAndroidKt.parseCellState` suspension at both suspension points
    (`getText` at `label = 1`, `CellStateParserKt.parseCellState` at `label = 2`) and continuation
    reuse on resume (`label = 0x80000001` and `label = 0x80000002`):
    1. Suspending at `getText` saves `L$2 := parser`, `label := 1`, and returns `COROUTINE_SUSPENDED`;
    2. Suspending at `parseCellState` (after synchronous `getText`) clears `L$2 := null`, sets `label := 2`,
       forwards `(parserId, some text)` to `CellStateParserKt.parseCellState`, and returns `COROUTINE_SUSPENDED`;
    3. Resuming `$parseCellState$1` at `label = 0x80000001` (`2147483649`) clears bit 31, restores `L$2` (`parser`),
       forwards `result` (`null` or `some text`) to `CellStateParserKt.parseCellState`, sets `label := 2`, and
       either suspends (`suspendOnParseText = true`) or returns the parsed `DeserializationResult`;
    4. Resuming `$parseCellState$1` at `label = 0x80000002` (`2147483650`) clears bit 31 and returns `result` directly. -/
theorem clipboardCellStateParser_parseCellState_suspendAndResume_equiv
    (parserId rwId contId : Nat) (text : String) (hNonEmpty : (text == "") = false)
    (suspendOnParseText : Bool) (resumedDeser : W9BDeserResult)
    (parseNonEmpty : String → W9BDeserResult) :
    let parsed := w9bParseCellStateText parseNonEmpty (some text)
    (∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 parsed) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState
          [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardRW rwId)), (2, .ext (.continuation contId))]
          { clipboardText := some text, suspendOnGetText := true }) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some (.ext (.cellStateParser parserId)) ∧
      endSt.heap.getTextCalls = [rwId] ∧
      endSt.heap.parseTextCalls = []) ∧
    (∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 parsed) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState
          [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardRW rwId)), (2, .ext (.continuation contId))]
          { clipboardText := some text, suspendOnGetText := false, suspendOnParseText := true }) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some .null ∧
      endSt.heap.getTextCalls = [rwId] ∧
      endSt.heap.parseTextCalls = [(parserId, some text)]) ∧
    (∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 parsed) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState
          [(0, .null), (1, .null), (2, .heapRef 0)]
          { suspendOnParseText := suspendOnParseText }
          (w9bMkParseContHeap 2147483649 (.ext (.charSeq text)) .null .null
            (.ext (.cellStateParser parserId)) (.ext (.continuation contId)))) =
        some (if suspendOnParseText then .ext .coroutineSuspended
              else .ext (.deserResult (parseNonEmpty text)), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some .null ∧
      endSt.heap.getTextCalls = [] ∧
      endSt.heap.parseTextCalls = [(parserId, some text)]) ∧
    (∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 parsed) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState
          [(0, .null), (1, .null), (2, .heapRef 0)]
          {}
          (w9bMkParseContHeap 2147483649 .null .null .null
            (.ext (.cellStateParser parserId)) (.ext (.continuation contId)))) =
        some (.ext (.deserResult (.unsuccessful "EmptyInput")), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.heap.parseTextCalls = [(parserId, none)]) ∧
    (∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 parsed) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState
          [(0, .null), (1, .null), (2, .heapRef 0)]
          {}
          (w9bMkParseContHeap 2147483650 (.ext (.deserResult resumedDeser)) .null .null
            .null (.ext (.continuation contId)))) =
        some (.ext (.deserResult resumedDeser), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.heap.getTextCalls = [] ∧
      endSt.heap.parseTextCalls = []) := by
  dsimp only
  simp only [w9bParseCellStateText, hNonEmpty]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · cases suspendOnParseText <;> jvm_prove
  · jvm_prove
  · jvm_prove

/-- Continuation-reuse guard in `ClipboardCellStateParser_nonAndroidKt.parseCellState`:
    if slot 2 is a `$parseCellState$1` instance whose `label` does NOT have `0x80000000` set
    (e.g. `label = 1`), the preamble allocates a fresh `$parseCellState$1` at `heapRef 1` rather
    than reusing `heapRef 0`. -/
theorem clipboardCellStateParser_parseCellState_noReuseWithoutHighBit_equiv
    (parserId rwId contId : Nat) (nonNullRes : W9BDeserResult) :
    let jh0 := w9bMkParseContHeap 1 .null .null .null .null (.ext (.continuation contId))
    let st0 := w9bClipInitState
      [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardRW rwId)), (2, .heapRef 0)]
      { clipboardText := none } jh0
    ∃ endSt,
      Jvm.runJvmRes (w9bClipHooks0 nonNullRes) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        st0 = some (.ext (.deserResult (.unsuccessful "EmptyInput")), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.heapRef 0) ∧
      endSt.heap.getTextCalls = [rwId] ∧
      endSt.heap.parseTextCalls = [(parserId, none)] := by
  jvm_prove

/-- Error paths of `ClipboardCellStateParser_nonAndroidKt.parseCellState`:
    1. Invalid `label = 0x80000003` (`2147483651`) throws `IllegalStateException("call to 'resume' before 'invoke' with coroutine")`;
    2. `Result.Failure(ex)` on resume at `label = 1` (`0x80000001`) throws `ex` without calling `CellStateParserKt.parseCellState`;
    3. `Result.Failure(ex)` on resume at `label = 2` (`0x80000002`) throws `ex` immediately. -/
theorem clipboardCellStateParser_parseCellState_errors_equiv
    (parserId contId : Nat) (exMsg : String) :
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9bClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9bClipExtractFailure?) 60
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState [(0, .null), (1, .null), (2, .heapRef 0)] {}
          (w9bMkParseContHeap 2147483651 .null .null .null .null (.ext (.continuation contId)))) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") ∧
      endSt.heap.parseTextCalls = []) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9bClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9bClipExtractFailure?) 60
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState [(0, .null), (1, .null), (2, .heapRef 0)] {}
          (w9bMkParseContHeap 2147483649 (.ext (.failureResult exMsg)) .null .null
            (.ext (.cellStateParser parserId)) (.ext (.continuation contId)))) =
        some (.thrown (.ext (.thrownEx exMsg)), endSt) ∧
      endSt.heap.parseTextCalls = []) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9bClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9bClipExtractFailure?) 60
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState [(0, .null), (1, .null), (2, .heapRef 0)] {}
          (w9bMkParseContHeap 2147483650 (.ext (.failureResult exMsg)) .null .null
            .null (.ext (.continuation contId)))) =
        some (.thrown (.ext (.thrownEx exMsg)), endSt) ∧
      endSt.heap.parseTextCalls = []) := by
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-- **End-to-End Composition of `$onPaste$1` with Real Lifted `ClipboardCellStateParser_nonAndroidKt.parseCellState`**:
    Executing the real lifted `onPaste$1.invoke` coroutine (which chains lifted `onPaste$1.create` ->
    lifted `onPaste$1.<init>` -> lifted `onPaste$1.invokeSuspend` -> **real lifted**
    `ClipboardCellStateParser_nonAndroidKt.parseCellState`):
    - On `none` (`null`) or `some ""` clipboard text: returns `Unit.INSTANCE` and leaves selection untouched (`[]`);
    - On valid non-empty clipboard text parsing to `Successful(csId)`: forwards the text to
      `CellStateParserKt.parseCellState`, dispatches `setSelectionToCellState(csId)`, and returns `Unit.INSTANCE`;
    - On valid non-empty clipboard text parsing to `Unsuccessful(err)`: leaves selection untouched and returns `Unit.INSTANCE`. -/
theorem editingState_onPaste_1_with_clipboardParser_equiv
    (parserId rwId ownerId origContId scopeId callContId csId : Nat)
    (validText errMsg : String) (hNonEmpty : (validText == "") = false)
    (parseNonEmpty : String → W9BDeserResult) :
    (∀ isEmptyStr : Bool,
      let clipText : Option String := if isEmptyStr then some "" else none
      ∃ endSt,
        Jvm.runJvmRes (w9bClipHooks2 (w9bParseCellStateText parseNonEmpty clipText)) 20
          InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
          (w9bClipInitState
            [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
            { clipboardText := clipText }
            (w9bMkOnPasteHeap parserId rwId ownerId origContId 0)) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.getTextCalls = [rwId] ∧
        endSt.heap.parseTextCalls = [(parserId, clipText)] ∧
        endSt.heap.selectionUpdates = []) ∧
    (parseNonEmpty validText = .successful csId →
      ∃ endSt,
        Jvm.runJvmRes (w9bClipHooks2 (w9bParseCellStateText parseNonEmpty (some validText))) 20
          InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
          (w9bClipInitState
            [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
            { clipboardText := some validText }
            (w9bMkOnPasteHeap parserId rwId ownerId origContId 0)) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.getTextCalls = [rwId] ∧
        endSt.heap.parseTextCalls = [(parserId, some validText)] ∧
        endSt.heap.selectionUpdates = [(ownerId, csId)]) ∧
    (parseNonEmpty validText = .unsuccessful errMsg →
      ∃ endSt,
        Jvm.runJvmRes (w9bClipHooks2 (w9bParseCellStateText parseNonEmpty (some validText))) 20
          InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
          (w9bClipInitState
            [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
            { clipboardText := some validText }
            (w9bMkOnPasteHeap parserId rwId ownerId origContId 0)) =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.getTextCalls = [rwId] ∧
        endSt.heap.parseTextCalls = [(parserId, some validText)] ∧
        endSt.heap.selectionUpdates = []) := by
  refine ⟨?_, ?_, ?_⟩
  · intro isEmptyStr
    cases isEmptyStr <;> jvm_prove
  · intro hSucc
    have hEq : w9bParseCellStateText parseNonEmpty (some validText) = .successful csId := by
      simp [w9bParseCellStateText, hNonEmpty, hSucc]
    rw [hEq]
    jvm_prove
  · intro hErr
    have hEq : w9bParseCellStateText parseNonEmpty (some validText) = .unsuccessful errMsg := by
      simp [w9bParseCellStateText, hNonEmpty, hErr]
    rw [hEq]
    jvm_prove

/-- **End-to-End Suspend/Resume Composition across `$onPaste$1` and `ClipboardCellStateParser_nonAndroidKt.parseCellState`**:
    1. Starting `onPaste$1.invokeSuspend` (`label = 0`) when `ClipboardReader.getText` suspends
       returns `COROUTINE_SUSPENDED` with `onPaste$1.label = 1` (at `heapRef 0`) and the newly allocated
       `$parseCellState$1` continuation at `heapRef 1` (`label = 1`, `L$2 = parser`, `completion = heapRef 0`);
    2. Resuming `ClipboardCellStateParser_nonAndroidKt.parseCellState` on `heapRef 1` with `label = 0x80000001`
       and `result = .ext (.charSeq validText)` produces `Successful(csId)`;
    3. Resuming `onPaste$1.invokeSuspend` on `heapRef 0` with `label = 1` and that `Successful(csId)` result
       calls `setSelectionToCellState(csId)` and returns `Unit.INSTANCE`. -/
theorem editingState_onPaste_1_with_clipboardParser_suspendResume_equiv
    (parserId rwId ownerId contId csId : Nat)
    (validText : String) (hNonEmpty : (validText == "") = false)
    (parseNonEmpty : String → W9BDeserResult) (hSucc : parseNonEmpty validText = .successful csId) :
    let parsed := w9bParseCellStateText parseNonEmpty (some validText)
    ∃ st1 st2 st3,
      Jvm.runJvmRes (w9bClipHooks1 parsed) 70
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext .unitObj)]
          { clipboardText := some validText, suspendOnGetText := true }
          (w9bMkOnPasteHeap parserId rwId ownerId contId 0)) =
        some (.ext .coroutineSuspended, st1) ∧
      st1.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      st1.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      st1.jvmHeap.readField? (.heapRef 1) "completion" = some (.heapRef 0) ∧
      st1.heap.selectionUpdates = [] ∧
      Jvm.runJvmRes (w9bClipHooks0 parsed) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState [(0, .null), (1, .null), (2, .heapRef 1)]
          { st1.heap with suspendOnGetText := false }
          ((st1.jvmHeap.writeField 1 "label" (.i32 2147483649)).writeField 1 "result" (.ext (.charSeq validText)))) =
        some (.ext (.deserResult (.successful csId)), st2) ∧
      Jvm.runJvmRes (w9bClipHooks1 parsed) 70
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext (.deserResult (.successful csId)))]
          st2.heap st2.jvmHeap) =
        some (.ext .unitObj, st3) ∧
      st3.heap.getTextCalls = [rwId] ∧
      st3.heap.parseTextCalls = [(parserId, some validText)] ∧
      st3.heap.selectionUpdates = [(ownerId, csId)] := by
  dsimp only
  have hEq : w9bParseCellStateText parseNonEmpty (some validText) = .successful csId := by
    simp [w9bParseCellStateText, hNonEmpty, hSucc]
  rw [hEq]
  have h1 : ∃ st1,
      Jvm.runJvmRes (w9bClipHooks1 (.successful csId)) 70
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext .unitObj)]
          { clipboardText := some validText, suspendOnGetText := true }
          (w9bMkOnPasteHeap parserId rwId ownerId contId 0)) =
        some (.ext .coroutineSuspended, st1) ∧
      st1.jvmHeap =
        { objects :=
            #[.instance w9bClsOnPaste1
                [("label", .i32 1),
                 ("$cellStateParser", .ext (.cellStateParser parserId)),
                 ("$clipboardReaderWriter", .ext (.clipboardRW rwId)),
                 ("this$0", .ext (.editingStateOwner ownerId)),
                 ("arity", .i32 2), ("completion", .ext (.continuation contId))],
              .instance w9bClsParseCellState1
                [("label", .i32 1), ("L$2", .ext (.cellStateParser parserId)),
                 ("L$1", .null), ("L$0", .null), ("completion", .heapRef 0), ("result", .null)]] } ∧
      st1.heap =
        { clipboardText := some validText, suspendOnGetText := true,
          getTextCalls := [rwId] } := by
    jvm_prove
  obtain ⟨st1, hRun1, hJh1, hHp1⟩ := h1
  have h2 : ∃ st2,
      Jvm.runJvmRes (w9bClipHooks0 (.successful csId)) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9bClipInitState [(0, .null), (1, .null), (2, .heapRef 1)]
          { st1.heap with suspendOnGetText := false }
          ((st1.jvmHeap.writeField 1 "label" (.i32 2147483649)).writeField 1 "result" (.ext (.charSeq validText)))) =
        some (.ext (.deserResult (.successful csId)), st2) ∧
      st2.jvmHeap =
        { objects :=
            #[.instance w9bClsOnPaste1
                [("label", .i32 1),
                 ("$cellStateParser", .ext (.cellStateParser parserId)),
                 ("$clipboardReaderWriter", .ext (.clipboardRW rwId)),
                 ("this$0", .ext (.editingStateOwner ownerId)),
                 ("arity", .i32 2), ("completion", .ext (.continuation contId))],
              .instance w9bClsParseCellState1
                [("label", .i32 2), ("L$2", .null), ("L$1", .null), ("L$0", .null),
                 ("result", .ext (.charSeq validText)), ("completion", .heapRef 0)]] } ∧
      st2.heap =
        { clipboardText := some validText, suspendOnGetText := false,
          getTextCalls := [rwId], parseTextCalls := [(parserId, some validText)] } := by
    rw [hJh1, hHp1]
    jvm_prove
  obtain ⟨st2, hRun2, hJh2, hHp2⟩ := h2
  have h3 : ∃ st3,
      Jvm.runJvmRes (w9bClipHooks1 (.successful csId)) 70
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext (.deserResult (.successful csId)))]
          st2.heap st2.jvmHeap) =
        some (.ext .unitObj, st3) ∧
      st3.heap.getTextCalls = [rwId] ∧
      st3.heap.parseTextCalls = [(parserId, some validText)] ∧
      st3.heap.selectionUpdates = [(ownerId, csId)] := by
    rw [hJh2, hHp2]
    jvm_prove
  obtain ⟨st3, hRun3, hGet3, hParse3, hSel3⟩ := h3
  exact ⟨st1, st2, st3, hRun1, by rw [hJh1]; rfl, by rw [hJh1]; rfl, by rw [hJh1]; rfl,
    by rw [hHp1], hRun2, hRun3, hGet3, hParse3, hSel3⟩

/-- **Full 3-Pipeline Clipboard Copy -> Paste -> nonAndroid Parser Round-Trip over Real Lifted Bytecode**:
    Executing lifted `onCopy$1.invoke` followed by lifted `onPaste$1.invoke` (which calls the real
    lifted `ClipboardCellStateParser_nonAndroidKt.parseCellState`) forwards the exact RLE string
    `String.intercalate "\n" (serializeRle csId)` to `CellStateParserKt.parseCellState` and updates
    selection to `csId` whenever serialization is non-empty and `parseNonEmpty` inverts it. -/
theorem editingState_copyPaste_nonAndroidParser_roundTrip_equiv
    (csId parserId rwId ownerId scopeId cont1 cont2 : Nat)
    (serializeRle : Nat → List String) (parseNonEmpty : String → W9BDeserResult)
    (hNonEmpty : (String.intercalate "\n" (serializeRle csId) == "") = false)
    (hInv : parseNonEmpty (String.intercalate "\n" (serializeRle csId)) = .successful csId) :
    let expectedText := String.intercalate "\n" (serializeRle csId)
    let hp0 : W9BClipHeap := { serializeRle := serializeRle }
    ∃ stCopy stPaste,
      Jvm.runJvmRes w9bClipHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont1))]
          hp0 (w9bMkOnCopyHeap csId rwId 0 0)) = some (.ext .unitObj, stCopy) ∧
      Jvm.runJvmRes (w9bClipHooks2 (w9bParseCellStateText parseNonEmpty stCopy.heap.clipboardText)) 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont2))]
          stCopy.heap (w9bMkOnPasteHeap parserId rwId ownerId 0 0)) = some (.ext .unitObj, stPaste) ∧
      stCopy.heap.clipboardText = some expectedText ∧
      stPaste.heap.getTextCalls = [rwId] ∧
      stPaste.heap.parseTextCalls = [(parserId, some expectedText)] ∧
      stPaste.heap.selectionUpdates = [(ownerId, csId)] := by
  dsimp only
  have hCopy : ∃ stCopy,
      Jvm.runJvmRes w9bClipHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont1))]
          { serializeRle := serializeRle }
          (w9bMkOnCopyHeap csId rwId 0 0)) = some (.ext .unitObj, stCopy) ∧
      stCopy.heap =
        { serializeRle := serializeRle,
          clipboardText := some (String.intercalate "\n" (serializeRle csId)),
          setTextCalls := [(rwId, String.intercalate "\n" (serializeRle csId))] } := by
    jvm_prove
  obtain ⟨stCopy, hRunCopy, hCopyHeap⟩ := hCopy
  have hClip : stCopy.heap.clipboardText = some (String.intercalate "\n" (serializeRle csId)) := by
    rw [hCopyHeap]
  have hEq : w9bParseCellStateText parseNonEmpty stCopy.heap.clipboardText = .successful csId := by
    rw [hClip]
    simp [w9bParseCellStateText, hNonEmpty, hInv]
  have hPaste : ∃ stPaste,
      Jvm.runJvmRes (w9bClipHooks2 (w9bParseCellStateText parseNonEmpty stCopy.heap.clipboardText)) 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
        (w9bClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont2))]
          stCopy.heap (w9bMkOnPasteHeap parserId rwId ownerId 0 0)) = some (.ext .unitObj, stPaste) ∧
      stPaste.heap.getTextCalls = [rwId] ∧
      stPaste.heap.parseTextCalls = [(parserId, some (String.intercalate "\n" (serializeRle csId)))] ∧
      stPaste.heap.selectionUpdates = [(ownerId, csId)] := by
    rw [hEq, hCopyHeap]
    jvm_prove
  obtain ⟨stPaste, hRunPaste, hGet, hParse, hSel⟩ := hPaste
  exact ⟨stCopy, stPaste, hRunCopy, hRunPaste, hClip, hGet, hParse, hSel⟩


/-! ============================================================================
    PART 2 — `GameOfLifeProgressIndicator` (5 progs, 168 instrs)
    + End-to-End Chaining from `__GENERATED__CALLABLES__Kt`
    ============================================================================ -/

private def w9bClsProgressIndicator : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator"

/-- Pure representation of a `Modifier` value passed to / substituted by `GameOfLifeProgressIndicator.invoke`. -/
inductive W9BModifierVal where
  | nullMod
  | companion
  | custom (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Record of a dispatched call to `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator`. -/
structure W9BProgKtCall where
  cellWindowId : Nat
  randomId : Nat
  clockId : Nat
  algorithmId : Nat
  dispatchersId : Nat
  modifier : W9BModifierVal
  changed : UInt32
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private inductive W9BProgExt where
  | provider (kind : Nat) (id : Nat)
  | provided (kind : Nat) (id : Nat)
  | modifier (id : Nat)
  | modifierCompanion
  | composer
  | scopeUpdateScope
  | recomposeInvokeLam (recvAddr : Nat) (modVal : W9BModifierVal) (changed : UInt32) (defMask : UInt32)
  | recomposeCallableLam (recvAddr : Nat) (modId? : Option Nat) (changed : UInt32)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9BProgVal := Jvm.JvmVal W9BProgExt

private def w9bToModifierVal : W9BProgVal → Option W9BModifierVal
  | .null => some .nullMod
  | .ext .modifierCompanion => some .companion
  | .ext (.modifier mId) => some (.custom mId)
  | _ => none

private structure W9BProgHeap where
  ctxChanged : Bool := true
  modifierChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  stableVal : UInt32 := 0
  startedGroups : List UInt32 := []
  usedChangedInstance : Bool := false
  changedQueries : List Nat := []
  providerInvocations : List (Nat × Nat) := []
  ktCalls : List W9BProgKtCall := []
  skippedGroups : Nat := 0
  updatedInvokeScopes : List (Nat × W9BModifierVal × UInt32 × UInt32) := []
  updatedCallableScopes : List (Nat × Option Nat × UInt32) := []
  deriving Repr, Inhabited

private abbrev W9BProgState := Jvm.JvmState W9BProgExt W9BProgHeap

private def w9bProgInitState (slots : List (Nat × W9BProgVal))
    (hp : W9BProgHeap := {}) (jh : Jvm.JvmHeap W9BProgExt := {}) : W9BProgState :=
  Jvm.initJvmState slots .null hp jh

private def w9bProgBeqRefExt : W9BProgExt → W9BProgExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .modifierCompanion, .modifierCompanion => some true
  | _, _ => none

private def w9bProgExtInstanceOf (cls : String) (e : W9BProgExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .modifier _ | .modifierCompanion => cls == "androidx/compose/ui/Modifier"
  | .provided 0 _ => cls == "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow"
  | .provided 1 _ => cls == "kotlin/random/Random"
  | .provided 2 _ => cls == "kotlin/time/Clock"
  | .provided 3 _ => cls == "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | .provided 4 _ => cls == "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
  | .provider _ _ => cls == "dev/zacsweers/metro/Provider"
  | _ => false

private def w9bProgExtCheckCast (cls : String) (e : W9BProgExt) : Option W9BProgVal :=
  if w9bProgExtInstanceOf cls e then some (.ext e) else none

private def w9bEmptyProgFields : List (String × W9BProgVal) :=
  [("$context_ImmutableCellWindow", .null), ("random", .null), ("clock", .null),
   ("gameOfLifeAlgorithm", .null), ("dispatchers", .null)]

private def w9bMkProgressIndicatorHeap (wId rId clId aId dId : Nat) : Jvm.JvmHeap W9BProgExt :=
  { objects := #[.instance w9bClsProgressIndicator
      [("$context_ImmutableCellWindow", .ext (.provider 0 wId)),
       ("random", .ext (.provider 1 rId)),
       ("clock", .ext (.provider 2 clId)),
       ("gameOfLifeAlgorithm", .ext (.provider 3 aId)),
       ("dispatchers", .ext (.provider 4 dId))]] }

private def w9bProgHooks0 : Jvm.JvmHooks W9BProgExt W9BProgHeap where
  beqRefExt := w9bProgBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9bProgExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9bProgExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", "$stable" =>
      some (.i32 st.heap.stableVal)
    | "androidx/compose/ui/Modifier", "Companion" =>
      some (.ext .modifierCompanion)
    | "kotlin/Unit", "INSTANCE" =>
      some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepInvokeStatic st cls method desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt",
        "GameOfLifeProgressIndicator",
        "(Lcom/alexvanyo/composelife/ui/cells/ImmutableCellWindow;Lkotlin/random/Random;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V",
        .i32 defMask :: .i32 chArg :: .ext .composer :: modVal ::
          .ext (.provided 4 dId) :: .ext (.provided 3 aId) :: .ext (.provided 2 clId) ::
          .ext (.provided 1 rId) :: .ext (.provided 0 wId) :: rest =>
        match w9bToModifierVal modVal with
        | some mv =>
          let call : W9BProgKtCall :=
            { cellWindowId := wId, randomId := rId, clockId := clId,
              algorithmId := aId, dispatchersId := dId,
              modifier := mv, changed := chArg, defMask := defMask }
          let hp' := { st.heap with ktCalls := st.heap.ktCalls ++ [call] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | none => .inr none
      | _, _, _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
      let hp' := { st.heap with startedGroups := st.heap.startedGroups ++ [key] }
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest, heap := hp' })
    | "changed", .heapRef _ :: .ext .composer :: rest =>
      let hp' := { st.heap with changedQueries := st.heap.changedQueries ++ [1] }
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.ctxChanged then 1 else 0) :: rest, heap := hp' })
    | "changed", modVal :: .ext .composer :: rest =>
      match w9bToModifierVal modVal with
      | some _ =>
        let hp' := { st.heap with changedQueries := st.heap.changedQueries ++ [0] }
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.modifierChanged then 1 else 0) :: rest, heap := hp' })
      | none => .inr none
    | "changedInstance", .heapRef _ :: .ext .composer :: rest =>
      let hp' := { st.heap with
        usedChangedInstance := true
        changedQueries := st.heap.changedQueries ++ [1] }
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.ctxChanged then 1 else 0) :: rest, heap := hp' })
    | "shouldExecute", .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
      let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
    | "skipToGroupEnd", .ext .composer :: rest =>
      let hp' := { st.heap with skippedGroups := st.heap.skippedGroups + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "endRestartGroup", .ext .composer :: rest =>
      let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "updateScope", .ext (.recomposeInvokeLam addr mv ch dm) :: .ext .scopeUpdateScope :: rest =>
      let hp' := { st.heap with updatedInvokeScopes := st.heap.updatedInvokeScopes ++ [(addr, mv, ch, dm)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "updateScope", .ext (.recomposeCallableLam addr mId? ch) :: .ext .scopeUpdateScope :: rest =>
      let hp' := { st.heap with updatedCallableScopes := st.heap.updatedCallableScopes ++ [(addr, mId?, ch)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "invoke", .ext (.provider kind id) :: rest =>
      let hp' := { st.heap with providerInvocations := st.heap.providerInvocations ++ [(kind, id)] }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.provided kind id) :: rest, heap := hp' })
    | _, _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 defMask :: .i32 ch :: modVal :: .heapRef addr :: rest =>
        match w9bToModifierVal modVal with
        | some mv =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeInvokeLam addr mv ch defMask) :: rest })
        | none => .inr none
      | .i32 ch :: .ext (.modifier mId) :: .heapRef addr :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeCallableLam addr (some mId) ch) :: rest })
      | .i32 ch :: .heapRef addr :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeCallableLam addr none ch) :: rest })
      | _ => .inr none
    else .inr none

/-- Level-1 hooks: dispatches `GameOfLifeProgressIndicator.<init>` and `GameOfLifeProgressIndicator.invoke`
    directly to their real lifted bytecode programs (`GameOfLifeProgressIndicator_init_prog` and
    `GameOfLifeProgressIndicator_invoke_prog`). -/
private def w9bProgHooks1 : Jvm.JvmHooks W9BProgExt W9BProgHeap :=
  { w9bProgHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p5 :: p4 :: p3 :: p2 :: p1 :: recv :: rest =>
        match Jvm.runJvmResFast w9bProgHooks0 30
            GameOfLifeProgressIndicator_init_prog 0 GameOfLifeProgressIndicator_init_prog
            (w9bProgInitState [(0, recv), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => w9bProgHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", "invoke",
        "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V",
        defMask :: chVal :: compVal :: modVal :: recv :: rest =>
        match Jvm.runJvmResFast w9bProgHooks0 180
            GameOfLifeProgressIndicator_invoke_prog 0 GameOfLifeProgressIndicator_invoke_prog
            (w9bProgInitState [(0, recv), (1, modVal), (2, compVal), (3, chVal), (4, defMask)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => w9bProgHooks0.stepInvokeVirtual st cls method desc }

/-- Level-2 hooks: dispatches `__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator` static overloads
    directly to their real lifted bytecode (which in turn invokes the real lifted `GameOfLifeProgressIndicator.invoke`). -/
private def w9bProgHooks2 : Jvm.JvmHooks W9BProgExt W9BProgHeap :=
  { w9bProgHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt",
        "GameOfLifeProgressIndicator",
        "(Lcom/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V",
        chVal :: compVal :: modVal :: ctxVal :: rest =>
        match Jvm.runJvmResFast w9bProgHooks1 160
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog 0
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog
            (w9bProgInitState [(0, ctxVal), (1, modVal), (2, compVal), (3, chVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt",
        "GameOfLifeProgressIndicator",
        "(Lcom/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator;Landroidx/compose/runtime/Composer;I)V",
        chVal :: compVal :: ctxVal :: rest =>
        match Jvm.runJvmResFast w9bProgHooks1 140
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog 0
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog
            (w9bProgInitState [(0, ctxVal), (1, compVal), (2, chVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => w9bProgHooks1.stepInvokeStatic st cls method desc }

/-- Pure expected `$dirty` bitmask for `GameOfLifeProgressIndicator.invoke(modifier, composer, 0, 0)`. -/
def w9bInvokeDirty (modChanged selfChanged : Bool) : UInt32 :=
  (if modChanged then 4 else 2) ||| (if selfChanged then 32 else 16)

/-- Pure expected `changed` bitmask forwarded from `GameOfLifeProgressIndicator.invoke` to
    `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator`. -/
def w9bInvokeKtChanged (dirty : UInt32) : UInt32 :=
  (458752 : UInt32) &&& (dirty <<< 15)

/-- Method 1 (`GameOfLifeProgressIndicator.<clinit>`):
    executes the empty static initializer cleanly, returning `.unit` while preserving heap and `jvmHeap`. -/
theorem gameOfLifeProgressIndicator_clinit_equiv (hp : W9BProgHeap) (jh : Jvm.JvmHeap W9BProgExt) :
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks0 10 GameOfLifeProgressIndicator_clinit_prog
        (w9bProgInitState [] hp jh) = some (.unit, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = jh := by
  jvm_prove

/-- Method 2 (`GameOfLifeProgressIndicator.<init>`):
    stores all 5 Metro `Provider` arguments (`$context_ImmutableCellWindow`, `random`, `clock`,
    `gameOfLifeAlgorithm`, `dispatchers`) into the corresponding fields on `this`. -/
theorem gameOfLifeProgressIndicator_init_equiv (wId rId clId aId dId : Nat) :
    let jh0 : Jvm.JvmHeap W9BProgExt :=
      { objects := #[.instance w9bClsProgressIndicator w9bEmptyProgFields] }
    let st0 := w9bProgInitState
      [(0, .heapRef 0),
       (1, .ext (.provider 0 wId)), (2, .ext (.provider 1 rId)), (3, .ext (.provider 2 clId)),
       (4, .ext (.provider 3 aId)), (5, .ext (.provider 4 dId))]
      {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks0 30 GameOfLifeProgressIndicator_init_prog st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$context_ImmutableCellWindow" = some (.ext (.provider 0 wId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "random" = some (.ext (.provider 1 rId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clock" = some (.ext (.provider 2 clId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "gameOfLifeAlgorithm" = some (.ext (.provider 3 aId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider 4 dId)) := by
  jvm_prove

/-- Method 3 (`GameOfLifeProgressIndicator.<init>` synthetic delegating constructor):
    forwards all 5 Metro `Provider` arguments directly to the real lifted `GameOfLifeProgressIndicator_init_prog`,
    wiring all 5 instance fields identically. -/
theorem gameOfLifeProgressIndicator_init_1_equiv (wId rId clId aId dId : Nat) :
    let jh0 : Jvm.JvmHeap W9BProgExt :=
      { objects := #[.instance w9bClsProgressIndicator w9bEmptyProgFields] }
    let st0 := w9bProgInitState
      [(0, .heapRef 0),
       (1, .ext (.provider 0 wId)), (2, .ext (.provider 1 rId)), (3, .ext (.provider 2 clId)),
       (4, .ext (.provider 3 aId)), (5, .ext (.provider 4 dId))]
      {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks1 20 GameOfLifeProgressIndicator_init_1_prog st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$context_ImmutableCellWindow" = some (.ext (.provider 0 wId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "random" = some (.ext (.provider 1 rId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clock" = some (.ext (.provider 2 clId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "gameOfLifeAlgorithm" = some (.ext (.provider 3 aId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider 4 dId)) := by
  jvm_prove

/-- Method 4 (`GameOfLifeProgressIndicator.invoke` with explicit modifier, `default = 0`, `changed = 0`):
    starts restart group `1854822485`, computes `dirty = w9bInvokeDirty modChanged selfChanged`,
    either skips to group end (when `!modChanged && !selfChanged` and not inserting, invoking zero providers)
    or unpacks all 5 Metro `Provider` fields in order and calls `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator`
    with `modifier` and `changed = w9bInvokeKtChanged dirty`, and registers the recomposition scope lambda
    when `endRestartGroup` is non-null. -/
theorem gameOfLifeProgressIndicator_invoke_explicitModifier_equiv
    (wId rId clId aId dId modId : Nat) (modChanged selfChanged returnNullScope : Bool) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := selfChanged, modifierChanged := modChanged,
        inserting := false, returnNullScope := returnNullScope }
    let dirty := w9bInvokeDirty modChanged selfChanged
    let shouldExec := modChanged || selfChanged
    let st0 := w9bProgInitState
      [(0, .heapRef 0), (1, .ext (.modifier modId)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
      hp0 (w9bMkProgressIndicatorHeap wId rId clId aId dId)
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks0 180 GameOfLifeProgressIndicator_invoke_prog st0 = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1854822485] ∧
      endSt.heap.providerInvocations =
        (if shouldExec then [(0, wId), (1, rId), (2, clId), (3, aId), (4, dId)] else []) ∧
      endSt.heap.ktCalls =
        (if shouldExec then
          [{ cellWindowId := wId, randomId := rId, clockId := clId,
             algorithmId := aId, dispatchersId := dId,
             modifier := .custom modId, changed := w9bInvokeKtChanged dirty, defMask := 0 }]
         else []) ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.updatedInvokeScopes =
        (if returnNullScope then [] else [(0, .custom modId, 0, 0)]) := by
  cases modChanged <;> cases selfChanged <;> cases returnNullScope <;> jvm_prove

/-- Method 4 (`GameOfLifeProgressIndicator.invoke` with default modifier bit `default = 1`, `modifier = null`):
    sets `dirty := 6 | (if selfChanged then 32 else 16)` without querying `composer.changed(modifier)`:
    - when `selfChanged = true` (`dirty = 38`): substitutes `Modifier.Companion` into slot 1, unpacks all 5 providers,
      calls `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator` with `Modifier.Companion` and `changed = 196608`,
      and captures `Modifier.Companion` in `updateScope`;
    - when `selfChanged = false` (`dirty = 22`, `22 & 19 = 18`): skips to group end without invoking providers
      and captures `null` in `updateScope`. -/
theorem gameOfLifeProgressIndicator_invoke_defaultModifier_equiv
    (wId rId clId aId dId : Nat) (selfChanged returnNullScope : Bool) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := selfChanged, modifierChanged := false,
        inserting := false, returnNullScope := returnNullScope }
    let st0 := w9bProgInitState
      [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)]
      hp0 (w9bMkProgressIndicatorHeap wId rId clId aId dId)
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks0 180 GameOfLifeProgressIndicator_invoke_prog st0 = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1854822485] ∧
      endSt.heap.changedQueries = [1] ∧
      endSt.heap.providerInvocations =
        (if selfChanged then [(0, wId), (1, rId), (2, clId), (3, aId), (4, dId)] else []) ∧
      endSt.heap.ktCalls =
        (if selfChanged then
          [{ cellWindowId := wId, randomId := rId, clockId := clId,
             algorithmId := aId, dispatchersId := dId,
             modifier := .companion, changed := w9bInvokeKtChanged 38, defMask := 0 }]
         else []) ∧
      endSt.heap.skippedGroups = (if selfChanged then 0 else 1) ∧
      endSt.heap.updatedInvokeScopes =
        (if returnNullScope then []
         else [(0, if selfChanged then .companion else .nullMod, 0, 1)]) := by
  cases selfChanged <;> cases returnNullScope <;> jvm_prove

/-- Method 4 (`GameOfLifeProgressIndicator.invoke` `changedInstance` branch when `changed = 64`):
    when bit 6 (`64`) of `changed` is set, Compose queries `composer.changedInstance(this)` instead of
    `composer.changed(this)`. -/
theorem gameOfLifeProgressIndicator_invoke_changedInstance_equiv
    (wId rId clId aId dId modId : Nat) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := true, modifierChanged := false, inserting := false, returnNullScope := true }
    let st0 := w9bProgInitState
      [(0, .heapRef 0), (1, .ext (.modifier modId)), (2, .ext .composer), (3, .i32 64), (4, .i32 0)]
      hp0 (w9bMkProgressIndicatorHeap wId rId clId aId dId)
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks0 180 GameOfLifeProgressIndicator_invoke_prog st0 = some (.unit, endSt) ∧
      endSt.heap.usedChangedInstance = true ∧
      endSt.heap.ktCalls =
        [{ cellWindowId := wId, randomId := rId, clockId := clId,
           algorithmId := aId, dispatchersId := dId,
           modifier := .custom modId, changed := w9bInvokeKtChanged 98, defMask := 0 }] := by
  jvm_prove

/-- Method 5 (`GameOfLifeProgressIndicator.invoke$lambda$0`):
    computes `updateChangedFlags(changed | 1)` (setting bit 0 so `shouldExecute` forces recomposition
    even when `modifierChanged = false` and `ctxChanged = false`), dispatches directly to the real lifted
    `GameOfLifeProgressIndicator_invoke_prog` (both for explicit modifier `default = 0` and default
    `Modifier.Companion` `default = 1`), unpacks all 5 providers, invokes `GameOfLifeProgressIndicatorKt`,
    and returns `Unit.INSTANCE`. -/
theorem gameOfLifeProgressIndicator_invoke_lambda_0_equiv
    (wId rId clId aId dId modId : Nat) (useDefault : Bool) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := false, modifierChanged := false, inserting := false, returnNullScope := true }
    let modVal : W9BProgVal := if useDefault then .null else .ext (.modifier modId)
    let defMask : UInt32 := if useDefault then 1 else 0
    let expectedMod : W9BModifierVal := if useDefault then .companion else .custom modId
    let expectedDirty : UInt32 := if useDefault then 23 else 19
    let st0 := w9bProgInitState
      [(0, .heapRef 0), (1, modVal), (2, .i32 0), (3, .i32 defMask), (4, .ext .composer), (5, .i32 0)]
      hp0 (w9bMkProgressIndicatorHeap wId rId clId aId dId)
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks1 25 GameOfLifeProgressIndicator_invoke_lambda_0_prog st0 =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1854822485] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.providerInvocations = [(0, wId), (1, rId), (2, clId), (3, aId), (4, dId)] ∧
      endSt.heap.ktCalls =
        [{ cellWindowId := wId, randomId := rId, clockId := clId,
           algorithmId := aId, dispatchersId := dId,
           modifier := expectedMod, changed := w9bInvokeKtChanged expectedDirty, defMask := 0 }] := by
  cases useDefault <;> jvm_prove

/-- **End-to-End Chaining: `__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator(ctx, modifier, composer, 0)` ->
    `GameOfLifeProgressIndicator.invoke`**:
    constructing a real `GameOfLifeProgressIndicator` instance via lifted `<init>` and calling the real
    lifted `__GENERATED__CALLABLES__Kt` explicit-modifier wrapper chains directly into the real lifted
    `GameOfLifeProgressIndicator_invoke_prog`:
    - When `!ctxChanged && !modChanged`: skips at outer group `539685649` with zero provider invocations;
    - When `ctxChanged || modChanged`: enters both groups `[539685649, 1854822485]`, forwards precomputed
      changed bits so `invoke` skips redundant `Composer.changed` queries (`changedQueries = [1, 0]`),
      unpacks all 5 Metro providers, and calls `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator`. -/
theorem generatedCallables_chained_gameOfLifeProgressIndicator_explicitModifier_equiv
    (wId rId clId aId dId modId : Nat) (ctxChanged modChanged : Bool) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := ctxChanged, modifierChanged := modChanged,
        inserting := false, returnNullScope := true }
    let shouldExec := ctxChanged || modChanged
    let outerDirty : UInt32 := (if ctxChanged then 4 else 2) ||| (if modChanged then 32 else 16)
    let forwardedChanged : UInt32 :=
      ((14 : UInt32) &&& (outerDirty >>> 3)) ||| ((112 : UInt32) &&& (outerDirty <<< 3))
    let st0 := w9bProgInitState
      [(0, .heapRef 0), (1, .ext (.modifier modId)), (2, .ext .composer), (3, .i32 0)]
      hp0 (w9bMkProgressIndicatorHeap wId rId clId aId dId)
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks1 160 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = (if shouldExec then [539685649, 1854822485] else [539685649]) ∧
      endSt.heap.changedQueries = [1, 0] ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.providerInvocations =
        (if shouldExec then [(0, wId), (1, rId), (2, clId), (3, aId), (4, dId)] else []) ∧
      endSt.heap.ktCalls =
        (if shouldExec then
          [{ cellWindowId := wId, randomId := rId, clockId := clId,
             algorithmId := aId, dispatchersId := dId,
             modifier := .custom modId, changed := w9bInvokeKtChanged forwardedChanged, defMask := 0 }]
         else []) := by
  cases ctxChanged <;> cases modChanged <;> jvm_prove

/-- **End-to-End Chaining: `__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator(ctx, composer, 0)` (default modifier) ->
    `GameOfLifeProgressIndicator.invoke`**:
    chains the real lifted default-modifier wrapper directly into lifted `GameOfLifeProgressIndicator_invoke_prog`:
    - When `ctxChanged = true`: enters groups `[3738446540, 1854822485]`, passes `(null, default = 1)`,
      `invoke` substitutes `Modifier.Companion` without redundant `changed` queries (`changedQueries = [1]`),
      unpacks all 5 Metro providers, and calls `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator`
      with `Modifier.Companion` and `changed = w9bInvokeKtChanged 38`;
    - When `ctxChanged = false`: skips at outer group `3738446540` with zero provider invocations. -/
theorem generatedCallables_chained_gameOfLifeProgressIndicator_defaultModifier_equiv
    (wId rId clId aId dId : Nat) (ctxChanged : Bool) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := ctxChanged, modifierChanged := false,
        inserting := false, returnNullScope := true }
    let st0 := w9bProgInitState
      [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)]
      hp0 (w9bMkProgressIndicatorHeap wId rId clId aId dId)
    ∃ endSt,
      Jvm.runJvmRes w9bProgHooks1 140 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = (if ctxChanged then [3738446540, 1854822485] else [3738446540]) ∧
      endSt.heap.changedQueries = [1] ∧
      endSt.heap.skippedGroups = (if ctxChanged then 0 else 1) ∧
      endSt.heap.providerInvocations =
        (if ctxChanged then [(0, wId), (1, rId), (2, clId), (3, aId), (4, dId)] else []) ∧
      endSt.heap.ktCalls =
        (if ctxChanged then
          [{ cellWindowId := wId, randomId := rId, clockId := clId,
             algorithmId := aId, dispatchersId := dId,
             modifier := .companion, changed := w9bInvokeKtChanged 38, defMask := 0 }]
         else []) := by
  cases ctxChanged <;> jvm_prove

/-- **3-Deep Recomposition Chaining**:
    `__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator$lambda$0` / `$lambda$1` ->
    `__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator` -> `GameOfLifeProgressIndicator.invoke` ->
    `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator`, verifying that outer recomposition
    with `ctxChanged = true` executes all 3 lifted Compose layers end-to-end and unpacks all 5 providers. -/
theorem generatedCallables_chained_recompose_lambdas_equiv
    (wId rId clId aId dId modId : Nat) :
    let hp0 : W9BProgHeap :=
      { ctxChanged := true, modifierChanged := false, inserting := false, returnNullScope := true }
    let jh0 := w9bMkProgressIndicatorHeap wId rId clId aId dId
    (∃ endSt,
      Jvm.runJvmRes w9bProgHooks2 25 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_lambda_0_prog
        (w9bProgInitState
          [(0, .heapRef 0), (1, .ext (.modifier modId)), (2, .i32 0), (3, .ext .composer), (4, .i32 0)]
          hp0 jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [539685649, 1854822485] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.ktCalls =
        [{ cellWindowId := wId, randomId := rId, clockId := clId,
           algorithmId := aId, dispatchersId := dId,
           modifier := .custom modId, changed := w9bInvokeKtChanged 34, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9bProgHooks2 25 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_lambda_1_prog
        (w9bProgInitState
          [(0, .heapRef 0), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          hp0 jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3738446540, 1854822485] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.ktCalls =
        [{ cellWindowId := wId, randomId := rId, clockId := clId,
           algorithmId := aId, dispatchersId := dId,
           modifier := .companion, changed := w9bInvokeKtChanged 38, defMask := 0 }]) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

end UiApp.KotlinJvmVerification
