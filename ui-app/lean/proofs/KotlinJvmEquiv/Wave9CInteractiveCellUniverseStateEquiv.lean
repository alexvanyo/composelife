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
import ComposeLife.UiApp.InteractiveUniverseModel

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeLife.UiApp.InteractiveUniverseModel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    PART 1 — `ClipboardCellStateParser_nonAndroidKt$parseCellState$1` (2 progs, 19 instrs)
    + Full End-to-End Continuation State Machine with `parseCellState`
    ============================================================================ -/

private def w9cClsParseCellState1 : String :=
  "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt$parseCellState$1"

/-- Pure representation of `DeserializationResult` for Wave 9C continuation proofs. -/
inductive W9CDeserResult where
  | successful (cellStateId : Nat)
  | unsuccessful (error : String)
  deriving DecidableEq, Repr, Inhabited

private inductive W9CClipExt where
  | cellStateParser (id : Nat)
  | clipboardReader (id : Nat)
  | outerContinuation (id : Nat)
  | charSeq (text : String)
  | deserResult (res : W9CDeserResult)
  | coroutineSuspended
  | failureResult (ex : String)
  | thrownEx (ex : String)
  deriving Repr, Inhabited

private abbrev W9CClipVal := Jvm.JvmVal W9CClipExt

private structure W9CClipHeap where
  clipboardText : Option String := none
  suspendOnGetText : Bool := false
  suspendOnParseText : Bool := false
  getTextCalls : List Nat := []
  parseTextCalls : List (Nat × Option String) := []
  deriving Repr, Inhabited

private abbrev W9CClipState := Jvm.JvmState W9CClipExt W9CClipHeap

private def w9cClipInitState (slots : List (Nat × W9CClipVal))
    (hp : W9CClipHeap := {}) (jh : Jvm.JvmHeap W9CClipExt := {}) : W9CClipState :=
  Jvm.initJvmState slots .null hp jh

private def w9cClipBeqRefExt : W9CClipExt → W9CClipExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | _, _ => none

private def w9cClipIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match subCls, supCls with
  | "java/lang/String", "java/lang/CharSequence" => true
  | c, "kotlin/coroutines/Continuation" => c == w9cClsParseCellState1
  | c, "kotlin/coroutines/jvm/internal/ContinuationImpl" => c == w9cClsParseCellState1
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9cClipExtInstanceOf (cls : String) (e : W9CClipExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .cellStateParser _ => cls == "com/alexvanyo/composelife/model/CellStateParser"
  | .clipboardReader _ => cls == "com/alexvanyo/composelife/ui/util/ClipboardReader"
  | .outerContinuation _ => cls == "kotlin/coroutines/Continuation"
  | .charSeq _ => cls == "java/lang/CharSequence" || cls == "java/lang/String"
  | .deserResult _ => cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | _ => false

private def w9cClipExtCheckCast (cls : String) (e : W9CClipExt) : Option W9CClipVal :=
  if w9cClipExtInstanceOf cls e then some (.ext e) else none

private def w9cClipNewClassFields (cls : String) : List (String × W9CClipVal) :=
  if cls == w9cClsParseCellState1 then
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null),
     ("L$2", .null), ("completion", .null)]
  else if cls == "java/lang/IllegalStateException" then
    [("message", .null)]
  else []

/-- Level-0 hooks for `$parseCellState$1.<init>` and `ClipboardCellStateParser_nonAndroidKt.parseCellState`. -/
private def w9cClipHooks0 (parseNonNullResult : W9CDeserResult := .unsuccessful "EmptyInput") :
    Jvm.JvmHooks W9CClipExt W9CClipHeap where
  beqRefExt := w9cClipBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9cClipIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9cClipExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9cClipExtCheckCast
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (w9cClipNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
      match method, st.stack with
      | "<init>", cont :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/lang/IllegalStateException" =>
      match method, st.stack with
      | "<init>", .str msg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/model/CellStateParserKt" =>
        match method, st.stack with
        | "parseCellState", _cont :: textVal :: .ext (.cellStateParser pId) :: rest =>
          let textOpt? : Option (Option String) :=
            match textVal with
            | .null => some none
            | .ext (.charSeq s) => some (some s)
            | .str s => some (some s)
            | _ => none
          match textOpt? with
          | some textOpt =>
            let hp' := { st.heap with parseTextCalls := st.heap.parseTextCalls ++ [(pId, textOpt)] }
            let ret : W9CClipVal :=
              if st.heap.suspendOnParseText then .ext .coroutineSuspended
              else match textOpt with
                | none => .ext (.deserResult (.unsuccessful "EmptyInput"))
                | some _ => .ext (.deserResult parseNonNullResult)
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
          | none => .inr none
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "com/alexvanyo/composelife/ui/util/ClipboardReader" =>
      match method, st.stack with
      | "getText", _cont :: .ext (.clipboardReader rwId) :: rest =>
        let hp' := { st.heap with getTextCalls := st.heap.getTextCalls ++ [rwId] }
        let ret : W9CClipVal :=
          if st.heap.suspendOnGetText then .ext .coroutineSuspended
          else match st.heap.clipboardText with
            | none => .null
            | some s => .ext (.charSeq s)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _ => .inr none
    | _ => .inr none

/-- Level-1 hooks: dispatches `$parseCellState$1.<init>` to real lifted
    `ClipboardCellStateParser_nonAndroidKt_parseCellState_1_init_prog`. -/
private def w9cClipHooks1 (parseNonNullResult : W9CDeserResult := .unsuccessful "EmptyInput") :
    Jvm.JvmHooks W9CClipExt W9CClipHeap :=
  let base := w9cClipHooks0 parseNonNullResult
  { base with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt$parseCellState$1" =>
        match method, st.stack with
        | "<init>", cont :: recv :: rest =>
          match Jvm.runJvmResFast base 15
              ClipboardCellStateParser_nonAndroidKt_parseCellState_1_init_prog 0
              ClipboardCellStateParser_nonAndroidKt_parseCellState_1_init_prog
              (w9cClipInitState [(0, recv), (1, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | _ => base.stepInvokeSpecial st cls method desc }

/-- Level-2 hooks: dispatches `ClipboardCellStateParser_nonAndroidKt.parseCellState` directly to real lifted
    `ClipboardCellStateParser_nonAndroidKt_parseCellState_prog` (which in turn calls real lifted
    `$parseCellState$1.<init>`). -/
private def w9cClipHooks2 (parseNonNullResult : W9CDeserResult := .unsuccessful "EmptyInput") :
    Jvm.JvmHooks W9CClipExt W9CClipHeap :=
  let base := w9cClipHooks1 parseNonNullResult
  { base with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt" =>
        match method, st.stack with
        | "parseCellState", cont :: reader :: parser :: rest =>
          match Jvm.runJvmResFast base 140
              ClipboardCellStateParser_nonAndroidKt_parseCellState_prog 0
              ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
              (w9cClipInitState [(0, parser), (1, reader), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | _ => base.stepInvokeStatic st cls method desc }

/-- Method 1 (`ClipboardCellStateParser_nonAndroidKt$parseCellState$1.<init>`):
    delegates to `ContinuationImpl.<init>(completion)`, storing `completion` on `this`. -/
theorem clipboardParseCellState1_init_equiv (contId : Nat) :
    let jh0 : Jvm.JvmHeap W9CClipExt :=
      { objects := #[.instance w9cClsParseCellState1 (w9cClipNewClassFields w9cClsParseCellState1)] }
    let st0 := w9cClipInitState [(0, .heapRef 0), (1, .ext (.outerContinuation contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes (w9cClipHooks0) 15
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_init_prog st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerContinuation contId)) := by
  jvm_prove

/-- Method 2 (`ClipboardCellStateParser_nonAndroidKt$parseCellState$1.invokeSuspend` from `label = 1`):
    stores `result`, sets `label |= Int.MIN_VALUE` (`0x80000000`), delegates back to real lifted
    `ClipboardCellStateParser_nonAndroidKt.parseCellState(null, null, this)` (which detects and clears the
    `Int.MIN_VALUE` bit, switches to `label = 1`, restores `L$2` = `parser`, forwards `result` to
    `CellStateParserKt.parseCellState`, advances `label := 2`, and returns the `DeserializationResult` or suspends). -/
theorem clipboardParseCellState1_invokeSuspend_fromLabel1_equiv
    (parserId : Nat) (text? : Option String) (parsed : W9CDeserResult) (suspendParse : Bool) :
    let textVal : W9CClipVal := match text? with | none => .null | some s => .ext (.charSeq s)
    let jh0 : Jvm.JvmHeap W9CClipExt :=
      { objects := #[.instance w9cClsParseCellState1
          [("label", .i32 1), ("result", .null), ("L$0", .null), ("L$1", .null),
           ("L$2", .ext (.cellStateParser parserId)), ("completion", .ext (.outerContinuation 0))]] }
    let hp0 : W9CClipHeap := { suspendOnParseText := suspendParse }
    let expected : W9CClipVal :=
      if suspendParse then .ext .coroutineSuspended
      else match text? with
        | none => .ext (.deserResult (.unsuccessful "EmptyInput"))
        | some _ => .ext (.deserResult parsed)
    let st0 := w9cClipInitState [(0, .heapRef 0), (1, textVal)] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes (w9cClipHooks2 parsed) 25
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_invokeSuspend_prog st0 =
          some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some .null ∧
      endSt.heap.parseTextCalls = [(parserId, text?)] := by
  cases text? <;> cases suspendParse <;> jvm_prove

/-- Method 2 (`ClipboardCellStateParser_nonAndroidKt$parseCellState$1.invokeSuspend` from `label = 2`):
    resuming after `CellStateParserKt.parseCellState` suspended sets `label |= Int.MIN_VALUE`, delegates back
    to `parseCellState`, clears `Int.MIN_VALUE`, checks `ResultKt.throwOnFailure`, and returns `deserRes`. -/
theorem clipboardParseCellState1_invokeSuspend_fromLabel2_equiv (deserRes : W9CDeserResult) :
    let jh0 : Jvm.JvmHeap W9CClipExt :=
      { objects := #[.instance w9cClsParseCellState1
          [("label", .i32 2), ("result", .null), ("L$0", .null), ("L$1", .null),
           ("L$2", .null), ("completion", .ext (.outerContinuation 0))]] }
    let st0 := w9cClipInitState [(0, .heapRef 0), (1, .ext (.deserResult deserRes))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes (w9cClipHooks2 deserRes) 25
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_invokeSuspend_prog st0 =
          some (.ext (.deserResult deserRes), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) := by
  jvm_prove

/-- **End-to-End 3-Stage Continuation State Machine (`parseCellState` ↔ `$parseCellState$1.invokeSuspend`)**:
    1. Entry `parseCellState(parser, reader, outerCont)` allocates `$parseCellState$1` via real lifted `<init>`,
       sets `label = 1`, `L$2 = parser`, and suspends at `reader.getText`.
    2. First resume `$parseCellState$1.invokeSuspend(CharSequence(text))` sets `label |= Int.MIN_VALUE`, re-enters
       `parseCellState`, clears `Int.MIN_VALUE`, forwards `text` to `CellStateParserKt.parseCellState`, sets `label = 2`,
       and suspends.
    3. Second resume `$parseCellState$1.invokeSuspend(deserRes)` sets `label |= Int.MIN_VALUE`, re-enters `parseCellState`,
       clears `Int.MIN_VALUE`, and returns `deserRes`. -/
theorem clipboardParseCellState_fullSuspendResume_stateMachine_equiv
    (parserId rwId outerContId : Nat) (text : String) (deserRes : W9CDeserResult) :
    let hpSuspendBoth : W9CClipHeap := { suspendOnGetText := true, suspendOnParseText := true }
    let st0 := w9cClipInitState
      [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardReader rwId)),
       (2, .ext (.outerContinuation outerContId))] hpSuspendBoth
    ∃ st1 st2 st3,
      Jvm.runJvmRes (w9cClipHooks1 deserRes) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog st0 =
          some (.ext .coroutineSuspended, st1) ∧
      st1.heap.getTextCalls = [rwId] ∧
      st1.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      st1.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerContinuation outerContId)) ∧
      Jvm.runJvmRes (w9cClipHooks2 deserRes) 25
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_invokeSuspend_prog
        (w9cClipInitState [(0, .heapRef 0), (1, .ext (.charSeq text))] st1.heap st1.jvmHeap) =
          some (.ext .coroutineSuspended, st2) ∧
      st2.heap.parseTextCalls = [(parserId, some text)] ∧
      st2.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 2) ∧
      Jvm.runJvmRes (w9cClipHooks2 deserRes) 25
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_invokeSuspend_prog
        (w9cClipInitState [(0, .heapRef 0), (1, .ext (.deserResult deserRes))] st2.heap st2.jvmHeap) =
          some (.ext (.deserResult deserRes), st3) := by
  have h1 : ∃ st1,
      Jvm.runJvmRes (w9cClipHooks1 deserRes) 140
        ClipboardCellStateParser_nonAndroidKt_parseCellState_prog
        (w9cClipInitState
          [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardReader rwId)),
           (2, .ext (.outerContinuation outerContId))]
          { suspendOnGetText := true, suspendOnParseText := true }) =
          some (.ext .coroutineSuspended, st1) ∧
      st1.heap = { suspendOnGetText := true, suspendOnParseText := true, getTextCalls := [rwId] } ∧
      st1.jvmHeap = { objects := #[.instance w9cClsParseCellState1
        [("label", .i32 1), ("L$2", .ext (.cellStateParser parserId)), ("L$1", .null),
         ("L$0", .null), ("completion", .ext (.outerContinuation outerContId)), ("result", .null)]] } := by
    jvm_prove
  obtain ⟨st1, hRun1, hHp1, hJh1⟩ := h1
  have h2 : ∃ st2,
      Jvm.runJvmRes (w9cClipHooks2 deserRes) 25
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_invokeSuspend_prog
        (w9cClipInitState [(0, .heapRef 0), (1, .ext (.charSeq text))] st1.heap st1.jvmHeap) =
          some (.ext .coroutineSuspended, st2) ∧
      st2.heap = { suspendOnGetText := true, suspendOnParseText := true,
                   getTextCalls := [rwId], parseTextCalls := [(parserId, some text)] } ∧
      st2.jvmHeap = { objects := #[.instance w9cClsParseCellState1
        [("label", .i32 2), ("L$2", .null), ("L$1", .null), ("L$0", .null),
         ("result", .ext (.charSeq text)), ("completion", .ext (.outerContinuation outerContId))]] } := by
    rw [hHp1, hJh1]
    jvm_prove
  obtain ⟨st2, hRun2, hHp2, hJh2⟩ := h2
  have h3 : ∃ st3,
      Jvm.runJvmRes (w9cClipHooks2 deserRes) 25
        ClipboardCellStateParser_nonAndroidKt_parseCellState_1_invokeSuspend_prog
        (w9cClipInitState [(0, .heapRef 0), (1, .ext (.deserResult deserRes))] st2.heap st2.jvmHeap) =
          some (.ext (.deserResult deserRes), st3) := by
    rw [hHp2, hJh2]
    jvm_prove
  obtain ⟨st3, hRun3⟩ := h3
  refine ⟨st1, st2, st3, hRun1, ?_, ?_, ?_, hRun2, ?_, ?_, hRun3⟩
  · rw [hHp1]
  · rw [hJh1]; rfl
  · rw [hJh1]; rfl
  · rw [hHp2]
  · rw [hJh2]; rfl


/-! ============================================================================
    PART 2 — `InteractiveCellUniverseStateKt` (All 24 progs, 1,564 instrs)
    + Card Mutual Exclusion / Top-Card Invariant (`CardsValid`)
    + `ViewportInteractionConfig` (`Tracking` / `Navigable`) Derivation Wiring
    ============================================================================ -/

private def w9cClsIcuKt : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt"

private def w9cClsIcu31 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1"

private def w9cClsEditing11 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1"

private def w9cClsInfoCard11 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$infoCardState$1$1"

private def w9cClsActionCard41 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$actionCardState$4$1"

private def w9cClsVpTracking : String :=
  "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking"

private def w9cClsVpNavigable : String :=
  "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable"

private def w9cClsTargetSingle : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$Single"

/-- Pure model of the current navigation event info on top of the navigation event history. -/
inductive W9CNavInfoKind where
  | none
  | infoCard
  | actionCard
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `NavigationEventTransitionState` returned by `dispatcher.transitionState`. -/
inductive W9CNavTransition where
  | idle
  | inProgress (progress : Float32)
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `TargetState<Boolean>` passed to `rememberCellUniverseInfoCardState` / `ActionCardState`. -/
inductive W9CBoolTargetState where
  | single (value : Bool)
  | inProgress (current provisional : Bool) (progress : Float32)
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `NavigationBackHandler` registration in `rememberInteractiveCellUniverseStateInternal`. -/
structure W9CBackHandlerCall where
  infoKind : W9CNavInfoKind
  isBackEnabled : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Record of the flags and target state passed to `rememberCellUniverseActionCardState`. -/
structure W9CActionCardCall where
  enableBackHandler : Bool
  isViewportTracking : Bool
  showImmersiveModeControl : Bool
  isImmersiveMode : Bool
  showFullSpaceModeControl : Bool
  isFullSpaceMode : Bool
  isExpanded : Bool
  expandedTargetState : W9CBoolTargetState
  deriving DecidableEq, Repr, Inhabited

private inductive W9CIcuExt where
  | cellStateParser (id : Nat)
  | clipboardRW (id : Nat)
  | fullscreenManager (id : Nat)
  | temporalState (id : Nat)
  | mutableViewport (id : Nat)
  | trackingViewport (id : Nat)
  | selectionHolder (id : Nat)
  | coroutineScope (id : Nat)
  | spatialController (id : Nat)
  | composer
  | composerEmpty
  | emptyCoroutineContext
  | uuidCompanion
  | uuid (n : Nat)
  | noSelection
  | mutableBoolState (slotId : Nat)
  | historyState
  | navHistory
  | navHistoryList
  | navInfo (kind : W9CNavInfoKind)
  | navDispatcherOwner
  | navDispatcher
  | navStateFlow (isHistory : Bool)
  | navTransitionState (tr : W9CNavTransition)
  | navTransitionStateHolder
  | navEvent (progress : Float32)
  | navEventState (kind : W9CNavInfoKind)
  | targetInProgressCompanion
  | targetInProgress (cur prov : Bool) (progress : Float32)
  | infoCardState (id : Nat)
  | actionCardState (id : Nat)
  | derivedVpState (trackingId : Nat) (mutableId : Nat) (isTrackingSlot : Nat)
  | vpConfigVal (isTracking : Bool) (trackingId : Nat) (mutableId : Nat)
  | vpStateHolder (isTracking : Bool) (trackingId : Nat) (mutableId : Nat)
  | saveableInitLam (idx : Nat)
  | backCompletedLam (isAction : Bool) (s0 s1 s2 : Nat)
  | setTrackingLam (slotId : Nat)
  | setImmersiveLam (fId : Nat)
  | setFullSpaceLam (sId : Nat)
  | derivedVpLam (trackingId : Nat) (mutableId : Nat) (isTrackingSlot : Nat)
  | singletonList (elem : W9CIcuExt)
  | deferred (enter : Bool)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9CIcuVal := Jvm.JvmVal W9CIcuExt

private structure W9CIcuHeap where
  /-- Backing storage for `MutableState<Boolean>` cells:
      slot 0 = `isViewportTracking`, slot 1 = `isActionCardTopCard`,
      slot 2 = `isInfoCardExpandedState`, slot 3 = `isActionCardExpandedState`. -/
  boolSlots : List (Nat × Bool) := []
  /-- Next `MutableState<Boolean>` slot ID allocated by `mutableStateOf`. -/
  nextSlotId : Nat := 0
  /-- Counter for `saveableInitLam` creation during `rememberInteractiveCellUniverseStateInternal`. -/
  saveableLamCount : Nat := 0
  /-- Counter for `backCompletedLam` creation (0 = info card, 1 = action card). -/
  backLamCount : Nat := 0
  /-- Whether `rememberSaveable` invokes the real lifted initializer (`true`) or restores `savedBools`. -/
  useRealSaveableInits : Bool := true
  /-- Saved boolean values used when `useRealSaveableInits = false`:
      `[isViewportTracking, isActionCardTopCard, isInfoCardExpanded, isActionCardExpanded]`. -/
  savedBools : List Bool := [false, true, false, false]
  /-- `LocalNavigationEventDispatcherOwner.current` nullability. -/
  hasNavDispatcherOwner : Bool := true
  /-- Current top `NavigationEventInfo` in `dispatcher.history`. -/
  currentNavInfo : W9CNavInfoKind := .none
  /-- Current `dispatcher.transitionState`. -/
  navTransition : W9CNavTransition := .idle
  /-- `spatialController.hasXrSpatialFeature`. -/
  hasXrSpatialFeature : Bool := false
  /-- `spatialController.isFullSpaceMode`. -/
  isFullSpaceMode : Bool := false
  /-- `fullscreenModeManager.isFullscreen` / `isImmersive`. -/
  isFullscreen : Bool := false
  isImmersive : Bool := false
  /-- Default `mutableCellWindowViewportState` ID returned by `rememberMutableCellWindowViewportState`. -/
  defaultMutableVpId : Nat := 99
  /-- Tracking viewport ID returned by `rememberTrackingCellWindowViewportState`. -/
  trackingVpId : Nat := 77
  /-- Next UUID counter. -/
  nextUuid : Nat := 1
  /-- Recorded fullscreen enter/exit requests (`true` = enter, `false` = exit). -/
  fullscreenRequests : List (Nat × Bool) := []
  /-- Recorded `spatialController.isFullSpaceMode = v` updates. -/
  fullSpaceUpdates : List (Nat × Bool) := []
  /-- Recorded `NavigationBackHandler` calls. -/
  backHandlers : List W9CBackHandlerCall := []
  /-- Recorded `rememberCellUniverseInfoCardState` target states. -/
  infoCardTargets : List W9CBoolTargetState := []
  /-- Recorded `rememberCellUniverseActionCardState` calls. -/
  actionCardCalls : List W9CActionCardCall := []
  /-- Whether `rememberMutableCellWindowViewportState` was called (default viewport bit). -/
  allocatedDefaultViewport : Bool := false
  deriving Repr, Inhabited

private abbrev W9CIcuState := Jvm.JvmState W9CIcuExt W9CIcuHeap

private def w9cIcuInitState (slots : List (Nat × W9CIcuVal))
    (hp : W9CIcuHeap := {}) (jh : Jvm.JvmHeap W9CIcuExt := {}) : W9CIcuState :=
  Jvm.initJvmState slots .null hp jh

private def w9cReadBoolSlot (slots : List (Nat × Bool)) (id : Nat) : Option Bool :=
  match slots with
  | [] => none
  | (k, v) :: rest => if k == id then some v else w9cReadBoolSlot rest id

private def w9cWriteBoolSlot (slots : List (Nat × Bool)) (id : Nat) (v : Bool) : List (Nat × Bool) :=
  match slots with
  | [] => [(id, v)]
  | (k, cur) :: rest => if k == id then (k, v) :: rest else (k, cur) :: w9cWriteBoolSlot rest id v

private def w9cIcuBeqRefExt : W9CIcuExt → W9CIcuExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .composer, .composer => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9cIcuIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match subCls, supCls with
  | c, "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" => c == w9cClsIcu31
  | c, "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState" => c == w9cClsEditing11
  | c, "kotlin/reflect/KFunction" => c == w9cClsInfoCard11 || c == w9cClsActionCard41
  | c, "kotlin/jvm/functions/Function1" => c == w9cClsInfoCard11 || c == w9cClsActionCard41
  | c, "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" =>
    c == w9cClsVpTracking || c == w9cClsVpNavigable
  | c, "com/alexvanyo/composelife/ui/util/TargetState" => c == w9cClsTargetSingle
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9cIcuExtInstanceOf (cls : String) (e : W9CIcuExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .temporalState _ =>
    cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState" ||
    cls == "com/alexvanyo/composelife/model/GameOfLifeState"
  | .emptyCoroutineContext => cls == "kotlin/coroutines/CoroutineContext"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .mutableBoolState _ =>
    cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .historyState | .navTransitionStateHolder | .derivedVpState _ _ _ | .vpStateHolder _ _ _ =>
    cls == "androidx/compose/runtime/State"
  | .navHistory => cls == "androidx/navigationevent/NavigationEventHistory"
  | .navInfo k =>
    if cls == "androidx/navigationevent/NavigationEventInfo" then true
    else match k with
      | .infoCard => cls == "com/alexvanyo/composelife/ui/app/InfoCardNavigationEventInfo"
      | .actionCard => cls == "com/alexvanyo/composelife/ui/app/ActionCardNavigationEventInfo"
      | .none => false
  | .navTransitionState tr =>
    if cls == "androidx/navigationevent/NavigationEventTransitionState" then true
    else match tr with
      | .idle => cls == "androidx/navigationevent/NavigationEventTransitionState$Idle"
      | .inProgress _ => cls == "androidx/navigationevent/NavigationEventTransitionState$InProgress"
  | .targetInProgress _ _ _ => cls == "com/alexvanyo/composelife/ui/util/TargetState"
  | .vpConfigVal _ _ _ => cls == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig"
  | .saveableInitLam _ | .backCompletedLam _ _ _ _ | .derivedVpLam _ _ _ =>
    cls == "kotlin/jvm/functions/Function0"
  | .setTrackingLam _ | .setImmersiveLam _ | .setFullSpaceLam _ =>
    cls == "kotlin/jvm/functions/Function1"
  | _ => false

private def w9cIcuExtCheckCast (cls : String) (e : W9CIcuExt) : Option W9CIcuVal :=
  if w9cIcuExtInstanceOf cls e then some (.ext e) else none

private def w9cExtractTargetState (jh : Jvm.JvmHeap W9CIcuExt) : W9CIcuVal → Option W9CBoolTargetState
  | .ext (.targetInProgress cur prov prog) => some (.inProgress cur prov prog)
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "current" with
    | some (.boxedBool b) => some (.single b)
    | _ => none
  | _ => none

/-- Level-0 hooks for `InteractiveCellUniverseStateKt` helper/state methods. -/
private def w9cIcuHooks0 : Jvm.JvmHooks W9CIcuExt W9CIcuHeap where
  beqRefExt := w9cIcuBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9cIcuIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9cIcuExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9cIcuExtCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
    | "androidx/compose/runtime/Composer" => if field == "Companion" then some (.ext .composer) else none
    | "kotlin/coroutines/EmptyCoroutineContext" =>
      if field == "INSTANCE" then some (.ext .emptyCoroutineContext) else none
    | "kotlin/uuid/Uuid" => if field == "Companion" then some (.ext .uuidCompanion) else none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
      if field == "INSTANCE" then some (.ext .noSelection) else none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      if field == "$stable" then some (.i32 0) else none
    | "com/alexvanyo/composelife/model/CellStateParser" =>
      if field == "$stable" then some (.i32 0) else none
    | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" =>
      if field == "INSTANCE" then some (.ext .navDispatcherOwner) else none
    | "androidx/navigationevent/NavigationEventTransitionState$Idle" =>
      if field == "INSTANCE" then some (.ext (.navTransitionState .idle)) else none
    | "com/alexvanyo/composelife/ui/app/InfoCardNavigationEventInfo" =>
      if field == "INSTANCE" then some (.ext (.navInfo .infoCard)) else none
    | "com/alexvanyo/composelife/ui/app/ActionCardNavigationEventInfo" =>
      if field == "INSTANCE" then some (.ext (.navInfo .actionCard)) else none
    | "com/alexvanyo/composelife/ui/util/TargetState$InProgress" =>
      if field == "Companion" then some (.ext .targetInProgressCompanion) else none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method, st.stack with
      | "<init>", v :: vId :: sId :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "sessionId" sId
        let h2 := h1.writeField addr "valueId" vId
        let h3 := h2.writeField addr "value" v
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
      match method, st.stack with
      | "<init>", cur :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "current" cur
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking" =>
      match method, st.stack with
      | "<init>", _marker :: _mask :: syncList :: _animSpec :: trackingVp :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "trackingCellWindowViewportState" trackingVp
        let h2 := h1.writeField addr "syncableMutableCellWindowViewportStates" syncList
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable" =>
      match method, st.stack with
      | "<init>", _marker :: _mask :: _syncList :: mutableVp :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "mutableCellWindowViewportState" mutableVp
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1" =>
      match method, st.stack with
      | "<init>", mv :: p :: rw :: sc :: tg :: sh :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "$selectionStateHolder" sh
        let h2 := h1.writeField addr "$temporalGameOfLifeState" tg
        let h3 := h2.writeField addr "$coroutineScope" sc
        let h4 := h3.writeField addr "$clipboardReaderWriter" rw
        let h5 := h4.writeField addr "$cellStateParser" p
        let h6 := h5.writeField addr "$mutableCellWindowViewportState" mv
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h6 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$infoCardState$1$1" =>
      match method, st.stack with
      | "<init>", s2 :: s1 :: s0 :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "$isInfoCardExpandedState" s0
        let h2 := h1.writeField addr "$isActionCardExpandedState" s1
        let h3 := h2.writeField addr "$isActionCardTopCard$delegate" s2
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$actionCardState$4$1" =>
      match method, st.stack with
      | "<init>", s2 :: s1 :: s0 :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "$isActionCardExpandedState" s0
        let h2 := h1.writeField addr "$isInfoCardExpandedState" s1
        let h3 := h2.writeField addr "$isActionCardTopCard$delegate" s2
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1" =>
      match method, st.stack with
      | "<init>", topSt :: vpSt :: sh :: ed :: ac :: ic :: tv :: mv :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "mutableCellWindowViewportState" mv
        let h2 := h1.writeField addr "trackingCellWindowViewportState" tv
        let h3 := h2.writeField addr "infoCardState" ic
        let h4 := h3.writeField addr "actionCardState" ac
        let h5 := h4.writeField addr "editingState" ed
        let h6 := h5.writeField addr "$selectionStateHolder" sh
        let h7 := h6.writeField addr "$viewportInteractionConfig$delegate" vpSt
        let h8 := h7.writeField addr "$isActionCardTopCard$delegate" topSt
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h8 })
      | _, _ => .inr none
    | "java/lang/IllegalArgumentException" =>
      match method, st.stack with
      | "<init>", .str msg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/lang/IllegalStateException" =>
      match method, st.stack with
      | "<init>", .str msg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "kotlin/KotlinNothingValueException" =>
      match method, st.stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
    | "java/lang/Object" =>
      match method, st.stack with
      | "toString", .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "kotlin/uuid/Uuid$Companion" =>
      match method, st.stack with
      | "random", .ext .uuidCompanion :: rest =>
        let n := st.heap.nextUuid
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid n) :: rest,
                             heap := { st.heap with nextUuid := n + 1 } })
      | _, _ => .inr none
    | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" =>
      match method, st.stack with
      | "getCurrent", .i32 _ :: .ext .composer :: .ext .navDispatcherOwner :: rest =>
        let ret := if st.heap.hasNavDispatcherOwner then .ext .navDispatcherOwner else .null
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _ => .inr none
    | "androidx/navigationevent/NavigationEventDispatcher" =>
      match method, st.stack with
      | "getHistory", .ext .navDispatcher :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navStateFlow true) :: rest })
      | "getTransitionState", .ext .navDispatcher :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navStateFlow false) :: rest })
      | _, _ => .inr none
    | "androidx/navigationevent/NavigationEventHistory" =>
      match method, st.stack with
      | "getMergedHistory", .ext .navHistory :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .navHistoryList :: rest })
      | "getCurrentIndex", .ext .navHistory :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _, _ => .inr none
    | "androidx/navigationevent/NavigationEventTransitionState$InProgress" =>
      match method, st.stack with
      | "getLatestEvent", .ext (.navTransitionState (.inProgress prog)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navEvent prog) :: rest })
      | _, _ => .inr none
    | "androidx/navigationevent/NavigationEvent" =>
      match method, st.stack with
      | "getProgress", .ext (.navEvent prog) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 prog :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/TargetState$InProgress$Companion" =>
      match method, st.stack with
      | "invoke", .f32 prog :: .boxedBool prov :: .boxedBool cur :: .ext .targetInProgressCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.targetInProgress cur prov prog) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.mutableBoolState sId) :: rest =>
        match w9cReadBoolSlot st.heap.boolSlots sId with
        | some b => .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
        | none => .inr none
      | "getValue", .ext .historyState :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .navHistory :: rest })
      | "getValue", .ext .navTransitionStateHolder :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navTransitionState st.heap.navTransition) :: rest })
      | "getValue", .ext (.vpStateHolder isT tId mId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.vpConfigVal isT tId mId) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "getValue", .ext (.mutableBoolState sId) :: rest =>
        match w9cReadBoolSlot st.heap.boolSlots sId with
        | some b => .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
        | none => .inr none
      | "setValue", .boxedBool b :: .ext (.mutableBoolState sId) :: rest =>
        let hp' := { st.heap with boolSlots := w9cWriteBoolSlot st.heap.boolSlots sId b }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _val :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "changed", _val :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | "changedInstance", _val :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | "startReplaceGroup", .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/navigationevent/NavigationEventDispatcherOwner" =>
      match method, st.stack with
      | "getNavigationEventDispatcher", .ext .navDispatcherOwner :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .navDispatcher :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/FullscreenModeManager" =>
      match method, st.stack with
      | "isFullscreen", .ext (.fullscreenManager _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isFullscreen then 1 else 0) :: rest })
      | "isImmersive", .ext (.fullscreenManager _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isImmersive then 1 else 0) :: rest })
      | "requestEnterFullscreenMode", .ext (.fullscreenManager fId) :: rest =>
        let hp' := { st.heap with fullscreenRequests := st.heap.fullscreenRequests ++ [(fId, true)] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred true) :: rest, heap := hp' })
      | "requestExitFullscreenMode", .ext (.fullscreenManager fId) :: rest =>
        let hp' := { st.heap with fullscreenRequests := st.heap.fullscreenRequests ++ [(fId, false)] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred false) :: rest, heap := hp' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/mobile/SpatialController" =>
      match method, st.stack with
      | "getHasXrSpatialFeature", .ext (.spatialController _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.hasXrSpatialFeature then 1 else 0) :: rest })
      | "isFullSpaceMode", .ext (.spatialController _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isFullSpaceMode then 1 else 0) :: rest })
      | "setFullSpaceMode", .i32 v :: .ext (.spatialController sId) :: rest =>
        let hp' := { st.heap with fullSpaceUpdates := st.heap.fullSpaceUpdates ++ [(sId, v != 0)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, st.stack with
        | "mutableStateOf$default", _marker :: _mask :: _policy :: .boxedBool b :: rest =>
          let sId := st.heap.nextSlotId
          let hp' := { st.heap with
            boolSlots := w9cWriteBoolSlot st.heap.boolSlots sId b
            nextSlotId := sId + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableBoolState sId) :: rest, heap := hp' })
        | "collectAsState", _def :: _ch :: .ext .composer :: _pol :: _ctx :: .ext (.navStateFlow isHist) :: rest =>
          let ret := if isHist then .ext .historyState else .ext .navTransitionStateHolder
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | "derivedStateOf", .ext (.derivedVpLam tId mId slotId) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.derivedVpState tId mId slotId) :: rest })
        | _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, st.stack with
        | "listOf", .ext elem :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonList elem) :: rest })
        | "getOrNull", .i32 _ :: .ext .navHistoryList :: rest =>
          let ret :=
            match st.heap.currentNavInfo with
            | .none => .null
            | k => .ext (.navInfo k)
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateKt" =>
        match method, st.stack with
        | "rememberMutableCellWindowViewportState-N6fFfp4",
            _def :: _ch :: .ext .composer :: _scaleRange :: _scale :: _offset :: rest =>
          let hp' := { st.heap with allocatedDefaultViewport := true }
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.mutableViewport st.heap.defaultMutableVpId) :: rest,
                               heap := hp' })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt" =>
        match method, st.stack with
        | "rememberTrackingCellWindowViewportState",
            _def :: _ch :: .ext .composer :: _scale :: _pad :: _gols :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.trackingViewport st.heap.trackingVpId) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionStateKt" =>
        match method, st.stack with
        | "rememberMutableSelectionStateHolder", _ch :: .ext .composer :: _sv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.selectionHolder 1) :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/EffectsKt" =>
        match method, st.stack with
        | "createCompositionCoroutineScope", .ext .composer :: _ctx :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope 1) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt" =>
        match method, st.stack with
        | "rememberSpatialController", _ch :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.spatialController 1) :: rest })
        | _, _ => .inr none
      | "androidx/navigationevent/compose/RememberNavigationEventStateKt" =>
        match method, st.stack with
        | "rememberNavigationEventState", _def :: _ch :: .ext .composer :: _fwd :: _back :: .ext (.navInfo k) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventState k) :: rest })
        | _, _ => .inr none
      | "androidx/navigationevent/compose/NavigationEventHandlerKt" =>
        match method, st.stack with
        | "NavigationBackHandler",
            _def :: _ch :: .ext .composer :: _onBackComp :: _onBackCanc :: .i32 enabled :: .ext (.navEventState k) :: rest =>
          let call : W9CBackHandlerCall := { infoKind := k, isBackEnabled := enabled != 0 }
          let hp' := { st.heap with backHandlers := st.heap.backHandlers ++ [call] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt" =>
        match method, st.stack with
        | "rememberCellUniverseInfoCardState", _ch :: .ext .composer :: targetVal :: _setExp :: rest =>
          match w9cExtractTargetState st.jvmHeap targetVal with
          | some ts =>
            let hp' := { st.heap with infoCardTargets := st.heap.infoCardTargets ++ [ts] }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.infoCardState 1) :: rest, heap := hp' })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt" =>
        match method, st.stack with
        | "rememberCellUniverseActionCardState",
            _ch1 :: _ch0 :: .ext .composer :: _ed :: _tg :: targetVal :: _setExp :: .i32 isExp ::
            _setFs :: .i32 isFs :: .i32 showFs :: _setImm :: .i32 isImm :: .i32 showImm ::
            _setTrack :: .i32 isTrack :: .i32 enableBack :: rest =>
          match w9cExtractTargetState st.jvmHeap targetVal with
          | some ts =>
            let call : W9CActionCardCall :=
              { enableBackHandler := enableBack != 0,
                isViewportTracking := isTrack != 0,
                showImmersiveModeControl := showImm != 0,
                isImmersiveMode := isImm != 0,
                showFullSpaceModeControl := showFs != 0,
                isFullSpaceMode := isFs != 0,
                isExpanded := isExp != 0,
                expandedTargetState := ts }
            let hp' := { st.heap with actionCardCalls := st.heap.actionCardCalls ++ [call] }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardState 1) :: rest, heap := hp' })
          | none => .inr none
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | [] =>
        let idx := st.heap.saveableLamCount
        let hp' := { st.heap with saveableLamCount := idx + 1 }
        .inl (some { st with pc := st.pc + 1, stack := [.ext (.saveableInitLam idx)], heap := hp' })
      | .ext (.mutableBoolState sId) :: .ext (.mutableViewport mId) :: .ext (.trackingViewport tId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.derivedVpLam tId mId sId) :: rest })
      | .ext (.mutableBoolState s2) :: .ext (.mutableBoolState s1) :: .ext (.mutableBoolState s0) :: rest =>
        let isAction := st.heap.backLamCount != 0
        let hp' := { st.heap with backLamCount := st.heap.backLamCount + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.backCompletedLam isAction s0 s1 s2) :: rest, heap := hp' })
      | .ext (.mutableBoolState sId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setTrackingLam sId) :: rest })
      | .ext (.fullscreenManager fId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setImmersiveLam fId) :: rest })
      | .ext (.spatialController sId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setFullSpaceLam sId) :: rest })
      | _ => .inr none
    else .inr none

/-- Level-1 hooks: dispatches leaf static helpers in `InteractiveCellUniverseStateKt` (`lambda$1`, `lambda$2`,
    `lambda$4`, `lambda$5`, `lambda$8`, `lambda$18`, and `rememberSaveable` calling `lambda$0$0`/`3$0`/`6$0`/`7$0`)
    directly to their real lifted bytecode programs. -/
private def w9cIcuHooks1 : Jvm.JvmHooks W9CIcuExt W9CIcuHeap :=
  { w9cIcuHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt" =>
        match method, st.stack with
        | "rememberInteractiveCellUniverseStateInternal$lambda$1", ms :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks0 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_1_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_1_prog
              (w9cIcuInitState [(0, ms)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal$lambda$2", v :: ms :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks0 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_2_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_2_prog
              (w9cIcuInitState [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal$lambda$4", ms :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks0 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_4_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_4_prog
              (w9cIcuInitState [(0, ms)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal$lambda$5", v :: ms :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks0 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_5_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_5_prog
              (w9cIcuInitState [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal$lambda$8", hs :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks0 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_8_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_8_prog
              (w9cIcuInitState [(0, hs)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal$lambda$18", vs :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks0 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_18_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_18_prog
              (w9cIcuInitState [(0, vs)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/runtime/saveable/RememberSaveableKt" =>
        match method, st.stack with
        | "rememberSaveable", _ch :: .ext .composer :: .ext (.saveableInitLam idx) :: _arr :: rest =>
          if st.heap.useRealSaveableInits then
            let initProg :=
              match idx with
              | 0 => InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_0_0_prog
              | 1 => InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_3_0_prog
              | 2 => InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_6_0_prog
              | _ => InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_7_0_prog
            match Jvm.runJvmResFast w9cIcuHooks0 20 initProg 0 initProg (w9cIcuInitState [] st.heap st.jvmHeap) with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          else
            let sId := st.heap.nextSlotId
            let savedVal := st.heap.savedBools.getD idx false
            let hp' := { st.heap with
              boolSlots := w9cWriteBoolSlot st.heap.boolSlots sId savedVal
              nextSlotId := sId + 1 }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableBoolState sId) :: rest, heap := hp' })
        | _, _ => .inr none
      | _ => w9cIcuHooks0.stepInvokeStatic st cls method desc }

/-- Level-2 hooks: dispatches `setIsInfoCardExpanded`, `setIsActionCardExpanded`, and
    `rememberInteractiveCellUniverseStateInternal` directly to their real lifted bytecode programs. -/
private def w9cIcuHooks2 : Jvm.JvmHooks W9CIcuExt W9CIcuHeap :=
  { w9cIcuHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt" =>
        match method, st.stack with
        | "rememberInteractiveCellUniverseStateInternal$setIsInfoCardExpanded", v :: s2 :: s1 :: s0 :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks1 30
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_setIsInfoCardExpanded_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_setIsInfoCardExpanded_prog
              (w9cIcuInitState [(0, s0), (1, s1), (2, s2), (3, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal$setIsActionCardExpanded", v :: s2 :: s1 :: s0 :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks1 30
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_setIsActionCardExpanded_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_setIsActionCardExpanded_prog
              (w9cIcuInitState [(0, s0), (1, s1), (2, s2), (3, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "rememberInteractiveCellUniverseStateInternal",
            defMask :: ch :: comp :: mv :: tg :: fm :: rw :: p :: rest =>
          match Jvm.runJvmResFast w9cIcuHooks1 1500
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog 0
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
              (w9cIcuInitState
                [(0, p), (1, rw), (2, fm), (3, tg), (4, mv), (5, comp), (6, ch), (7, defMask)]
                st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => w9cIcuHooks1.stepInvokeStatic st cls method desc
      | _ => w9cIcuHooks1.stepInvokeStatic st cls method desc }

private def w9cClassNameOf? {Ext : Type} (jh : Jvm.JvmHeap Ext) : Jvm.JvmVal Ext → Option String
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance cls _) => some cls
    | _ => none
  | _ => none

/-- Encode `InteractiveCardsState` into the 3 backing `MutableState<Boolean>` slots
    (slot 1 = `isActionCardTopCard`, slot 2 = `isInfoCardExpanded`, slot 3 = `isActionCardExpanded`). -/
private def w9cCardBoolSlots (c : InteractiveCardsState) : List (Nat × Bool) :=
  [(1, c.isActionCardTopCard), (2, c.isInfoCardExpanded), (3, c.isActionCardExpanded)]

/-- Methods 3–6 (`lambda$1`, `lambda$2`, `lambda$4`, `lambda$5`):
    `MutableState<Boolean>` property getter/setter delegates for `isViewportTracking` and `isActionCardTopCard`. -/
theorem interactiveCellUniverseStateKt_boolDelegates_equiv (b0 b1 : Bool) :
    let hp0 : W9CIcuHeap := { boolSlots := [(0, b0), (1, b0)] }
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_1_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 0))] hp0) =
          some (.i32 (if b0 then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_2_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 0)), (1, .i32 (if b1 then 1 else 0))] hp0) =
          some (.unit, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some b1) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_4_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 1))] hp0) =
          some (.i32 (if b0 then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_5_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 1)), (1, .i32 (if b1 then 1 else 0))] hp0) =
          some (.unit, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some b1) := by
  cases b0 <;> cases b1 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Methods 9–10 (`lambda$8`, `lambda$18`):
    `State.getValue()` unwrappers for `navigationEventHistory` and `viewportInteractionConfig`. -/
theorem interactiveCellUniverseStateKt_stateDelegates_equiv (isT : Bool) (tId mId : Nat) :
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_8_prog
        (w9cIcuInitState [(0, .ext .historyState)]) = some (.ext .navHistory, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_18_prog
        (w9cIcuInitState [(0, .ext (.vpStateHolder isT tId mId))]) =
          some (.ext (.vpConfigVal isT tId mId), endSt)) := by
  cases isT <;> refine ⟨?_, ?_⟩ <;> jvm_prove

/-- Methods 11–14 (`lambda$0$0`, `lambda$3$0`, `lambda$6$0`, `lambda$7$0`):
    `rememberSaveable` initializers produce the exact default values
    (`isViewportTracking = false`, `isActionCardTopCard = true`, `isInfoCardExpanded = false`,
    `isActionCardExpanded = false`), matching `InteractiveUniverseModel.initialCardsState`. -/
theorem interactiveCellUniverseStateKt_saveableInitializers_equiv :
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_0_0_prog
        (w9cIcuInitState []) = some (.ext (.mutableBoolState 0), endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some false) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_3_0_prog
        (w9cIcuInitState []) = some (.ext (.mutableBoolState 0), endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some initialCardsState.isActionCardTopCard) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_6_0_prog
        (w9cIcuInitState []) = some (.ext (.mutableBoolState 0), endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some initialCardsState.isInfoCardExpanded) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_7_0_prog
        (w9cIcuInitState []) = some (.ext (.mutableBoolState 0), endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some initialCardsState.isActionCardExpanded) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Method 7 & Behavioral Theorem (**Info Card Mutual Exclusion & Top-Card Coordination**):
    `rememberInteractiveCellUniverseStateInternal$setIsInfoCardExpanded` updates the 3 `MutableState<Boolean>`
    backing cells identically to `InteractiveUniverseModel.setIsInfoCardExpanded` (chaining through real lifted
    `lambda$5`), and preserves `CardsValid` (if `value = true`, forces `isActionCardExpanded := false` and
    `isActionCardTopCard := false`; if `value = false`, leaves action card and top-card untouched). -/
theorem interactiveCellUniverseStateKt_setIsInfoCardExpanded_equiv_and_invariant
    (c : InteractiveCardsState) (value : Bool) (hValid : CardsValid c) :
    let hp0 : W9CIcuHeap := { boolSlots := w9cCardBoolSlots c }
    let c' := setIsInfoCardExpanded c value
    let st0 := w9cIcuInitState
      [(0, .ext (.mutableBoolState 2)), (1, .ext (.mutableBoolState 3)),
       (2, .ext (.mutableBoolState 1)), (3, .i32 (if value then 1 else 0))] hp0
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 30
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_setIsInfoCardExpanded_prog st0 =
          some (.unit, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some c'.isInfoCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some c'.isActionCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some c'.isActionCardTopCard) ∧
    CardsValid c' := by
  rcases c with ⟨info, act, top, tab⟩
  rcases hValid with ⟨hM, hI, hA⟩
  refine ⟨?_, ?_⟩
  · cases info <;> cases act <;> cases top <;> cases value <;> jvm_prove
  · cases info <;> cases act <;> cases top <;> cases value <;>
      exact ⟨by simp_all [setIsInfoCardExpanded],
             by simp_all [setIsInfoCardExpanded],
             by simp_all [setIsInfoCardExpanded]⟩

/-- Method 8 & Behavioral Theorem (**Action Card Mutual Exclusion & Top-Card Coordination**):
    `rememberInteractiveCellUniverseStateInternal$setIsActionCardExpanded` updates the 3 `MutableState<Boolean>`
    backing cells identically to `InteractiveUniverseModel.setIsActionCardExpanded` (chaining through real lifted
    `lambda$5`), and preserves `CardsValid` (if `value = true`, forces `isInfoCardExpanded := false` and
    `isActionCardTopCard := true`; if `value = false`, leaves info card and top-card untouched). -/
theorem interactiveCellUniverseStateKt_setIsActionCardExpanded_equiv_and_invariant
    (c : InteractiveCardsState) (value : Bool) (hValid : CardsValid c) :
    let hp0 : W9CIcuHeap := { boolSlots := w9cCardBoolSlots c }
    let c' := setIsActionCardExpanded c value
    let st0 := w9cIcuInitState
      [(0, .ext (.mutableBoolState 3)), (1, .ext (.mutableBoolState 2)),
       (2, .ext (.mutableBoolState 1)), (3, .i32 (if value then 1 else 0))] hp0
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 30
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_setIsActionCardExpanded_prog st0 =
          some (.unit, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some c'.isInfoCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some c'.isActionCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some c'.isActionCardTopCard) ∧
    CardsValid c' := by
  rcases c with ⟨info, act, top, tab⟩
  rcases hValid with ⟨hM, hI, hA⟩
  refine ⟨?_, ?_⟩
  · cases info <;> cases act <;> cases top <;> cases value <;> jvm_prove
  · cases info <;> cases act <;> cases top <;> cases value <;>
      exact ⟨by simp_all [setIsActionCardExpanded],
             by simp_all [setIsActionCardExpanded],
             by simp_all [setIsActionCardExpanded]⟩

/-- Methods 15–16 (`lambda$9$0`, `lambda$10$0`):
    `onBackCompleted` callbacks for info card and action card collapse their respective card via real lifted
    `setIsInfoCardExpanded(..., false)` / `setIsActionCardExpanded(..., false)` and return `Unit.INSTANCE`. -/
theorem interactiveCellUniverseStateKt_backCompletedLambdas_equiv (c : InteractiveCardsState) :
    let hp0 : W9CIcuHeap := { boolSlots := w9cCardBoolSlots c }
    let cInfo := setIsInfoCardExpanded c false
    let cAct := setIsActionCardExpanded c false
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_9_0_prog
        (w9cIcuInitState
          [(0, .ext (.mutableBoolState 2)), (1, .ext (.mutableBoolState 3)),
           (2, .ext (.mutableBoolState 1))] hp0) = some (.ext .unitObj, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some cInfo.isInfoCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some cInfo.isActionCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some cInfo.isActionCardTopCard) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_10_0_prog
        (w9cIcuInitState
          [(0, .ext (.mutableBoolState 3)), (1, .ext (.mutableBoolState 2)),
           (2, .ext (.mutableBoolState 1))] hp0) = some (.ext .unitObj, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some cAct.isInfoCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some cAct.isActionCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some cAct.isActionCardTopCard) := by
  rcases c with ⟨info, act, top, tab⟩
  cases info <;> cases act <;> cases top <;> refine ⟨?_, ?_⟩ <;> jvm_prove

/-- Methods 17–19 (`lambda$13$0`, `lambda$14$0`, `lambda$15$0`):
    - `lambda$13$0`: updates `isViewportTracking` via real lifted `lambda$2`;
    - `lambda$14$0`: calls `requestEnterFullscreenMode()` when `true`, `requestExitFullscreenMode()` when `false`;
    - `lambda$15$0`: forwards `setFullSpaceMode(v)` to `spatialController`. -/
theorem interactiveCellUniverseStateKt_actionCardCallbackLambdas_equiv
    (fId sId : Nat) (b0 b1 : Bool) :
    let hp0 : W9CIcuHeap := { boolSlots := [(0, b0)] }
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_13_0_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 0)), (1, .i32 (if b1 then 1 else 0))] hp0) =
          some (.ext .unitObj, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some b1) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_14_0_prog
        (w9cIcuInitState [(0, .ext (.fullscreenManager fId)), (1, .i32 (if b1 then 1 else 0))] hp0) =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.fullscreenRequests = [(fId, b1)]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_15_0_prog
        (w9cIcuInitState [(0, .ext (.spatialController sId)), (1, .i32 (if b1 then 1 else 0))] hp0) =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.fullSpaceUpdates = [(sId, b1)]) := by
  cases b0 <;> cases b1 <;> refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-- Method 20 & Behavioral Theorem (**ViewportInteractionConfig Derivation**):
    `rememberInteractiveCellUniverseStateInternal$lambda$17$0` reads `isViewportTracking` via real lifted
    `lambda$1` and constructs:
    - `ViewportInteractionConfig.Tracking(trackingState, listOf(mutableState))` when `isViewportTracking = true`;
    - `ViewportInteractionConfig.Navigable(mutableState)` when `isViewportTracking = false`. -/
theorem interactiveCellUniverseStateKt_viewportDerivationLambda_equiv
    (tId mId : Nat) (isTracking : Bool) :
    let hp0 : W9CIcuHeap := { boolSlots := [(0, isTracking)] }
    let st0 := w9cIcuInitState
      [(0, .ext (.trackingViewport tId)), (1, .ext (.mutableViewport mId)),
       (2, .ext (.mutableBoolState 0))] hp0
    ∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 35
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_17_0_prog st0 =
          some (.heapRef 0, endSt) ∧
      (if isTracking then
        w9cClassNameOf? endSt.jvmHeap (.heapRef 0) = some w9cClsVpTracking ∧
        endSt.jvmHeap.readField? (.heapRef 0) "trackingCellWindowViewportState" = some (.ext (.trackingViewport tId)) ∧
        endSt.jvmHeap.readField? (.heapRef 0) "syncableMutableCellWindowViewportStates" =
          some (.ext (.singletonList (.mutableViewport mId)))
      else
        w9cClassNameOf? endSt.jvmHeap (.heapRef 0) = some w9cClsVpNavigable ∧
        endSt.jvmHeap.readField? (.heapRef 0) "mutableCellWindowViewportState" = some (.ext (.mutableViewport mId))) := by
  cases isTracking <;> jvm_prove

/-- Methods 21–24 (All 4 `access$rememberInteractiveCellUniverseStateInternal$...` synthetic accessors):
    delegate directly to real lifted `setIsInfoCardExpanded`, `setIsActionCardExpanded`, `lambda$4`,
    and `lambda$18` (clearing all 4 `InteractiveCellUniverseStateKt` hooks in `hooked-methods.txt`). -/
theorem interactiveCellUniverseStateKt_syntheticAccessors_equiv
    (c : InteractiveCardsState) (value isT : Bool) (tId mId : Nat) :
    let hp0 : W9CIcuHeap := { boolSlots := w9cCardBoolSlots c }
    let cInfo := setIsInfoCardExpanded c value
    let cAct := setIsActionCardExpanded c value
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks2 20
        InteractiveCellUniverseStateKt_access_rememberInteractiveCellUniverseStateInternal_setIsInfoCardExpanded_prog
        (w9cIcuInitState
          [(0, .ext (.mutableBoolState 2)), (1, .ext (.mutableBoolState 3)),
           (2, .ext (.mutableBoolState 1)), (3, .i32 (if value then 1 else 0))] hp0) =
          some (.unit, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some cInfo.isInfoCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some cInfo.isActionCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some cInfo.isActionCardTopCard) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks2 20
        InteractiveCellUniverseStateKt_access_rememberInteractiveCellUniverseStateInternal_setIsActionCardExpanded_prog
        (w9cIcuInitState
          [(0, .ext (.mutableBoolState 3)), (1, .ext (.mutableBoolState 2)),
           (2, .ext (.mutableBoolState 1)), (3, .i32 (if value then 1 else 0))] hp0) =
          some (.unit, endSt) ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some cAct.isInfoCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some cAct.isActionCardExpanded ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some cAct.isActionCardTopCard) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 15
        InteractiveCellUniverseStateKt_access_rememberInteractiveCellUniverseStateInternal_lambda_4_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 1))] hp0) =
          some (.i32 (if c.isActionCardTopCard then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 15
        InteractiveCellUniverseStateKt_access_rememberInteractiveCellUniverseStateInternal_lambda_18_prog
        (w9cIcuInitState [(0, .ext (.vpStateHolder isT tId mId))] hp0) =
          some (.ext (.vpConfigVal isT tId mId), endSt)) := by
  rcases c with ⟨info, act, top, tab⟩
  cases info <;> cases act <;> cases top <;> cases value <;> cases isT <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Method 2 (`rememberInteractiveCellUniverseStateInternal` — Initial Composition & Viewport Derivation Wiring):
    executes the full 1,277-instruction Composable with real lifted `rememberSaveable` initializers
    (`lambda$0$0`, `lambda$3$0`, `lambda$6$0`, `lambda$7$0`) for both explicit viewport (`default = 0`)
    and default viewport (`default = 16`), verifying:
    - `boolSlots` initialized to `isViewportTracking = false`, `isActionCardTopCard = true`,
      `isInfoCardExpanded = false`, `isActionCardExpanded = false`;
    - `NavigationBackHandler` registered for both `InfoCardNavigationEventInfo` and `ActionCardNavigationEventInfo`
      with `isBackEnabled = false`;
    - `rememberCellUniverseInfoCardState` receives `TargetState.Single(false)`;
    - the returned `$3$1` object wires `$viewportInteractionConfig$delegate = derivedVpState(trackingId, vpId, 0)`
      and `$isActionCardTopCard$delegate = mutableBoolState 1`. -/
theorem interactiveCellUniverseStateKt_rememberInternal_initialComposition_equiv
    (pId rwId fmId tgId mvId : Nat) (useDefaultVp : Bool) :
    let defMask : UInt32 := if useDefaultVp then 16 else 0
    let mvArg : W9CIcuVal := if useDefaultVp then .null else .ext (.mutableViewport mvId)
    let expectedVpId : Nat := if useDefaultVp then 99 else mvId
    let hp0 : W9CIcuHeap :=
      { useRealSaveableInits := true,
        defaultMutableVpId := 99,
        trackingVpId := 77 }
    let st0 := w9cIcuInitState
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, mvArg), (5, .ext .composer), (6, .i32 0), (7, .i32 defMask)] hp0
    ∃ retRef endSt,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog st0 =
          some (retRef, endSt) ∧
      w9cClassNameOf? endSt.jvmHeap retRef = some w9cClsIcu31 ∧
      endSt.heap.allocatedDefaultViewport = useDefaultVp ∧
      w9cReadBoolSlot endSt.heap.boolSlots 0 = some false ∧
      w9cReadBoolSlot endSt.heap.boolSlots 1 = some true ∧
      w9cReadBoolSlot endSt.heap.boolSlots 2 = some false ∧
      w9cReadBoolSlot endSt.heap.boolSlots 3 = some false ∧
      endSt.heap.backHandlers =
        [{ infoKind := .infoCard, isBackEnabled := false },
         { infoKind := .actionCard, isBackEnabled := false }] ∧
      endSt.heap.infoCardTargets = [.single false] ∧
      endSt.heap.actionCardCalls =
        [{ enableBackHandler := true,
           isViewportTracking := false,
           showImmersiveModeControl := true,
           isImmersiveMode := false,
           showFullSpaceModeControl := false,
           isFullSpaceMode := false,
           isExpanded := false,
           expandedTargetState := .single false }] ∧
      endSt.jvmHeap.readField? retRef "mutableCellWindowViewportState" = some (.ext (.mutableViewport expectedVpId)) ∧
      endSt.jvmHeap.readField? retRef "trackingCellWindowViewportState" = some (.ext (.trackingViewport 77)) ∧
      endSt.jvmHeap.readField? retRef "$viewportInteractionConfig$delegate" =
        some (.ext (.derivedVpState 77 expectedVpId 0)) ∧
      endSt.jvmHeap.readField? retRef "$isActionCardTopCard$delegate" = some (.ext (.mutableBoolState 1)) := by
  cases useDefaultVp <;> exact ⟨.heapRef 10, by jvm_prove⟩

/-- Method 2 (`rememberInteractiveCellUniverseStateInternal` — XR Spatial & Immersive/Fullscreen Control Flags):
    verifies that `rememberCellUniverseActionCardState` receives exact spatial/immersive flags:
    - `showImmersiveModeControl = !hasXrSpatialFeature`,
    - `showFullSpaceModeControl = hasXrSpatialFeature`,
    - `isFullSpaceMode = spatialController.isFullSpaceMode`,
    - `isImmersiveMode = fullscreenModeManager.isFullscreen || fullscreenModeManager.isImmersive`. -/
theorem interactiveCellUniverseStateKt_rememberInternal_spatialFlags_equiv
    (pId rwId fmId tgId mvId : Nat) (hasXr isFs : Bool) :
    let hp0 : W9CIcuHeap :=
      { useRealSaveableInits := true,
        hasXrSpatialFeature := hasXr,
        isFullSpaceMode := isFs,
        defaultMutableVpId := 99,
        trackingVpId := 77 }
    let st0 := w9cIcuInitState
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, .ext (.mutableViewport mvId)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog st0 =
          some (.heapRef 10, endSt) ∧
      endSt.heap.actionCardCalls =
        [{ enableBackHandler := true,
           isViewportTracking := false,
           showImmersiveModeControl := !hasXr,
           isImmersiveMode := false,
           showFullSpaceModeControl := hasXr,
           isFullSpaceMode := isFs,
           isExpanded := false,
           expandedTargetState := .single false }] := by
  cases hasXr <;> cases isFs <;> jvm_prove

/-- Method 2 (`rememberInteractiveCellUniverseStateInternal` — Fullscreen/Immersive Disjunction):
    verifies `isImmersiveMode = fullscreenModeManager.isFullscreen || fullscreenModeManager.isImmersive`
    across all 4 Boolean combinations of `(isFullscreen, isImmersive)`. -/
theorem interactiveCellUniverseStateKt_rememberInternal_immersiveDisjunction_equiv
    (pId rwId fmId tgId mvId : Nat) (isFull isImm : Bool) :
    let hp0 : W9CIcuHeap :=
      { useRealSaveableInits := true,
        isFullscreen := isFull,
        isImmersive := isImm,
        defaultMutableVpId := 99,
        trackingVpId := 77 }
    let st0 := w9cIcuInitState
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, .ext (.mutableViewport mvId)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog st0 =
          some (.heapRef 10, endSt) ∧
      endSt.heap.actionCardCalls =
        [{ enableBackHandler := true,
           isViewportTracking := false,
           showImmersiveModeControl := true,
           isImmersiveMode := isFull || isImm,
           showFullSpaceModeControl := false,
           isFullSpaceMode := false,
           isExpanded := false,
           expandedTargetState := .single false }] := by
  cases isFull <;> cases isImm <;> jvm_prove

/-- Method 2 (`rememberInteractiveCellUniverseStateInternal` — Predictive Back & Back-Handler Enablement):
    under any saved `CardsValid` card state and navigation event transition (`Idle` or `InProgress(progress)`):
    - `NavigationBackHandler` enablements match `InteractiveUniverseModel.infoCardBackEnabled`
      (`isInfoCardExpanded && !isActionCardTopCard`) and `actionCardBackEnabled` (`isActionCardExpanded`);
    - when `currentNavInfo = .infoCard` and `isInfoCardExpanded = true` with `InProgress(progress)`,
      `rememberCellUniverseInfoCardState` receives `TargetState.InProgress(true, false, progress)` while
      `actionCardState` receives `TargetState.Single(isActionCardExpanded)`;
    - when `currentNavInfo = .actionCard` and `isActionCardExpanded = true` with `InProgress(progress)`,
      `rememberCellUniverseActionCardState` receives `TargetState.InProgress(true, false, progress)` while
      `infoCardState` receives `TargetState.Single(isInfoCardExpanded)`. -/
theorem interactiveCellUniverseStateKt_rememberInternal_predictiveBack_equiv
    (pId rwId fmId tgId mvId : Nat) (isTracking : Bool) (progress : Float32) :
    let hpInfoInProg : W9CIcuHeap :=
      { useRealSaveableInits := false,
        savedBools := [isTracking, false, true, false],
        currentNavInfo := .infoCard,
        navTransition := .inProgress progress }
    let hpActInProg : W9CIcuHeap :=
      { useRealSaveableInits := false,
        savedBools := [isTracking, true, false, true],
        currentNavInfo := .actionCard,
        navTransition := .inProgress progress }
    let baseSlots : List (Nat × W9CIcuVal) :=
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, .ext (.mutableViewport mvId)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
        (w9cIcuInitState baseSlots hpInfoInProg) = some (.heapRef 9, endSt) ∧
      endSt.heap.backHandlers =
        [{ infoKind := .infoCard, isBackEnabled := true },
         { infoKind := .actionCard, isBackEnabled := false }] ∧
      endSt.heap.infoCardTargets = [.inProgress true false progress] ∧
      endSt.heap.actionCardCalls =
        [{ enableBackHandler := false,
           isViewportTracking := isTracking,
           showImmersiveModeControl := true,
           isImmersiveMode := false,
           showFullSpaceModeControl := false,
           isFullSpaceMode := false,
           isExpanded := false,
           expandedTargetState := .single false }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
        (w9cIcuInitState baseSlots hpActInProg) = some (.heapRef 9, endSt) ∧
      endSt.heap.backHandlers =
        [{ infoKind := .infoCard, isBackEnabled := false },
         { infoKind := .actionCard, isBackEnabled := true }] ∧
      endSt.heap.infoCardTargets = [.single false] ∧
      endSt.heap.actionCardCalls =
        [{ enableBackHandler := true,
           isViewportTracking := isTracking,
           showImmersiveModeControl := true,
           isImmersiveMode := false,
           showFullSpaceModeControl := false,
           isFullSpaceMode := false,
           isExpanded := true,
           expandedTargetState := .inProgress true false progress }]) := by
  cases isTracking <;> refine ⟨?_, ?_⟩ <;> jvm_prove

/-- Method 2 (`rememberInteractiveCellUniverseStateInternal` — Defensive Precondition Checks):
    1. When `LocalNavigationEventDispatcherOwner.current == null`, throws `IllegalArgumentException("Required value was null.")`;
    2. When `InfoCardNavigationEventInfo` is `InProgress` while `isInfoCardExpanded = false`, throws `IllegalStateException("Check failed.")`;
    3. When `ActionCardNavigationEventInfo` is `InProgress` while `isActionCardExpanded = false`, throws `IllegalStateException("Check failed.")`. -/
theorem interactiveCellUniverseStateKt_rememberInternal_preconditionThrows_equiv
    (pId rwId fmId tgId mvId : Nat) (progress : Float32) :
    let baseSlots : List (Nat × W9CIcuVal) :=
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, .ext (.mutableViewport mvId)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
    let hpNullOwner : W9CIcuHeap := { hasNavDispatcherOwner := false }
    let hpBadInfo : W9CIcuHeap :=
      { useRealSaveableInits := false, savedBools := [false, false, false, false],
        currentNavInfo := .infoCard, navTransition := .inProgress progress }
    let hpBadAct : W9CIcuHeap :=
      { useRealSaveableInits := false, savedBools := [false, true, false, false],
        currentNavInfo := .actionCard, navTransition := .inProgress progress }
    (∃ exRef endSt,
      Jvm.runJvmResWithHandlers w9cIcuHooks1 [] (fun _ _ => none) 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
        (w9cIcuInitState baseSlots hpNullOwner) = some (.thrown exRef, endSt) ∧
      w9cClassNameOf? endSt.jvmHeap exRef = some "java/lang/IllegalArgumentException" ∧
      endSt.jvmHeap.readField? exRef "message" = some (.str "Required value was null.")) ∧
    (∃ exRef endSt,
      Jvm.runJvmResWithHandlers w9cIcuHooks1 [] (fun _ _ => none) 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
        (w9cIcuInitState baseSlots hpBadInfo) = some (.thrown exRef, endSt) ∧
      w9cClassNameOf? endSt.jvmHeap exRef = some "java/lang/IllegalStateException" ∧
      endSt.jvmHeap.readField? exRef "message" = some (.str "Check failed.")) ∧
    (∃ exRef endSt,
      Jvm.runJvmResWithHandlers w9cIcuHooks1 [] (fun _ _ => none) 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
        (w9cIcuInitState baseSlots hpBadAct) = some (.thrown exRef, endSt) ∧
      w9cClassNameOf? endSt.jvmHeap exRef = some "java/lang/IllegalStateException" ∧
      endSt.jvmHeap.readField? exRef "message" = some (.str "Check failed.")) := by
  refine ⟨⟨.heapRef 5, ?_⟩, ⟨.heapRef 7, ?_⟩, ⟨.heapRef 9, ?_⟩⟩ <;> jvm_prove

/-- Method 1 (`InteractiveCellUniverseStateKt.rememberInteractiveCellUniverseState`):
    public context-parameter entry point. When `default = 2`, allocates a default `MutableCellWindowViewportState`;
    when `default = 0`, forwards the explicit `mutableCellWindowViewportState`; in both cases delegates directly
    to the real lifted `rememberInteractiveCellUniverseStateInternal_prog` and returns the constructed `$3$1` state
    with the derived `ViewportInteractionConfig` wired to `isViewportTracking` (slot 0). -/
theorem interactiveCellUniverseStateKt_rememberInteractiveCellUniverseState_equiv
    (pId rwId fmId tgId mvId : Nat) (useDefaultVp : Bool) :
    let defMask : UInt32 := if useDefaultVp then 2 else 0
    let mvArg : W9CIcuVal := if useDefaultVp then .null else .ext (.mutableViewport mvId)
    let expectedVpId : Nat := if useDefaultVp then 99 else mvId
    let hp0 : W9CIcuHeap := { defaultMutableVpId := 99, trackingVpId := 77 }
    let st0 := w9cIcuInitState
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, mvArg), (5, .ext .composer), (6, .i32 0), (7, .i32 defMask)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9cIcuHooks2 100
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseState_prog st0 =
          some (.heapRef 10, endSt) ∧
      w9cClassNameOf? endSt.jvmHeap (.heapRef 10) = some w9cClsIcu31 ∧
      endSt.heap.allocatedDefaultViewport = useDefaultVp ∧
      endSt.jvmHeap.readField? (.heapRef 10) "mutableCellWindowViewportState" =
        some (.ext (.mutableViewport expectedVpId)) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "$viewportInteractionConfig$delegate" =
        some (.ext (.derivedVpState 77 expectedVpId 0)) := by
  cases useDefaultVp <;> jvm_prove

/-- **End-to-End Viewport Derivation Theorem (`rememberInteractiveCellUniverseStateInternal` + `lambda$13$0` + `lambda$17$0`)**:
    Starting from a real lifted `rememberInteractiveCellUniverseStateInternal` composition:
    1. Initially `isViewportTracking = false`, so evaluating the wired `derivedStateOf` body (`lambda$17$0`)
       produces `ViewportInteractionConfig.Navigable(mutableViewport)`;
    2. Toggling `isViewportTracking := true` via the real lifted `setIsViewportTracking` callback (`lambda$13$0`)
       and re-evaluating `lambda$17$0` produces `ViewportInteractionConfig.Tracking(trackingViewport, [mutableViewport])`. -/
theorem interactiveCellUniverseStateKt_viewportDerivation_endToEnd_equiv
    (pId rwId fmId tgId mvId : Nat) :
    let st0 := w9cIcuInitState
      [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
       (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
       (4, .ext (.mutableViewport mvId)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
      { defaultMutableVpId := 99, trackingVpId := 77 }
    ∃ stComp stNav stToggle stTrack,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog st0 =
          some (.heapRef 10, stComp) ∧
      stComp.jvmHeap.readField? (.heapRef 10) "$viewportInteractionConfig$delegate" =
        some (.ext (.derivedVpState 77 mvId 0)) ∧
      Jvm.runJvmRes w9cIcuHooks1 35
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_17_0_prog
        (w9cIcuInitState
          [(0, .ext (.trackingViewport 77)), (1, .ext (.mutableViewport mvId)),
           (2, .ext (.mutableBoolState 0))] stComp.heap) =
          some (.heapRef 0, stNav) ∧
      w9cClassNameOf? stNav.jvmHeap (.heapRef 0) = some w9cClsVpNavigable ∧
      stNav.jvmHeap.readField? (.heapRef 0) "mutableCellWindowViewportState" =
        some (.ext (.mutableViewport mvId)) ∧
      Jvm.runJvmRes w9cIcuHooks1 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_13_0_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 0)), (1, .i32 1)] stComp.heap) =
          some (.ext .unitObj, stToggle) ∧
      Jvm.runJvmRes w9cIcuHooks1 35
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_17_0_prog
        (w9cIcuInitState
          [(0, .ext (.trackingViewport 77)), (1, .ext (.mutableViewport mvId)),
           (2, .ext (.mutableBoolState 0))] stToggle.heap) =
          some (.heapRef 0, stTrack) ∧
      w9cClassNameOf? stTrack.jvmHeap (.heapRef 0) = some w9cClsVpTracking ∧
      stTrack.jvmHeap.readField? (.heapRef 0) "trackingCellWindowViewportState" =
        some (.ext (.trackingViewport 77)) ∧
      stTrack.jvmHeap.readField? (.heapRef 0) "syncableMutableCellWindowViewportStates" =
        some (.ext (.singletonList (.mutableViewport mvId))) := by
  let expectedHpComp : W9CIcuHeap :=
    { boolSlots := [(0, false), (1, true), (2, false), (3, false)],
      nextSlotId := 4, saveableLamCount := 4, backLamCount := 2,
      defaultMutableVpId := 99, trackingVpId := 77, nextUuid := 3,
      backHandlers :=
        [{ infoKind := .infoCard, isBackEnabled := false },
         { infoKind := .actionCard, isBackEnabled := false }],
      infoCardTargets := [.single false],
      actionCardCalls :=
        [{ enableBackHandler := true, isViewportTracking := false,
           showImmersiveModeControl := true, isImmersiveMode := false,
           showFullSpaceModeControl := false, isFullSpaceMode := false,
           isExpanded := false, expandedTargetState := .single false }] }
  have hComp : ∃ stComp,
      Jvm.runJvmRes w9cIcuHooks1 1500
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_prog
        (w9cIcuInitState
          [(0, .ext (.cellStateParser pId)), (1, .ext (.clipboardRW rwId)),
           (2, .ext (.fullscreenManager fmId)), (3, .ext (.temporalState tgId)),
           (4, .ext (.mutableViewport mvId)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          { defaultMutableVpId := 99, trackingVpId := 77 }) =
          some (.heapRef 10, stComp) ∧
      stComp.jvmHeap.readField? (.heapRef 10) "$viewportInteractionConfig$delegate" =
        some (.ext (.derivedVpState 77 mvId 0)) ∧
      stComp.heap = expectedHpComp := by
    jvm_prove
  obtain ⟨stComp, hRunComp, hField, hHpComp⟩ := hComp
  have hNav : ∃ stNav,
      Jvm.runJvmRes w9cIcuHooks1 35
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_17_0_prog
        (w9cIcuInitState
          [(0, .ext (.trackingViewport 77)), (1, .ext (.mutableViewport mvId)),
           (2, .ext (.mutableBoolState 0))] stComp.heap) =
          some (.heapRef 0, stNav) ∧
      w9cClassNameOf? stNav.jvmHeap (.heapRef 0) = some w9cClsVpNavigable ∧
      stNav.jvmHeap.readField? (.heapRef 0) "mutableCellWindowViewportState" =
        some (.ext (.mutableViewport mvId)) := by
    rw [hHpComp]
    jvm_prove
  obtain ⟨stNav, hRunNav, hNavCls, hNavFld⟩ := hNav
  let expectedHpToggle : W9CIcuHeap :=
    { expectedHpComp with boolSlots := [(0, true), (1, true), (2, false), (3, false)] }
  have hToggle : ∃ stToggle,
      Jvm.runJvmRes w9cIcuHooks1 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_13_0_prog
        (w9cIcuInitState [(0, .ext (.mutableBoolState 0)), (1, .i32 1)] stComp.heap) =
          some (.ext .unitObj, stToggle) ∧
      stToggle.heap = expectedHpToggle := by
    rw [hHpComp]
    jvm_prove
  obtain ⟨stToggle, hRunToggle, hHpToggle⟩ := hToggle
  have hTrack : ∃ stTrack,
      Jvm.runJvmRes w9cIcuHooks1 35
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_lambda_17_0_prog
        (w9cIcuInitState
          [(0, .ext (.trackingViewport 77)), (1, .ext (.mutableViewport mvId)),
           (2, .ext (.mutableBoolState 0))] stToggle.heap) =
          some (.heapRef 0, stTrack) ∧
      w9cClassNameOf? stTrack.jvmHeap (.heapRef 0) = some w9cClsVpTracking ∧
      stTrack.jvmHeap.readField? (.heapRef 0) "trackingCellWindowViewportState" =
        some (.ext (.trackingViewport 77)) ∧
      stTrack.jvmHeap.readField? (.heapRef 0) "syncableMutableCellWindowViewportStates" =
        some (.ext (.singletonList (.mutableViewport mvId))) := by
    rw [hHpToggle]
    jvm_prove
  obtain ⟨stTrack, hRunTrack, hTrackCls, hTrackVp, hTrackSync⟩ := hTrack
  exact ⟨stComp, stNav, stToggle, stTrack, hRunComp, hField, hRunNav, hNavCls, hNavFld,
         hRunToggle, hRunTrack, hTrackCls, hTrackVp, hTrackSync⟩

end UiApp.KotlinJvmVerification
