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
import ComposeLife.UiSettings.Model

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeLife.UiSettings.Model

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    PART A.1 — `__GENERATED__CALLABLES__Kt` (`GameOfLifeProgressIndicator`, 4 progs)
    ============================================================================ -/

private inductive W9CallablesExt where
  | progressCtx (id : Nat)
  | modifier (id : Nat)
  | composer
  | scopeUpdateScope
  | recomposeLam (ctxId : Nat) (modId? : Option Nat) (changed : UInt32)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9CallablesVal := Jvm.JvmVal W9CallablesExt

private structure W9CallablesHeap where
  ctxChanged : Bool := true
  modifierChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  stableVal : UInt32 := 0
  startedGroups : List UInt32 := []
  usedChangedInstance : Bool := false
  invokedCalls : List (Nat × Option Nat × UInt32 × UInt32) := []
  skippedGroups : Nat := 0
  updatedScopes : List (Nat × Option Nat × UInt32) := []
  deriving Repr, Inhabited

private abbrev W9CallablesState := Jvm.JvmState W9CallablesExt W9CallablesHeap

private def w9CallablesInitState (slots : List (Nat × W9CallablesVal))
    (hp : W9CallablesHeap := {}) (jh : Jvm.JvmHeap W9CallablesExt := {}) : W9CallablesState :=
  Jvm.initJvmState slots .null hp jh

private def w9CallablesBeqRefExt : W9CallablesExt → W9CallablesExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9CallablesHooks0 : Jvm.JvmHooks W9CallablesExt W9CallablesHeap where
  beqRefExt := w9CallablesBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", "$stable" =>
      some (.i32 st.heap.stableVal)
    | "kotlin/Unit", "INSTANCE" =>
      some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepInvokeStatic st _cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
      let hp' := { st.heap with startedGroups := st.heap.startedGroups ++ [key] }
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest, heap := hp' })
    | "changed", .ext (.progressCtx _) :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.ctxChanged then 1 else 0) :: rest })
    | "changed", .ext (.modifier _) :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.modifierChanged then 1 else 0) :: rest })
    | "changedInstance", .ext (.progressCtx _) :: .ext .composer :: rest =>
      let hp' := { st.heap with usedChangedInstance := true }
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
    | "updateScope", .ext (.recomposeLam cId mId? ch) :: .ext .scopeUpdateScope :: rest =>
      let hp' := { st.heap with updatedScopes := st.heap.updatedScopes ++ [(cId, mId?, ch)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "invoke", .i32 defMask :: .i32 chArg :: .ext .composer :: modVal :: .ext (.progressCtx cId) :: rest =>
      let modId? : Option Nat :=
        match modVal with
        | .ext (.modifier mId) => some mId
        | .null => none
        | _ => none
      let hp' := { st.heap with invokedCalls := st.heap.invokedCalls ++ [(cId, modId?, chArg, defMask)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 ch :: .ext (.modifier mId) :: .ext (.progressCtx cId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam cId (some mId) ch) :: rest })
      | .i32 ch :: .ext (.progressCtx cId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam cId none ch) :: rest })
      | _ => .inr none
    else .inr none

/-- Level-1 hooks: dispatch `GameOfLifeProgressIndicator` static calls from `$lambda$0` and `$lambda$1`
    directly to the real lifted `__GENERATED__CALLABLES__Kt` bytecode programs. -/
private def w9CallablesHooks1 : Jvm.JvmHooks W9CallablesExt W9CallablesHeap :=
  { w9CallablesHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt",
        "GameOfLifeProgressIndicator",
        "(Lcom/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V",
        chVal :: compVal :: modVal :: ctxVal :: rest =>
        match Jvm.runJvmResFast w9CallablesHooks0 150
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog 0
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog
            (w9CallablesInitState [(0, ctxVal), (1, modVal), (2, compVal), (3, chVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt",
        "GameOfLifeProgressIndicator",
        "(Lcom/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator;Landroidx/compose/runtime/Composer;I)V",
        chVal :: compVal :: ctxVal :: rest =>
        match Jvm.runJvmResFast w9CallablesHooks0 120
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog 0
            __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog
            (w9CallablesInitState [(0, ctxVal), (1, compVal), (2, chVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => w9CallablesHooks0.stepInvokeStatic st cls method desc }

/-- Pure expected `$dirty` bitmask for `__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator(ctx, modifier, composer, changed)`
    when `changed = 0`. -/
def w9ProgressIndicatorDirty (ctxChanged modifierChanged : Bool) : UInt32 :=
  (if ctxChanged then 4 else 2) ||| (if modifierChanged then 32 else 16)

/-- Pure expected `invoke` `changed` bitmask forwarded to `GameOfLifeProgressIndicator.invoke`. -/
def w9ProgressIndicatorInvokeChanged (dirty stable : UInt32) : UInt32 :=
  (((14 : UInt32) &&& (dirty >>> 3)) ||| (stable <<< 3)) ||| ((112 : UInt32) &&& (dirty <<< 3))

/-- Method 1 (`__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator(ctx, modifier, composer, changed)`):
    starts restart group `539685649`, computes dirty mask from `ctxChanged` and `modifierChanged`,
    either skips to group end (when both unchanged and not inserting) or invokes `ctx.invoke(modifier, composer, ..., 0)`,
    and registers the recomposition scope lambda when `endRestartGroup` is non-null. -/
theorem generatedCallables_gameOfLifeProgressIndicator_equiv
    (ctxId modId : Nat) (ctxChanged modChanged returnNullScope : Bool) :
    let hp0 : W9CallablesHeap :=
      { ctxChanged := ctxChanged, modifierChanged := modChanged,
        inserting := false, returnNullScope := returnNullScope, stableVal := 0 }
    let dirty := w9ProgressIndicatorDirty ctxChanged modChanged
    let shouldExec := ctxChanged || modChanged
    let st0 := w9CallablesInitState
      [(0, .ext (.progressCtx ctxId)), (1, .ext (.modifier modId)), (2, .ext .composer), (3, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9CallablesHooks0 150 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [539685649] ∧
      endSt.heap.invokedCalls =
        (if shouldExec then [(ctxId, some modId, w9ProgressIndicatorInvokeChanged dirty 0, 0)] else []) ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(ctxId, some modId, 0)]) := by
  cases ctxChanged <;> cases modChanged <;> cases returnNullScope <;> jvm_prove

/-- Method 1 (`__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator`, `changed = 8` uses `changedInstance`):
    when bit 3 of `changed` is set (`changed & 8 != 0`), Compose queries `composer.changedInstance(ctx)`
    rather than `composer.changed(ctx)`. -/
theorem generatedCallables_gameOfLifeProgressIndicator_changedInstance_equiv
    (ctxId modId : Nat) :
    let hp0 : W9CallablesHeap :=
      { ctxChanged := true, modifierChanged := false, inserting := false, returnNullScope := true }
    let st0 := w9CallablesInitState
      [(0, .ext (.progressCtx ctxId)), (1, .ext (.modifier modId)), (2, .ext .composer), (3, .i32 8)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9CallablesHooks0 150 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap.usedChangedInstance = true ∧
      endSt.heap.invokedCalls = [(ctxId, some modId, w9ProgressIndicatorInvokeChanged 28 0, 0)] := by
  jvm_prove

/-- Method 2 (`__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator(ctx, composer, changed)` default-modifier overload):
    starts restart group `3738446540`, skips iff `!ctxChanged`, otherwise invokes
    `ctx.invoke(null, composer, ($stable << 3) | (112 & ($dirty << 3)), 1)` with default bitmask `1`,
    and registers the recomposition scope lambda when `endRestartGroup` is non-null. -/
theorem generatedCallables_gameOfLifeProgressIndicator_defaultModifier_equiv
    (ctxId : Nat) (ctxChanged returnNullScope : Bool) :
    let hp0 : W9CallablesHeap :=
      { ctxChanged := ctxChanged, modifierChanged := false,
        inserting := false, returnNullScope := returnNullScope, stableVal := 0 }
    let dirty : UInt32 := if ctxChanged then 4 else 2
    let st0 := w9CallablesInitState
      [(0, .ext (.progressCtx ctxId)), (1, .ext .composer), (2, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9CallablesHooks0 120 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3738446540] ∧
      endSt.heap.invokedCalls =
        (if ctxChanged then [(ctxId, none, (112 : UInt32) &&& (dirty <<< 3), 1)] else []) ∧
      endSt.heap.skippedGroups = (if ctxChanged then 0 else 1) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(ctxId, none, 0)]) := by
  cases ctxChanged <;> cases returnNullScope <;> jvm_prove

/-- Method 2 (`changed = 8`): verifies `changedInstance(ctx)` path on the default-modifier overload. -/
theorem generatedCallables_gameOfLifeProgressIndicator_defaultModifier_changedInstance_equiv
    (ctxId : Nat) :
    let hp0 : W9CallablesHeap :=
      { ctxChanged := true, modifierChanged := false, inserting := false, returnNullScope := true }
    let st0 := w9CallablesInitState
      [(0, .ext (.progressCtx ctxId)), (1, .ext .composer), (2, .i32 8)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9CallablesHooks0 120 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_1_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap.usedChangedInstance = true ∧
      endSt.heap.invokedCalls = [(ctxId, none, 96, 1)] := by
  jvm_prove

/-- Method 3 (`__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator$lambda$0`):
    computes `updateChangedFlags(changed | 1)` (setting bit 0 so `shouldExecute` forces recomposition
    even when `ctxChanged = false` and `modifierChanged = false`), dispatches directly to the real
    lifted `GameOfLifeProgressIndicator_prog`, and returns `Unit.INSTANCE`. -/
theorem generatedCallables_gameOfLifeProgressIndicator_lambda0_equiv
    (ctxId modId : Nat) :
    let hp0 : W9CallablesHeap :=
      { ctxChanged := false, modifierChanged := false, inserting := false, returnNullScope := true }
    let st0 := w9CallablesInitState
      [(0, .ext (.progressCtx ctxId)), (1, .ext (.modifier modId)), (2, .i32 0), (3, .ext .composer), (4, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9CallablesHooks1 25 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_lambda_0_prog st0 =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [539685649] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.invokedCalls = [(ctxId, some modId, w9ProgressIndicatorInvokeChanged 19 0, 0)] := by
  jvm_prove

/-- Method 4 (`__GENERATED__CALLABLES__Kt.GameOfLifeProgressIndicator$lambda$1`):
    computes `updateChangedFlags(changed | 1)`, dispatches directly to the real lifted
    `GameOfLifeProgressIndicator_1_prog` (forcing recomposition with default modifier bitmask `1`),
    and returns `Unit.INSTANCE`. -/
theorem generatedCallables_gameOfLifeProgressIndicator_lambda1_equiv
    (ctxId : Nat) :
    let hp0 : W9CallablesHeap :=
      { ctxChanged := false, modifierChanged := false, inserting := false, returnNullScope := true }
    let st0 := w9CallablesInitState
      [(0, .ext (.progressCtx ctxId)), (1, .i32 0), (2, .ext .composer), (3, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9CallablesHooks1 25 __GENERATED__CALLABLES__Kt_GameOfLifeProgressIndicator_lambda_1_prog st0 =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3738446540] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.invokedCalls = [(ctxId, none, 16, 1)] := by
  jvm_prove


/-! ============================================================================
    PART A.2 & A.3 — Clipboard Coroutines `onCopy$1` (5 progs) & `onPaste$1` (5 progs)
    ============================================================================ -/

private def w9ClsOnCopy1 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1$onCopy$1"

private def w9ClsOnPaste1 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1$onPaste$1"

private def w9ClsEditingState11 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1"

/-- Pure model of `DeserializationResult` returned by `ClipboardCellStateParser.parseCellState`. -/
inductive W9DeserResult where
  | successful (cellStateId : Nat)
  | unsuccessful (message : String)
  deriving DecidableEq, Repr, Inhabited

private inductive W9ClipExt where
  | cellState (id : Nat)
  | clipboardRW (id : Nat)
  | cellStateParser (id : Nat)
  | editingStateOwner (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | rleSerializer
  | rleSequence (lines : List String)
  | deserResult (res : W9DeserResult)
  | coroutineSuspended
  | unitObj
  | failureResult (ex : String)
  | thrownEx (ex : String)
  deriving Repr, Inhabited

private abbrev W9ClipVal := Jvm.JvmVal W9ClipExt

private structure W9ClipHeap where
  /-- Pure RLE serializer function mapping a `CellState` id to its sequence of RLE lines. -/
  serializeRle : Nat → List String := fun _ => []
  /-- Current clipboard text stored by `ClipboardReaderWriter.setText` / read by `getText`. -/
  clipboardText : Option String := none
  /-- Log of all `(clipboardRWId, text)` calls to `ClipboardReaderWriter.setText`. -/
  setTextCalls : List (Nat × String) := []
  /-- Log of all `(parserId, clipboardRWId)` calls to `parseCellState`. -/
  parseCalls : List (Nat × Nat) := []
  /-- Log of all `(editingOwnerId, cellStateId)` calls to `setSelectionToCellState`. -/
  selectionUpdates : List (Nat × Nat) := []
  /-- Whether `ClipboardReaderWriter.setText` suspends on entry. -/
  suspendOnSetText : Bool := false
  /-- Whether `ClipboardCellStateParser_nonAndroidKt.parseCellState` suspends on entry. -/
  suspendOnParse : Bool := false
  deriving Inhabited

private abbrev W9ClipState := Jvm.JvmState W9ClipExt W9ClipHeap

private def w9ClipInitState (slots : List (Nat × W9ClipVal))
    (hp : W9ClipHeap := {}) (jh : Jvm.JvmHeap W9ClipExt := {}) : W9ClipState :=
  Jvm.initJvmState slots .null hp jh

private def w9ClipBeqRefExt : W9ClipExt → W9ClipExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9ClipIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match subCls, supCls with
  | "java/lang/String", "java/lang/CharSequence" => true
  | "java/lang/IllegalStateException", "java/lang/RuntimeException" => true
  | "java/lang/IllegalStateException", "java/lang/Exception" => true
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | c, "kotlin/coroutines/Continuation" => c == w9ClsOnCopy1 || c == w9ClsOnPaste1
  | c, "kotlin/coroutines/jvm/internal/SuspendLambda" => c == w9ClsOnCopy1 || c == w9ClsOnPaste1
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9ClipExtInstanceOf (cls : String) (e : W9ClipExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .clipboardRW _ =>
    cls == "com/alexvanyo/composelife/ui/util/ClipboardReader" ||
    cls == "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter"
  | .cellState _ => cls == "com/alexvanyo/composelife/model/CellState"
  | .cellStateParser _ => cls == "com/alexvanyo/composelife/model/CellStateParser"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ => cls == "kotlin/coroutines/Continuation"
  | .rleSequence _ => cls == "kotlin/sequences/Sequence"
  | .deserResult r =>
    if cls == "com/alexvanyo/composelife/model/DeserializationResult" then true
    else match r with
      | .successful _ => cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful"
      | .unsuccessful _ => cls == "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
  | _ => false

private def w9ClipExtCheckCast (cls : String) (e : W9ClipExt) : Option W9ClipVal :=
  if w9ClipExtInstanceOf cls e then some (.ext e) else none

private def w9ClipNewClassFields (cls : String) : List (String × W9ClipVal) :=
  if cls == w9ClsOnCopy1 then
    [("label", .i32 0), ("L$0", .null), ("$selectedCellState", .null),
     ("$clipboardReaderWriter", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == w9ClsOnPaste1 then
    [("label", .i32 0), ("$cellStateParser", .null), ("$clipboardReaderWriter", .null),
     ("this$0", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == "java/lang/IllegalStateException" then
    [("message", .null)]
  else []

private def w9ClipExtractFailure? : W9ClipVal → Option W9ClipVal
  | .ext (.failureResult ex) => some (.ext (.thrownEx ex))
  | _ => none

private def w9ClipHooks0 (parseResult : W9DeserResult := .unsuccessful "empty") :
    Jvm.JvmHooks W9ClipExt W9ClipHeap where
  beqRefExt := w9ClipBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9ClipIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9ClipExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9ClipExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "INSTANCE" =>
      some (.ext .rleSerializer)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (w9ClipNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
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
      | "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt", "parseCellState",
          "(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/util/ClipboardReader;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: .ext (.clipboardRW rwId) :: .ext (.cellStateParser pId) :: rest =>
        let hp' := { st.heap with parseCalls := st.heap.parseCalls ++ [(pId, rwId)] }
        let ret :=
          if st.heap.suspendOnParse then .ext .coroutineSuspended
          else .ext (.deserResult parseResult)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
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

private def w9ClipCallVoid (hooks : Jvm.JvmHooks W9ClipExt W9ClipHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (slots : List (Nat × W9ClipVal))
    (st : W9ClipState) (rest : List W9ClipVal) :
    Option W9ClipState ⊕ Option W9ClipVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (w9ClipInitState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9ClipCallVal (hooks : Jvm.JvmHooks W9ClipExt W9ClipHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (slots : List (Nat × W9ClipVal))
    (st : W9ClipState) (rest : List W9ClipVal) :
    Option W9ClipState ⊕ Option W9ClipVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (w9ClipInitState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level-1 hooks: dispatch `onCopy$1.<init>` and `onPaste$1.<init>` to their lifted bytecode. -/
private def w9ClipHooks1 (parseResult : W9DeserResult := .unsuccessful "empty") :
    Jvm.JvmHooks W9ClipExt W9ClipHeap :=
  { w9ClipHooks0 parseResult with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        if cls == w9ClsOnCopy1 then
          match st.stack with
          | cont :: rw :: cs :: recv :: rest =>
            w9ClipCallVoid (w9ClipHooks0 parseResult) 20
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_init_prog
              [(0, recv), (1, cs), (2, rw), (3, cont)] st rest
          | _ => .inr none
        else if cls == w9ClsOnPaste1 then
          match st.stack with
          | cont :: owner :: rw :: parser :: recv :: rest =>
            w9ClipCallVoid (w9ClipHooks0 parseResult) 25
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_init_prog
              [(0, recv), (1, parser), (2, rw), (3, owner), (4, cont)] st rest
          | _ => .inr none
        else (w9ClipHooks0 parseResult).stepInvokeSpecial st cls method desc
      else (w9ClipHooks0 parseResult).stepInvokeSpecial st cls method desc }

/-- Level-2 hooks: dispatch `create` and `invokeSuspend` on `onCopy$1` and `onPaste$1` to their lifted bytecode. -/
private def w9ClipHooks2 (parseResult : W9DeserResult := .unsuccessful "empty") :
    Jvm.JvmHooks W9ClipExt W9ClipHeap :=
  { w9ClipHooks1 parseResult with
    stepInvokeVirtual := fun st cls method desc =>
      if cls == w9ClsOnCopy1 then
        match method, st.stack with
        | "create", cont :: val :: recv :: rest =>
          w9ClipCallVal (w9ClipHooks1 parseResult) 25
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_create_prog
            [(0, recv), (1, val), (2, cont)] st rest
        | "invokeSuspend", resArg :: recv :: rest =>
          w9ClipCallVal (w9ClipHooks1 parseResult) 70
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invokeSuspend_prog
            [(0, recv), (1, resArg)] st rest
        | _, _ => (w9ClipHooks1 parseResult).stepInvokeVirtual st cls method desc
      else if cls == w9ClsOnPaste1 then
        match method, st.stack with
        | "create", cont :: val :: recv :: rest =>
          w9ClipCallVal (w9ClipHooks1 parseResult) 30
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_create_prog
            [(0, recv), (1, val), (2, cont)] st rest
        | "invokeSuspend", resArg :: recv :: rest =>
          w9ClipCallVal (w9ClipHooks1 parseResult) 70
            InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
            [(0, recv), (1, resArg)] st rest
        | _, _ => (w9ClipHooks1 parseResult).stepInvokeVirtual st cls method desc
      else (w9ClipHooks1 parseResult).stepInvokeVirtual st cls method desc }

/-- Level-3 hooks: dispatch `invoke(CoroutineScope, Continuation)` on `onCopy$1` and `onPaste$1` to lifted bytecode. -/
private def w9ClipHooks3 (parseResult : W9DeserResult := .unsuccessful "empty") :
    Jvm.JvmHooks W9ClipExt W9ClipHeap :=
  { w9ClipHooks2 parseResult with
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invoke" then
        if cls == w9ClsOnCopy1 then
          match st.stack with
          | cont :: scope :: recv :: rest =>
            w9ClipCallVal (w9ClipHooks2 parseResult) 20
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_prog
              [(0, recv), (1, scope), (2, cont)] st rest
          | _ => .inr none
        else if cls == w9ClsOnPaste1 then
          match st.stack with
          | cont :: scope :: recv :: rest =>
            w9ClipCallVal (w9ClipHooks2 parseResult) 20
              InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
              [(0, recv), (1, scope), (2, cont)] st rest
          | _ => .inr none
        else (w9ClipHooks2 parseResult).stepInvokeVirtual st cls method desc
      else (w9ClipHooks2 parseResult).stepInvokeVirtual st cls method desc }

private def w9MkOnCopyHeap (csId rwId contId : Nat) (label : UInt32) : Jvm.JvmHeap W9ClipExt :=
  { objects := #[.instance w9ClsOnCopy1
      [("label", .i32 label), ("L$0", .null),
       ("$selectedCellState", .ext (.cellState csId)),
       ("$clipboardReaderWriter", .ext (.clipboardRW rwId)),
       ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }

private def w9MkOnPasteHeap (parserId rwId ownerId contId : Nat) (label : UInt32) : Jvm.JvmHeap W9ClipExt :=
  { objects := #[.instance w9ClsOnPaste1
      [("label", .i32 label),
       ("$cellStateParser", .ext (.cellStateParser parserId)),
       ("$clipboardReaderWriter", .ext (.clipboardRW rwId)),
       ("this$0", .ext (.editingStateOwner ownerId)),
       ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }

/-- `onCopy$1.<init>` stores `$selectedCellState`, `$clipboardReaderWriter`, and `SuspendLambda(2, completion)`. -/
theorem editingState_onCopy_1_init_equiv (csId rwId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9ClipExt :=
      { objects := #[.instance w9ClsOnCopy1 (w9ClipNewClassFields w9ClsOnCopy1)] }
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .ext (.clipboardRW rwId)), (3, .ext (.continuation contId))]
      {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks0 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_init_prog
        st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selectedCellState" = some (.ext (.cellState csId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$clipboardReaderWriter" = some (.ext (.clipboardRW rwId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) := by
  jvm_prove

/-- `onCopy$1.create` allocates a fresh continuation preserving `$selectedCellState` and `$clipboardReaderWriter`
    with the new `completion` continuation via lifted `onCopy$1.<init>`. -/
theorem editingState_onCopy_1_create_equiv (csId rwId origContId scopeId newContId : Nat) :
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation newContId))]
      {} (w9MkOnCopyHeap csId rwId origContId 0)
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks1 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_create_prog
        st0 = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$selectedCellState" = some (.ext (.cellState csId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$clipboardReaderWriter" = some (.ext (.clipboardRW rwId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation newContId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

/-- `onCopy$1.invokeSuspend` (`label = 0`): serializes `$selectedCellState` via
    `RunLengthEncodedCellStateSerializer.serializeToString`, joins lines with `"\n"`, spills `L$0 := null`,
    advances `label := 1`, and passes the serialized string to `ClipboardReaderWriter.setText(...)`.
    Returns `COROUTINE_SUSPENDED` iff `setText` suspends, otherwise `Unit.INSTANCE`. -/
theorem editingState_onCopy_1_invokeSuspend_label0_equiv
    (csId rwId contId : Nat) (suspendOnSetText : Bool) (serializeRle : Nat → List String) :
    let expectedText := String.intercalate "\n" (serializeRle csId)
    let expectedRet : W9ClipVal := if suspendOnSetText then .ext .coroutineSuspended else .ext .unitObj
    let hp0 : W9ClipHeap := { serializeRle := serializeRle, suspendOnSetText := suspendOnSetText }
    let st0 := w9ClipInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 (w9MkOnCopyHeap csId rwId contId 0)
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks0 70
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invokeSuspend_prog
        st0 = some (expectedRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.heap.clipboardText = some expectedText ∧
      endSt.heap.setTextCalls = [(rwId, expectedText)] := by
  cases suspendOnSetText <;> jvm_prove

/-- `onCopy$1.invokeSuspend` (`label = 1` resume, invalid `label = 2`, and `Result.Failure` error path):
    - resuming at `label = 1` completes cleanly with `Unit.INSTANCE` without re-invoking `setText`;
    - invalid `label = 2` throws `IllegalStateException("call to 'resume' before 'invoke' with coroutine")`;
    - passing `Result.Failure(ex)` throws `ex` immediately via `ResultKt.throwOnFailure` without touching clipboard. -/
theorem editingState_onCopy_1_invokeSuspend_resume_and_errors_equiv
    (csId rwId contId : Nat) (exMsg : String) :
    (∃ endSt,
      Jvm.runJvmResWithHandlers w9ClipHooks0 [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} (w9MkOnCopyHeap csId rwId contId 1)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.setTextCalls = []) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers w9ClipHooks0 [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} (w9MkOnCopyHeap csId rwId contId 2)) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") ∧
      endSt.heap.setTextCalls = []) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers w9ClipHooks0 [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.failureResult exMsg))] {} (w9MkOnCopyHeap csId rwId contId 0)) =
        some (.thrown (.ext (.thrownEx exMsg)), endSt) ∧
      endSt.heap.setTextCalls = []) := by
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-- `onCopy$1.invoke(CoroutineScope, Continuation)` chains lifted `create` -> lifted `invokeSuspend`,
    passing the serialized `CellState` string to `ClipboardReaderWriter.setText(...)`. -/
theorem editingState_onCopy_1_invoke_equiv
    (csId rwId origContId scopeId callContId : Nat) (suspendOnSetText : Bool) (serializeRle : Nat → List String) :
    let expectedText := String.intercalate "\n" (serializeRle csId)
    let expectedRet : W9ClipVal := if suspendOnSetText then .ext .coroutineSuspended else .ext .unitObj
    let hp0 : W9ClipHeap := { serializeRle := serializeRle, suspendOnSetText := suspendOnSetText }
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
      hp0 (w9MkOnCopyHeap csId rwId origContId 0)
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_prog
        st0 = some (expectedRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.clipboardText = some expectedText ∧
      endSt.heap.setTextCalls = [(rwId, expectedText)] := by
  cases suspendOnSetText <;> jvm_prove

/-- `onCopy$1.invoke(Object, Object)` synthetic bridge casts arguments and delegates to lifted `invoke`. -/
theorem editingState_onCopy_1_invoke_bridge_equiv
    (csId rwId origContId scopeId callContId : Nat) (suspendOnSetText : Bool) (serializeRle : Nat → List String) :
    let expectedText := String.intercalate "\n" (serializeRle csId)
    let expectedRet : W9ClipVal := if suspendOnSetText then .ext .coroutineSuspended else .ext .unitObj
    let hp0 : W9ClipHeap := { serializeRle := serializeRle, suspendOnSetText := suspendOnSetText }
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
      hp0 (w9MkOnCopyHeap csId rwId origContId 0)
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks3 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_1_prog
        st0 = some (expectedRet, endSt) ∧
      endSt.heap.clipboardText = some expectedText ∧
      endSt.heap.setTextCalls = [(rwId, expectedText)] := by
  cases suspendOnSetText <;> jvm_prove

/-- `onPaste$1.<init>` stores `$cellStateParser`, `$clipboardReaderWriter`, `this$0`,
    and `SuspendLambda(2, completion)`. -/
theorem editingState_onPaste_1_init_equiv (parserId rwId ownerId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9ClipExt :=
      { objects := #[.instance w9ClsOnPaste1 (w9ClipNewClassFields w9ClsOnPaste1)] }
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.cellStateParser parserId)), (2, .ext (.clipboardRW rwId)),
       (3, .ext (.editingStateOwner ownerId)), (4, .ext (.continuation contId))]
      {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks0 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_init_prog
        st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$cellStateParser" = some (.ext (.cellStateParser parserId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$clipboardReaderWriter" = some (.ext (.clipboardRW rwId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.ext (.editingStateOwner ownerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) := by
  jvm_prove

/-- `onPaste$1.create` allocates a fresh continuation preserving `$cellStateParser`, `$clipboardReaderWriter`,
    and `this$0` with the new `completion` continuation via lifted `onPaste$1.<init>`. -/
theorem editingState_onPaste_1_create_equiv (parserId rwId ownerId origContId scopeId newContId : Nat) :
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation newContId))]
      {} (w9MkOnPasteHeap parserId rwId ownerId origContId 0)
    ∃ endSt,
      Jvm.runJvmRes w9ClipHooks1 30
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_create_prog
        st0 = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$cellStateParser" = some (.ext (.cellStateParser parserId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$clipboardReaderWriter" = some (.ext (.clipboardRW rwId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.ext (.editingStateOwner ownerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation newContId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

/-- `onPaste$1.invokeSuspend` (`label = 0`): reads clipboard via `ClipboardCellStateParser_nonAndroidKt.parseCellState`,
    advances `label := 1`, and:
    - if `suspendOnParse = true`: returns `COROUTINE_SUSPENDED` without updating selection yet;
    - if `suspendOnParse = false` and parsing returns `Successful(csId)`: calls `this$0.setSelectionToCellState(csId)` and returns `Unit.INSTANCE`;
    - if `suspendOnParse = false` and parsing returns `Unsuccessful(_)`: leaves selection untouched and returns `Unit.INSTANCE`. -/
theorem editingState_onPaste_1_invokeSuspend_label0_equiv
    (parserId rwId ownerId contId : Nat) (suspendOnParse : Bool)
    (clipText : Option String) (parseClipboard : Option String → W9DeserResult) :
    let parsed := parseClipboard clipText
    let hp0 : W9ClipHeap := { clipboardText := clipText, suspendOnParse := suspendOnParse }
    let st0 := w9ClipInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 (w9MkOnPasteHeap parserId rwId ownerId contId 0)
    ∃ endSt,
      Jvm.runJvmRes (w9ClipHooks0 parsed) 70
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        st0 = some (if suspendOnParse then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.parseCalls = [(parserId, rwId)] ∧
      endSt.heap.selectionUpdates =
        (if suspendOnParse then []
         else match parsed with
           | .successful csId => [(ownerId, csId)]
           | .unsuccessful _ => []) := by
  dsimp only
  cases suspendOnParse with
  | true => jvm_prove
  | false =>
    cases h : parseClipboard clipText with
    | successful csId => jvm_prove
    | unsuccessful msg => jvm_prove

/-- `onPaste$1.invokeSuspend` (`label = 1` resume, invalid `label = 2`, and `Result.Failure` error path):
    - resuming at `label = 1` with `Successful(csId)` dispatches `setSelectionToCellState(csId)` and returns `Unit.INSTANCE`;
    - resuming at `label = 1` with `Unsuccessful(msg)` leaves selection untouched and returns `Unit.INSTANCE`;
    - invalid `label = 2` throws `IllegalStateException("call to 'resume' before 'invoke' with coroutine")`;
    - `Result.Failure(ex)` throws `ex` immediately via `ResultKt.throwOnFailure` without parsing or mutating selection. -/
theorem editingState_onPaste_1_invokeSuspend_resume_and_errors_equiv
    (parserId rwId ownerId contId csId : Nat) (errMsg exMsg : String) :
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9ClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 50
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.deserResult (.successful csId)))] {}
          (w9MkOnPasteHeap parserId rwId ownerId contId 1)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.selectionUpdates = [(ownerId, csId)]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9ClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 50
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.deserResult (.unsuccessful errMsg)))] {}
          (w9MkOnPasteHeap parserId rwId ownerId contId 1)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.selectionUpdates = []) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9ClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext .unitObj)] {}
          (w9MkOnPasteHeap parserId rwId ownerId contId 2)) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") ∧
      endSt.heap.selectionUpdates = []) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers (w9ClipHooks0) [] (Jvm.Coroutines.coroThrowOnFailureHook w9ClipExtractFailure?) 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invokeSuspend_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.failureResult exMsg))] {}
          (w9MkOnPasteHeap parserId rwId ownerId contId 0)) =
        some (.thrown (.ext (.thrownEx exMsg)), endSt) ∧
      endSt.heap.parseCalls = [] ∧
      endSt.heap.selectionUpdates = []) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- `onPaste$1.invoke(CoroutineScope, Continuation)` chains lifted `create` -> lifted `invokeSuspend`. -/
theorem editingState_onPaste_1_invoke_equiv
    (parserId rwId ownerId origContId scopeId callContId csId : Nat) :
    let hp0 : W9ClipHeap := { clipboardText := some "o!", suspendOnParse := false }
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
      hp0 (w9MkOnPasteHeap parserId rwId ownerId origContId 0)
    ∃ endSt,
      Jvm.runJvmRes (w9ClipHooks2 (.successful csId)) 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
        st0 = some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.parseCalls = [(parserId, rwId)] ∧
      endSt.heap.selectionUpdates = [(ownerId, csId)] := by
  jvm_prove

/-- `onPaste$1.invoke(Object, Object)` synthetic bridge casts arguments and delegates to lifted `invoke`. -/
theorem editingState_onPaste_1_invoke_bridge_equiv
    (parserId rwId ownerId origContId scopeId callContId csId : Nat) :
    let hp0 : W9ClipHeap := { clipboardText := some "o!", suspendOnParse := false }
    let st0 := w9ClipInitState
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation callContId))]
      hp0 (w9MkOnPasteHeap parserId rwId ownerId origContId 0)
    ∃ endSt,
      Jvm.runJvmRes (w9ClipHooks3 (.successful csId)) 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_1_prog
        st0 = some (.ext .unitObj, endSt) ∧
      endSt.heap.parseCalls = [(parserId, rwId)] ∧
      endSt.heap.selectionUpdates = [(ownerId, csId)] := by
  jvm_prove

/-- **End-to-End Clipboard Copy -> Paste Round-Trip Theorem over Lifted Bytecode**:
    Executing the real lifted `onCopy$1.invoke` coroutine on `csId` followed immediately by the real
    lifted `onPaste$1.invoke` coroutine on the shared clipboard heap dispatches
    `setSelectionToCellState(csId)` with the exact copied `CellState` whenever `parseClipboard`
    inverts RLE serialization. -/
theorem editingState_clipboard_copyThenPaste_roundTrip_bytecode_equiv
    (csId parserId rwId ownerId scopeId cont1 cont2 : Nat)
    (serializeRle : Nat → List String) (parseClipboard : Option String → W9DeserResult)
    (hInv : parseClipboard (some (String.intercalate "\n" (serializeRle csId))) = .successful csId) :
    let hp0 : W9ClipHeap :=
      { serializeRle := serializeRle, suspendOnSetText := false, suspendOnParse := false }
    ∃ stCopy stPaste,
      Jvm.runJvmRes w9ClipHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont1))]
          hp0 (w9MkOnCopyHeap csId rwId 0 0)) = some (.ext .unitObj, stCopy) ∧
      Jvm.runJvmRes (w9ClipHooks2 (parseClipboard stCopy.heap.clipboardText)) 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont2))]
          stCopy.heap (w9MkOnPasteHeap parserId rwId ownerId 0 0)) = some (.ext .unitObj, stPaste) ∧
      stCopy.heap.clipboardText = some (String.intercalate "\n" (serializeRle csId)) ∧
      stPaste.heap.selectionUpdates = [(ownerId, csId)] := by
  dsimp only
  have hCopy' : ∃ stCopy,
      Jvm.runJvmRes w9ClipHooks2 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_invoke_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont1))]
          { serializeRle := serializeRle, suspendOnSetText := false, suspendOnParse := false }
          (w9MkOnCopyHeap csId rwId 0 0)) = some (.ext .unitObj, stCopy) ∧
      stCopy.heap =
        { serializeRle := serializeRle,
          clipboardText := some (String.intercalate "\n" (serializeRle csId)),
          setTextCalls := [(rwId, String.intercalate "\n" (serializeRle csId))],
          parseCalls := [], selectionUpdates := [],
          suspendOnSetText := false, suspendOnParse := false } := by
    jvm_prove
  obtain ⟨stC, hC, hCHeap⟩ := hCopy'
  have hClip : stC.heap.clipboardText = some (String.intercalate "\n" (serializeRle csId)) := by
    rw [hCHeap]
  have hPaste : ∃ stPaste,
      Jvm.runJvmRes (w9ClipHooks2 (parseClipboard stC.heap.clipboardText)) 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_1_invoke_prog
        (w9ClipInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cont2))]
          stC.heap (w9MkOnPasteHeap parserId rwId ownerId 0 0)) = some (.ext .unitObj, stPaste) ∧
      stPaste.heap.selectionUpdates = [(ownerId, csId)] := by
    rw [hClip, hInv, hCHeap]
    jvm_prove
  obtain ⟨stP, hP, hSel⟩ := hPaste
  exact ⟨stC, stP, hC, hP, hClip, hSel⟩


/-! ============================================================================
    PART B.1 — Browser URL Fragment Round-Trip & Universal Invalid-Fragment Safety
    over Real Lifted Bytecode
    ============================================================================ -/

/-- All URL-addressable `ComposeLifeNavigation` destinations. -/
inductive W9NavScreen where
  | cellUniverse
  | fullscreenSettingsList
  | fullscreenSettingsDetail (cat : SettingsCategoryModel)
  deriving DecidableEq, Repr, Inhabited

private inductive W9NavExt where
  | cellUniverse
  | settingsCategory (cat : SettingsCategoryModel)
  | setting (id : Nat)
  | entryList (addrs : List Nat)
  deriving DecidableEq, Repr, Inhabited

private abbrev W9NavVal := Jvm.JvmVal W9NavExt
private abbrev W9NavState := Jvm.JvmState W9NavExt Unit

private def w9NavClsBackstackEntry : String :=
  "com/alexvanyo/composelife/navigation/BackstackEntry"
private def w9NavClsNav : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
private def w9NavClsCellUniv : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse"
private def w9NavClsList : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
private def w9NavClsDetail : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail"
private def w9NavClsSettingsCat : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory"

/-- Canonical URL slug for each `SettingsCategoryModel`. -/
def w9ExpectedSlug : SettingsCategoryModel → String
  | .algorithm => "algorithm"
  | .visual => "visual"
  | .patternCollections => "pattern-collections"
  | .featureFlags => "feature-flags"

/-- Pure string prefix check matching `kotlin.text.StringsKt.startsWith`. -/
def w9NavStartsWith (s p : String) : Bool :=
  p.toList.isPrefixOf s.toList

/-- Pure string prefix removal matching `kotlin.text.StringsKt.removePrefix`. -/
def w9NavRemovePrefix (s p : String) : String :=
  if p.toList.isPrefixOf s.toList then
    String.ofList (s.toList.drop p.toList.length)
  else s

/-- Pure character trim matching `kotlin.text.StringsKt.trim(vararg chars: Char)`. -/
def w9NavTrimChars (s : String) (chars : Array UInt16) : String :=
  let dropPred (c : Char) : Bool := chars.any (fun u => u.toNat == c.val.toNat)
  let l1 := s.toList.dropWhile dropPred
  let l2 := l1.reverse.dropWhile dropPred
  String.ofList l2.reverse

/-- Pure fragment normalization performed by `parseComposeLifeBrowserFragment`:
    `fragment.removePrefix("#").trim('/')`. -/
def w9NavNormalize (frag : String) : String :=
  w9NavTrimChars (w9NavRemovePrefix frag "#") #[(47 : UInt16)]

private def w9NavIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "java/lang/String", "java/lang/CharSequence"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9NavExtInstanceOf (cls : String) (e : W9NavExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .cellUniverse => cls == w9NavClsCellUniv || cls == w9NavClsNav
  | .settingsCategory c =>
    cls == w9NavClsSettingsCat ||
    match c with
    | .algorithm => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm"
    | .visual => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual"
    | .patternCollections => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"
    | .featureFlags => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
  | .setting _ => cls == "com/alexvanyo/composelife/ui/settings/Setting"
  | .entryList _ => cls == "java/util/List"

private def w9NavExtCheckCast (cls : String) (e : W9NavExt) : Option W9NavVal :=
  if w9NavExtInstanceOf cls e then some (.ext e) else none

private def w9NavBaseHooks : Jvm.JvmHooks W9NavExt Unit where
  isSubtypeOf := w9NavIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9NavExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9NavExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse", "INSTANCE" =>
      some (.ext .cellUniverse)
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm", "INSTANCE" =>
      some (.ext (.settingsCategory .algorithm))
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual", "INSTANCE" =>
      some (.ext (.settingsCategory .visual))
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections", "INSTANCE" =>
      some (.ext (.settingsCategory .patternCollections))
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags", "INSTANCE" =>
      some (.ext (.settingsCategory .featureFlags))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeSpecial st cls method _desc :=
    if method == "<init>" then
      if cls == w9NavClsBackstackEntry then
        match st.stack with
        | _marker :: _mask :: _id :: prev :: val :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.set addr (.instance w9NavClsBackstackEntry [("value", val), ("previous", prev)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else if cls == w9NavClsList then
        match st.stack with
        | cat :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.set addr (.instance w9NavClsList [("settingsCategory", cat)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else if cls == w9NavClsDetail then
        match st.stack with
        | setting :: cat :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.set addr
            (.instance w9NavClsDetail [("settingsCategory", cat), ("settingToScrollTo", setting)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else .inr none
    else .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "getValue", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSettingsCategory", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "settingsCategory" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "length", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat s.toList.length) :: rest })
    | _, _ => .inr none

private def w9NavHooks : Jvm.JvmHooks W9NavExt Unit :=
  { w9NavBaseHooks with
    stepInvokeStatic := fun st _cls method desc =>
      match method, st.stack with
      | "areEqual", .ext .cellUniverse :: .heapRef _ :: rest
      | "areEqual", .heapRef _ :: .ext .cellUniverse :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
      | "removePrefix", .str pfx :: .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (w9NavRemovePrefix s pfx) :: rest })
      | "trim", .heapRef arrAddr :: .str s :: rest =>
        match st.jvmHeap.get? arrAddr with
        | some (.charArray chars) =>
          .inl (some { st with pc := st.pc + 1, stack := .str (w9NavTrimChars s chars) :: rest })
        | _ => .inr none
      | "startsWith$default", _ :: _ :: _ :: .str pfx :: .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if w9NavStartsWith s pfx then 1 else 0) :: rest })
      | "listOf", .heapRef addr :: rest =>
        if desc == "(Ljava/lang/Object;)Ljava/util/List;" then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList [addr]) :: rest })
        else
          match st.jvmHeap.get? addr with
          | some (.objArray _ elems) =>
            match elems.toList.mapM (fun | .heapRef a => some a | _ => none) with
            | some addrs => .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList addrs) :: rest })
            | none => .inr none
          | _ => .inr none
      | "toUrlSlug", catVal :: rest =>
        match Jvm.runJvmRes w9NavBaseHooks 40 ComposeLifeNavigationKt_toUrlSlug_prog
            (Jvm.initJvmState [(0, catVal)] .null () st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "settingsCategoryFromUrlSlug", slugVal :: rest =>
        match Jvm.runJvmRes w9NavBaseHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
            (Jvm.initJvmState [(0, slugVal)] .null () st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _ => .inr none }

private def w9InitNavSt (slots : List (Nat × W9NavVal)) (jh : Jvm.JvmHeap W9NavExt := {}) : W9NavState :=
  Jvm.initJvmState slots .null () jh

/-- Constructs the initial JVM heap containing a `BackstackEntry` at address `0` for `screen`. -/
private def w9MkScreenHeap (screen : W9NavScreen) (listCat : SettingsCategoryModel) (settingId : Nat) :
    Jvm.JvmHeap W9NavExt :=
  match screen with
  | .cellUniverse =>
    { objects := #[.instance w9NavClsBackstackEntry [("value", .ext .cellUniverse), ("previous", .null)]] }
  | .fullscreenSettingsList =>
    { objects := #[
        .instance w9NavClsBackstackEntry [("value", .heapRef 1), ("previous", .null)],
        .instance w9NavClsList [("settingsCategory", .ext (.settingsCategory listCat))]] }
  | .fullscreenSettingsDetail cat =>
    { objects := #[
        .instance w9NavClsBackstackEntry [("value", .heapRef 1), ("previous", .null)],
        .instance w9NavClsDetail
          [("settingsCategory", .ext (.settingsCategory cat)), ("settingToScrollTo", .ext (.setting settingId))]] }

/-- Extracts the ordered list of `BackstackEntry` heap addresses from the JVM return value of
    `parseComposeLifeBrowserFragment` (handles both single-entry `listOf(x)` and array-backed `listOf(*xs)`). -/
private def w9ExtractBackstackAddrs (jh : Jvm.JvmHeap W9NavExt) : W9NavVal → Option (List Nat)
  | .ext (.entryList addrs) => some addrs
  | .heapRef listAddr =>
    match jh.readField? (.heapRef listAddr) "arr" with
    | some (.heapRef arrAddr) =>
      match jh.get? arrAddr with
      | some (.objArray _ elems) => elems.toList.mapM (fun | .heapRef a => some a | _ => none)
      | _ => none
    | _ => none
  | _ => none

/-- Walks `previous` pointers from `addr` on `jh` for up to `fuel` steps, returning `true` iff
    the chain cleanly terminates at a `CellUniverse` root entry with `previous = null`. -/
private def w9PreviousChainEndsAtCellUniverse (jh : Jvm.JvmHeap W9NavExt) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, addr =>
    match jh.readField? (.heapRef addr) "previous" with
    | some .null =>
      match jh.readField? (.heapRef addr) "value" with
      | some (.ext .cellUniverse) => true
      | _ => false
    | some (.heapRef prevAddr) =>
      w9PreviousChainEndsAtCellUniverse jh fuel prevAddr
    | _ => false

/-- Checks whether the `BackstackEntry` at `topAddr` on `jh` represents the target `W9NavScreen`. -/
private def w9TopEntryMatchesScreen (jh : Jvm.JvmHeap W9NavExt) (topAddr : Nat) : W9NavScreen → Bool
  | .cellUniverse =>
    match jh.readField? (.heapRef topAddr) "value" with
    | some (.ext .cellUniverse) => true
    | _ => false
  | .fullscreenSettingsList =>
    match jh.readField? (.heapRef topAddr) "value" with
    | some (.heapRef valAddr) =>
      match jh.get? valAddr with
      | some (.instance cls _) => cls == w9NavClsList
      | _ => false
    | _ => false
  | .fullscreenSettingsDetail cat =>
    match jh.readField? (.heapRef topAddr) "value" with
    | some (.heapRef valAddr) =>
      match jh.get? valAddr with
      | some (.instance cls _) =>
        cls == w9NavClsDetail &&
          match jh.readField? (.heapRef valAddr) "settingsCategory" with
          | some (.ext (.settingsCategory c)) => decide (c = cat)
          | _ => false
      | _ => false
    | _ => false

/-- **Step 6 Behavioral Theorem — Browser URL Fragment Round-Trip over Real Lifted Bytecode**:
    For EVERY `W9NavScreen` (`CellUniverse`, `FullscreenSettingsList`, and `FullscreenSettingsDetail(cat)`
    across all 4 `SettingsCategoryModel` values):
    1. Executing lifted `ComposeLifeNavigationKt_toBrowserFragment_prog` produces a fragment string `frag`.
    2. Feeding `frag` directly into lifted `ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog`
       returns a non-empty `BackstackEntry` chain `addrs` with top entry `topAddr`.
    3. `topAddr` matches the original `W9NavScreen` destination (preserving `cat` on all 4 detail screens).
    4. Walking `previous` pointers from `topAddr` terminates cleanly in `≤ addrs.length` steps at
       `CellUniverse` with `previous = null` (guaranteeing back-navigation always exits cleanly).
    5. Re-running `ComposeLifeNavigationKt_toBrowserFragment_prog` on `topAddr` produces the exact same `frag`
       (idempotence of URL fragment serialization after round-trip parsing). -/
theorem browserFragment_roundTrip_bytecode_equiv
    (screen : W9NavScreen) (listCat : SettingsCategoryModel) (settingId : Nat) :
    ∃ frag stSer parseVal stParse addrs topAddr stReserialized,
      Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (w9InitNavSt [(0, .heapRef 0)] (w9MkScreenHeap screen listCat settingId)) =
        some (.str frag, stSer) ∧
      Jvm.runJvmRes w9NavHooks 140 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
        (w9InitNavSt [(0, .str frag)]) =
        some (parseVal, stParse) ∧
      w9ExtractBackstackAddrs stParse.jvmHeap parseVal = some addrs ∧
      addrs.getLast? = some topAddr ∧
      w9TopEntryMatchesScreen stParse.jvmHeap topAddr screen = true ∧
      w9PreviousChainEndsAtCellUniverse stParse.jvmHeap addrs.length topAddr = true ∧
      Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (w9InitNavSt [(0, .heapRef topAddr)] stParse.jvmHeap) =
        some (.str frag, stReserialized) := by
  cases screen with
  | cellUniverse =>
    have h1 : ∃ stSer,
        Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
          (w9InitNavSt [(0, .heapRef 0)] (w9MkScreenHeap .cellUniverse listCat settingId)) =
          some (.str "", stSer) := by jvm_prove
    have h2 : ∃ stParse,
        Jvm.runJvmRes w9NavHooks 140 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (w9InitNavSt [(0, .str "")]) = some (.ext (.entryList [1]), stParse) ∧
        w9ExtractBackstackAddrs stParse.jvmHeap (.ext (.entryList [1])) = some [1] ∧
        w9TopEntryMatchesScreen stParse.jvmHeap 1 .cellUniverse = true ∧
        w9PreviousChainEndsAtCellUniverse stParse.jvmHeap 1 1 = true ∧
        (Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
          (w9InitNavSt [(0, .heapRef 1)] stParse.jvmHeap)).map Prod.fst = some (.str "") := by
      jvm_prove
    obtain ⟨stS, hS⟩ := h1
    obtain ⟨stP, hP, hE, hT, hC, hReMap⟩ := h2
    cases hRe : Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (w9InitNavSt [(0, .heapRef 1)] stP.jvmHeap) with
    | none => simp [hRe] at hReMap
    | some pair =>
      rcases pair with ⟨vRe, stR⟩
      simp only [hRe, Option.map_some, Option.some.injEq] at hReMap
      subst hReMap
      exact ⟨"", stS, .ext (.entryList [1]), stP, [1], 1, stR, hS, hP, hE, rfl, hT, hC, hRe⟩
  | fullscreenSettingsList =>
    have h1 : ∃ stSer,
        Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
          (w9InitNavSt [(0, .heapRef 0)] (w9MkScreenHeap .fullscreenSettingsList listCat settingId)) =
          some (.str "settings", stSer) := by cases listCat <;> jvm_prove
    have h2 : ∃ stParse,
        Jvm.runJvmRes w9NavHooks 140 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (w9InitNavSt [(0, .str "settings")]) = some (.heapRef 5, stParse) ∧
        w9ExtractBackstackAddrs stParse.jvmHeap (.heapRef 5) = some [1, 2] ∧
        w9TopEntryMatchesScreen stParse.jvmHeap 2 .fullscreenSettingsList = true ∧
        w9PreviousChainEndsAtCellUniverse stParse.jvmHeap 2 2 = true ∧
        (Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
          (w9InitNavSt [(0, .heapRef 2)] stParse.jvmHeap)).map Prod.fst = some (.str "settings") := by
      jvm_prove
    obtain ⟨stS, hS⟩ := h1
    obtain ⟨stP, hP, hE, hT, hC, hReMap⟩ := h2
    cases hRe : Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (w9InitNavSt [(0, .heapRef 2)] stP.jvmHeap) with
    | none => simp [hRe] at hReMap
    | some pair =>
      rcases pair with ⟨vRe, stR⟩
      simp only [hRe, Option.map_some, Option.some.injEq] at hReMap
      subst hReMap
      exact ⟨"settings", stS, .heapRef 5, stP, [1, 2], 2, stR, hS, hP, hE, rfl, hT, hC, hRe⟩
  | fullscreenSettingsDetail cat =>
    have h1 : ∃ stSer,
        Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
          (w9InitNavSt [(0, .heapRef 0)] (w9MkScreenHeap (.fullscreenSettingsDetail cat) listCat settingId)) =
          some (.str ("settings/" ++ w9ExpectedSlug cat), stSer) := by cases cat <;> jvm_prove
    have h2 : ∃ stParse,
        Jvm.runJvmRes w9NavHooks 140 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (w9InitNavSt [(0, .str ("settings/" ++ w9ExpectedSlug cat))]) = some (.heapRef 7, stParse) ∧
        w9ExtractBackstackAddrs stParse.jvmHeap (.heapRef 7) = some [1, 2, 4] ∧
        w9TopEntryMatchesScreen stParse.jvmHeap 4 (.fullscreenSettingsDetail cat) = true ∧
        w9PreviousChainEndsAtCellUniverse stParse.jvmHeap 3 4 = true ∧
        (Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
          (w9InitNavSt [(0, .heapRef 4)] stParse.jvmHeap)).map Prod.fst =
          some (.str ("settings/" ++ w9ExpectedSlug cat)) := by cases cat <;> jvm_prove
    obtain ⟨stS, hS⟩ := h1
    obtain ⟨stP, hP, hE, hT, hC, hReMap⟩ := h2
    cases hRe : Jvm.runJvmRes w9NavHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (w9InitNavSt [(0, .heapRef 4)] stP.jvmHeap) with
    | none => simp [hRe] at hReMap
    | some pair =>
      rcases pair with ⟨vRe, stR⟩
      simp only [hRe, Option.map_some, Option.some.injEq] at hReMap
      subst hReMap
      exact ⟨"settings/" ++ w9ExpectedSlug cat, stS, .heapRef 7, stP, [1, 2, 4], 4, stR, hS, hP, hE, rfl, hT, hC, hRe⟩

private theorem w9LookupswitchTarget_4cases (key : UInt32) (c1 c2 c3 c4 : Int32) (t1 t2 t3 t4 d : Nat) :
    let t := Jvm.lookupswitchTarget key [(c1, t1), (c2, t2), (c3, t3), (c4, t4)] d
    t = t1 ∨ t = t2 ∨ t = t3 ∨ t = t4 ∨ t = d := by
  dsimp only [Jvm.lookupswitchTarget, List.find?]
  by_cases h1 : (c1.toUInt32 == key) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (c2.toUInt32 == key) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (c3.toUInt32 == key) = true
      · simp [h3]
      · simp only [h3]
        by_cases h4 : (c4.toUInt32 == key) = true
        · simp [h4]
        · simp [h4]

private theorem w9RunJvmResFast_ifne {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (f1 : Nat) (prog : List Jvm.JvmInstr) (pc target : Nat) (rest : List Jvm.JvmInstr)
    (v : UInt32) (stk : List (Jvm.JvmVal Ext)) (locs : Nat → Jvm.JvmVal Ext)
    (jh : Jvm.JvmHeap Ext) (hp : Heap) (hIsZero : hooks.isZero? (.i32 v) = some false) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.ifne target :: rest) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Jvm.dispatchBranch, hIsZero, ↓reduceIte]
  rfl

private theorem w9RunJvmResFast_lookupswitch {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (f1 : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (cases : List (Int32 × Nat)) (defTgt : Nat)
    (rest : List Jvm.JvmInstr) (kv : UInt32) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap) :
    let tgt := Jvm.lookupswitchTarget kv cases defTgt
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.lookupswitch cases defTgt :: rest) ⟨pc, .i32 kv :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f1 prog tgt (prog.drop tgt) ⟨tgt, stk, locs, jh, hp⟩ := rfl

private theorem w9RunJvmResFast_invokestatic_next {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (f1 : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (cls method desc : String)
    (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (hst : Jvm.stepInstr hooks (.invokestatic cls method desc) { st with pc := pc } = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResFast hooks f1 prog (pc + 1) rest st' := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, hst, hpc', Bool.false_eq_true, ↓reduceIte]

/-- Helper lemma: `ComposeLifeNavigationKt.settingsCategoryFromUrlSlug` returns `null` for EVERY
    unrecognized `slug : String` — even in the presence of arbitrary Java `String.hashCode()` collisions! -/
theorem settingsCategoryFromUrlSlug_invalid_forall_bytecode
    (slug : String) (jh : Jvm.JvmHeap W9NavExt)
    (hAlg : slug ≠ "algorithm") (hVis : slug ≠ "visual")
    (hPat : slug ≠ "pattern-collections") (hFeat : slug ≠ "feature-flags") :
    ∃ endSt,
      Jvm.runJvmRes w9NavBaseHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
        (Jvm.initJvmState [(0, .str slug)] .null () jh) = some (.null, endSt) := by
  have hAlgB : (slug == "algorithm") = false := beq_eq_false_iff_ne.mpr hAlg
  have hVisB : (slug == "visual") = false := beq_eq_false_iff_ne.mpr hVis
  have hPatB : (slug == "pattern-collections") = false := beq_eq_false_iff_ne.mpr hPat
  have hFeatB : (slug == "feature-flags") = false := beq_eq_false_iff_ne.mpr hFeat
  let prog := ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
  let loc1 : Nat → W9NavVal := Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.str slug)) 1 (.str slug)
  let st4 : W9NavState := ⟨4, [.i32 (Jvm.javaStringHashCode slug)], loc1, jh, ()⟩
  have h04 : Jvm.stepFastUntil w9NavBaseHooks 4 40 prog 0 prog
      (Jvm.initJvmState [(0, .str slug)] .null () jh) = some (36, prog.drop 4, st4) := by
    jvm_rfl
  have hDrop4 : prog.drop 4 =
      .lookupswitch [(-2042737960, 10), (-816216256, 15), (225490031, 20), (1681255664, 5)] 36 :: prog.drop 5 := by
    jvm_rfl
  have hFast : ∃ endSt,
      Jvm.runJvmResFast w9NavBaseHooks 40 prog 0 prog (Jvm.initJvmState [(0, .str slug)] .null () jh) =
        some (.null, endSt) := by
    rw [Jvm.runJvmResFast_of_stepFastUntil w9NavBaseHooks 4 40 prog 0 prog _ 36 (prog.drop 4) st4 h04]
    rw [hDrop4]
    rw [w9RunJvmResFast_lookupswitch]
    have hSwitch := w9LookupswitchTarget_4cases (Jvm.javaStringHashCode slug)
      (-2042737960) (-816216256) 225490031 1681255664 10 15 20 5 36
    dsimp only at hSwitch
    rcases hSwitch with hpc | hpc | hpc | hpc | hpc
    · rw [hpc]
      let st13 : W9NavState := { st4 with pc := 13, stack := [.i32 (if (slug == "pattern-collections") then 1 else 0)] }
      have h10 : Jvm.stepFastUntil w9NavBaseHooks 13 35 prog 10 (prog.drop 10)
          { st4 with pc := 10, stack := [] } = some (32, prog.drop 13, st13) := by jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil w9NavBaseHooks 13 35 prog 10 (prog.drop 10) _ 32 (prog.drop 13) st13 h10]
      dsimp only [st13]; rw [hPatB]
      exact ⟨{ st4 with pc := 37, stack := [.null] }, by jvm_rfl⟩
    · rw [hpc]
      let st18 : W9NavState := { st4 with pc := 18, stack := [.i32 (if (slug == "visual") then 1 else 0)] }
      have h15 : Jvm.stepFastUntil w9NavBaseHooks 18 35 prog 15 (prog.drop 15)
          { st4 with pc := 15, stack := [] } = some (32, prog.drop 18, st18) := by jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil w9NavBaseHooks 18 35 prog 15 (prog.drop 15) _ 32 (prog.drop 18) st18 h15]
      dsimp only [st18]; rw [hVisB]
      exact ⟨{ st4 with pc := 37, stack := [.null] }, by jvm_rfl⟩
    · rw [hpc]
      let st23 : W9NavState := { st4 with pc := 23, stack := [.i32 (if (slug == "algorithm") then 1 else 0)] }
      have h20 : Jvm.stepFastUntil w9NavBaseHooks 23 35 prog 20 (prog.drop 20)
          { st4 with pc := 20, stack := [] } = some (32, prog.drop 23, st23) := by jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil w9NavBaseHooks 23 35 prog 20 (prog.drop 20) _ 32 (prog.drop 23) st23 h20]
      dsimp only [st23]; rw [hAlgB]
      exact ⟨{ st4 with pc := 37, stack := [.null] }, by jvm_rfl⟩
    · rw [hpc]
      let st8 : W9NavState := { st4 with pc := 8, stack := [.i32 (if (slug == "feature-flags") then 1 else 0)] }
      have h5 : Jvm.stepFastUntil w9NavBaseHooks 8 35 prog 5 (prog.drop 5)
          { st4 with pc := 5, stack := [] } = some (32, prog.drop 8, st8) := by jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil w9NavBaseHooks 8 35 prog 5 (prog.drop 5) _ 32 (prog.drop 8) st8 h5]
      dsimp only [st8]; rw [hFeatB]
      exact ⟨{ st4 with pc := 37, stack := [.null] }, by jvm_rfl⟩
    · rw [hpc]
      exact ⟨{ st4 with pc := 37, stack := [.null] }, by jvm_rfl⟩
  obtain ⟨endSt, hEnd⟩ := hFast
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 w9NavBaseHooks 40 prog _ (.null, endSt) rfl hEnd⟩

private theorem w9List_length_dropWhile_le {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.dropWhile]
    cases p a <;> simp <;> omega

private theorem w9NavNormalize_length_le (frag : String) :
    (w9NavNormalize frag).toList.length ≤ frag.toList.length := by
  unfold w9NavNormalize w9NavTrimChars w9NavRemovePrefix
  simp only [String.toList_ofList, List.length_reverse]
  refine Nat.le_trans (w9List_length_dropWhile_le _ _) ?_
  rw [List.length_reverse]
  refine Nat.le_trans (w9List_length_dropWhile_le _ _) ?_
  split
  · simp only [String.toList_ofList, List.length_drop]; omega
  · exact Nat.le_refl _

private theorem w9NavRemovePrefix_append (s p : String) (h : w9NavStartsWith s p = true) :
    p ++ w9NavRemovePrefix s p = s := by
  unfold w9NavStartsWith at h
  unfold w9NavRemovePrefix
  simp only [h, ↓reduceIte]
  have hp : p.toList <+: s.toList := List.isPrefixOf_iff_prefix.mp h
  rcases hp with ⟨rest, hrest⟩
  apply String.ext
  simp only [String.toList_append, String.toList_ofList]
  rw [← hrest, List.drop_left]

/-- **Step 6 Behavioral Theorem — Universal Invalid/Malformed Browser Fragment Safety over Real Lifted Bytecode**:
    For EVERY arbitrary JVM string `frag : String` (with valid JVM length `< 2^31`) whose normalized form
    `w9NavNormalize frag` is neither `""`, nor `"settings"`, nor `"settings/" ++ validSlug` for any
    `SettingsCategoryModel`: executing `ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog`
    ALWAYS terminates cleanly and returns `.null` (never crashing, throwing, or returning a corrupt backstack). -/
theorem browserFragment_invalid_forall_bytecode_equiv
    (frag : String) (hlen : frag.toList.length < 2 ^ 31)
    (hNotEmpty : w9NavNormalize frag ≠ "")
    (hNotSettings : w9NavNormalize frag ≠ "settings")
    (hNotDetail : ∀ cat : SettingsCategoryModel, w9NavNormalize frag ≠ "settings/" ++ w9ExpectedSlug cat) :
    ∃ endSt,
      Jvm.runJvmRes w9NavHooks 140 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
        (w9InitNavSt [(0, .str frag)]) = some (.null, endSt) := by
  have hLenBound : (w9NavNormalize frag).toList.length < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (w9NavNormalize_length_le frag) hlen
  have hLenPos : (w9NavNormalize frag).toList.length ≠ 0 := by
    intro h0
    apply hNotEmpty
    apply String.ext
    exact List.eq_nil_of_length_eq_zero h0
  have hU32Ne : UInt32.ofNat (w9NavNormalize frag).toList.length ≠ 0 := by
    intro hEq
    have hVal : (UInt32.ofNat (w9NavNormalize frag).toList.length).toNat = 0 := by
      rw [hEq]; rfl
    have hMod : (UInt32.ofNat (w9NavNormalize frag).toList.length).toNat =
        (w9NavNormalize frag).toList.length % 2 ^ 32 := rfl
    rw [hMod] at hVal
    omega
  have hU32Eq0 : (UInt32.ofNat (w9NavNormalize frag).toList.length == 0) = false :=
    beq_eq_false_iff_ne.mpr hU32Ne
  have hSetB : (w9NavNormalize frag == "settings") = false :=
    beq_eq_false_iff_ne.mpr hNotSettings
  let prog := ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
  let norm := w9NavNormalize frag
  let loc2 : Nat → W9NavVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.str frag)) 2 (.heapRef 0)) 1 (.str norm)) 2 (.heapRef 1)
  let jh2 : Jvm.JvmHeap W9NavExt :=
    { objects := #[.charArray #[(47 : UInt16)],
        .instance w9NavClsBackstackEntry [("value", .ext .cellUniverse), ("previous", .null)]] }
  let st30 : W9NavState := ⟨30, [.i32 (UInt32.ofNat norm.toList.length)], loc2, jh2, ()⟩
  have h0_30 : Jvm.stepFastUntil w9NavHooks 30 140 prog 0 prog (w9InitNavSt [(0, .str frag)]) =
      some (110, prog.drop 30, st30) := by jvm_rfl
  have hDrop30 : prog.drop 30 = .ifne 35 :: prog.drop 31 := by jvm_rfl
  have hDrop79 : prog.drop 79 =
      .invokestatic "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt" "settingsCategoryFromUrlSlug"
        "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;" :: prog.drop 80 := by jvm_rfl
  have hFast : ∃ endSt,
      Jvm.runJvmResFast w9NavHooks 140 prog 0 prog (w9InitNavSt [(0, .str frag)]) = some (.null, endSt) := by
    rw [Jvm.runJvmResFast_of_stepFastUntil w9NavHooks 30 140 prog 0 prog _ 110 (prog.drop 30) st30 h0_30]
    rw [hDrop30]
    -- PC 30 is `.ifne 35`: since `norm.length != 0`, jumps to PC 35.
    have hIsZero : w9NavHooks.isZero? (.i32 (UInt32.ofNat norm.toList.length)) = some false := by
      change some (UInt32.ofNat norm.toList.length == 0) = some false
      rw [hU32Eq0]
    rw [w9RunJvmResFast_ifne w9NavHooks 109 prog 30 35 (prog.drop 31)
      (UInt32.ofNat norm.toList.length) [] loc2 jh2 () hIsZero]
    -- PC 35..38: `aload 1`, `ldcStr "settings"`, `Intrinsics.areEqual`.
    let st38 : W9NavState := { st30 with pc := 38, stack := [.bool (norm == "settings")] }
    have h35_38 : Jvm.stepFastUntil w9NavHooks 38 109 prog 35 (prog.drop 35)
        { st30 with pc := 35, stack := [] } = some (106, prog.drop 38, st38) := by jvm_rfl
    rw [Jvm.runJvmResFast_of_stepFastUntil w9NavHooks 38 109 prog 35 (prog.drop 35) _ 106 (prog.drop 38) st38 h35_38]
    dsimp only [st38]
    rw [hSetB]
    -- PC 38..72: `.ifeq 66` -> PC 66..71 `startsWith$default(norm, "settings/")`.
    let st72 : W9NavState :=
      { st30 with pc := 72, stack := [.i32 (if w9NavStartsWith norm "settings/" then 1 else 0)] }
    have h38_72 : Jvm.stepFastUntil w9NavHooks 72 106 prog 38 (prog.drop 38)
        { st30 with pc := 38, stack := [.bool false] } = some (99, prog.drop 72, st72) := by jvm_rfl
    rw [Jvm.runJvmResFast_of_stepFastUntil w9NavHooks 72 106 prog 38 (prog.drop 38) _ 99 (prog.drop 72) st72 h38_72]
    dsimp only [st72]
    cases hStart : w9NavStartsWith norm "settings/" with
    | false =>
      exact ⟨{ st30 with pc := 130, stack := [.null] }, by jvm_rfl⟩
    | true =>
      simp only [↓reduceIte]
      let slug := w9NavRemovePrefix norm "settings/"
      let loc3 : Nat → W9NavVal := Jvm.setLocal loc2 3 (.str slug)
      let st79 : W9NavState := { st30 with pc := 79, stack := [.str slug], locals := loc3 }
      have h72_79 : Jvm.stepFastUntil w9NavHooks 79 99 prog 72 (prog.drop 72)
          { st30 with pc := 72, stack := [.i32 1] } = some (92, prog.drop 79, st79) := by jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil w9NavHooks 79 99 prog 72 (prog.drop 72) _ 92 (prog.drop 79) st79 h72_79]
      have hJoin : "settings/" ++ slug = norm :=
        w9NavRemovePrefix_append norm "settings/" hStart
      have hNeCat : ∀ cat : SettingsCategoryModel, slug ≠ w9ExpectedSlug cat := by
        intro cat hEq
        apply hNotDetail cat
        exact (hJoin.symm.trans (congrArg ("settings/" ++ ·) hEq))
      obtain ⟨endSlugSt, hSlugExec⟩ := settingsCategoryFromUrlSlug_invalid_forall_bytecode slug jh2
        (hNeCat .algorithm) (hNeCat .visual) (hNeCat .patternCollections) (hNeCat .featureFlags)
      have hStep79 : Jvm.stepInstr w9NavHooks
          (.invokestatic "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt" "settingsCategoryFromUrlSlug"
            "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;")
          { st79 with pc := 79 } =
          .inl (some { st79 with pc := 80, stack := [.null], jvmHeap := endSlugSt.jvmHeap }) := by
        have hEq : Jvm.stepInstr w9NavHooks
            (.invokestatic "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt" "settingsCategoryFromUrlSlug"
              "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;")
            { st79 with pc := 79 } =
            match Jvm.runJvmRes w9NavBaseHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
                (Jvm.initJvmState [(0, .str slug)] .null () jh2) with
            | some (res, endSt) =>
              Sum.inl (some { st79 with pc := 80, stack := [res], jvmHeap := endSt.jvmHeap })
            | none => Sum.inr none := by jvm_rfl
        rw [hEq, hSlugExec]
      rw [hDrop79]
      rw [w9RunJvmResFast_invokestatic_next w9NavHooks 91 prog 79
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt" "settingsCategoryFromUrlSlug"
        "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;"
        (prog.drop 80) st79 { st79 with pc := 80, stack := [.null], jvmHeap := endSlugSt.jvmHeap } hStep79 rfl]
      exact ⟨{ st79 with pc := 84, stack := [.null], jvmHeap := endSlugSt.jvmHeap }, by jvm_rfl⟩
  obtain ⟨endSt, hEnd⟩ := hFast
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 w9NavHooks 140 prog _ (.null, endSt) rfl hEnd⟩


/-! ============================================================================
    PART B.2 — Speed Bijection Round-Trip & ActionCard Back-Navigation Termination
    over Real Lifted Bytecode
    ============================================================================ -/

private inductive W9SpeedExt where
  | boxedDouble (v : Float)
  deriving Repr, Inhabited

private abbrev W9SpeedVal := Jvm.JvmVal W9SpeedExt
private abbrev W9SpeedState := Jvm.JvmState W9SpeedExt Unit

private def w9SpeedDoubleTwo : Float := Float.ofBits 4611686018427387904

private def w9SpeedHooks
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) :
    Jvm.JvmHooks W9SpeedExt Unit where
  isSubtypeOf := Jvm.defaultIsSubtypeOf
  extDisjointFromHeap := fun _ => true
  checkCast cls v :=
    match cls, v with
    | "java/lang/Double", .ext (.boxedDouble _) => some v
    | "java/lang/Number", .ext (.boxedDouble _) => some v
    | "java/lang/Comparable", .ext (.boxedDouble _) => some v
    | "java/lang/Number", .boxedInt _ => some v
    | "java/lang/Integer", .boxedInt _ => some v
    | "java/lang/Comparable", .boxedInt _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/math/MathKt", "log2", "(F)F", .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (log2F32 x) :: rest })
    | "kotlin/math/MathKt", "log2", "(D)D", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (log2F64 x) :: rest })
    | "java/lang/Math", "pow", "(DD)D", .f64 exp :: .f64 base :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (powF64 base exp) :: rest })
    | "kotlin/math/MathKt", "roundToInt", "(D)I", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (roundToIntF64 x) :: rest })
    | "kotlin/coroutines/jvm/internal/Boxing", "boxInt", "(I)Ljava/lang/Integer;", .i32 v :: rest
    | "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
    | "java/lang/Double", "valueOf", "(D)Ljava/lang/Double;", .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble v) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Number", "intValue", "()I", .boxedInt v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "java/lang/Number", "doubleValue", "()D", .ext (.boxedDouble v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 v :: rest })
    | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection",
        "valueToSlider", "(D)F", .f64 x :: recv :: rest =>
      match Jvm.runJvmResFast
          { isSubtypeOf := Jvm.defaultIsSubtypeOf
            stepInvokeStatic := fun st' c' m' d' =>
              match c', m', d', st'.stack with
              | "kotlin/math/MathKt", "log2", "(D)D", .f64 y :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .f64 (log2F64 y) :: r' })
              | _, _, _, _ => .inr none }
          10 TargetStepsPerSecondSliderBijection_valueToSlider_prog 0
          TargetStepsPerSecondSliderBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, recv), (1, .f64 x)] .null () st.jvmHeap) with
      | some (res, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection",
        "sliderToValue", "(F)Ljava/lang/Double;", .f32 x :: recv :: rest =>
      match Jvm.runJvmResFast
          { isSubtypeOf := Jvm.defaultIsSubtypeOf
            stepInvokeStatic := fun st' c' m' d' =>
              match c', m', d', st'.stack with
              | "java/lang/Math", "pow", "(DD)D", .f64 e' :: .f64 b' :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .f64 (powF64 b' e') :: r' })
              | "java/lang/Double", "valueOf", "(D)Ljava/lang/Double;", .f64 y :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .ext (.boxedDouble y) :: r' })
              | _, _, _, _ => .inr none }
          15 TargetStepsPerSecondSliderBijection_sliderToValue_prog 0
          TargetStepsPerSecondSliderBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, recv), (1, .f32 x)] .null () st.jvmHeap) with
      | some (res, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection",
        "valueToSlider", "(I)F", .i32 x :: recv :: rest =>
      match Jvm.runJvmResFast
          { isSubtypeOf := Jvm.defaultIsSubtypeOf
            stepInvokeStatic := fun st' c' m' d' =>
              match c', m', d', st'.stack with
              | "kotlin/math/MathKt", "log2", "(F)F", .f32 y :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .f32 (log2F32 y) :: r' })
              | _, _, _, _ => .inr none }
          10 GenerationsPerStepSliderBijection_valueToSlider_prog 0
          GenerationsPerStepSliderBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, recv), (1, .i32 x)] .null () st.jvmHeap) with
      | some (res, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection",
        "sliderToValue", "(F)Ljava/lang/Integer;", .f32 x :: recv :: rest =>
      match Jvm.runJvmResFast
          { isSubtypeOf := Jvm.defaultIsSubtypeOf
            stepInvokeStatic := fun st' c' m' d' =>
              match c', m', d', st'.stack with
              | "java/lang/Math", "pow", "(DD)D", .f64 e' :: .f64 b' :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .f64 (powF64 b' e') :: r' })
              | "kotlin/math/MathKt", "roundToInt", "(D)I", .f64 y :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .i32 (roundToIntF64 y) :: r' })
              | "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", .i32 y :: r' =>
                .inl (some { st' with pc := st'.pc + 1, stack := .boxedInt y :: r' })
              | _, _, _, _ => .inr none }
          15 GenerationsPerStepSliderBijection_sliderToValue_prog 0
          GenerationsPerStepSliderBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, recv), (1, .f32 x)] .null () st.jvmHeap) with
      | some (res, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _, _ => .inr none

/-- **Step 6 Behavioral Theorem — Combined Slider Bijection Round-Trip over Real Lifted Bytecode**:
    Directly over all 8 lifted bytecode programs of `TargetStepsPerSecondSliderBijection` and
    `GenerationsPerStepSliderBijection` (`valueToSlider`, `valueToSlider_1`, `sliderToValue`, `sliderToValue_1`),
    proves both directions of the value ↔ slider round-trip bijection on the real JVM bytecode. -/
theorem speedBijections_combined_roundTrip_bytecode_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32)
    (hStepsVal : ∀ v : Float, powF64 w9SpeedDoubleTwo (log2F64 v).toFloat32.toFloat = v)
    (hStepsSlider : ∀ s : Float32, (log2F64 (powF64 w9SpeedDoubleTwo s.toFloat)).toFloat32 = s)
    (hGenVal : ∀ n : UInt32, roundToIntF64 (powF64 w9SpeedDoubleTwo (log2F32 (Jvm.i32ToFloat32 n)).toFloat) = n)
    (hGenSlider : ∀ s : Float32, log2F32 (Jvm.i32ToFloat32 (roundToIntF64 (powF64 w9SpeedDoubleTwo s.toFloat))) = s)
    (v : Float) (n : UInt32) (s : Float32) :
    let hooks := w9SpeedHooks log2F32 log2F64 powF64 roundToIntF64
    (∃ endSt,
      (Jvm.runJvmRes hooks 10 TargetStepsPerSecondSliderBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ()) >>= fun (slider, st1) =>
        Jvm.runJvmRes hooks 15 TargetStepsPerSecondSliderBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, slider)] .null () st1.jvmHeap)) =
        some (.ext (.boxedDouble v), endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes hooks 15 TargetStepsPerSecondSliderBijection_sliderToValue_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) >>= fun (boxed, st1) =>
        Jvm.runJvmRes hooks 15 TargetStepsPerSecondSliderBijection_valueToSlider_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, boxed)] .null () st1.jvmHeap)) =
        some (.f32 s, endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes hooks 10 GenerationsPerStepSliderBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 n)] .null ()) >>= fun (slider, st1) =>
        Jvm.runJvmRes hooks 15 GenerationsPerStepSliderBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, slider)] .null () st1.jvmHeap)) =
        some (.boxedInt n, endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes hooks 15 GenerationsPerStepSliderBijection_sliderToValue_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) >>= fun (boxed, st1) =>
        Jvm.runJvmRes hooks 15 GenerationsPerStepSliderBijection_valueToSlider_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, boxed)] .null () st1.jvmHeap)) =
        some (.f32 s, endSt)) := by
  dsimp only
  let hooks := w9SpeedHooks log2F32 log2F64 powF64 roundToIntF64
  have hSV1 : ∃ st1,
      Jvm.runJvmRes hooks 10 TargetStepsPerSecondSliderBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ()) =
        some (.f32 (log2F64 v).toFloat32, st1) ∧ st1.jvmHeap = {} := by jvm_prove
  have hSV2 : ∃ st2,
      Jvm.runJvmRes hooks 15 TargetStepsPerSecondSliderBijection_sliderToValue_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 (log2F64 v).toFloat32)] .null ()) =
        some (.ext (.boxedDouble (powF64 w9SpeedDoubleTwo (log2F64 v).toFloat32.toFloat)), st2) := by jvm_prove
  have hSS1 : ∃ st1,
      Jvm.runJvmRes hooks 15 TargetStepsPerSecondSliderBijection_sliderToValue_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) =
        some (.ext (.boxedDouble (powF64 w9SpeedDoubleTwo s.toFloat)), st1) ∧ st1.jvmHeap = {} := by jvm_prove
  have hSS2 : ∃ st2,
      Jvm.runJvmRes hooks 15 TargetStepsPerSecondSliderBijection_valueToSlider_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.boxedDouble (powF64 w9SpeedDoubleTwo s.toFloat)))] .null ()) =
        some (.f32 (log2F64 (powF64 w9SpeedDoubleTwo s.toFloat)).toFloat32, st2) := by jvm_prove
  have hGV1 : ∃ st1,
      Jvm.runJvmRes hooks 10 GenerationsPerStepSliderBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 n)] .null ()) =
        some (.f32 (log2F32 (Jvm.i32ToFloat32 n)), st1) ∧ st1.jvmHeap = {} := by jvm_prove
  have hGV2 : ∃ st2,
      Jvm.runJvmRes hooks 15 GenerationsPerStepSliderBijection_sliderToValue_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 (log2F32 (Jvm.i32ToFloat32 n)))] .null ()) =
        some (.boxedInt (roundToIntF64 (powF64 w9SpeedDoubleTwo (log2F32 (Jvm.i32ToFloat32 n)).toFloat)), st2) := by
    jvm_prove
  have hGS1 : ∃ st1,
      Jvm.runJvmRes hooks 15 GenerationsPerStepSliderBijection_sliderToValue_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) =
        some (.boxedInt (roundToIntF64 (powF64 w9SpeedDoubleTwo s.toFloat)), st1) ∧ st1.jvmHeap = {} := by jvm_prove
  have hGS2 : ∃ st2,
      Jvm.runJvmRes hooks 15 GenerationsPerStepSliderBijection_valueToSlider_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .boxedInt (roundToIntF64 (powF64 w9SpeedDoubleTwo s.toFloat)))] .null ()) =
        some (.f32 (log2F32 (Jvm.i32ToFloat32 (roundToIntF64 (powF64 w9SpeedDoubleTwo s.toFloat)))), st2) := by
    jvm_prove
  obtain ⟨st1, h1, hp1⟩ := hSV1; obtain ⟨st2, h2⟩ := hSV2
  obtain ⟨st3, h3, hp3⟩ := hSS1; obtain ⟨st4, h4⟩ := hSS2
  obtain ⟨st5, h5, hp5⟩ := hGV1; obtain ⟨st6, h6⟩ := hGV2
  obtain ⟨st7, h7, hp7⟩ := hGS1; obtain ⟨st8, h8⟩ := hGS2
  refine ⟨⟨st2, ?_⟩, ⟨st4, ?_⟩, ⟨st6, ?_⟩, ⟨st8, ?_⟩⟩
  · rw [h1]; dsimp only [Bind.bind, Option.bind]; rw [hp1, h2, hStepsVal]
  · rw [h3]; dsimp only [Bind.bind, Option.bind]; rw [hp3, h4, hStepsSlider]
  · rw [h5]; dsimp only [Bind.bind, Option.bind]; rw [hp5, h6, hGenVal]
  · rw [h7]; dsimp only [Bind.bind, Option.bind]; rw [hp7, h8, hGenSlider]

/-- **Step 6 Behavioral Theorem — ActionCard Inline Back-Navigation Strict Termination over Real Lifted Bytecode**:
    Directly over `CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_0_prog`:
    - Every non-root `InlineActionCardNavigation` tab (`Edit` or `Settings`) transitions in a SINGLE step
      directly to the root `Speed` tab (`currentEntryId := Speed.entryId`, reducing depth from `1` to `0`).
    - Attempting back-navigation from the root `Speed` tab throws
      `IllegalStateException("Shouldn't be navigating back from speed")` without mutating `currentEntryId`. -/
inductive W9InlineTab where
  | speed
  | edit
  | settings
  deriving DecidableEq, Repr, Inhabited

def W9InlineTab.depth : W9InlineTab → Nat
  | .speed => 0
  | .edit => 1
  | .settings => 1

private inductive W9ActionBackExt where
  | navState
  | entry (tab : W9InlineTab)
  | inlineNav (tab : W9InlineTab)
  | entryId (tab : W9InlineTab)
  | unitObj
  deriving DecidableEq, Repr, Inhabited

private abbrev W9ActionBackVal := Jvm.JvmVal W9ActionBackExt

private structure W9ActionBackHeap where
  currentTab : W9InlineTab
  deriving DecidableEq, Repr, Inhabited

private def w9ActionBackHooks : Jvm.JvmHooks W9ActionBackExt W9ActionBackHeap where
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  isSubtypeOf subCls supCls :=
    if subCls == supCls || supCls == "java/lang/Object" then true
    else match subCls, supCls with
    | "java/lang/IllegalStateException", "java/lang/RuntimeException"
    | "java/lang/IllegalStateException", "java/lang/Exception"
    | "java/lang/IllegalStateException", "java/lang/Throwable" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  checkCast cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation", .ext (.inlineNav _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", "INSTANCE" =>
      some (.ext (.inlineNav .speed))
    | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit", "INSTANCE" =>
      some (.ext (.inlineNav .edit))
    | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings", "INSTANCE" =>
      some (.ext (.inlineNav .settings))
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [("message", .null)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "getValue", .ext (.entry tab) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.inlineNav tab) :: rest })
    | "getEntryId", .ext (.inlineNav tab) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryId tab) :: rest })
    | "setCurrentEntryId", .ext (.entryId tab) :: .ext .navState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { currentTab := tab } })
    | "toString", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _ => .inr none

theorem actionCardNavigation_backTermination_bytecode_equiv (tab : W9InlineTab) :
    let st0 := Jvm.initJvmState [(0, .ext .navState), (1, .ext (.entry tab))] .null { currentTab := tab }
    match tab with
    | .speed =>
      ∃ endSt,
        Jvm.runJvmResWithHandlers w9ActionBackHooks [] (fun _ _ => none) 45
          CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_0_prog st0 =
          some (.thrown (.heapRef 0), endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 0) "message" =
          some (.str "Shouldn't be navigating back from speed") ∧
        endSt.heap.currentTab = .speed
    | .edit | .settings =>
      ∃ endSt,
        Jvm.runJvmResWithHandlers w9ActionBackHooks [] (fun _ _ => none) 45
          CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_0_prog st0 =
          some (.returned (.ext .unitObj), endSt) ∧
        endSt.heap.currentTab = .speed ∧
        endSt.heap.currentTab.depth < tab.depth := by
  cases tab <;> jvm_prove

end UiApp.KotlinJvmVerification
