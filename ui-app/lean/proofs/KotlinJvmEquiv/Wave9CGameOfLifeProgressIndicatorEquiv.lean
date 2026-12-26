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
    Wave 9C — `GameOfLifeProgressIndicatorKt` (9 progs, 965 instrs) +
    All 4 Coroutine Inner Classes (20 progs + 1 handler table, 274 instrs) +
    End-to-End Chaining from Wave 9B's `GameOfLifeProgressIndicator`
    ============================================================================ -/

private def w9cClsProgInd : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator"

private def w9cClsProgIndKt : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt"

private def w9cClsProgInd11 : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicator$1$1"

private def w9cClsFg11 : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1"

private def w9cClsFg111 : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1"

private def w9cClsFg1111 : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1$1"

private def w9cClsVpFixed : String :=
  "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed"

/-- Pure representation of a Compose `Modifier` chain built inside `GameOfLifeProgressIndicator`. -/
inductive W9CModExpr where
  | nullMod
  | companion
  | custom (id : Nat)
  | sized (inner : W9CModExpr) (dp : Float32)
  | clipped (inner : W9CModExpr)
  | progressSem (inner : W9CModExpr)
  | clearSem (inner : W9CModExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of an `OscillatorPattern` bounding box `(width, height)` and seed ID. -/
structure W9COscPattern where
  id : Nat
  seedCellStateId : Nat
  width : UInt32
  height : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Pure IEEE-754 `Float32` packed `Offset` formula from `GameOfLifeProgressIndicator.kt:160-163`:
    `Offset((width - 1) / 2f, (height - 1) / 2f)`. -/
def w9cProgressOffset (w h : UInt32) : UInt64 :=
  let ox : Float32 := Jvm.i32ToFloat32 (w - 1) / Float32.ofBits 1073741824
  let oy : Float32 := Jvm.i32ToFloat32 (h - 1) / Float32.ofBits 1073741824
  let lx : UInt64 := UInt64.ofBitVec ((ox.toBits.toBitVec).signExtend 64)
  let ly : UInt64 := UInt64.ofBitVec ((oy.toBits.toBitVec).signExtend 64)
  (lx <<< 32) ||| (ly &&& 4294967295)

/-- Pure IEEE-754 `Float32` scale formula from `GameOfLifeProgressIndicator.kt:164-167`:
    `1f / max(width, height)`. -/
def w9cProgressScale (w h : UInt32) : Float32 :=
  let m : UInt32 := if w.toBitVec.slt h.toBitVec then h else w
  Float32.ofBits 1065353216 / Jvm.i32ToFloat32 m

/-- Record of an `ImmutableCellWindow` call made by `GameOfLifeProgressIndicator(pattern, gameOfLifeState, modifier)`. -/
structure W9CImmCellWindowCall where
  cellWindowId : Nat
  gameOfLifeStateId : Nat
  offsetBits : UInt64
  scaleBits : UInt32
  modifier : W9CModExpr
  cellDpSizeBits : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `LaunchedEffect` call. -/
inductive W9CLaunchedEffectCall where
  | mutatorEffect (mutatorId : Nat)
  | foregroundEffect (lifecycleOwnerId : Nat) (stateId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Record of a recomposition scope lambda registered via `ScopeUpdateScope.updateScope`. -/
inductive W9CScopeLambda where
  | outerIndicator (wId rId clId aId dId : Nat) (modExpr : W9CModExpr) (changed defMask : UInt32)
  | innerIndicator (wId : Nat) (pat : W9COscPattern) (golsId : Nat) (modExpr : W9CModExpr) (changed defMask : UInt32)
  | foregroundEffect (stateId : Nat) (changed : UInt32)
  | invokeWrapper (recvAddr : Nat) (modExpr : W9CModExpr) (changed defMask : UInt32)
  deriving DecidableEq, Repr, Inhabited

private inductive W9CProgExt where
  | provider (kind : Nat) (id : Nat)
  | cellWindow (id : Nat)
  | random (id : Nat)
  | clock (id : Nat)
  | algorithm (id : Nat)
  | dispatchers (id : Nat)
  | modifier (expr : W9CModExpr)
  | oscillatorCompanion
  | oscillatorList (pats : List W9COscPattern)
  | oscillator (pat : W9COscPattern)
  | intRect (w h : UInt32)
  | cellState (id : Nat)
  | temporalState (id : Nat)
  | mutator (id : Nat)
  | lifecycleOwner (id : Nat)
  | lifecycleStateStarted
  | localLifecycleOwner
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | coroutineContext (hasPolicy : Bool) (policyId : Nat)
  | infinitePolicyKey
  | infinitePolicy (id : Nat)
  | wrappedCont (id : Nat)
  | composer
  | composerEmpty
  | scopeUpdateScope
  | uuidCompanion
  | uuid (n : Nat)
  | noSelection
  | viewportState (offsetBits : UInt64) (scale : Float32)
  | interactionState (offsetBits : UInt64) (scale : Float32)
  | clearSemLam
  | scopeLam (lam : W9CScopeLambda)
  | semanticsReceiver
  | coroutineSuspended
  | unitObj
  | failureResult (exMsg : String)
  | thrownEx (exMsg : String)
  deriving Repr, Inhabited

private abbrev W9CProgVal := Jvm.JvmVal W9CProgExt

private def w9cToModExpr : W9CProgVal → Option W9CModExpr
  | .null => some .nullMod
  | .ext (.modifier e) => some e
  | _ => none

private structure W9CProgHeap where
  /-- Whether Composer reports parameters as changed (`changed` / `changedInstance`). -/
  paramsChanged : Bool := true
  /-- Whether Composer is inserting. -/
  inserting : Bool := false
  /-- Whether `endRestartGroup` returns `null` (`true`) or `scopeUpdateScope` (`false`). -/
  returnNullScope : Bool := false
  /-- Available oscillator patterns returned by `OscillatorPattern._values`. -/
  patterns : List W9COscPattern := [{ id := 0, seedCellStateId := 10, width := 3, height := 3 }]
  /-- Index returned by `random.nextInt(size)`. -/
  nextIntResult : UInt32 := 0
  /-- `LocalLifecycleOwner.current` ID. -/
  lifecycleOwnerId : Nat := 5
  /-- Whether `coroutineContext[InfiniteAnimationPolicy]` is present. -/
  hasInfinitePolicy : Bool := false
  /-- Policy ID when `hasInfinitePolicy = true`. -/
  infinitePolicyId : Nat := 1
  /-- Whether `mutator.update` suspends (`true`) or returns `Unit` (`false`). -/
  suspendOnUpdate : Bool := true
  /-- Whether `awaitCancellation` suspends (`true`) or returns normally (`false`). -/
  suspendOnAwaitCancel : Bool := true
  /-- Whether `repeatOnLifecycle` suspends (`true`) or completes immediately (`false`). -/
  suspendOnRepeat : Bool := true
  /-- Whether `withInfiniteAnimationPolicy` / `onInfiniteOperation` suspends (`true`), returns (`false`), or throws. -/
  suspendOnPolicy : Bool := true
  /-- Next UUID counter. -/
  nextUuid : Nat := 1
  /-- Recorded `startRestartGroup` keys. -/
  startedGroups : List UInt32 := []
  /-- Recorded `startMovableGroup` pattern IDs. -/
  movableGroupPatterns : List Nat := []
  /-- Count of `skipToGroupEnd` calls. -/
  skippedGroups : Nat := 0
  /-- Recorded `temporalGameOfLifeState.setIsRunning(b)` calls. -/
  runningUpdates : List (Nat × Bool) := []
  /-- Recorded `mutator.update()` calls. -/
  mutatorUpdateCalls : List Nat := []
  /-- Recorded `repeatOnLifecycle(ownerId, STARTED)` calls. -/
  repeatOnLifecycleCalls : List Nat := []
  /-- Recorded `InfiniteAnimationPolicy.onInfiniteOperation(policyId)` calls. -/
  policyCalls : List Nat := []
  /-- Recorded `LaunchedEffect` calls. -/
  launchedEffects : List W9CLaunchedEffectCall := []
  /-- Recorded `ImmutableCellWindow` calls. -/
  cellWindowCalls : List W9CImmCellWindowCall := []
  /-- Recorded `updateScope` registrations. -/
  updatedScopes : List W9CScopeLambda := []
  deriving Repr, Inhabited

private abbrev W9CProgState := Jvm.JvmState W9CProgExt W9CProgHeap

private def w9cProgInitState (slots : List (Nat × W9CProgVal))
    (hp : W9CProgHeap := {}) (jh : Jvm.JvmHeap W9CProgExt := {}) : W9CProgState :=
  Jvm.initJvmState slots .null hp jh

private def w9cProgClassNameOf? (jh : Jvm.JvmHeap W9CProgExt) : W9CProgVal → Option String
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance cls _) => some cls
    | _ => none
  | _ => none

private def w9cProgBeqRefExt : W9CProgExt → W9CProgExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .composer, .composer => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9cProgIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match subCls, supCls with
  | "java/lang/IllegalStateException", "java/lang/RuntimeException" => true
  | "java/lang/IllegalStateException", "java/lang/Exception" => true
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException" => true
  | "kotlin/KotlinNothingValueException", "java/lang/Exception" => true
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | c, "kotlin/coroutines/Continuation" =>
    c == w9cClsProgInd11 || c == w9cClsFg11 || c == w9cClsFg111 || c == w9cClsFg1111
  | c, "kotlin/jvm/functions/Function2" =>
    c == w9cClsProgInd11 || c == w9cClsFg11 || c == w9cClsFg111
  | c, "kotlin/jvm/functions/Function1" =>
    c == w9cClsFg1111
  | c, "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" =>
    c == w9cClsVpFixed
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9cProgExtInstanceOf (cls : String) (e : W9CProgExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .cellWindow _ => cls == "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow"
  | .random _ => cls == "kotlin/random/Random"
  | .clock _ => cls == "kotlin/time/Clock"
  | .algorithm _ => cls == "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | .dispatchers _ => cls == "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
  | .modifier _ => cls == "androidx/compose/ui/Modifier"
  | .oscillator _ => cls == "com/alexvanyo/composelife/patterns/OscillatorPattern"
  | .temporalState _ =>
    cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState" ||
    cls == "com/alexvanyo/composelife/model/GameOfLifeState"
  | .mutator _ => cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator"
  | .lifecycleOwner _ => cls == "androidx/lifecycle/LifecycleOwner"
  | .localLifecycleOwner => cls == "androidx/compose/runtime/CompositionLocal"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ | .wrappedCont _ => cls == "kotlin/coroutines/Continuation"
  | .infinitePolicyKey => cls == "kotlin/coroutines/CoroutineContext$Key"
  | .infinitePolicy _ => cls == "androidx/compose/ui/platform/InfiniteAnimationPolicy"
  | .clearSemLam => cls == "kotlin/jvm/functions/Function1"
  | .thrownEx _ => cls == "java/lang/Throwable" || cls == "java/lang/Exception"
  | _ => false

private def w9cProgExtCheckCast (cls : String) (e : W9CProgExt) : Option W9CProgVal :=
  if w9cProgExtInstanceOf cls e then some (.ext e) else none

private def w9cProgNewClassFields (cls : String) : List (String × W9CProgVal) :=
  if cls == w9cClsProgInd11 then
    [("label", .i32 0), ("$temporalGameOfLifeStateMutator", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == w9cClsFg11 then
    [("label", .i32 0), ("$lifecycleOwner", .null), ("$temporalGameOfLifeState", .null),
     ("arity", .i32 0), ("completion", .null)]
  else if cls == w9cClsFg111 then
    [("label", .i32 0), ("$temporalGameOfLifeState", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == w9cClsFg1111 then
    [("label", .i32 0), ("$temporalGameOfLifeState", .null), ("arity", .i32 0), ("completion", .null)]
  else if cls == "java/lang/IllegalStateException" then
    [("message", .null)]
  else []

/-- Throw hook for `ResultKt.throwOnFailure` when passed `.ext (.failureResult msg)` inside a `try/finally` block. -/
private def w9cProgThrowHook : Jvm.JvmThrowHook W9CProgExt W9CProgHeap := fun st instr =>
  match instr, st.stack with
  | .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V", .ext (.failureResult msg) :: _ =>
    some (.ext (.thrownEx msg), st.jvmHeap, st.heap)
  | _, _ => none

/-- Level-0 hooks for `GameOfLifeProgressIndicatorKt` and its 4 coroutine inner classes. -/
private def w9cProgHooks0 : Jvm.JvmHooks W9CProgExt W9CProgHeap where
  beqRefExt := w9cProgBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9cProgIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9cProgExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9cProgExtCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
    | "androidx/compose/ui/Modifier" =>
      if field == "Companion" then some (.ext (.modifier .companion)) else none
    | "androidx/compose/runtime/Composer" =>
      if field == "Companion" then some (.ext .composer) else none
    | "com/alexvanyo/composelife/patterns/OscillatorPattern" =>
      match field with
      | "Companion" => some (.ext .oscillatorCompanion)
      | "$stable" => some (.i32 0)
      | _ => none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator" =>
      if field == "$stable" then some (.i32 0) else none
    | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator" =>
      if field == "$stable" then some (.i32 0) else none
    | "androidx/lifecycle/Lifecycle$State" =>
      if field == "STARTED" then some (.ext .lifecycleStateStarted) else none
    | "androidx/compose/ui/platform/InfiniteAnimationPolicy" =>
      if field == "Key" then some (.ext .infinitePolicyKey) else none
    | "kotlin/uuid/Uuid" =>
      if field == "Companion" then some (.ext .uuidCompanion) else none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
      if field == "INSTANCE" then some (.ext .noSelection) else none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (w9cProgNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
      match method, st.stack with
      | "<init>", cont :: arity :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "arity" arity
        let h2 := h1.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method, st.stack with
      | "<init>", v :: vId :: sId :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "sessionId" sId
        let h2 := h1.writeField addr "valueId" vId
        let h3 := h2.writeField addr "value" v
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed" =>
      match method, st.stack with
      | "<init>", _marker :: _mask :: _sync :: vpSt :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "cellWindowViewportState" vpSt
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
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "kotlin/random/Random" =>
      match method, st.stack with
      | "nextInt", .i32 _bound :: .ext (.random _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.nextIntResult :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/patterns/OscillatorPattern" =>
      match method, st.stack with
      | "getSeedCellState", .ext (.oscillator pat) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState pat.seedCellStateId) :: rest })
      | "getBoundingBox-wpbbTek", .ext (.oscillator pat) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.intRect pat.width pat.height) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator" =>
      match method, st.stack with
      | "update", _cont :: .ext (.mutator mId) :: rest =>
        let hp' := { st.heap with mutatorUpdateCalls := st.heap.mutatorUpdateCalls ++ [mId] }
        let ret : W9CProgVal := if st.heap.suspendOnUpdate then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _ => .inr none
    | "kotlin/uuid/Uuid$Companion" =>
      match method, st.stack with
      | "random", .ext .uuidCompanion :: rest =>
        let n := st.heap.nextUuid
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid n) :: rest,
                             heap := { st.heap with nextUuid := n + 1 } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
        let hp' := { st.heap with startedGroups := st.heap.startedGroups ++ [key] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest, heap := hp' })
      | "changed", _val :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramsChanged then 1 else 0) :: rest })
      | "changedInstance", _val :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramsChanged then 1 else 0) :: rest })
      | "shouldExecute", .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        let hp' := { st.heap with skippedGroups := st.heap.skippedGroups + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "endRestartGroup", .ext .composer :: rest =>
        let ret : W9CProgVal := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _val :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "startMovableGroup", .ext (.oscillator pat) :: .i32 _key :: .ext .composer :: rest =>
        let hp' := { st.heap with movableGroupPatterns := st.heap.movableGroupPatterns ++ [pat.id] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "endMovableGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "consume", .ext .localLifecycleOwner :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lifecycleOwner st.heap.lifecycleOwnerId) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", .ext (.scopeLam lam) :: .ext .scopeUpdateScope :: rest =>
        let hp' := { st.heap with updatedScopes := st.heap.updatedScopes ++ [lam] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "java/util/List" =>
      match method, st.stack with
      | "size", .ext (.oscillatorList pats) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat pats.length) :: rest })
      | "get", .i32 idx :: .ext (.oscillatorList pats) :: rest =>
        match pats[idx.toNat]? with
        | some pat => .inl (some { st with pc := st.pc + 1, stack := .ext (.oscillator pat) :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState" =>
      match method, st.stack with
      | "setIsRunning", .i32 v :: .ext (.temporalState sId) :: rest =>
        let hp' := { st.heap with runningUpdates := st.heap.runningUpdates ++ [(sId, v != 0)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlin/coroutines/Continuation" =>
      match method, st.stack with
      | "getContext", _cont :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.coroutineContext st.heap.hasInfinitePolicy st.heap.infinitePolicyId) :: rest })
      | _, _ => .inr none
    | "kotlin/coroutines/CoroutineContext" =>
      match method, st.stack with
      | "get", .ext .infinitePolicyKey :: .ext (.coroutineContext hasPol polId) :: rest =>
        let ret : W9CProgVal := if hasPol then .ext (.infinitePolicy polId) else .null
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/platform/InfiniteAnimationPolicy" =>
      match method, st.stack with
      | "onInfiniteOperation", _cont :: _block :: .ext (.infinitePolicy polId) :: rest =>
        let hp' := { st.heap with policyCalls := st.heap.policyCalls ++ [polId] }
        let ret : W9CProgVal := if st.heap.suspendOnPolicy then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _ => .inr none
    | "dev/zacsweers/metro/Provider" =>
      match method, st.stack with
      | "invoke", .ext (.provider kind id) :: rest =>
        let ret : W9CProgVal :=
          match kind with
          | 0 => .ext (.cellWindow id)
          | 1 => .ext (.random id)
          | 2 => .ext (.clock id)
          | 3 => .ext (.algorithm id)
          | _ => .ext (.dispatchers id)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/patterns/OscillatorPatterns_desktopKt" =>
          match method, st.stack with
          | "get_values", .ext .oscillatorCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.oscillatorList st.heap.patterns) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateKt" =>
          match method, st.stack with
          | "rememberTemporalGameOfLifeState",
              _def :: _ch :: .ext .composer :: _targetSps :: _genPerStep :: _isRun :: .ext (.cellState seedId) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.temporalState seedId) :: rest })
          | "rememberTemporalGameOfLifeStateMutator",
              _ch :: .ext .composer :: _clk :: _alg :: _disp :: .ext (.temporalState sId) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mutator sId) :: rest })
          | _, _ => .inr none
        | "androidx/lifecycle/compose/LocalLifecycleOwnerKt" =>
          match method, st.stack with
          | "getLocalLifecycleOwner", rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .localLifecycleOwner :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/EffectsKt" =>
          match method, st.stack with
          | "LaunchedEffect", _ch :: .ext .composer :: _block :: .ext (.mutator mId) :: rest =>
            let hp' := { st.heap with launchedEffects := st.heap.launchedEffects ++ [.mutatorEffect mId] }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | "LaunchedEffect",
              _ch :: .ext .composer :: _block :: .ext (.temporalState sId) :: .ext (.lifecycleOwner loId) :: rest =>
            let hp' := { st.heap with launchedEffects := st.heap.launchedEffects ++ [.foregroundEffect loId sId] }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/Dp" =>
          match method, st.stack with
          | "constructor-impl", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/SizeKt" =>
          match method, st.stack with
          | "size-3ABfNKs", .f32 dp :: .ext (.modifier m) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.sized m dp)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/draw/ClipKt" =>
          match method, st.stack with
          | "clipToBounds", .ext (.modifier m) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.clipped m)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/ProgressSemanticsKt" =>
          match method, st.stack with
          | "progressSemantics", .ext (.modifier m) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.progressSem m)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/semantics/SemanticsModifierKt" =>
          match method, st.stack with
          | "clearAndSetSemantics", .ext .clearSemLam :: .ext (.modifier m) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.clearSem m)) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/CellWindow" =>
          match method, st.stack with
          | "getWidth-impl", .ext (.intRect w _h) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
          | "getHeight-impl", .ext (.intRect _w h) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset" =>
          match method, st.stack with
          | "constructor-impl", .i64 bits :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt" =>
          match method, st.stack with
          | "CellWindowViewportState-3MmeM6k", .f32 scale :: .i64 offBits :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.viewportState offBits scale) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt" =>
          match method, st.stack with
          | "CellWindowInteractionState", _sv :: .heapRef fixedAddr :: rest =>
            match st.jvmHeap.readField? (.heapRef fixedAddr) "cellWindowViewportState" with
            | some (.ext (.viewportState offBits scale)) =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.interactionState offBits scale) :: rest })
            | _ => .inr none
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
          match method, st.stack with
          | "ImmutableCellWindow-3xixttE",
              _ch :: .ext .composer :: .f32 cellDp :: .ext (.modifier modExpr) ::
              .ext (.interactionState offBits scale) :: .ext (.temporalState sId) :: .ext (.cellWindow wId) :: rest =>
            let call : W9CImmCellWindowCall :=
              { cellWindowId := wId, gameOfLifeStateId := sId,
                offsetBits := offBits, scaleBits := scale.toBits,
                modifier := modExpr, cellDpSizeBits := cellDp.toBits }
            let hp' := { st.heap with cellWindowCalls := st.heap.cellWindowCalls ++ [call] }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "kotlinx/coroutines/DelayKt" =>
          match method, st.stack with
          | "awaitCancellation", _cont :: rest =>
            let ret : W9CProgVal := if st.heap.suspendOnAwaitCancel then .ext .coroutineSuspended else .ext .unitObj
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
          | _, _ => .inr none
        | "androidx/lifecycle/RepeatOnLifecycleKt" =>
          match method, st.stack with
          | "repeatOnLifecycle", _cont :: _block :: .ext .lifecycleStateStarted :: .ext (.lifecycleOwner loId) :: rest =>
            let hp' := { st.heap with repeatOnLifecycleCalls := st.heap.repeatOnLifecycleCalls ++ [loId] }
            let ret : W9CProgVal := if st.heap.suspendOnRepeat then .ext .coroutineSuspended else .ext .unitObj
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
          | _, _ => .inr none
        | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
          match method, st.stack with
          | "wrapContinuation", _cont :: _arr :: _line :: _file :: _meth :: _cls :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.wrappedCont 0) :: rest })
          | _, _ => .inr none
        | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | [] =>
        .inl (some { st with pc := st.pc + 1, stack := [.ext .clearSemLam] })
      | .i32 defMask :: .i32 ch :: modVal :: .ext (.dispatchers dId) :: .ext (.algorithm aId) ::
          .ext (.clock clId) :: .ext (.random rId) :: .ext (.cellWindow wId) :: rest =>
        match w9cToModExpr modVal with
        | some mv =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.scopeLam (.outerIndicator wId rId clId aId dId mv ch defMask)) :: rest })
        | none => .inr none
      | .i32 defMask :: .i32 ch :: modVal :: .ext (.temporalState sId) ::
          .ext (.oscillator pat) :: .ext (.cellWindow wId) :: rest =>
        match w9cToModExpr modVal with
        | some mv =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.scopeLam (.innerIndicator wId pat sId mv ch defMask)) :: rest })
        | none => .inr none
      | .i32 ch :: .ext (.temporalState sId) :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.scopeLam (.foregroundEffect sId ch)) :: rest })
      | .i32 defMask :: .i32 ch :: modVal :: .heapRef addr :: rest =>
        match w9cToModExpr modVal with
        | some mv =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.scopeLam (.invokeWrapper addr mv ch defMask)) :: rest })
        | none => .inr none
      | _ => .inr none
    else .inr none

/-- Level-1 hooks: dispatches constructors of all 4 inner coroutine classes (`$1$1`, `ForegroundEffect$1$1`,
    `$1$1$1`, `$1$1$1$1`) and `Function1.invoke` on `$1$1$1$1` to their real lifted bytecode programs. -/
private def w9cProgHooks1 : Jvm.JvmHooks W9CProgExt W9CProgHeap :=
  { w9cProgHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicator$1$1" =>
        match method, st.stack with
        | "<init>", cont :: mutVal :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks0 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_init_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_init_prog
              (w9cProgInitState [(0, recv), (1, mutVal), (2, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1" =>
        match method, st.stack with
        | "<init>", cont :: tg :: lo :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks0 25
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_init_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_init_prog
              (w9cProgInitState [(0, recv), (1, lo), (2, tg), (3, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1" =>
        match method, st.stack with
        | "<init>", cont :: tg :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks0 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_init_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_init_prog
              (w9cProgInitState [(0, recv), (1, tg), (2, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1$1" =>
        match method, st.stack with
        | "<init>", cont :: tg :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks0 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_init_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_init_prog
              (w9cProgInitState [(0, recv), (1, tg), (2, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | _ => w9cProgHooks0.stepInvokeSpecial st cls method desc }

/-- Level-2 hooks: dispatches `create` / `invokeSuspend` / `invoke` of all 4 inner coroutine classes,
    `withInfiniteAnimationPolicy`, and inner `GameOfLifeProgressIndicator` / `ForegroundEffect` composables
    directly to their real lifted bytecode programs. -/
private def w9cProgHooks2 : Jvm.JvmHooks W9CProgExt W9CProgHeap :=
  { w9cProgHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicator$1$1" =>
        match method, st.stack with
        | "create", cont :: obj :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 25
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_create_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_create_prog
              (w9cProgInitState [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "invokeSuspend", arg :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 50
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invokeSuspend_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invokeSuspend_prog
              (w9cProgInitState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1$1" =>
        match method, st.stack with
        | "create", cont :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 25
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_create_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_create_prog
              (w9cProgInitState [(0, recv), (1, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "invokeSuspend", arg :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 50
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invokeSuspend_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invokeSuspend_prog
              (w9cProgInitState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1" =>
        match method, st.stack with
        | "create", cont :: obj :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 25
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_create_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_create_prog
              (w9cProgInitState [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1" =>
        match method, st.stack with
        | "create", cont :: obj :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 25
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_create_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_create_prog
              (w9cProgInitState [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "invokeSuspend", arg :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 55
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invokeSuspend_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invokeSuspend_prog
              (w9cProgInitState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | _ => w9cProgHooks1.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt" =>
        match method, desc, st.stack with
        | "GameOfLifeProgressIndicatorForegroundEffect", _, ch :: comp :: tg :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 200
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_prog
              (w9cProgInitState [(0, tg), (1, comp), (2, ch)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "GameOfLifeProgressIndicator",
          "(Lcom/alexvanyo/composelife/ui/cells/ImmutableCellWindow;Lcom/alexvanyo/composelife/patterns/OscillatorPattern;Lcom/alexvanyo/composelife/model/GameOfLifeState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V",
          defMask :: ch :: comp :: modVal :: gols :: pat :: cw :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 400
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_prog
              (w9cProgInitState
                [(0, cw), (1, pat), (2, gols), (3, modVal), (4, comp), (5, ch), (6, defMask)]
                st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "withInfiniteAnimationPolicy", _, cont :: blk :: rest =>
          match Jvm.runJvmResFast w9cProgHooks1 90
              GameOfLifeProgressIndicatorKt_withInfiniteAnimationPolicy_prog 0
              GameOfLifeProgressIndicatorKt_withInfiniteAnimationPolicy_prog
              (w9cProgInitState [(0, blk), (1, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => w9cProgHooks1.stepInvokeStatic st cls method desc }

/-- Level-3 hooks: dispatches:
    - `Function1.invoke` on `$1$1$1$1` -> real lifted `$1$1$1$1.invoke_1` (which calls `invoke` -> `create` -> `invokeSuspend`),
    - `access$withInfiniteAnimationPolicy` -> real lifted `access_withInfiniteAnimationPolicy_prog` -> `withInfiniteAnimationPolicy_prog`,
    - `invoke` on all 4 coroutine classes for synthetic bridge (`invoke_1`) proofs,
    - `GameOfLifeProgressIndicatorKt.GameOfLifeProgressIndicator` (outer overload) for recomposition & Wave 9B chaining! -/
private def w9cProgHooks3 : Jvm.JvmHooks W9CProgExt W9CProgHeap :=
  { w9cProgHooks2 with
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "kotlin/jvm/functions/Function1" =>
        match method, st.stack with
        | "invoke", arg :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast w9cProgHooks2 30
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invoke_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invoke_prog
              (w9cProgInitState [(0, .heapRef addr), (1, arg)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => .inr none
      | _ => w9cProgHooks2.stepInvokeInterface st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicator$1$1" =>
        match method, st.stack with
        | "invoke", cont :: scope :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks2 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invoke_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invoke_prog
              (w9cProgInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => w9cProgHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1$1" =>
        match method, st.stack with
        | "invoke", cont :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks2 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invoke_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invoke_prog
              (w9cProgInitState [(0, recv), (1, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => w9cProgHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1" =>
        match method, st.stack with
        | "invoke", cont :: scope :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks2 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invoke_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invoke_prog
              (w9cProgInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => w9cProgHooks2.stepInvokeVirtual st cls method desc
      | _ => w9cProgHooks2.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt" =>
        match method, desc, st.stack with
        | "access$withInfiniteAnimationPolicy", _, cont :: blk :: rest =>
          match Jvm.runJvmResFast w9cProgHooks2 15
              GameOfLifeProgressIndicatorKt_access_withInfiniteAnimationPolicy_prog 0
              GameOfLifeProgressIndicatorKt_access_withInfiniteAnimationPolicy_prog
              (w9cProgInitState [(0, blk), (1, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "GameOfLifeProgressIndicator",
          "(Lcom/alexvanyo/composelife/ui/cells/ImmutableCellWindow;Lkotlin/random/Random;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V",
          defMask :: ch :: comp :: modVal :: disp :: alg :: clk :: rand :: cw :: rest =>
          match Jvm.runJvmResFast w9cProgHooks2 450
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_prog
              (w9cProgInitState
                [(0, cw), (1, rand), (2, clk), (3, alg), (4, disp), (5, modVal), (6, comp), (7, ch), (8, defMask)]
                st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _, _ => w9cProgHooks2.stepInvokeStatic st cls method desc
      | _ => w9cProgHooks2.stepInvokeStatic st cls method desc }

/-- Level-4 hooks: dispatches `ForegroundEffect$1$1$1.invokeSuspend` (using `w9cProgHooks3` so `access$withInfiniteAnimationPolicy`
    runs through real lifted `withInfiniteAnimationPolicy` -> `$1$1$1$1`) and `ForegroundEffect$1$1$1.invoke`. -/
private def w9cProgHooks4 : Jvm.JvmHooks W9CProgExt W9CProgHeap :=
  { w9cProgHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1" =>
        match method, st.stack with
        | "invokeSuspend", arg :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks3 70
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_prog
              (w9cProgInitState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => w9cProgHooks3.stepInvokeVirtual st cls method desc
      | _ => w9cProgHooks3.stepInvokeVirtual st cls method desc }

private def w9cProgHooks5 : Jvm.JvmHooks W9CProgExt W9CProgHeap :=
  { w9cProgHooks4 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt$GameOfLifeProgressIndicatorForegroundEffect$1$1$1" =>
        match method, st.stack with
        | "invoke", cont :: scope :: recv :: rest =>
          match Jvm.runJvmResFast w9cProgHooks4 20
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invoke_prog 0
              GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invoke_prog
              (w9cProgInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _ => w9cProgHooks4.stepInvokeVirtual st cls method desc
      | _ => w9cProgHooks4.stepInvokeVirtual st cls method desc }

/-! ### Part 1 — Coroutine Inner Class 1: `$GameOfLifeProgressIndicator$1$1` (5 progs) -/

/-- All 5 methods of `$GameOfLifeProgressIndicator$1$1` (`<init>`, `create`, `invokeSuspend`, `invoke`, `invoke_1`):
    calls `temporalGameOfLifeStateMutator.update()`, returning `COROUTINE_SUSPENDED` when `update()` suspends,
    throwing `KotlinNothingValueException` if `update()` ever returns normally, and throwing `IllegalStateException`
    on an invalid coroutine label. -/
theorem progressIndicator_1_1_allMethods_equiv (mId scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsProgInd11 (w9cProgNewClassFields w9cClsProgInd11)] }
    let jhReady : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsProgInd11
          [("label", .i32 0), ("$temporalGameOfLifeStateMutator", .ext (.mutator mId)),
           ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }
    let jhBadLabel : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsProgInd11
          [("label", .i32 9), ("$temporalGameOfLifeStateMutator", .ext (.mutator mId)),
           ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_init_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.mutator mId)), (2, .ext (.continuation contId))] {} jh0) =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$temporalGameOfLifeStateMutator" = some (.ext (.mutator mId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_create_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          {} jhReady) = some (.heapRef 1, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap (.heapRef 1) = some w9cClsProgInd11 ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$temporalGameOfLifeStateMutator" = some (.ext (.mutator mId))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 50
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)] { suspendOnUpdate := true } jhReady) =
          some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.mutatorUpdateCalls = [mId] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks2 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invoke_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          { suspendOnUpdate := true } jhReady) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.mutatorUpdateCalls = [mId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invoke_1_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          { suspendOnUpdate := true } jhReady) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.mutatorUpdateCalls = [mId]) ∧
    (∃ exRef endSt,
      Jvm.runJvmResWithHandlers w9cProgHooks0 [] (fun _ _ => none) 50
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)] { suspendOnUpdate := false } jhReady) =
          some (.thrown exRef, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap exRef = some "kotlin/KotlinNothingValueException") ∧
    (∃ exRef endSt,
      Jvm.runJvmResWithHandlers w9cProgHooks0 [] (fun _ _ => none) 50
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhBadLabel) =
          some (.thrown exRef, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap exRef = some "java/lang/IllegalStateException") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨.heapRef 1, ?_⟩, ⟨.heapRef 1, ?_⟩⟩ <;> jvm_prove

/-! ### Part 2 — Coroutine Inner Class 2: `$ForegroundEffect$1$1$1$1` (5 progs) -/

/-- All 5 methods of `$GameOfLifeProgressIndicatorForegroundEffect$1$1$1$1`:
    sets `temporalGameOfLifeState.setIsRunning(true)` and suspends indefinitely at `awaitCancellation()`. -/
theorem foregroundEffect_1_1_1_1_allMethods_equiv (sId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg1111 (w9cProgNewClassFields w9cClsFg1111)] }
    let jhReady : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg1111
          [("label", .i32 0), ("$temporalGameOfLifeState", .ext (.temporalState sId)),
           ("arity", .i32 1), ("completion", .ext (.continuation contId))]] }
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_init_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.temporalState sId)), (2, .ext (.continuation contId))] {} jh0) =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$temporalGameOfLifeState" = some (.ext (.temporalState sId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_create_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] {} jhReady) =
          some (.heapRef 1, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap (.heapRef 1) = some w9cClsFg1111) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 50
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)] { suspendOnAwaitCancel := true } jhReady) =
          some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.runningUpdates = [(sId, true)] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks2 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invoke_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.continuation contId))]
          { suspendOnAwaitCancel := true } jhReady) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.runningUpdates = [(sId, true)]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_1_invoke_1_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.continuation contId))]
          { suspendOnAwaitCancel := true } jhReady) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.runningUpdates = [(sId, true)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### Part 3 — `withInfiniteAnimationPolicy` & `access$withInfiniteAnimationPolicy` (2 progs) -/

/-- `withInfiniteAnimationPolicy` & `access$withInfiniteAnimationPolicy`:
    - When `coroutineContext[InfiniteAnimationPolicy.Key] == null`: invokes `block` directly (chaining to real
      lifted `$1$1$1$1`, setting `isRunning := true` and suspending at `awaitCancellation()`).
    - When `coroutineContext[InfiniteAnimationPolicy.Key] == policy`: delegates to `policy.onInfiniteOperation(block)`. -/
theorem withInfiniteAnimationPolicy_and_accessor_equiv (sId polId contId : Nat) (hasPolicy : Bool) :
    let jhBlock : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg1111
          [("label", .i32 0), ("$temporalGameOfLifeState", .ext (.temporalState sId)),
           ("arity", .i32 1), ("completion", .null)]] }
    let hp0 : W9CProgHeap :=
      { hasInfinitePolicy := hasPolicy, infinitePolicyId := polId,
        suspendOnAwaitCancel := true, suspendOnPolicy := true }
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 90
        GameOfLifeProgressIndicatorKt_withInfiniteAnimationPolicy_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp0 jhBlock) =
          some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.policyCalls = (if hasPolicy then [polId] else []) ∧
      endSt.heap.runningUpdates = (if hasPolicy then [] else [(sId, true)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 15
        GameOfLifeProgressIndicatorKt_access_withInfiniteAnimationPolicy_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.continuation contId))]
          { hasInfinitePolicy := true, infinitePolicyId := polId, suspendOnPolicy := true } jhBlock) =
          some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.policyCalls = [polId]) := by
  cases hasPolicy <;> refine ⟨?_, ?_⟩ <;> jvm_prove

/-! ### Part 4 — Coroutine Inner Class 3: `$ForegroundEffect$1$1$1` (5 progs + `try/finally` Handler Safety) -/

/-- All 5 methods of `$GameOfLifeProgressIndicatorForegroundEffect$1$1$1` + **`try / finally` Cancellation Safety**:
    1. On `label = 0`: allocates `$1$1$1$1` and calls `access$withInfiniteAnimationPolicy` -> suspends;
    2. On `label = 1` resumed with a cancellation failure (`Result.Failure(ex)`): `ResultKt.throwOnFailure` throws,
       the real lifted exception handler table (`..._invokeSuspend_handlers`, range `[26, 35) -> 35`) intercepts it,
       calls `temporalGameOfLifeState.setIsRunning(false)`, and rethrows `ex`!
    3. On `label = 1` resumed normally (unreachable `Nothing` return): throws `KotlinNothingValueException`,
       caught by the same `finally` handler (`[26, 35) -> 35`) which STILL guarantees `setIsRunning(false)`! -/
theorem foregroundEffect_1_1_1_allMethods_and_finallySafety_equiv
    (sId polId scopeId contId : Nat) (cancelMsg : String) :
    let jh0 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg111 (w9cProgNewClassFields w9cClsFg111)] }
    let jhLabel0 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg111
          [("label", .i32 0), ("$temporalGameOfLifeState", .ext (.temporalState sId)),
           ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }
    let jhLabel1 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg111
          [("label", .i32 1), ("$temporalGameOfLifeState", .ext (.temporalState sId)),
           ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }
    let hpPol : W9CProgHeap :=
      { hasInfinitePolicy := true, infinitePolicyId := polId, suspendOnPolicy := true }
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_init_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.temporalState sId)), (2, .ext (.continuation contId))] {} jh0) =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$temporalGameOfLifeState" = some (.ext (.temporalState sId))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_create_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          {} jhLabel0) = some (.heapRef 1, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap (.heapRef 1) = some w9cClsFg111) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers w9cProgHooks3
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_handlers
        w9cProgThrowHook 70
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpPol jhLabel0) =
          some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.heap.policyCalls = [polId] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers w9cProgHooks3
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_handlers
        w9cProgThrowHook 70
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.failureResult cancelMsg))] {} jhLabel1) =
          some (.thrown (.ext (.thrownEx cancelMsg)), endSt) ∧
      endSt.heap.runningUpdates = [(sId, false)]) ∧
    (∃ exRef endSt,
      Jvm.runJvmResWithHandlers w9cProgHooks3
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_handlers
        w9cProgThrowHook 70
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhLabel1) =
          some (.thrown exRef, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap exRef = some "kotlin/KotlinNothingValueException" ∧
      endSt.heap.runningUpdates = [(sId, false)]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks4 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invoke_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hpPol jhLabel0) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.policyCalls = [polId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks5 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_1_invoke_1_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hpPol jhLabel0) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.policyCalls = [polId]) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨.heapRef 1, ?_⟩, ?_, ?_⟩ <;> jvm_prove

/-! ### Part 5 — Coroutine Inner Class 4: `$ForegroundEffect$1$1` (5 progs) -/

/-- All 5 methods of `$GameOfLifeProgressIndicatorForegroundEffect$1$1`:
    allocates `$ForegroundEffect$1$1$1` and calls `lifecycleOwner.repeatOnLifecycle(Lifecycle.State.STARTED, block)`,
    returning `COROUTINE_SUSPENDED` when suspended or `Unit.INSTANCE` on completion. -/
theorem foregroundEffect_1_1_allMethods_equiv (loId sId scopeId contId : Nat) (suspendRepeat : Bool) :
    let jh0 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg11 (w9cProgNewClassFields w9cClsFg11)] }
    let jhReady : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsFg11
          [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner loId)),
           ("$temporalGameOfLifeState", .ext (.temporalState sId)),
           ("arity", .i32 2), ("completion", .ext (.continuation contId))]] }
    let expected : W9CProgVal := if suspendRepeat then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_init_prog
        (w9cProgInitState
          [(0, .heapRef 0), (1, .ext (.lifecycleOwner loId)),
           (2, .ext (.temporalState sId)), (3, .ext (.continuation contId))] {} jh0) =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lifecycleOwner" = some (.ext (.lifecycleOwner loId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$temporalGameOfLifeState" = some (.ext (.temporalState sId))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_create_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          {} jhReady) = some (.heapRef 1, endSt) ∧
      w9cProgClassNameOf? endSt.jvmHeap (.heapRef 1) = some w9cClsFg11) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 55
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invokeSuspend_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext .unitObj)]
          { suspendOnRepeat := suspendRepeat } jhReady) = some (expected, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = [loId] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks2 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invoke_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          { suspendOnRepeat := suspendRepeat } jhReady) = some (expected, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = [loId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 20
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_1_1_invoke_1_prog
        (w9cProgInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          { suspendOnRepeat := suspendRepeat } jhReady) = some (expected, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = [loId]) := by
  cases suspendRepeat <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### Part 6 — `GameOfLifeProgressIndicatorKt` Composable Functions & Recomposition Lambdas (7 progs) -/

/-- `GameOfLifeProgressIndicator$lambda$4$0`: empty `clearAndSetSemantics {}` block validates non-null receiver
    and returns `Unit.INSTANCE`. -/
theorem gameOfLifeProgressIndicator_clearSemanticsLambda_equiv :
    ∃ endSt,
      Jvm.runJvmRes w9cProgHooks0 15
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_lambda_4_0_prog
        (w9cProgInitState [(0, .ext .semanticsReceiver)]) = some (.ext .unitObj, endSt) := by
  jvm_prove

/-- `GameOfLifeProgressIndicatorForegroundEffect` & `$lambda$1`:
    - Starts restart group `3683371066`;
    - When `paramsChanged = false` (and not inserting): skips to group end without launching any effect;
    - When `paramsChanged = true`: consumes `LocalLifecycleOwner.current`, constructs `$ForegroundEffect$1$1`,
      and calls `LaunchedEffect(lifecycleOwner, temporalGameOfLifeState, block)`;
    - Registers `$lambda$1` on `updateScope` when `endRestartGroup` is non-null;
    - Invoking `$lambda$1` sets `updateChangedFlags(changed | 1)` and forces recomposition even when `paramsChanged = false`. -/
theorem gameOfLifeProgressIndicatorForegroundEffect_and_recompose_equiv
    (sId loId : Nat) (paramsChanged returnNullScope : Bool) :
    let hp0 : W9CProgHeap :=
      { paramsChanged := paramsChanged, inserting := false,
        returnNullScope := returnNullScope, lifecycleOwnerId := loId }
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 200
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_prog
        (w9cProgInitState [(0, .ext (.temporalState sId)), (1, .ext .composer), (2, .i32 0)] hp0) =
          some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3683371066] ∧
      endSt.heap.skippedGroups = (if paramsChanged then 0 else 1) ∧
      endSt.heap.launchedEffects = (if paramsChanged then [.foregroundEffect loId sId] else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [.foregroundEffect sId 0])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks2 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicatorForegroundEffect_lambda_1_prog
        (w9cProgInitState [(0, .ext (.temporalState sId)), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          { paramsChanged := false, inserting := false, returnNullScope := true, lifecycleOwnerId := loId }) =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3683371066] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.launchedEffects = [.foregroundEffect loId sId]) := by
  cases paramsChanged <;> cases returnNullScope <;> refine ⟨?_, ?_⟩ <;> jvm_prove

/-- `GameOfLifeProgressIndicator(pattern, gameOfLifeState, modifier)` (inner overload, 328 instrs) & `$lambda$5`:
    - Starts restart group `487259769`;
    - When `paramsChanged = false` and `useDefaultMod = false`: skips to group end with zero `ImmutableCellWindow` calls;
    - When executing: substitutes `Modifier.Companion` iff `default = 4`, wraps modifier with
      `size(64.dp).clipToBounds().progressSemantics().clearAndSetSemantics {}`, computes exact centered
      `Offset((w - 1) / 2f, (h - 1) / 2f)` and `scale = 1f / max(w, h)`, and invokes `ImmutableCellWindow` with `48.dp`;
    - Registers `$lambda$5` on `updateScope` when `endRestartGroup` is non-null;
    - Invoking `$lambda$5` forces recomposition via `updateChangedFlags(changed | 1)` and invokes `ImmutableCellWindow`. -/
theorem gameOfLifeProgressIndicator_inner_and_recompose_equiv
    (wId sId modId : Nat) (pat : W9COscPattern) (paramsChanged useDefaultMod returnNullScope : Bool) :
    let hp0 : W9CProgHeap :=
      { paramsChanged := paramsChanged, inserting := false, returnNullScope := returnNullScope }
    let modArg : W9CProgVal := if useDefaultMod then .null else .ext (.modifier (.custom modId))
    let defMask : UInt32 := if useDefaultMod then 4 else 0
    let baseMod : W9CModExpr := if useDefaultMod then .companion else .custom modId
    let expectedMod : W9CModExpr :=
      .clearSem (.progressSem (.clipped (.sized baseMod (Jvm.i32ToFloat32 64))))
    let expectedScopeMod : W9CModExpr :=
      if useDefaultMod then (if paramsChanged then .companion else .nullMod) else .custom modId
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks1 400
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_1_prog
        (w9cProgInitState
          [(0, .ext (.cellWindow wId)), (1, .ext (.oscillator pat)), (2, .ext (.temporalState sId)),
           (3, modArg), (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)] hp0) =
          some (.unit, endSt) ∧
      endSt.heap.startedGroups = [487259769] ∧
      endSt.heap.skippedGroups = (if paramsChanged then 0 else 1) ∧
      endSt.heap.cellWindowCalls =
        (if paramsChanged then
          [{ cellWindowId := wId, gameOfLifeStateId := sId,
             offsetBits := w9cProgressOffset pat.width pat.height,
             scaleBits := (w9cProgressScale pat.width pat.height).toBits,
             modifier := expectedMod,
             cellDpSizeBits := (Jvm.i32ToFloat32 48).toBits }]
         else []) ∧
      endSt.heap.updatedScopes =
        (if returnNullScope then [] else [.innerIndicator wId pat sId expectedScopeMod 0 defMask])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks2 25
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_lambda_5_prog
        (w9cProgInitState
          [(0, .ext (.cellWindow wId)), (1, .ext (.oscillator pat)), (2, .ext (.temporalState sId)),
           (3, modArg), (4, .i32 0), (5, .i32 defMask), (6, .ext .composer), (7, .i32 0)]
          { paramsChanged := false, inserting := false, returnNullScope := true }) =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [487259769] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.cellWindowCalls =
        [{ cellWindowId := wId, gameOfLifeStateId := sId,
           offsetBits := w9cProgressOffset pat.width pat.height,
           scaleBits := (w9cProgressScale pat.width pat.height).toBits,
           modifier := expectedMod,
           cellDpSizeBits := (Jvm.i32ToFloat32 48).toBits }]) := by
  cases paramsChanged <;> cases useDefaultMod <;> cases returnNullScope <;>
    refine ⟨?_, ?_⟩ <;> jvm_prove

/-- `GameOfLifeProgressIndicator(random, clock, gameOfLifeAlgorithm, dispatchers, modifier)` (outer overload, 371 instrs)
    & `$lambda$2`:
    - Starts restart group `2131856514`;
    - When `paramsChanged = false`: skips to group end with zero child groups, zero `LaunchedEffect`s,
      and zero `ImmutableCellWindow` calls;
    - When `paramsChanged = true`: selects `OscillatorPattern._values[random.nextInt(size)]`, opens movable group
      keyed on `pattern`, creates `TemporalGameOfLifeState` & mutator, launches mutator effect, chains directly
      into real lifted `GameOfLifeProgressIndicatorForegroundEffect` (group `3683371066`) AND real lifted inner
      `GameOfLifeProgressIndicator` (group `487259769`), invoking `ImmutableCellWindow` with exact centered viewport;
    - Registers `$lambda$2` on `updateScope` when `endRestartGroup` is non-null;
    - Invoking `$lambda$2` forces recomposition via `updateChangedFlags(changed | 1)` and executes all 3 nested groups. -/
theorem gameOfLifeProgressIndicator_outer_and_recompose_equiv
    (wId rId clId aId dId modId loId : Nat) (pat : W9COscPattern)
    (paramsChanged useDefaultMod returnNullScope : Bool) :
    let hp0 : W9CProgHeap :=
      { paramsChanged := paramsChanged, inserting := false,
        returnNullScope := returnNullScope, patterns := [pat],
        nextIntResult := 0, lifecycleOwnerId := loId }
    let modArg : W9CProgVal := if useDefaultMod then .null else .ext (.modifier (.custom modId))
    let defMask : UInt32 := if useDefaultMod then 16 else 0
    let baseMod : W9CModExpr := if useDefaultMod then .companion else .custom modId
    let expectedMod : W9CModExpr :=
      .clearSem (.progressSem (.clipped (.sized baseMod (Jvm.i32ToFloat32 64))))
    let expectedScopeMod : W9CModExpr :=
      if useDefaultMod then (if paramsChanged then .companion else .nullMod) else .custom modId
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks2 450
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_prog
        (w9cProgInitState
          [(0, .ext (.cellWindow wId)), (1, .ext (.random rId)), (2, .ext (.clock clId)),
           (3, .ext (.algorithm aId)), (4, .ext (.dispatchers dId)), (5, modArg),
           (6, .ext .composer), (7, .i32 0), (8, .i32 defMask)] hp0) =
          some (.unit, endSt) ∧
      endSt.heap.startedGroups = (if paramsChanged then [2131856514, 3683371066, 487259769] else [2131856514]) ∧
      endSt.heap.skippedGroups = (if paramsChanged then 0 else 1) ∧
      endSt.heap.movableGroupPatterns = (if paramsChanged then [pat.id] else []) ∧
      endSt.heap.launchedEffects =
        (if paramsChanged then [.mutatorEffect pat.seedCellStateId, .foregroundEffect loId pat.seedCellStateId]
         else []) ∧
      endSt.heap.cellWindowCalls =
        (if paramsChanged then
          [{ cellWindowId := wId, gameOfLifeStateId := pat.seedCellStateId,
             offsetBits := w9cProgressOffset pat.width pat.height,
             scaleBits := (w9cProgressScale pat.width pat.height).toBits,
             modifier := expectedMod,
             cellDpSizeBits := (Jvm.i32ToFloat32 48).toBits }]
         else []) ∧
      endSt.heap.updatedScopes =
        (if returnNullScope then []
         else if paramsChanged then
           [.foregroundEffect pat.seedCellStateId 0,
            .innerIndicator wId pat pat.seedCellStateId baseMod (if useDefaultMod then 3076 else 2052) 0,
            .outerIndicator wId rId clId aId dId expectedScopeMod 0 defMask]
         else [.outerIndicator wId rId clId aId dId expectedScopeMod 0 defMask])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 30
        GameOfLifeProgressIndicatorKt_GameOfLifeProgressIndicator_lambda_2_prog
        (w9cProgInitState
          [(0, .ext (.cellWindow wId)), (1, .ext (.random rId)), (2, .ext (.clock clId)),
           (3, .ext (.algorithm aId)), (4, .ext (.dispatchers dId)), (5, modArg),
           (6, .i32 0), (7, .i32 defMask), (8, .ext .composer), (9, .i32 0)]
          { paramsChanged := false, inserting := false, returnNullScope := true,
            patterns := [pat], nextIntResult := 0, lifecycleOwnerId := loId }) =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2131856514, 3683371066, 487259769] ∧
      endSt.heap.skippedGroups = 2 ∧
      endSt.heap.movableGroupPatterns = [pat.id] ∧
      endSt.heap.launchedEffects = [.mutatorEffect pat.seedCellStateId] ∧
      endSt.heap.cellWindowCalls = []) := by
  cases paramsChanged <;> cases useDefaultMod <;> cases returnNullScope <;>
    refine ⟨?_, ?_⟩ <;> jvm_prove

/-! ### Part 7 — End-to-End 4-Layer Chaining from Wave 9B's `GameOfLifeProgressIndicator.invoke` -/

/-- **End-to-End Chaining (Wave 9B `GameOfLifeProgressIndicator.invoke` → Wave 9C `GameOfLifeProgressIndicatorKt`)**:
    Invoking the real lifted Wave 9B Metro wrapper `GameOfLifeProgressIndicator_invoke_prog` with a real heap
    instance holding 5 Metro `Provider`s:
    - When `paramsChanged = false`: skips at group `1854822485` without unpacking any providers or entering `Kt`;
    - When `paramsChanged = true`: unpacks all 5 providers and chains directly through ALL 4 real lifted Compose
      groups `[1854822485, 2131856514, 3683371066, 487259769]`, launching both effects (`mutator.update` +
      `ForegroundEffect`) and rendering `ImmutableCellWindow` with exact centered viewport `(w-1)/2f, (h-1)/2f`,
      scale `1f / max(w, h)`, `64.dp` clipped/semantics-cleared modifier, and `48.dp` cell size! -/
theorem gameOfLifeProgressIndicator_wave9B_to_wave9C_endToEnd_equiv
    (wId rId clId aId dId modId loId : Nat) (pat : W9COscPattern)
    (paramsChanged useDefaultMod : Bool) :
    let jh0 : Jvm.JvmHeap W9CProgExt :=
      { objects := #[.instance w9cClsProgInd
          [("$context_ImmutableCellWindow", .ext (.provider 0 wId)),
           ("random", .ext (.provider 1 rId)),
           ("clock", .ext (.provider 2 clId)),
           ("gameOfLifeAlgorithm", .ext (.provider 3 aId)),
           ("dispatchers", .ext (.provider 4 dId))]] }
    let hp0 : W9CProgHeap :=
      { paramsChanged := paramsChanged, inserting := false, returnNullScope := true,
        patterns := [pat], nextIntResult := 0, lifecycleOwnerId := loId }
    let modArg : W9CProgVal := if useDefaultMod then .null else .ext (.modifier (.custom modId))
    let defMask : UInt32 := if useDefaultMod then 1 else 0
    let baseMod : W9CModExpr := if useDefaultMod then .companion else .custom modId
    let expectedMod : W9CModExpr :=
      .clearSem (.progressSem (.clipped (.sized baseMod (Jvm.i32ToFloat32 64))))
    ∃ endSt,
      Jvm.runJvmRes w9cProgHooks3 200
        GameOfLifeProgressIndicator_invoke_prog
        (w9cProgInitState
          [(0, .heapRef 0), (1, modArg), (2, .ext .composer), (3, .i32 0), (4, .i32 defMask)] hp0 jh0) =
          some (.unit, endSt) ∧
      endSt.heap.startedGroups =
        (if paramsChanged then [1854822485, 2131856514, 3683371066, 487259769] else [1854822485]) ∧
      endSt.heap.skippedGroups = (if paramsChanged then 0 else 1) ∧
      endSt.heap.launchedEffects =
        (if paramsChanged then [.mutatorEffect pat.seedCellStateId, .foregroundEffect loId pat.seedCellStateId]
         else []) ∧
      endSt.heap.cellWindowCalls =
        (if paramsChanged then
          [{ cellWindowId := wId, gameOfLifeStateId := pat.seedCellStateId,
             offsetBits := w9cProgressOffset pat.width pat.height,
             scaleBits := (w9cProgressScale pat.width pat.height).toBits,
             modifier := expectedMod,
             cellDpSizeBits := (Jvm.i32ToFloat32 48).toBits }]
         else []) := by
  cases paramsChanged <;> cases useDefaultMod <;> jvm_prove

end UiApp.KotlinJvmVerification
