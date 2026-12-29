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
import ComposerRuntime
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal Recomposition Skipping Soundness & Side-Effect Freedom for `:ui-cells`

Proves directly over the real lifted JVM bytecode across all 17 core cell-universe & rendering
composables in `:ui-cells` that whenever `Composer.shouldExecute(false, 0) = false`:

1. **`CellsZeroSideEffects`**: Execution takes the `Composer.skipToGroupEnd()` fast path with:
   - Identically unchanged `jvmHeap` (for any universally quantified initial heap `jh`)
   - Zero emitted Compose UI nodes (`emittedUiNodeCount = 0`)
   - Zero `Canvas` / `DrawScope` draw calls (`canvasDrawCallCount = 0`)
   - Zero `LaunchedEffect` / `DisposableEffect` / coroutine launches (`launchedEffectCount = 0`)
   - Zero snapshot / mutable state writes (`stateWriteCount = 0`)
   - Exactly one `Composer.skipToGroupEnd()` call (`skipToGroupEndCount = 1`)
   - Balanced restart group (`startRestartGroupCount = 1 ∧ endRestartGroupCount = 1`)
   - Balanced trace events (`traceEventStartCount = traceEventEndCount ∧ traceEventStartCount = 0`,
     independent of `traceEnabled : Bool`)
   - Exact `Composer.shouldExecute(false, 0)` query observation (`shouldExecuteCalls = [(false, 0)]`).

2. **`CellsExactRecomposeForwarding`**:
   - `ScopeUpdateScope.updateScope` registers the exact `LambdaMetafactory` target and captured
     parameter tuple `(origArgs, 0, 0)`.
   - Invoking the registered `updateScope` lambda bytecode with any symbolic `changed`, `defaultMask`,
     and `jhLam` returns `kotlin.Unit.INSTANCE` with unchanged `jvmHeap` and forwards the exact
     original argument tuple together with `RecomposeScopeImplKt.updateChangedFlags(changed ||| 1)`
     (computed via the real bitwise `Compose.updateChangedFlags` specification) and `defaultMask`.
-/

/-- Domain extension values for `:ui-cells` recomposition-skip soundness proofs. -/
inductive CSkipExt where
  | composer
  | scopeUpdate
  | unitObj
  | obj (id : Nat)
  | updateScopeLambda (id : Nat)
  deriving Repr, Inhabited

abbrev CSkipVal := Jvm.JvmVal CSkipExt

/-- Execution-state observer for recomposition skipping, side-effect freedom, and `updateScope`
    recomposition forwarding. -/
structure CSkipHeap where
  skipping : Bool := true
  traceEnabled : Bool := false
  shouldExecuteCalls : List (Bool × UInt32) := []
  startRestartGroupCount : Nat := 0
  startRestartGroupKeys : List UInt32 := []
  endRestartGroupCount : Nat := 0
  skipToGroupEndCount : Nat := 0
  traceEventStartCount : Nat := 0
  traceEventEndCount : Nat := 0
  emittedUiNodeCount : Nat := 0
  canvasDrawCallCount : Nat := 0
  launchedEffectCount : Nat := 0
  stateWriteCount : Nat := 0
  nextLambdaId : Nat := 0
  lambdas : List (Nat × String × List CSkipVal) := []
  registeredUpdateScope : Option (String × List CSkipVal) := none
  recomposeCalls : List (String × String × List CSkipVal) := []
  deriving Inhabited

abbrev CSkipState := Jvm.JvmState CSkipExt CSkipHeap

/-- Construct an initial JVM state for recomposition-skip soundness verification. -/
def initCSkipState (slots : List (Nat × CSkipVal))
    (hp : CSkipHeap := {}) (jh : Jvm.JvmHeap CSkipExt := {}) : CSkipState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cSkipSplitInitLast : List CSkipVal → Option (List CSkipVal × CSkipVal)
  | [] => none
  | [x] => some ([], x)
  | x :: xs =>
    match cSkipSplitInitLast xs with
    | some (init, last) => some (x :: init, last)
    | none => none

private def cSkipLookupLambda (id : Nat) : List (Nat × String × List CSkipVal) → Option (String × List CSkipVal)
  | [] => none
  | (lid, sig, caps) :: rest =>
    if lid == id then some (sig, caps) else cSkipLookupLambda id rest

private def cSkipRecordRecompose (st : CSkipState) (cls method : String)
    (args : List CSkipVal) (rest : List CSkipVal) :
    Option CSkipState ⊕ Option CSkipVal :=
  .inl (some { st with
    pc := st.pc + 1,
    stack := rest,
    heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [(cls, method, args)] } })

private def cSkipBeqRefExt : CSkipExt → CSkipExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdate, .scopeUpdate => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

/-- Faithful, fail-closed JVM hooks for `:ui-cells` recomposition-skip and `updateScope` verification. -/
def cSkipHooks : Jvm.JvmHooks CSkipExt CSkipHeap where
  beqRefExt := cSkipBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic _ cls field _desc :=
    match cls with
    | "kotlin/Unit" =>
      match field with
      | "INSTANCE" => some (.ext .unitObj)
      | _ => none
    | _ => none
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match cSkipSplitInitLast st.stack with
      | some (capsRev, .ext .scopeUpdate) =>
        let lid := st.heap.nextLambdaId
        let hp' := { st.heap with
          nextLambdaId := lid + 1,
          lambdas := (lid, name, capsRev.reverse) :: st.heap.lambdas }
        .inl (some { st with
          pc := st.pc + 1,
          stack := [.ext (.updateScopeLambda lid), .ext .scopeUpdate],
          heap := hp' })
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match method with
    | "checkNotNullParameter" =>
      match st.stack with
      | _ :: .null :: _ => .inr none
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "sourceInformation" =>
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "sourceInformationMarkerStart" =>
      match st.stack with
      | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "sourceInformationMarkerEnd" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "isTraceInProgress" =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.traceEnabled then 1 else 0) :: st.stack })
    | "traceEventStart" =>
      match st.stack with
      | _ :: _ :: _ :: _ :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with traceEventStartCount := st.heap.traceEventStartCount + 1 } })
      | _ => .inr none
    | "traceEventEnd" =>
      .inl (some { st with
        pc := st.pc + 1,
        heap := { st.heap with traceEventEndCount := st.heap.traceEventEndCount + 1 } })
    | "updateChangedFlags" =>
      match st.stack with
      | .i32 f :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (Compose.updateChangedFlags f) :: rest })
      | _ => .inr none
    | _ =>
      match cls with
      | "androidx/compose/foundation/CanvasKt" =>
        match method, desc, st.stack with
        | "Canvas", _, _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with canvasDrawCallCount := st.heap.canvasDrawCallCount + 1 } })
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/DrawScope" =>
        match method, desc, st.stack with
        | "drawRoundRect-u-Aw5IA$default", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with canvasDrawCallCount := st.heap.canvasDrawCallCount + 1 } })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/EffectsKt" =>
        match method, desc, st.stack with
        | "LaunchedEffect", _, _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with launchedEffectCount := st.heap.launchedEffectCount + 1 } })
        | "DisposableEffect", _, _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with launchedEffectCount := st.heap.launchedEffectCount + 1 } })
        | _, _, _ => .inr none
      | "androidx/compose/material3/SurfaceKt" =>
        match method, desc, st.stack with
        | "Surface-T9BRK9s", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with emittedUiNodeCount := st.heap.emittedUiNodeCount + 1 } })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowKt" =>
        match method, desc, st.stack with
        | "ThumbnailImmutableCellWindow-8d-DW2g", _,
          a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rest
        | "ImmutableCellWindow-8d-DW2g", _,
          a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rest
        | "MutableCellWindow-_62KBrs", _,
          a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" =>
        match method, desc, st.stack with
        | "CellWindowImpl-_2aneaI", _,
          a12 :: a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" =>
        match method, desc, st.stack with
        | "InteractableCells-hqcRQO0", _,
          a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCellKt" =>
        match method, desc, st.stack with
        | "InteractableCell", _,
          a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" =>
        match method, desc, st.stack with
        | "NonInteractableCells-eFsUips", _,
          a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt" =>
        match method, desc, st.stack with
        | "PlatformNonInteractableCells-eFsUips", _,
          a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt" =>
        match method, desc, st.stack with
        | "CanvasNonInteractableCells-LZQHP4Q", _,
          a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt" =>
        match method, desc, st.stack with
        | "SKSLNonInteractableCells-LZQHP4Q", _,
          a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt" =>
        match method, desc, st.stack with
        | "CoilNonInteractableCells-UfhJqbk", _,
          a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
        match method, desc, st.stack with
        | "SelectionOverlay-lp7fDWU", _,
          a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" =>
        match method, desc, st.stack with
        | "SelectionBoxOverlay-h8_qAlU", _,
          a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
        match method, desc, st.stack with
        | "FixedSelectingBoxOverlay-L6O1Gz0", _,
          a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6, a7, a8] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt" =>
        match method, desc, st.stack with
        | "TransientSelectingBoxOverlay-0ghyQm8", _,
          a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5, a6] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" =>
        match method, desc, st.stack with
        | "SelectingBox-iJQMabo", _, a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4] rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" =>
        match method, desc, st.stack with
        | "SelectionHandle-FNF3uiM", _, a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
          cSkipRecordRecompose st cls method [a0, a1, a2, a3, a4, a5] rest
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", _, .i32 key :: .ext .composer :: rest =>
        .inl (some { st with
          pc := st.pc + 1,
          stack := .ext .composer :: rest,
          heap := { st.heap with
            startRestartGroupCount := st.heap.startRestartGroupCount + 1,
            startRestartGroupKeys := st.heap.startRestartGroupKeys ++ [key] } })
      | "changed", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "changedInstance", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "shouldExecute", _, .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let pcChanged := paramsChanged != 0
        let exec := pcChanged || !st.heap.skipping
        .inl (some { st with
          pc := st.pc + 1,
          stack := .i32 (if exec then 1 else 0) :: rest,
          heap := { st.heap with
            shouldExecuteCalls := st.heap.shouldExecuteCalls ++ [(pcChanged, flags)] } })
      | "skipToGroupEnd", _, .ext .composer :: rest =>
        .inl (some { st with
          pc := st.pc + 1,
          stack := rest,
          heap := { st.heap with skipToGroupEndCount := st.heap.skipToGroupEndCount + 1 } })
      | "endRestartGroup", _, .ext .composer :: rest =>
        .inl (some { st with
          pc := st.pc + 1,
          stack := .ext .scopeUpdate :: rest,
          heap := { st.heap with endRestartGroupCount := st.heap.endRestartGroupCount + 1 } })
      | "startReusableNode", _, .ext .composer :: rest =>
        .inl (some { st with
          pc := st.pc + 1,
          stack := rest,
          heap := { st.heap with emittedUiNodeCount := st.heap.emittedUiNodeCount + 1 } })
      | "createNode", _, _ :: .ext .composer :: rest =>
        .inl (some { st with
          pc := st.pc + 1,
          stack := rest,
          heap := { st.heap with emittedUiNodeCount := st.heap.emittedUiNodeCount + 1 } })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", _, .ext (.updateScopeLambda lid) :: .ext .scopeUpdate :: rest =>
        match cSkipLookupLambda lid st.heap.lambdas with
        | some entry =>
          .inl (some { st with
            pc := st.pc + 1,
            stack := rest,
            heap := { st.heap with registeredUpdateScope := some entry } })
        | none => .inr none
      | _, _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, desc, st.stack with
      | "setValue", _, _ :: _ :: rest =>
        .inl (some { st with
          pc := st.pc + 1,
          stack := rest,
          heap := { st.heap with stateWriteCount := st.heap.stateWriteCount + 1 } })
      | _, _, _ => .inr none
    | _ => .inr none

/-! ## Side-Effect-Freedom & Exact Recompose-Forwarding Predicates -/

/-- Side-effect-freedom predicate on the post-skip JVM & Compose execution state:
    - `jvmHeap` is identically unchanged (`endSt.jvmHeap = initJvmHeap`)
    - zero emitted Compose UI nodes
    - zero `Canvas` / `DrawScope` draw calls
    - zero `LaunchedEffect` / `DisposableEffect` / coroutine launches
    - zero snapshot / mutable state writes
    - `skipToGroupEndCount = 1`
    - balanced restart group (`startRestartGroupCount = 1 ∧ endRestartGroupCount = 1`)
    - balanced trace events (`traceEventStartCount = traceEventEndCount ∧ traceEventStartCount = 0`)
    - `Composer.shouldExecute` queried with `(false, 0)`. -/
def CellsZeroSideEffects (initJvmHeap : Jvm.JvmHeap CSkipExt) (endSt : CSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.emittedUiNodeCount = 0 ∧
  endSt.heap.canvasDrawCallCount = 0 ∧
  endSt.heap.launchedEffectCount = 0 ∧
  endSt.heap.stateWriteCount = 0 ∧
  endSt.heap.skipToGroupEndCount = 1 ∧
  endSt.heap.startRestartGroupCount = 1 ∧
  endSt.heap.endRestartGroupCount = 1 ∧
  endSt.heap.traceEventStartCount = endSt.heap.traceEventEndCount ∧
  endSt.heap.traceEventStartCount = 0 ∧
  endSt.heap.shouldExecuteCalls = [(false, 0)]

/-- Exact `updateScope` registration and recomposition-forwarding predicate:
    1. `ScopeUpdateScope.updateScope` recorded `expectedLamSig` capturing the exact original
       parameter tuple `(origArgs, initChanged, initDefault)`.
    2. Invoking `lamProg` with the original parameters, any symbolic `changed` and `defaultMask`,
       a fresh `Composer`, and any symbolic heap object store `objs` returns `kotlin.Unit.INSTANCE`
       with unchanged `jvmHeap` and calls `(targetCls, targetMethod)` with the exact original
       parameter tuple, `Composer`, `Compose.updateChangedFlags (changed ||| 1)`, and `defaultMask`. -/
def CellsExactRecomposeForwarding
    (expectedLamSig targetCls targetMethod : String)
    (lamProg : List Jvm.JvmInstr)
    (origArgs : List CSkipVal)
    (initChanged initDefault : UInt32)
    (skipEndSt : CSkipState)
    (buildLamSlots : UInt32 → UInt32 → List (Nat × CSkipVal)) : Prop :=
  skipEndSt.heap.registeredUpdateScope =
    some (expectedLamSig, origArgs ++ [.i32 initChanged, .i32 initDefault]) ∧
  ∀ (changed defaultMask : UInt32) (objs : Array (Jvm.HeapObj CSkipExt)),
    let jhLam : Jvm.JvmHeap CSkipExt := { objects := objs }
    ∃ lamEndSt,
      Jvm.runJvmRes cSkipHooks 30 lamProg (initCSkipState (buildLamSlots changed defaultMask) {} jhLam) =
        some (.ext .unitObj, lamEndSt) ∧
      lamEndSt.jvmHeap = jhLam ∧
      lamEndSt.heap.recomposeCalls =
        [(targetCls, targetMethod,
          origArgs ++ [.ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defaultMask])]

private theorem cSkipCombineProof
    {fuel : Nat} {prog lamProg : List Jvm.JvmInstr}
    {slots : List (Nat × CSkipVal)} {traceEnabled : Bool} {jh : Jvm.JvmHeap CSkipExt}
    {expectedLamSig targetCls targetMethod : String}
    {origArgs : List CSkipVal} {initChanged initDefault : UInt32}
    {buildLamSlots : UInt32 → UInt32 → List (Nat × CSkipVal)}
    (hSkip : ∃ endSt,
      Jvm.runJvmRes cSkipHooks fuel prog (initCSkipState slots { traceEnabled := traceEnabled } jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap.emittedUiNodeCount = 0 ∧
      endSt.heap.canvasDrawCallCount = 0 ∧
      endSt.heap.launchedEffectCount = 0 ∧
      endSt.heap.stateWriteCount = 0 ∧
      endSt.heap.skipToGroupEndCount = 1 ∧
      endSt.heap.startRestartGroupCount = 1 ∧
      endSt.heap.endRestartGroupCount = 1 ∧
      endSt.heap.traceEventStartCount = 0 ∧
      endSt.heap.traceEventEndCount = 0 ∧
      endSt.heap.shouldExecuteCalls = [(false, 0)] ∧
      endSt.heap.registeredUpdateScope =
        some (expectedLamSig, origArgs ++ [.i32 initChanged, .i32 initDefault]))
    (hLam : ∀ (changed defaultMask : UInt32) (objs : Array (Jvm.HeapObj CSkipExt)),
      ∃ lamEndSt,
        Jvm.runJvmRes cSkipHooks 30 lamProg
          (initCSkipState (buildLamSlots changed defaultMask) {} { objects := objs }) =
          some (.ext .unitObj, lamEndSt) ∧
        lamEndSt.jvmHeap = { objects := objs } ∧
        lamEndSt.heap.recomposeCalls =
          [(targetCls, targetMethod,
            origArgs ++ [.ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defaultMask])]) :
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks fuel prog (initCSkipState slots { traceEnabled := traceEnabled } jh) =
        some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        expectedLamSig targetCls targetMethod lamProg origArgs initChanged initDefault endSt buildLamSlots := by
  rcases hSkip with ⟨endSt, hRun, hJh, hUi, hCanv, hLe, hSw, hSk, hSr, hEr, hTs, hTe, hSe, hReg⟩
  exact ⟨endSt, hRun,
    ⟨hJh, hUi, hCanv, hLe, hSw, hSk, hSr, hEr, by rw [hTs, hTe], hTs, hSe⟩,
    ⟨hReg, hLam⟩⟩

/-! ## 1. `CellWindowKt.{ThumbnailImmutableCellWindow, ImmutableCellWindow, MutableCellWindow}` -/

private abbrev cSkipLamSigThumbnail : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowKt.ThumbnailImmutableCellWindow_8d_DW2g$lambda$0:(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/ViewportInteractionConfig;Landroidx/compose/ui/Modifier;FJZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigImmutable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowKt.ImmutableCellWindow_8d_DW2g$lambda$0:(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/CellWindowInteractionState;Landroidx/compose/ui/Modifier;FJZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigMutable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowKt.MutableCellWindow__62KBrs$lambda$0:(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;FJZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for `CellWindowKt.ThumbnailImmutableCellWindow`. -/
theorem thumbnailImmutableCellWindow_recompositionSkip_sound
    (cwImplId golStateId vpCfgId modId : Nat) (cellDpSize : Float32) (centerOffset : UInt64)
    (inOverlay traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj cwImplId), .ext (.obj golStateId), .ext (.obj vpCfgId), .ext (.obj modId),
       .f32 cellDpSize, .i64 centerOffset, .i32 (if inOverlay then 1 else 0)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj vpCfgId)),
       (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
       (7, .i32 (if inOverlay then 1 else 0)), (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj vpCfgId)),
       (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
       (7, .i32 (if inOverlay then 1 else 0)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CellWindowKt_ThumbnailImmutableCellWindow_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigThumbnail
        "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ThumbnailImmutableCellWindow-8d-DW2g"
        CellWindowKt_ThumbnailImmutableCellWindow_8d_DW2g_lambda_0_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for `CellWindowKt.ImmutableCellWindow`. -/
theorem immutableCellWindow_recompositionSkip_sound
    (cwImplId golStateId interStateId modId : Nat) (cellDpSize : Float32) (centerOffset : UInt64)
    (inOverlay traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj cwImplId), .ext (.obj golStateId), .ext (.obj interStateId), .ext (.obj modId),
       .f32 cellDpSize, .i64 centerOffset, .i32 (if inOverlay then 1 else 0)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj interStateId)),
       (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
       (7, .i32 (if inOverlay then 1 else 0)), (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj interStateId)),
       (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
       (7, .i32 (if inOverlay then 1 else 0)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CellWindowKt_ImmutableCellWindow_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigImmutable
        "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ImmutableCellWindow-8d-DW2g"
        CellWindowKt_ImmutableCellWindow_8d_DW2g_lambda_0_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for `CellWindowKt.MutableCellWindow`. -/
theorem mutableCellWindow_recompositionSkip_sound
    (cwImplId mutGolId mutInterId modId isEditableId : Nat) (cellDpSize : Float32)
    (centerOffset : UInt64) (inOverlay traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj cwImplId), .ext (.obj mutGolId), .ext (.obj mutInterId), .ext (.obj modId),
       .ext (.obj isEditableId), .f32 cellDpSize, .i64 centerOffset, .i32 (if inOverlay then 1 else 0)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj cwImplId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj mutInterId)),
       (3, .ext (.obj modId)), (4, .ext (.obj isEditableId)), (5, .f32 cellDpSize),
       (6, .i64 centerOffset), (8, .i32 (if inOverlay then 1 else 0)),
       (9, .ext .composer), (10, .i32 0), (11, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj cwImplId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj mutInterId)),
       (3, .ext (.obj modId)), (4, .ext (.obj isEditableId)), (5, .f32 cellDpSize),
       (6, .i64 centerOffset), (8, .i32 (if inOverlay then 1 else 0)),
       (9, .i32 ch), (10, .i32 defM), (11, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CellWindowKt_MutableCellWindow_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigMutable
        "com/alexvanyo/composelife/ui/cells/CellWindowKt" "MutableCellWindow-_62KBrs"
        CellWindowKt_MutableCellWindow__62KBrs_lambda_0_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 2. `CellWindowImplKt.CellWindowImpl` -/

private abbrev cSkipLamSigCellWindowImpl : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowImplKt.CellWindowImpl__2aneaI$lambda$8:(Lcom/alexvanyo/composelife/ui/cells/NonInteractableCells;Lcom/alexvanyo/composelife/ui/cells/InteractableCells;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionOverlay;Lcom/alexvanyo/composelife/ui/cells/CellWindowUiState;FJZLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for `CellWindowImplKt.CellWindowImpl`. -/
theorem cellWindowImpl_recompositionSkip_sound
    (nicId icId prefsId parserId selOvId uiStateId modId : Nat) (cellDpSize : Float32)
    (centerOffset : UInt64) (inOverlay traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj nicId), .ext (.obj icId), .ext (.obj prefsId), .ext (.obj parserId),
       .ext (.obj selOvId), .ext (.obj uiStateId), .f32 cellDpSize, .i64 centerOffset,
       .i32 (if inOverlay then 1 else 0), .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj nicId)), (1, .ext (.obj icId)), (2, .ext (.obj prefsId)),
       (3, .ext (.obj parserId)), (4, .ext (.obj selOvId)), (5, .ext (.obj uiStateId)),
       (6, .f32 cellDpSize), (7, .i64 centerOffset), (9, .i32 (if inOverlay then 1 else 0)),
       (10, .ext (.obj modId)), (11, .ext .composer), (12, .i32 0), (13, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj nicId)), (1, .ext (.obj icId)), (2, .ext (.obj prefsId)),
       (3, .ext (.obj parserId)), (4, .ext (.obj selOvId)), (5, .ext (.obj uiStateId)),
       (6, .f32 cellDpSize), (7, .i64 centerOffset), (9, .i32 (if inOverlay then 1 else 0)),
       (10, .ext (.obj modId)), (11, .i32 ch), (12, .i32 defM), (13, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 300 CellWindowImplKt_CellWindowImpl_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigCellWindowImpl
        "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" "CellWindowImpl-_2aneaI"
        CellWindowImplKt_CellWindowImpl__2aneaI_lambda_8_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 3. `InteractableCellsKt.InteractableCells` & `InteractableCellKt.InteractableCell` -/

private abbrev cSkipLamSigInteractableCells : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellsKt.InteractableCells_hqcRQO0$lambda$2:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigInteractableCell : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$4:(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/cells/DrawState;Lcom/alexvanyo/composelife/preferences/CurrentShape;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for `InteractableCellsKt.InteractableCells`. -/
theorem interactableCells_recompositionSkip_sound
    (prefsId mutGolId setSelId cellWindowId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj prefsId), .ext (.obj mutGolId), .ext (.obj setSelId), .f32 scaledCellDpSize,
       .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj prefsId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj setSelId)),
       (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
       (7, .ext (.obj modId)), (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj prefsId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj setSelId)),
       (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
       (7, .ext (.obj modId)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 InteractableCellsKt_InteractableCells_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigInteractableCells
        "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" "InteractableCells-hqcRQO0"
        InteractableCellsKt_InteractableCells_hqcRQO0_lambda_2_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for `InteractableCellKt.InteractableCell`
    (for arbitrary nullable `onLongClick : CSkipVal` and `contentDescription : String`). -/
theorem interactableCell_recompositionSkip_sound
    (modId drawStateId shapeId onValueChangeId : Nat) (contentDescription : String)
    (onLongClick : CSkipVal) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj modId), .ext (.obj drawStateId), .ext (.obj shapeId), .str contentDescription,
       .ext (.obj onValueChangeId), onLongClick]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj modId)), (1, .ext (.obj drawStateId)), (2, .ext (.obj shapeId)),
       (3, .str contentDescription), (4, .ext (.obj onValueChangeId)), (5, onLongClick),
       (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj modId)), (1, .ext (.obj drawStateId)), (2, .ext (.obj shapeId)),
       (3, .str contentDescription), (4, .ext (.obj onValueChangeId)), (5, onLongClick),
       (6, .i32 ch), (7, .i32 defM), (8, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 InteractableCellKt_InteractableCell_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigInteractableCell
        "com/alexvanyo/composelife/ui/cells/InteractableCellKt" "InteractableCell"
        InteractableCellKt_InteractableCell_lambda_4_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 4. `NonInteractableCellsKt`, `NonInteractableCells_skikoKt`, `Canvas*`, `SKSL*`, & `Coil*` -/

private abbrev cSkipLamSigNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt.NonInteractableCells_eFsUips$lambda$0:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigPlatformNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt.PlatformNonInteractableCells_eFsUips$lambda$0:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigCanvasNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt.CanvasNonInteractableCells_LZQHP4Q$lambda$3:(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigSkslNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$5:(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigCoilNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt.CoilNonInteractableCells_UfhJqbk$lambda$11:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for `NonInteractableCellsKt.NonInteractableCells`. -/
theorem nonInteractableCells_recompositionSkip_sound
    (imgLoaderId prefsId golStateId cellWindowId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (isThumbnail inOverlay traceEnabled : Bool)
    (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj imgLoaderId), .ext (.obj prefsId), .ext (.obj golStateId),
       .f32 scaledCellDpSize, .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter,
       .i32 (if isThumbnail then 1 else 0), .ext (.obj modId), .i32 (if inOverlay then 1 else 0)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
       (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
       (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
       (9, .i32 (if inOverlay then 1 else 0)), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
       (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
       (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
       (9, .i32 (if inOverlay then 1 else 0)), (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 NonInteractableCellsKt_NonInteractableCells_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigNonInteractable
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" "NonInteractableCells-eFsUips"
        NonInteractableCellsKt_NonInteractableCells_eFsUips_lambda_0_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for
    `NonInteractableCells_skikoKt.PlatformNonInteractableCells`. -/
theorem platformNonInteractableCells_recompositionSkip_sound
    (imgLoaderId prefsId golStateId cellWindowId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (isThumbnail inOverlay traceEnabled : Bool)
    (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj imgLoaderId), .ext (.obj prefsId), .ext (.obj golStateId),
       .f32 scaledCellDpSize, .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter,
       .i32 (if isThumbnail then 1 else 0), .ext (.obj modId), .i32 (if inOverlay then 1 else 0)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
       (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
       (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
       (9, .i32 (if inOverlay then 1 else 0)), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
       (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
       (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
       (9, .i32 (if inOverlay then 1 else 0)), (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigPlatformNonInteractable
        "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt"
        "PlatformNonInteractableCells-eFsUips"
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for
    `CanvasNonInteractableCellsKt.CanvasNonInteractableCells`. -/
theorem canvasNonInteractableCells_recompositionSkip_sound
    (golStateId cellWindowId shapeId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj golStateId), .f32 scaledCellDpSize, .ext (.obj cellWindowId),
       .ext (.obj shapeId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
       (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
       (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
       (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
       (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CanvasNonInteractableCellsKt_CanvasNonInteractableCells_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigCanvasNonInteractable
        "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt"
        "CanvasNonInteractableCells-LZQHP4Q"
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_3_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for
    `SKSLNonInteractableCellsKt.SKSLNonInteractableCells`. -/
theorem skslNonInteractableCells_recompositionSkip_sound
    (golStateId cellWindowId shapeId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj golStateId), .f32 scaledCellDpSize, .ext (.obj cellWindowId),
       .ext (.obj shapeId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
       (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
       (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
       (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
       (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SKSLNonInteractableCellsKt_SKSLNonInteractableCells_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSkslNonInteractable
        "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt"
        "SKSLNonInteractableCells-LZQHP4Q"
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_5_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for
    `CoilNonInteractableCellsKt.CoilNonInteractableCells`. -/
theorem coilNonInteractableCells_recompositionSkip_sound
    (imgLoaderId golStateId cellWindowId shapeId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj imgLoaderId), .ext (.obj golStateId), .f32 scaledCellDpSize,
       .ext (.obj cellWindowId), .ext (.obj shapeId), .i64 pixelOffsetFromCenter,
       .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj golStateId)), (2, .f32 scaledCellDpSize),
       (3, .ext (.obj cellWindowId)), (4, .ext (.obj shapeId)), (5, .i64 pixelOffsetFromCenter),
       (7, .ext (.obj modId)), (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj golStateId)), (2, .f32 scaledCellDpSize),
       (3, .ext (.obj cellWindowId)), (4, .ext (.obj shapeId)), (5, .i64 pixelOffsetFromCenter),
       (7, .ext (.obj modId)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CoilNonInteractableCellsKt_CoilNonInteractableCells_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigCoilNonInteractable
        "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt"
        "CoilNonInteractableCells-UfhJqbk"
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_11_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 5. `SelectionOverlayKt.SelectionOverlay` & `SelectionBoxOverlayKt.SelectionBoxOverlay` -/

private abbrev cSkipLamSigSelectionOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$12:(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionBoxOverlay;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigSelectionBoxOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt.SelectionBoxOverlay_h8_qAlU$lambda$14:(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for `SelectionOverlayKt.SelectionOverlay`. -/
theorem selectionOverlay_recompositionSkip_sound
    (parserId selBoxOvId selSessionId setSelId getSelCsId cellWindowId modId : Nat)
    (scaledCellDpSize : Float32) (pixelOffsetFromCenter : UInt64)
    (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj parserId), .ext (.obj selBoxOvId), .ext (.obj selSessionId),
       .ext (.obj setSelId), .ext (.obj getSelCsId), .f32 scaledCellDpSize,
       .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj parserId)), (1, .ext (.obj selBoxOvId)), (2, .ext (.obj selSessionId)),
       (3, .ext (.obj setSelId)), (4, .ext (.obj getSelCsId)), (5, .f32 scaledCellDpSize),
       (6, .ext (.obj cellWindowId)), (7, .i64 pixelOffsetFromCenter), (9, .ext (.obj modId)),
       (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj parserId)), (1, .ext (.obj selBoxOvId)), (2, .ext (.obj selSessionId)),
       (3, .ext (.obj setSelId)), (4, .ext (.obj getSelCsId)), (5, .f32 scaledCellDpSize),
       (6, .ext (.obj cellWindowId)), (7, .i64 pixelOffsetFromCenter), (9, .ext (.obj modId)),
       (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectionOverlayKt_SelectionOverlay_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectionOverlay
        "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" "SelectionOverlay-lp7fDWU"
        SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_12_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for `SelectionBoxOverlayKt.SelectionBoxOverlay`. -/
theorem selectionBoxOverlay_recompositionSkip_sound
    (thumbCwId selSessionId setSelId getSelCsId cellWindowId modId : Nat)
    (scaledCellPixelSize : Float32) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj thumbCwId), .ext (.obj selSessionId), .ext (.obj setSelId),
       .ext (.obj getSelCsId), .f32 scaledCellPixelSize, .ext (.obj cellWindowId),
       .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj thumbCwId)), (1, .ext (.obj selSessionId)), (2, .ext (.obj setSelId)),
       (3, .ext (.obj getSelCsId)), (4, .f32 scaledCellPixelSize), (5, .ext (.obj cellWindowId)),
       (6, .ext (.obj modId)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj thumbCwId)), (1, .ext (.obj selSessionId)), (2, .ext (.obj setSelId)),
       (3, .ext (.obj getSelCsId)), (4, .f32 scaledCellPixelSize), (5, .ext (.obj cellWindowId)),
       (6, .ext (.obj modId)), (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectionBoxOverlayKt_SelectionBoxOverlay_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectionBoxOverlay
        "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" "SelectionBoxOverlay-h8_qAlU"
        SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_14_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 6. `FixedSelectingBoxOverlayKt` & `TransientSelectingBoxOverlayKt` -/

private abbrev cSkipLamSigFixedSelectingBoxOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay_L6O1Gz0$lambda$1:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigTransientSelectingBoxOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$1:(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for
    `FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay`. -/
theorem fixedSelectingBoxOverlay_recompositionSkip_sound
    (selSessionId setSelId getSelCsId cellWindowId modId : Nat)
    (scaledCellPixelSize : Float32) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj selSessionId), .ext (.obj setSelId), .ext (.obj getSelCsId),
       .f32 scaledCellPixelSize, .ext (.obj cellWindowId), .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj selSessionId)), (1, .ext (.obj setSelId)), (2, .ext (.obj getSelCsId)),
       (3, .f32 scaledCellPixelSize), (4, .ext (.obj cellWindowId)), (5, .ext (.obj modId)),
       (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj selSessionId)), (1, .ext (.obj setSelId)), (2, .ext (.obj getSelCsId)),
       (3, .f32 scaledCellPixelSize), (4, .ext (.obj cellWindowId)), (5, .ext (.obj modId)),
       (6, .i32 ch), (7, .i32 defM), (8, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigFixedSelectingBoxOverlay
        "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt"
        "FixedSelectingBoxOverlay-L6O1Gz0"
        FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_1_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for
    `TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay`. -/
theorem transientSelectingBoxOverlay_recompositionSkip_sound
    (selStateId cellWindowId modId : Nat) (scaledCellPixelSize : Float32)
    (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.ext (.obj selStateId), .f32 scaledCellPixelSize,
       .ext (.obj cellWindowId), .ext (.obj modId)]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj selStateId)), (1, .f32 scaledCellPixelSize),
       (2, .ext (.obj cellWindowId)), (3, .ext (.obj modId)),
       (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj selStateId)), (1, .f32 scaledCellPixelSize),
       (2, .ext (.obj cellWindowId)), (3, .ext (.obj modId)),
       (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigTransientSelectingBoxOverlay
        "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt"
        "TransientSelectingBoxOverlay-0ghyQm8"
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 7. `SelectingBoxKt.SelectingBox` & `SelectionHandleKt.SelectionHandle` -/

private abbrev cSkipLamSigSelectingBox : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectingBoxKt.SelectingBox_iJQMabo$lambda$1:(Landroidx/compose/ui/Modifier;JIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigSelectionHandle : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionHandleKt.SelectionHandle_FNF3uiM$lambda$1:(ZLandroidx/compose/ui/Modifier;JIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Recomposition skip soundness & side-effect freedom for `SelectingBoxKt.SelectingBox`. -/
theorem selectingBox_recompositionSkip_sound
    (modId : Nat) (selectionColor : UInt64) (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal := [.ext (.obj modId), .i64 selectionColor]
    let slots : List (Nat × CSkipVal) :=
      [(0, .ext (.obj modId)), (1, .i64 selectionColor),
       (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .ext (.obj modId)), (1, .i64 selectionColor),
       (3, .i32 ch), (4, .i32 defM), (5, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectingBoxKt_SelectingBox_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectingBox
        "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" "SelectingBox-iJQMabo"
        SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-- Recomposition skip soundness & side-effect freedom for `SelectionHandleKt.SelectionHandle`. -/
theorem selectionHandle_recompositionSkip_sound
    (isSelected : Bool) (modId : Nat) (color : UInt64)
    (traceEnabled : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    let origArgs : List CSkipVal :=
      [.i32 (if isSelected then 1 else 0), .ext (.obj modId), .i64 color]
    let slots : List (Nat × CSkipVal) :=
      [(0, .i32 (if isSelected then 1 else 0)), (1, .ext (.obj modId)), (2, .i64 color),
       (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
    let buildLamSlots (ch defM : UInt32) : List (Nat × CSkipVal) :=
      [(0, .i32 (if isSelected then 1 else 0)), (1, .ext (.obj modId)), (2, .i64 color),
       (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)]
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectionHandleKt_SelectionHandle_prog
        (initCSkipState slots { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectionHandle
        "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" "SelectionHandle-FNF3uiM"
        SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
        origArgs 0 0 endSt buildLamSlots := by
  dsimp only
  refine cSkipCombineProof ?_ ?_
  · jvm_prove
  · intro changed defaultMask jhLam; jvm_prove

/-! ## 8. Master Theorem Across All Core `:ui-cells` Composables -/

/-- Master theorem: whenever `Composer.shouldExecute(false, 0) = false`, every core cell-universe
    and rendering composable in `:ui-cells` (all 17 composables across `CellWindowKt`,
    `CellWindowImplKt`, `InteractableCellsKt`, `InteractableCellKt`, `NonInteractableCellsKt`,
    `NonInteractableCells_skikoKt`, `CanvasNonInteractableCellsKt`, `SKSLNonInteractableCellsKt`,
    `CoilNonInteractableCellsKt`, `SelectionOverlayKt`, `SelectionBoxOverlayKt`,
    `FixedSelectingBoxOverlayKt`, `TransientSelectingBoxOverlayKt`, `SelectingBoxKt`, and
    `SelectionHandleKt`) takes the `Composer.skipToGroupEnd()` fast path with strictly zero side
    effects (`CellsZeroSideEffects`) AND its registered `ScopeUpdateScope.updateScope` lambda
    forwards the exact original parameter tuple with `Compose.updateChangedFlags (changed ||| 1)`
    (`CellsExactRecomposeForwarding`). -/
theorem uiCells_allComposables_recompositionSkip_sideEffectFree_and_updateScope_sound
    (p0 p1 p2 p3 p4 p5 p6 : Nat) (contentDesc : String) (onLongClick : CSkipVal)
    (fSize : Float32) (u64Arg : UInt64) (flagA flagB traceEnabled : Bool)
    (jh : Jvm.JvmHeap CSkipExt) :
    -- 1a. CellWindowKt.ThumbnailImmutableCellWindow
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CellWindowKt_ThumbnailImmutableCellWindow_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigThumbnail
        "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ThumbnailImmutableCellWindow-8d-DW2g"
        CellWindowKt_ThumbnailImmutableCellWindow_8d_DW2g_lambda_0_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3),
         .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])) ∧
    -- 1b. CellWindowKt.ImmutableCellWindow
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CellWindowKt_ImmutableCellWindow_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigImmutable
        "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ImmutableCellWindow-8d-DW2g"
        CellWindowKt_ImmutableCellWindow_8d_DW2g_lambda_0_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3),
         .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])) ∧
    -- 1c. CellWindowKt.MutableCellWindow
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CellWindowKt_MutableCellWindow_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .ext (.obj p4)), (5, .f32 fSize), (6, .i64 u64Arg),
           (8, .i32 (if flagA then 1 else 0)), (9, .ext .composer), (10, .i32 0), (11, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigMutable
        "com/alexvanyo/composelife/ui/cells/CellWindowKt" "MutableCellWindow-_62KBrs"
        CellWindowKt_MutableCellWindow__62KBrs_lambda_0_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3), .ext (.obj p4),
         .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .ext (.obj p4)), (5, .f32 fSize), (6, .i64 u64Arg),
           (8, .i32 (if flagA then 1 else 0)), (9, .i32 ch), (10, .i32 defM), (11, .ext .composer)])) ∧
    -- 2. CellWindowImplKt.CellWindowImpl
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 300 CellWindowImplKt_CellWindowImpl_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .ext (.obj p4)), (5, .ext (.obj p5)), (6, .f32 fSize), (7, .i64 u64Arg),
           (9, .i32 (if flagA then 1 else 0)), (10, .ext (.obj p6)),
           (11, .ext .composer), (12, .i32 0), (13, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigCellWindowImpl
        "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" "CellWindowImpl-_2aneaI"
        CellWindowImplKt_CellWindowImpl__2aneaI_lambda_8_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3), .ext (.obj p4),
         .ext (.obj p5), .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0), .ext (.obj p6)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .ext (.obj p4)), (5, .ext (.obj p5)), (6, .f32 fSize), (7, .i64 u64Arg),
           (9, .i32 (if flagA then 1 else 0)), (10, .ext (.obj p6)),
           (11, .i32 ch), (12, .i32 defM), (13, .ext .composer)])) ∧
    -- 3a. InteractableCellsKt.InteractableCells
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 InteractableCellsKt_InteractableCells_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
           (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigInteractableCells
        "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" "InteractableCells-hqcRQO0"
        InteractableCellsKt_InteractableCells_hqcRQO0_lambda_2_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize,
         .ext (.obj p3), .i64 u64Arg, .ext (.obj p4)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
           (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])) ∧
    -- 3b. InteractableCellKt.InteractableCell
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 InteractableCellKt_InteractableCell_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .str contentDesc),
           (4, .ext (.obj p3)), (5, onLongClick), (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigInteractableCell
        "com/alexvanyo/composelife/ui/cells/InteractableCellKt" "InteractableCell"
        InteractableCellKt_InteractableCell_lambda_4_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .str contentDesc,
         .ext (.obj p3), onLongClick]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .str contentDesc),
           (4, .ext (.obj p3)), (5, onLongClick), (6, .i32 ch), (7, .i32 defM),
           (8, .ext .composer)])) ∧
    -- 4a. NonInteractableCellsKt.NonInteractableCells
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 NonInteractableCellsKt_NonInteractableCells_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
           (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigNonInteractable
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" "NonInteractableCells-eFsUips"
        NonInteractableCellsKt_NonInteractableCells_eFsUips_lambda_0_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize, .ext (.obj p3), .i64 u64Arg,
         .i32 (if flagA then 1 else 0), .ext (.obj p4), .i32 (if flagB then 1 else 0)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
           (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])) ∧
    -- 4b. NonInteractableCells_skikoKt.PlatformNonInteractableCells
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
           (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigPlatformNonInteractable
        "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt"
        "PlatformNonInteractableCells-eFsUips"
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize, .ext (.obj p3), .i64 u64Arg,
         .i32 (if flagA then 1 else 0), .ext (.obj p4), .i32 (if flagB then 1 else 0)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
           (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
           (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])) ∧
    -- 4c. CanvasNonInteractableCellsKt.CanvasNonInteractableCells
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CanvasNonInteractableCellsKt_CanvasNonInteractableCells_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
           (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigCanvasNonInteractable
        "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt"
        "CanvasNonInteractableCells-LZQHP4Q"
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_3_prog
        [.ext (.obj p0), .f32 fSize, .ext (.obj p1), .ext (.obj p2), .i64 u64Arg, .ext (.obj p3)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
           (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .i32 ch), (8, .i32 defM),
           (9, .ext .composer)])) ∧
    -- 4d. SKSLNonInteractableCellsKt.SKSLNonInteractableCells
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SKSLNonInteractableCellsKt_SKSLNonInteractableCells_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
           (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSkslNonInteractable
        "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt"
        "SKSLNonInteractableCells-LZQHP4Q"
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_5_prog
        [.ext (.obj p0), .f32 fSize, .ext (.obj p1), .ext (.obj p2), .i64 u64Arg, .ext (.obj p3)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
           (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .i32 ch), (8, .i32 defM),
           (9, .ext .composer)])) ∧
    -- 4e. CoilNonInteractableCellsKt.CoilNonInteractableCells
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 CoilNonInteractableCellsKt_CoilNonInteractableCells_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .f32 fSize), (3, .ext (.obj p2)),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
           (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigCoilNonInteractable
        "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt"
        "CoilNonInteractableCells-UfhJqbk"
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_11_prog
        [.ext (.obj p0), .ext (.obj p1), .f32 fSize, .ext (.obj p2),
         .ext (.obj p3), .i64 u64Arg, .ext (.obj p4)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .f32 fSize), (3, .ext (.obj p2)),
           (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
           (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])) ∧
    -- 5a. SelectionOverlayKt.SelectionOverlay
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectionOverlayKt_SelectionOverlay_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .ext (.obj p4)), (5, .f32 fSize), (6, .ext (.obj p5)), (7, .i64 u64Arg),
           (9, .ext (.obj p6)), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectionOverlay
        "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" "SelectionOverlay-lp7fDWU"
        SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_12_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3), .ext (.obj p4),
         .f32 fSize, .ext (.obj p5), .i64 u64Arg, .ext (.obj p6)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .ext (.obj p4)), (5, .f32 fSize), (6, .ext (.obj p5)), (7, .i64 u64Arg),
           (9, .ext (.obj p6)), (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])) ∧
    -- 5b. SelectionBoxOverlayKt.SelectionBoxOverlay
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectionBoxOverlayKt_SelectionBoxOverlay_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .f32 fSize), (5, .ext (.obj p4)), (6, .ext (.obj p5)),
           (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectionBoxOverlay
        "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" "SelectionBoxOverlay-h8_qAlU"
        SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_14_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3),
         .f32 fSize, .ext (.obj p4), .ext (.obj p5)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
           (4, .f32 fSize), (5, .ext (.obj p4)), (6, .ext (.obj p5)),
           (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])) ∧
    -- 6a. FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .ext (.obj p4)), (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigFixedSelectingBoxOverlay
        "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt"
        "FixedSelectingBoxOverlay-L6O1Gz0"
        FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_1_prog
        [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize,
         .ext (.obj p3), .ext (.obj p4)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
           (4, .ext (.obj p3)), (5, .ext (.obj p4)), (6, .i32 ch), (7, .i32 defM),
           (8, .ext .composer)])) ∧
    -- 6b. TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigTransientSelectingBoxOverlay
        "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt"
        "TransientSelectingBoxOverlay-0ghyQm8"
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
        [.ext (.obj p0), .f32 fSize, .ext (.obj p1), .ext (.obj p2)]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
           (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)])) ∧
    -- 7a. SelectingBoxKt.SelectingBox
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectingBoxKt_SelectingBox_prog
        (initCSkipState
          [(0, .ext (.obj p0)), (1, .i64 u64Arg), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectingBox
        "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" "SelectingBox-iJQMabo"
        SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
        [.ext (.obj p0), .i64 u64Arg]
        0 0 endSt
        (fun ch defM =>
          [(0, .ext (.obj p0)), (1, .i64 u64Arg), (3, .i32 ch), (4, .i32 defM),
           (5, .ext .composer)])) ∧
    -- 7b. SelectionHandleKt.SelectionHandle
    (∃ endSt,
      Jvm.runJvmRes cSkipHooks 260 SelectionHandleKt_SelectionHandle_prog
        (initCSkipState
          [(0, .i32 (if flagA then 1 else 0)), (1, .ext (.obj p0)), (2, .i64 u64Arg),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { traceEnabled := traceEnabled } jh) = some (.unit, endSt) ∧
      CellsZeroSideEffects jh endSt ∧
      CellsExactRecomposeForwarding
        cSkipLamSigSelectionHandle
        "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" "SelectionHandle-FNF3uiM"
        SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
        [.i32 (if flagA then 1 else 0), .ext (.obj p0), .i64 u64Arg]
        0 0 endSt
        (fun ch defM =>
          [(0, .i32 (if flagA then 1 else 0)), (1, .ext (.obj p0)), (2, .i64 u64Arg),
           (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)])) :=
  ⟨thumbnailImmutableCellWindow_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg flagA traceEnabled jh,
   immutableCellWindow_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg flagA traceEnabled jh,
   mutableCellWindow_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg flagA traceEnabled jh,
   cellWindowImpl_recompositionSkip_sound p0 p1 p2 p3 p4 p5 p6 fSize u64Arg flagA traceEnabled jh,
   interactableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg traceEnabled jh,
   interactableCell_recompositionSkip_sound p0 p1 p2 p3 contentDesc onLongClick traceEnabled jh,
   nonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg flagA flagB traceEnabled jh,
   platformNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg flagA flagB traceEnabled jh,
   canvasNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg traceEnabled jh,
   skslNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg traceEnabled jh,
   coilNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg traceEnabled jh,
   selectionOverlay_recompositionSkip_sound p0 p1 p2 p3 p4 p5 p6 fSize u64Arg traceEnabled jh,
   selectionBoxOverlay_recompositionSkip_sound p0 p1 p2 p3 p4 p5 fSize traceEnabled jh,
   fixedSelectingBoxOverlay_recompositionSkip_sound p0 p1 p2 p3 p4 fSize traceEnabled jh,
   transientSelectingBoxOverlay_recompositionSkip_sound p0 p1 p2 fSize traceEnabled jh,
   selectingBox_recompositionSkip_sound p0 u64Arg traceEnabled jh,
   selectionHandle_recompositionSkip_sound flagA p0 u64Arg traceEnabled jh⟩

end UiCells.KotlinJvmVerification
