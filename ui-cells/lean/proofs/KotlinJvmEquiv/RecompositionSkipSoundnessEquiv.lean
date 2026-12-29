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

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-!
# Two-Sided Recomposition Skipping Soundness for `:ui-cells`

Proves **both** skipping soundness (Direction 1) and non-skipping soundness (Direction 2) directly
over the real lifted desktop JVM bytecode across all **17** core cell-universe, overlay, and
rendering composables in `:ui-cells` (**17** composable entry points + **17** `updateScope`
recomposition lambdas = **34** lifted JVM bytecode programs):

- `CellWindowKt.{ThumbnailImmutableCellWindow, ImmutableCellWindow, MutableCellWindow}`
- `CellWindowImplKt.CellWindowImpl`
- `InteractableCellsKt.InteractableCells`, `InteractableCellKt.InteractableCell`
- `NonInteractableCellsKt.NonInteractableCells`, `NonInteractableCells_skikoKt.PlatformNonInteractableCells`
- `CanvasNonInteractableCellsKt.CanvasNonInteractableCells`,
  `SKSLNonInteractableCellsKt.SKSLNonInteractableCells`,
  `CoilNonInteractableCellsKt.CoilNonInteractableCells`
- `SelectionOverlayKt.SelectionOverlay`, `SelectionBoxOverlayKt.SelectionBoxOverlay`
- `FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay`,
  `TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay`
- `SelectingBoxKt.SelectingBox`, `SelectionHandleKt.SelectionHandle`

Android-only renderers (`AGSLNonInteractableCells`, `OpenGLNonInteractableCells`) are outside
desktop (`jbMain`/`commonMain`) JVM bytecode lifting scope.

## What Is Proved (Honest Scope)

1. **Direction 1 — Skip-Path Protocol & Exact `updateScope` Forwarding (`CellsSkipPathProtocol` +
   `CellsExactRecomposeForwarding`)**:
   - When `changed = 0`, all prologue `Composer.changed`/`changedInstance` queries return `0`
     (unchanged), and `inserting = false`, for **both** `returnNullScope = false` and
     `returnNullScope = true`, and for **both** `defaultMask = 0` and non-zero defaulted-parameter
     bitmask `defaultMask = defaultSkipBit`:
     - the prologue computes `parametersChanged = false`, `flags = 0`, and invokes
       `Composer.shouldExecute(false, 0) = false`,
     - execution takes the `ifeq` skip jump to `Composer.skipToGroupEnd()` (`skipToGroupEndCount = 1`),
       bypassing 100% of the active composable body (all body methods are unhooked / fail-closed
       when `stopAtActiveBody = false`),
     - the restart group is balanced (`startRestartGroupCount = 1`, `endRestartGroupCount = 1`,
       `restartGroupDepth = 0`),
     - `jvmHeap` is identically unchanged (`endSt.jvmHeap = initJvmHeap`),
     - `ScopeUpdateScope.updateScope` registers `none` when `returnNullScope = true`, and the exact
       `LambdaMetafactory` target `(bsmArg, factoryDesc)` and captured tuple `(origArgs, 0, defaultMask)`
       (validated against exact capture count with zero leftover stack items) when `returnNullScope = false`.
   - Executing the real lifted `updateScope` lambda for any symbolic `(changed, defaultMask : UInt32)`
     and any heap object store returns `kotlin.Unit.INSTANCE` with unchanged `jvmHeap` and calls the
     **exact JVM `(cls, method, desc)`** with the exact original parameter tuple, `Composer`,
     `Compose.updateChangedFlags (changed ||| 1)`, and `defaultMask`.

2. **Direction 2 — Non-Skipping Soundness (`CellsNonSkipActiveBodySound`)**:
   - Executes the real lifted prologue, `Composer.shouldExecute`, and the real `.ifeq` skip guard,
     halting cleanly at the first active-body entry marker (`ComposerKt.isTraceInProgress()Z` or
     `Composer.startDefaults()V`, strictly past the `ifeq` skip jump) with `skipToGroupEndCount = 0`
     and `restartGroupDepth = 1`:
     - **Every prologue-checked parameter slot (`∀ dirtySlot : Fin numChangedChecks`, 111 total
       parameter checks across the 17 composables)**: if call `dirtySlot` to
       `Composer.changed`/`changedInstance` returns `1`, the prologue computes
       `shouldExecute(true, 0) = true` and enters the active body at `bodyMarkerPc`.
       (Note: `CellWindowImpl` checks 9 of its 10 arguments because slot 3 `cellStateParser` is not
       checked in its prologue; `PlatformNonInteractableCells` checks 8 of its 9 arguments because
       `inOverlay` is unused on Skiko desktop.)
     - **Force-recompose bit (`changed = 1`)**: the prologue computes `shouldExecute(true, 1) = true`
       (`parametersChanged = true` and `(flags &&& 1) = 1 ≠ 0`) and enters the active body.
     - **Caller-supplied dirty bit (`changed = 4`, i.e., `0b100 << 0`)**: the prologue preserves the
       caller's dirty bit, calls `shouldExecute(true, 0) = true`, and enters the active body.
     - **Initial composition (`inserting = true`)**: even with `changed = 0` and all `changed`
       queries returning `0`, `shouldExecute(false, 0)` returns `true` and enters the active body.

## Explicit Active-Composition Disclosure

This file proves **skip-path body bypass** (Direction 1) and **prologue non-skipping soundness**
(Direction 2). It does **not** claim active-composition state-write freedom across `:ui-cells`:
two composables intentionally mutate snapshot `MutableState` during active composition:
- `FixedSelectingBoxOverlay.kt:291-293`
  (`confirmValueChangeStates[index].value = selectionDraggableHandleState.confirmValueChange`)
- `CoilNonInteractableCells.kt:93-97`
  (`previousPixelOffsetsFromCenter.apply { get(model.cacheKey())?.value = pixelOffsetFromCenter }`)

Full active-composition semantics for individual composables are verified in sibling files
(`InteractableCellUi*.lean`, `CellsOverlaysAndRendererUi.lean`, `SelectionHandleUi.lean`,
`CellWindowEquiv.lean`, `CellWindowImplEquiv.lean`, `InteractableCellsEquiv.lean`,
`NonInteractableAndSelectionBoxEquiv.lean`, `SelectingBoxOverlaysEquiv.lean`,
`SelectionOverlayUiEquiv.lean`).
-/

/-- Domain extension values for `:ui-cells` two-sided recomposition-skip soundness proofs. -/
inductive CSkipExt where
  | composer
  | scopeUpdate
  | unitObj
  | activeBodyEntered
  | obj (id : Nat)
  | updateScopeLambda (id : Nat)
  deriving Repr, Inhabited

abbrev CSkipVal := Jvm.JvmVal CSkipExt

/-- Captured `ScopeUpdateScope.updateScope` lambda target, factory descriptor, and exact captures. -/
structure CSkipCapturedLam where
  bsmArg : String
  factoryDesc : String
  captures : List CSkipVal
  deriving Inhabited

/-- Recorded recomposition call issued by executing a registered `updateScope` lambda,
    recording exact `(cls, method, desc)` asserted definitionally in every theorem. -/
structure CSkipRecomposeCall where
  cls : String
  method : String
  desc : String
  forwardedArgs : List CSkipVal
  deriving Inhabited

/-- Compose restart-group protocol & dirty-bitmask instrumentation heap for `:ui-cells`. -/
structure CSkipHeap where
  inserting : Bool := false
  returnNullScope : Bool := false
  /-- Exact expected capture arity validated by `stepInvokeDynamic` (must equal `captures.length`
      leaving `[.ext .scopeUpdate]` as the sole remaining stack item). -/
  expectedCaptureArity : Nat := 0
  /-- Optional 0-based index of the `Composer.changed`/`changedInstance` call that reports `1`. -/
  dirtyCallIdx : Option Nat := none
  /-- When `true`, hitting the first active-body entry marker (`isTraceInProgress` / `startDefaults`)
      halts cleanly with `.ext .activeBodyEntered`. When `false` (skip path), those markers fail closed. -/
  stopAtActiveBody : Bool := false
  changedCallCount : Nat := 0
  startRestartGroupCount : Nat := 0
  endRestartGroupCount : Nat := 0
  restartGroupDepth : Nat := 0
  skipToGroupEndCount : Nat := 0
  shouldExecuteLog : List (Bool × UInt32 × Bool) := []
  nextLambdaId : Nat := 0
  lambdas : List (Nat × CSkipCapturedLam) := []
  registeredUpdateScope : Option CSkipCapturedLam := none
  recomposeCalls : List CSkipRecomposeCall := []
  deriving Inhabited

abbrev CSkipState := Jvm.JvmState CSkipExt CSkipHeap

/-- Construct an initial JVM state for `:ui-cells` recomposition-skip soundness verification. -/
def initCSkipState (slots : List (Nat × CSkipVal))
    (hp : CSkipHeap := {}) (jh : Jvm.JvmHeap CSkipExt := {}) : CSkipState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cSkipPopArgs (n : Nat) (stk : List CSkipVal) : Option (List CSkipVal × List CSkipVal) :=
  let rec go : Nat → List CSkipVal → List CSkipVal → Option (List CSkipVal × List CSkipVal)
    | 0, rest, acc => some (acc, rest)
    | k + 1, v :: rest, acc => go k rest (v :: acc)
    | _ + 1, [], _ => none
  go n stk []

private def cSkipLookupLambda (id : Nat) : List (Nat × CSkipCapturedLam) → Option CSkipCapturedLam
  | [] => none
  | (lid, entry) :: rest =>
    if lid == id then some entry else cSkipLookupLambda id rest

private def cSkipStepChanged (st : CSkipState) (rest : List CSkipVal) :
    Option CSkipState ⊕ Option CSkipVal :=
  if st.heap.restartGroupDepth == 0 then .inr none
  else
    let idx := st.heap.changedCallCount
    let isDirty :=
      match st.heap.dirtyCallIdx with
      | some k => k == idx
      | none => false
    .inl (some {
      st with
      pc := st.pc + 1
      stack := .i32 (if isDirty then 1 else 0) :: rest
      heap := { st.heap with changedCallCount := idx + 1 }
    })

private def cSkipRecordRecompose (st : CSkipState) (cls method desc : String) (arity : Nat) :
    Option CSkipState ⊕ Option CSkipVal :=
  match cSkipPopArgs arity st.stack with
  | some (args, []) =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := []
      heap := {
        st.heap with
        recomposeCalls := st.heap.recomposeCalls ++
          [{ cls := cls, method := method, desc := desc, forwardedArgs := args }]
      }
    })
  | _ => .inr none

private def cSkipBeqRefExt : CSkipExt → CSkipExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdate, .scopeUpdate => some true
  | .unitObj, .unitObj => some true
  | .activeBodyEntered, .activeBodyEntered => some true
  | _, _ => none

/-- Recompose-forwarding static dispatch for all 17 `:ui-cells` composables.
    Records the verbatim JVM `desc` into `recomposeCalls` (asserted equal to the exact expected
    descriptor by O(1) kernel definitional equality in `CellsExactRecomposeForwarding`) and enforces
    exact argument count with an empty remaining operand stack. -/
private def cSkipStepRecomposeStatic (st : CSkipState) (cls method desc : String) :
    Option CSkipState ⊕ Option CSkipVal :=
  match cls with
  | "com/alexvanyo/composelife/ui/cells/CellWindowKt" =>
    match method with
    | "ThumbnailImmutableCellWindow-8d-DW2g" => cSkipRecordRecompose st cls method desc 10
    | "ImmutableCellWindow-8d-DW2g" => cSkipRecordRecompose st cls method desc 10
    | "MutableCellWindow-_62KBrs" => cSkipRecordRecompose st cls method desc 11
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" =>
    if method == "CellWindowImpl-_2aneaI" then cSkipRecordRecompose st cls method desc 13
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" =>
    if method == "InteractableCells-hqcRQO0" then cSkipRecordRecompose st cls method desc 10
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/InteractableCellKt" =>
    if method == "InteractableCell" then cSkipRecordRecompose st cls method desc 9
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" =>
    if method == "NonInteractableCells-eFsUips" then cSkipRecordRecompose st cls method desc 12
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt" =>
    if method == "PlatformNonInteractableCells-eFsUips" then cSkipRecordRecompose st cls method desc 12
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt" =>
    if method == "CanvasNonInteractableCells-LZQHP4Q" then cSkipRecordRecompose st cls method desc 9
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt" =>
    if method == "SKSLNonInteractableCells-LZQHP4Q" then cSkipRecordRecompose st cls method desc 9
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt" =>
    if method == "CoilNonInteractableCells-UfhJqbk" then cSkipRecordRecompose st cls method desc 10
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
    if method == "SelectionOverlay-lp7fDWU" then cSkipRecordRecompose st cls method desc 12
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" =>
    if method == "SelectionBoxOverlay-h8_qAlU" then cSkipRecordRecompose st cls method desc 10
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
    if method == "FixedSelectingBoxOverlay-L6O1Gz0" then cSkipRecordRecompose st cls method desc 9
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt" =>
    if method == "TransientSelectingBoxOverlay-0ghyQm8" then cSkipRecordRecompose st cls method desc 7
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" =>
    if method == "SelectingBox-iJQMabo" then cSkipRecordRecompose st cls method desc 5
    else .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" =>
    if method == "SelectionHandle-FNF3uiM" then cSkipRecordRecompose st cls method desc 6
    else .inr none
  | _ => .inr none

/-- Fail-closed JVM hooks for `:ui-cells` two-sided recomposition-skip and `updateScope` verification.
    Matches exact `(cls, method, desc)` on every Compose runtime call, records verbatim `(cls, method, desc)`
    on recompose-forwarding targets and verbatim `(bsmArg, factoryDesc)` on `LambdaMetafactory` (asserted
    definitionally in every theorem), validates exact capture arity in `stepInvokeDynamic` with zero
    leftover stack elements, enforces `restartGroupDepth > 0` on `changed*`, `shouldExecute`,
    `skipToGroupEnd`, and `endRestartGroup`, honors `flags &&& 1` and `inserting` in `shouldExecute`,
    and leaves all active-body methods unhooked (except the explicit `stopAtActiveBody` entry probe). -/
def cSkipHooks : Jvm.JvmHooks CSkipExt CSkipHeap where
  beqRefExt := cSkipBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic _ cls field desc :=
    match cls, field, desc with
    | "kotlin/Unit", "INSTANCE", "Lkotlin/Unit;" => some (.ext .unitObj)
    | _, _, _ => none
  stepInvokeDynamic st bsm name desc :=
    if bsm == "LambdaMetafactory" then
      match cSkipPopArgs st.heap.expectedCaptureArity st.stack with
      | some (caps, [.ext .scopeUpdate]) =>
        let lid := st.heap.nextLambdaId
        let hp' := {
          st.heap with
          nextLambdaId := lid + 1
          lambdas := (lid, { bsmArg := name, factoryDesc := desc, captures := caps }) :: st.heap.lambdas
        }
        .inl (some {
          st with
          pc := st.pc + 1
          stack := [.ext (.updateScopeLambda lid), .ext .scopeUpdate]
          heap := hp'
        })
      | _ => .inr none
    else .inr none
  stepInvokeStatic st cls method desc :=
    match method with
    | "checkNotNullParameter" =>
      if cls == "kotlin/jvm/internal/Intrinsics" &&
         desc == "(Ljava/lang/Object;Ljava/lang/String;)V" then
        match st.stack with
        | .str _ :: v :: rest =>
          if v.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      else .inr none
    | "sourceInformation" =>
      if cls == "androidx/compose/runtime/ComposerKt" &&
         desc == "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V" then
        match st.stack with
        | .str _ :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      else .inr none
    | "updateChangedFlags" =>
      if cls == "androidx/compose/runtime/RecomposeScopeImplKt" && desc == "(I)I" then
        match st.stack with
        | .i32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (Compose.updateChangedFlags f) :: rest })
        | _ => .inr none
      else .inr none
    | "isTraceInProgress" =>
      if cls == "androidx/compose/runtime/ComposerKt" && desc == "()Z" &&
         st.heap.stopAtActiveBody && st.heap.restartGroupDepth > 0 then
        .inr (some (.ext .activeBodyEntered))
      else .inr none
    | _ => cSkipStepRecomposeStatic st cls method desc
  stepInvokeInterface st cls method desc :=
    match method with
    | "changed" =>
      if cls == "androidx/compose/runtime/Composer" then
        match desc, st.stack with
        | "(Ljava/lang/Object;)Z", _ :: .ext .composer :: rest => cSkipStepChanged st rest
        | "(Z)Z", .i32 _ :: .ext .composer :: rest => cSkipStepChanged st rest
        | "(F)Z", .f32 _ :: .ext .composer :: rest => cSkipStepChanged st rest
        | "(J)Z", .i64 _ :: .ext .composer :: rest => cSkipStepChanged st rest
        | _, _ => .inr none
      else .inr none
    | "changedInstance" =>
      if cls == "androidx/compose/runtime/Composer" && desc == "(Ljava/lang/Object;)Z" then
        match st.stack with
        | _ :: .ext .composer :: rest => cSkipStepChanged st rest
        | _ => .inr none
      else .inr none
    | "startRestartGroup" =>
      if cls == "androidx/compose/runtime/Composer" &&
         desc == "(I)Landroidx/compose/runtime/Composer;" then
        match st.stack with
        | .i32 _ :: .ext .composer :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext .composer :: rest
            heap := {
              st.heap with
              startRestartGroupCount := st.heap.startRestartGroupCount + 1
              restartGroupDepth := st.heap.restartGroupDepth + 1
            }
          })
        | _ => .inr none
      else .inr none
    | "shouldExecute" =>
      if cls == "androidx/compose/runtime/Composer" && desc == "(ZI)Z" then
        if st.heap.restartGroupDepth == 0 then .inr none
        else
          match st.stack with
          | .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
            let pCh := paramsChanged != 0
            let exec := pCh || ((flags &&& 1) != 0) || st.heap.inserting
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .i32 (if exec then 1 else 0) :: rest
              heap := {
                st.heap with
                shouldExecuteLog := st.heap.shouldExecuteLog ++ [(pCh, flags, exec)]
              }
            })
          | _ => .inr none
      else .inr none
    | "skipToGroupEnd" =>
      if cls == "androidx/compose/runtime/Composer" && desc == "()V" then
        if st.heap.restartGroupDepth == 0 then .inr none
        else
          match st.stack with
          | .ext .composer :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := { st.heap with skipToGroupEndCount := st.heap.skipToGroupEndCount + 1 }
            })
          | _ => .inr none
      else .inr none
    | "endRestartGroup" =>
      if cls == "androidx/compose/runtime/Composer" &&
         desc == "()Landroidx/compose/runtime/ScopeUpdateScope;" then
        if st.heap.restartGroupDepth == 0 then .inr none
        else
          match st.stack with
          | .ext .composer :: rest =>
            let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdate
            .inl (some {
              st with
              pc := st.pc + 1
              stack := ret :: rest
              heap := {
                st.heap with
                endRestartGroupCount := st.heap.endRestartGroupCount + 1
                restartGroupDepth := st.heap.restartGroupDepth - 1
              }
            })
          | _ => .inr none
      else .inr none
    | "startDefaults" =>
      if cls == "androidx/compose/runtime/Composer" && desc == "()V" &&
         st.heap.stopAtActiveBody && st.heap.restartGroupDepth > 0 then
        match st.stack with
        | .ext .composer :: _ => .inr (some (.ext .activeBodyEntered))
        | _ => .inr none
      else .inr none
    | "updateScope" =>
      if cls == "androidx/compose/runtime/ScopeUpdateScope" &&
         desc == "(Lkotlin/jvm/functions/Function2;)V" then
        match st.stack with
        | .ext (.updateScopeLambda lid) :: .ext .scopeUpdate :: rest =>
          match cSkipLookupLambda lid st.heap.lambdas with
          | some entry =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := { st.heap with registeredUpdateScope := some entry }
            })
          | none => .inr none
        | _ => .inr none
      else .inr none
    | _ => .inr none

/-! ## Honest Two-Sided Skip-Protocol, `updateScope`, and Non-Skipping Predicates -/

/-- Post-skip Compose protocol predicate:
    - `jvmHeap` is identically unchanged (`endSt.jvmHeap = initJvmHeap`)
    - exact `changedCallCount` prologue queries executed
    - `Composer.shouldExecute(false, 0)` observed and returned `false`
    - `Composer.skipToGroupEnd()` called once (`skipToGroupEndCount = 1`, bypassing 100% of body)
    - balanced restart group (`startRestartGroupCount = 1`, `endRestartGroupCount = 1`,
      `restartGroupDepth = 0`). -/
def CellsSkipPathProtocol
    (initJvmHeap : Jvm.JvmHeap CSkipExt)
    (expectedChangedCalls : Nat)
    (endSt : CSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.changedCallCount = expectedChangedCalls ∧
  endSt.heap.shouldExecuteLog = [(false, 0, false)] ∧
  endSt.heap.skipToGroupEndCount = 1 ∧
  endSt.heap.startRestartGroupCount = 1 ∧
  endSt.heap.endRestartGroupCount = 1 ∧
  endSt.heap.restartGroupDepth = 0

/-- Exact `updateScope` lambda forwarding predicate:
    invoking the real lifted `updateScope` lambda for any symbolic `(changed, defaultMask : UInt32)`
    and any heap object store returns `kotlin.Unit.INSTANCE` with unchanged `jvmHeap` and calls the
    exact `(targetCls, targetMethod, targetDesc)` with the exact original parameter tuple,
    `Composer`, `Compose.updateChangedFlags (changed ||| 1)`, and `defaultMask`. -/
def CellsExactRecomposeForwarding
    (targetCls targetMethod targetDesc : String)
    (lamProg : List Jvm.JvmInstr)
    (origArgs : List CSkipVal)
    (buildLamSlots : UInt32 → UInt32 → List (Nat × CSkipVal)) : Prop :=
  ∀ (changed defaultMask : UInt32) (objs : Array (Jvm.HeapObj CSkipExt)),
    let jhLam : Jvm.JvmHeap CSkipExt := { objects := objs }
    ∃ lamEndSt,
      Jvm.runJvmRes cSkipHooks 30 lamProg (initCSkipState (buildLamSlots changed defaultMask) {} jhLam) =
        some (.ext .unitObj, lamEndSt) ∧
      lamEndSt.jvmHeap = jhLam ∧
      lamEndSt.heap.recomposeCalls =
        [{ cls := targetCls
           method := targetMethod
           desc := targetDesc
           forwardedArgs :=
             origArgs ++
             [.ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defaultMask] }]

/-- Active-body entry observation for Direction 2 (non-skipping soundness):
    executing the real prologue + `shouldExecute` + `.ifeq` skip guard enters the active body at
    `bodyMarkerPc` (strictly past the `ifeq` skip jump), with `skipToGroupEndCount = 0`,
    `endRestartGroupCount = 0`, `restartGroupDepth = 1`, unchanged `jvmHeap`, and the exact
    `shouldExecute(expectedParamsChanged, expectedFlags) = true` observation. -/
def CellsEnteredActiveBody
    (initJvmHeap : Jvm.JvmHeap CSkipExt)
    (bodyMarkerPc : Nat)
    (expectedParamsChanged : Bool)
    (expectedFlags : UInt32)
    (endSt : CSkipState) : Prop :=
  endSt.pc = bodyMarkerPc ∧
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.skipToGroupEndCount = 0 ∧
  endSt.heap.startRestartGroupCount = 1 ∧
  endSt.heap.endRestartGroupCount = 0 ∧
  endSt.heap.restartGroupDepth = 1 ∧
  endSt.heap.shouldExecuteLog = [(expectedParamsChanged, expectedFlags, true)]

/-- Direction 2 — Non-Skipping Soundness across:
    1. Every prologue-checked parameter slot (`∀ dirtySlot : Fin numChangedChecks`): reporting
       `1` on call `dirtySlot` to `Composer.changed`/`changedInstance` yields
       `shouldExecute(true, 0) = true` and enters the active body at `bodyMarkerPc`.
    2. Force-recompose bit (`changed = 1`): yields `shouldExecute(true, 1) = true` and enters
       the active body at `bodyMarkerPc`.
    3. Caller-supplied dirty bit (`changed = 4`, slot 0 dirty): yields `shouldExecute(true, 0) = true`
       and enters the active body at `bodyMarkerPc`.
    4. Initial composition (`inserting = true`): yields `shouldExecute(false, 0) = true` and enters
       the active body at `bodyMarkerPc`. -/
def CellsNonSkipActiveBodySound
    (prog : List Jvm.JvmInstr)
    (fuel : Nat)
    (numChangedChecks bodyMarkerPc : Nat)
    (buildSlots : UInt32 → UInt32 → List (Nat × CSkipVal))
    (jh : Jvm.JvmHeap CSkipExt) : Prop :=
  (∀ (dirtySlot : Fin numChangedChecks),
    ∃ endSt,
      Jvm.runJvmRes cSkipHooks fuel prog
        (initCSkipState (buildSlots 0 0)
          { dirtyCallIdx := some dirtySlot.val, stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, endSt) ∧
      CellsEnteredActiveBody jh bodyMarkerPc true 0 endSt) ∧
  (∃ endSt,
    Jvm.runJvmRes cSkipHooks fuel prog
      (initCSkipState (buildSlots 1 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, endSt) ∧
    CellsEnteredActiveBody jh bodyMarkerPc true 1 endSt) ∧
  (∃ endSt,
    Jvm.runJvmRes cSkipHooks fuel prog
      (initCSkipState (buildSlots 4 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, endSt) ∧
    CellsEnteredActiveBody jh bodyMarkerPc true 0 endSt) ∧
  (∃ endSt,
    Jvm.runJvmRes cSkipHooks fuel prog
      (initCSkipState (buildSlots 0 0) { inserting := true, stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, endSt) ∧
    CellsEnteredActiveBody jh bodyMarkerPc false 0 endSt)

/-- Full Two-Sided Recomposition Skipping Soundness specification for a `:ui-cells` composable:
    - Direction 1a: Skip path (`defaultMask = 0`) for both `returnNullScope = true/false`.
    - Direction 1b: Skip path with non-zero defaulted parameter mask (`defaultMask = defaultSkipBit`)
      for both `returnNullScope = true/false`.
    - Direction 1c: Exact `updateScope` lambda forwarding (`CellsExactRecomposeForwarding`).
    - Direction 2: Non-skipping soundness (`CellsNonSkipActiveBodySound`). -/
def CellsTwoSidedSkipSpec
    (prog lamProg : List Jvm.JvmInstr)
    (fuel : Nat)
    (expectedLamSig expectedFactoryDesc targetCls targetMethod targetDesc : String)
    (numChangedChecks defaultSkipBit numChangedChecksDefault bodyMarkerPc : Nat)
    (origArgs : List CSkipVal)
    (buildSlots : UInt32 → UInt32 → List (Nat × CSkipVal))
    (buildLamSlots : UInt32 → UInt32 → List (Nat × CSkipVal))
    (returnNullScope : Bool)
    (jh : Jvm.JvmHeap CSkipExt) : Prop :=
  let skipHp : CSkipHeap :=
    { returnNullScope := returnNullScope, expectedCaptureArity := origArgs.length + 2 }
  (∃ endSt,
    Jvm.runJvmRes cSkipHooks fuel prog (initCSkipState (buildSlots 0 0) skipHp jh) =
      some (.unit, endSt) ∧
    CellsSkipPathProtocol jh numChangedChecks endSt ∧
    endSt.heap.registeredUpdateScope =
      if returnNullScope then none
      else some {
        bsmArg := expectedLamSig
        factoryDesc := expectedFactoryDesc
        captures := origArgs ++ [.i32 0, .i32 0]
      }) ∧
  (∃ endSt,
    Jvm.runJvmRes cSkipHooks fuel prog
      (initCSkipState (buildSlots 0 defaultSkipBit.toUInt32) skipHp jh) =
      some (.unit, endSt) ∧
    CellsSkipPathProtocol jh numChangedChecksDefault endSt ∧
    endSt.heap.registeredUpdateScope =
      if returnNullScope then none
      else some {
        bsmArg := expectedLamSig
        factoryDesc := expectedFactoryDesc
        captures := origArgs ++ [.i32 0, .i32 defaultSkipBit.toUInt32]
      }) ∧
  CellsExactRecomposeForwarding targetCls targetMethod targetDesc lamProg origArgs buildLamSlots ∧
  CellsNonSkipActiveBodySound prog fuel numChangedChecks bodyMarkerPc buildSlots jh

private theorem cSkipForAllFinZero {P : Fin 0 → Prop} : ∀ i : Fin 0, P i :=
  fun i => absurd i.isLt (Nat.not_lt_zero _)

private theorem cSkipForAllFinSucc {n : Nat} {P : Fin (n + 1) → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ n⟩)
    (hrest : ∀ i : Fin n, P i.succ) : ∀ i : Fin (n + 1), P i := by
  intro ⟨v, hv⟩
  cases v with
  | zero => exact h0
  | succ k => exact hrest ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-! ## 1. `CellWindowKt.{ThumbnailImmutableCellWindow, ImmutableCellWindow, MutableCellWindow}` -/

private abbrev cSkipLamSigThumbnail : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowKt.ThumbnailImmutableCellWindow_8d_DW2g$lambda$0:(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/ViewportInteractionConfig;Landroidx/compose/ui/Modifier;FJZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescThumbnail : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/ViewportInteractionConfig;Landroidx/compose/ui/Modifier;FJZII)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescThumbnail : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/ViewportInteractionConfig;Landroidx/compose/ui/Modifier;FJZLandroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigImmutable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowKt.ImmutableCellWindow_8d_DW2g$lambda$0:(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/CellWindowInteractionState;Landroidx/compose/ui/Modifier;FJZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescImmutable : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/CellWindowInteractionState;Landroidx/compose/ui/Modifier;FJZII)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescImmutable : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/CellWindowInteractionState;Landroidx/compose/ui/Modifier;FJZLandroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigMutable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowKt.MutableCellWindow__62KBrs$lambda$0:(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;FJZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescMutable : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;FJZII)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescMutable : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;FJZLandroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for `CellWindowKt.ThumbnailImmutableCellWindow`. -/
theorem thumbnailImmutableCellWindow_recompositionSkip_sound
    (cwImplId golStateId vpCfgId modId : Nat) (cellDpSize : Float32) (centerOffset : UInt64)
    (inOverlay returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      CellWindowKt_ThumbnailImmutableCellWindow_prog
      CellWindowKt_ThumbnailImmutableCellWindow_8d_DW2g_lambda_0_prog
      260 cSkipLamSigThumbnail cSkipFactoryDescThumbnail
      "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ThumbnailImmutableCellWindow-8d-DW2g"
      cSkipDescThumbnail 7 4 6 209
      [.ext (.obj cwImplId), .ext (.obj golStateId), .ext (.obj vpCfgId), .ext (.obj modId),
       .f32 cellDpSize, .i64 centerOffset, .i32 (if inOverlay then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj vpCfgId)),
         (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
         (7, .i32 (if inOverlay then 1 else 0)), (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj vpCfgId)),
         (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
         (7, .i32 (if inOverlay then 1 else 0)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for `CellWindowKt.ImmutableCellWindow`. -/
theorem immutableCellWindow_recompositionSkip_sound
    (cwImplId golStateId interStateId modId : Nat) (cellDpSize : Float32) (centerOffset : UInt64)
    (inOverlay returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      CellWindowKt_ImmutableCellWindow_prog
      CellWindowKt_ImmutableCellWindow_8d_DW2g_lambda_0_prog
      260 cSkipLamSigImmutable cSkipFactoryDescImmutable
      "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ImmutableCellWindow-8d-DW2g"
      cSkipDescImmutable 7 4 6 201
      [.ext (.obj cwImplId), .ext (.obj golStateId), .ext (.obj interStateId), .ext (.obj modId),
       .f32 cellDpSize, .i64 centerOffset, .i32 (if inOverlay then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj interStateId)),
         (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
         (7, .i32 (if inOverlay then 1 else 0)), (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj cwImplId)), (1, .ext (.obj golStateId)), (2, .ext (.obj interStateId)),
         (3, .ext (.obj modId)), (4, .f32 cellDpSize), (5, .i64 centerOffset),
         (7, .i32 (if inOverlay then 1 else 0)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for `CellWindowKt.MutableCellWindow`. -/
theorem mutableCellWindow_recompositionSkip_sound
    (cwImplId mutGolId mutInterId modId isEditableId : Nat) (cellDpSize : Float32)
    (centerOffset : UInt64) (inOverlay returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      CellWindowKt_MutableCellWindow_prog
      CellWindowKt_MutableCellWindow__62KBrs_lambda_0_prog
      260 cSkipLamSigMutable cSkipFactoryDescMutable
      "com/alexvanyo/composelife/ui/cells/CellWindowKt" "MutableCellWindow-_62KBrs"
      cSkipDescMutable 8 4 7 231
      [.ext (.obj cwImplId), .ext (.obj mutGolId), .ext (.obj mutInterId), .ext (.obj modId),
       .ext (.obj isEditableId), .f32 cellDpSize, .i64 centerOffset, .i32 (if inOverlay then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj cwImplId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj mutInterId)),
         (3, .ext (.obj modId)), (4, .ext (.obj isEditableId)), (5, .f32 cellDpSize),
         (6, .i64 centerOffset), (8, .i32 (if inOverlay then 1 else 0)),
         (9, .ext .composer), (10, .i32 ch), (11, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj cwImplId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj mutInterId)),
         (3, .ext (.obj modId)), (4, .ext (.obj isEditableId)), (5, .f32 cellDpSize),
         (6, .i64 centerOffset), (8, .i32 (if inOverlay then 1 else 0)),
         (9, .i32 ch), (10, .i32 defM), (11, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 2. `CellWindowImplKt.CellWindowImpl` -/

private abbrev cSkipLamSigCellWindowImpl : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindowImplKt.CellWindowImpl__2aneaI$lambda$8:(Lcom/alexvanyo/composelife/ui/cells/NonInteractableCells;Lcom/alexvanyo/composelife/ui/cells/InteractableCells;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionOverlay;Lcom/alexvanyo/composelife/ui/cells/CellWindowUiState;FJZLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescCellWindowImpl : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/NonInteractableCells;Lcom/alexvanyo/composelife/ui/cells/InteractableCells;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionOverlay;Lcom/alexvanyo/composelife/ui/cells/CellWindowUiState;FJZLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescCellWindowImpl : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/NonInteractableCells;Lcom/alexvanyo/composelife/ui/cells/InteractableCells;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionOverlay;Lcom/alexvanyo/composelife/ui/cells/CellWindowUiState;FJZLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for `CellWindowImplKt.CellWindowImpl`. -/
theorem cellWindowImpl_recompositionSkip_sound
    (nicId icId prefsId parserId selOvId uiStateId modId : Nat) (cellDpSize : Float32)
    (centerOffset : UInt64) (inOverlay returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      CellWindowImplKt_CellWindowImpl_prog
      CellWindowImplKt_CellWindowImpl__2aneaI_lambda_8_prog
      300 cSkipLamSigCellWindowImpl cSkipFactoryDescCellWindowImpl
      "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" "CellWindowImpl-_2aneaI"
      cSkipDescCellWindowImpl 9 16 8 215
      [.ext (.obj nicId), .ext (.obj icId), .ext (.obj prefsId), .ext (.obj parserId),
       .ext (.obj selOvId), .ext (.obj uiStateId), .f32 cellDpSize, .i64 centerOffset,
       .i32 (if inOverlay then 1 else 0), .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj nicId)), (1, .ext (.obj icId)), (2, .ext (.obj prefsId)),
         (3, .ext (.obj parserId)), (4, .ext (.obj selOvId)), (5, .ext (.obj uiStateId)),
         (6, .f32 cellDpSize), (7, .i64 centerOffset), (9, .i32 (if inOverlay then 1 else 0)),
         (10, .ext (.obj modId)), (11, .ext .composer), (12, .i32 ch), (13, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj nicId)), (1, .ext (.obj icId)), (2, .ext (.obj prefsId)),
         (3, .ext (.obj parserId)), (4, .ext (.obj selOvId)), (5, .ext (.obj uiStateId)),
         (6, .f32 cellDpSize), (7, .i64 centerOffset), (9, .i32 (if inOverlay then 1 else 0)),
         (10, .ext (.obj modId)), (11, .i32 ch), (12, .i32 defM), (13, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 3. `InteractableCellsKt.InteractableCells` & `InteractableCellKt.InteractableCell` -/

private abbrev cSkipLamSigInteractableCells : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellsKt.InteractableCells_hqcRQO0$lambda$2:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescInteractableCells : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescInteractableCells : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigInteractableCell : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$4:(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/cells/DrawState;Lcom/alexvanyo/composelife/preferences/CurrentShape;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescInteractableCell : String :=
  "(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/cells/DrawState;Lcom/alexvanyo/composelife/preferences/CurrentShape;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescInteractableCell : String :=
  "(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/cells/DrawState;Lcom/alexvanyo/composelife/preferences/CurrentShape;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for `InteractableCellsKt.InteractableCells`. -/
theorem interactableCells_recompositionSkip_sound
    (prefsId mutGolId setSelId cellWindowId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      InteractableCellsKt_InteractableCells_prog
      InteractableCellsKt_InteractableCells_hqcRQO0_lambda_2_prog
      260 cSkipLamSigInteractableCells cSkipFactoryDescInteractableCells
      "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" "InteractableCells-hqcRQO0"
      cSkipDescInteractableCells 7 32 6 149
      [.ext (.obj prefsId), .ext (.obj mutGolId), .ext (.obj setSelId), .f32 scaledCellDpSize,
       .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj prefsId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj setSelId)),
         (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
         (7, .ext (.obj modId)), (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj prefsId)), (1, .ext (.obj mutGolId)), (2, .ext (.obj setSelId)),
         (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
         (7, .ext (.obj modId)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for `InteractableCellKt.InteractableCell`
    (for arbitrary nullable `onLongClick : CSkipVal` and `contentDescription : String`). -/
theorem interactableCell_recompositionSkip_sound
    (modId drawStateId shapeId onValueChangeId : Nat) (contentDescription : String)
    (onLongClick : CSkipVal) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      InteractableCellKt_InteractableCell_prog
      InteractableCellKt_InteractableCell_lambda_4_prog
      260 cSkipLamSigInteractableCell cSkipFactoryDescInteractableCell
      "com/alexvanyo/composelife/ui/cells/InteractableCellKt" "InteractableCell"
      cSkipDescInteractableCell 6 32 5 153
      [.ext (.obj modId), .ext (.obj drawStateId), .ext (.obj shapeId), .str contentDescription,
       .ext (.obj onValueChangeId), onLongClick]
      (fun ch defM =>
        [(0, .ext (.obj modId)), (1, .ext (.obj drawStateId)), (2, .ext (.obj shapeId)),
         (3, .str contentDescription), (4, .ext (.obj onValueChangeId)), (5, onLongClick),
         (6, .ext .composer), (7, .i32 ch), (8, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj modId)), (1, .ext (.obj drawStateId)), (2, .ext (.obj shapeId)),
         (3, .str contentDescription), (4, .ext (.obj onValueChangeId)), (5, onLongClick),
         (6, .i32 ch), (7, .i32 defM), (8, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 4. `NonInteractableCellsKt`, `NonInteractableCells_skikoKt`, `Canvas*`, `SKSL*`, & `Coil*` -/

private abbrev cSkipLamSigNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt.NonInteractableCells_eFsUips$lambda$0:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescNonInteractable : String :=
  "(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZII)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescNonInteractable : String :=
  "(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZLandroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigPlatformNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt.PlatformNonInteractableCells_eFsUips$lambda$0:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigCanvasNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt.CanvasNonInteractableCells_LZQHP4Q$lambda$3:(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescCanvasSksl : String :=
  "(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescCanvasSksl : String :=
  "(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigSkslNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$5:(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipLamSigCoilNonInteractable : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt.CoilNonInteractableCells_UfhJqbk$lambda$11:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescCoilNonInteractable : String :=
  "(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescCoilNonInteractable : String :=
  "(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for `NonInteractableCellsKt.NonInteractableCells`. -/
theorem nonInteractableCells_recompositionSkip_sound
    (imgLoaderId prefsId golStateId cellWindowId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (isThumbnail inOverlay returnNullScope : Bool)
    (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      NonInteractableCellsKt_NonInteractableCells_prog
      NonInteractableCellsKt_NonInteractableCells_eFsUips_lambda_0_prog
      260 cSkipLamSigNonInteractable cSkipFactoryDescNonInteractable
      "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" "NonInteractableCells-eFsUips"
      cSkipDescNonInteractable 9 32 8 200
      [.ext (.obj imgLoaderId), .ext (.obj prefsId), .ext (.obj golStateId),
       .f32 scaledCellDpSize, .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter,
       .i32 (if isThumbnail then 1 else 0), .ext (.obj modId), .i32 (if inOverlay then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
         (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
         (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
         (9, .i32 (if inOverlay then 1 else 0)), (10, .ext .composer), (11, .i32 ch), (12, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
         (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
         (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
         (9, .i32 (if inOverlay then 1 else 0)), (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for
    `NonInteractableCells_skikoKt.PlatformNonInteractableCells`. -/
theorem platformNonInteractableCells_recompositionSkip_sound
    (imgLoaderId prefsId golStateId cellWindowId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (isThumbnail inOverlay returnNullScope : Bool)
    (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
      260 cSkipLamSigPlatformNonInteractable cSkipFactoryDescNonInteractable
      "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt"
      "PlatformNonInteractableCells-eFsUips"
      cSkipDescNonInteractable 8 32 7 177
      [.ext (.obj imgLoaderId), .ext (.obj prefsId), .ext (.obj golStateId),
       .f32 scaledCellDpSize, .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter,
       .i32 (if isThumbnail then 1 else 0), .ext (.obj modId), .i32 (if inOverlay then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
         (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
         (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
         (9, .i32 (if inOverlay then 1 else 0)), (10, .ext .composer), (11, .i32 ch), (12, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj prefsId)), (2, .ext (.obj golStateId)),
         (3, .f32 scaledCellDpSize), (4, .ext (.obj cellWindowId)), (5, .i64 pixelOffsetFromCenter),
         (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.obj modId)),
         (9, .i32 (if inOverlay then 1 else 0)), (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for
    `CanvasNonInteractableCellsKt.CanvasNonInteractableCells`. -/
theorem canvasNonInteractableCells_recompositionSkip_sound
    (golStateId cellWindowId shapeId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_prog
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_3_prog
      260 cSkipLamSigCanvasNonInteractable cSkipFactoryDescCanvasSksl
      "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt"
      "CanvasNonInteractableCells-LZQHP4Q"
      cSkipDescCanvasSksl 6 32 5 140
      [.ext (.obj golStateId), .f32 scaledCellDpSize, .ext (.obj cellWindowId),
       .ext (.obj shapeId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
         (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
         (7, .ext .composer), (8, .i32 ch), (9, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
         (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
         (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for
    `SKSLNonInteractableCellsKt.SKSLNonInteractableCells`. -/
theorem skslNonInteractableCells_recompositionSkip_sound
    (golStateId cellWindowId shapeId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_prog
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_5_prog
      260 cSkipLamSigSkslNonInteractable cSkipFactoryDescCanvasSksl
      "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt"
      "SKSLNonInteractableCells-LZQHP4Q"
      cSkipDescCanvasSksl 6 32 5 140
      [.ext (.obj golStateId), .f32 scaledCellDpSize, .ext (.obj cellWindowId),
       .ext (.obj shapeId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
         (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
         (7, .ext .composer), (8, .i32 ch), (9, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj golStateId)), (1, .f32 scaledCellDpSize), (2, .ext (.obj cellWindowId)),
         (3, .ext (.obj shapeId)), (4, .i64 pixelOffsetFromCenter), (6, .ext (.obj modId)),
         (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for
    `CoilNonInteractableCellsKt.CoilNonInteractableCells`.
    (Note: on the active composition path, `CoilNonInteractableCells.kt:93-97` mutates cached
    `MutableState<Offset>` entries; this theorem certifies skip-path body bypass and prologue
    non-skipping soundness only.) -/
theorem coilNonInteractableCells_recompositionSkip_sound
    (imgLoaderId golStateId cellWindowId shapeId modId : Nat) (scaledCellDpSize : Float32)
    (pixelOffsetFromCenter : UInt64) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      CoilNonInteractableCellsKt_CoilNonInteractableCells_prog
      CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_11_prog
      260 cSkipLamSigCoilNonInteractable cSkipFactoryDescCoilNonInteractable
      "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt"
      "CoilNonInteractableCells-UfhJqbk"
      cSkipDescCoilNonInteractable 7 32 6 165
      [.ext (.obj imgLoaderId), .ext (.obj golStateId), .f32 scaledCellDpSize,
       .ext (.obj cellWindowId), .ext (.obj shapeId), .i64 pixelOffsetFromCenter,
       .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj golStateId)), (2, .f32 scaledCellDpSize),
         (3, .ext (.obj cellWindowId)), (4, .ext (.obj shapeId)), (5, .i64 pixelOffsetFromCenter),
         (7, .ext (.obj modId)), (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj imgLoaderId)), (1, .ext (.obj golStateId)), (2, .f32 scaledCellDpSize),
         (3, .ext (.obj cellWindowId)), (4, .ext (.obj shapeId)), (5, .i64 pixelOffsetFromCenter),
         (7, .ext (.obj modId)), (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 5. `SelectionOverlayKt.SelectionOverlay` & `SelectionBoxOverlayKt.SelectionBoxOverlay` -/

private abbrev cSkipLamSigSelectionOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$12:(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionBoxOverlay;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescSelectionOverlay : String :=
  "(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionBoxOverlay;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescSelectionOverlay : String :=
  "(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/cells/SelectionBoxOverlay;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;FLandroidx/compose/ui/unit/IntRect;JLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigSelectionBoxOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt.SelectionBoxOverlay_h8_qAlU$lambda$14:(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescSelectionBoxOverlay : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescSelectionBoxOverlay : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for `SelectionOverlayKt.SelectionOverlay`. -/
theorem selectionOverlay_recompositionSkip_sound
    (parserId selBoxOvId selSessionId setSelId getSelCsId cellWindowId modId : Nat)
    (scaledCellDpSize : Float32) (pixelOffsetFromCenter : UInt64)
    (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      SelectionOverlayKt_SelectionOverlay_prog
      SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_12_prog
      260 cSkipLamSigSelectionOverlay cSkipFactoryDescSelectionOverlay
      "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" "SelectionOverlay-lp7fDWU"
      cSkipDescSelectionOverlay 9 64 8 199
      [.ext (.obj parserId), .ext (.obj selBoxOvId), .ext (.obj selSessionId),
       .ext (.obj setSelId), .ext (.obj getSelCsId), .f32 scaledCellDpSize,
       .ext (.obj cellWindowId), .i64 pixelOffsetFromCenter, .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj parserId)), (1, .ext (.obj selBoxOvId)), (2, .ext (.obj selSessionId)),
         (3, .ext (.obj setSelId)), (4, .ext (.obj getSelCsId)), (5, .f32 scaledCellDpSize),
         (6, .ext (.obj cellWindowId)), (7, .i64 pixelOffsetFromCenter), (9, .ext (.obj modId)),
         (10, .ext .composer), (11, .i32 ch), (12, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj parserId)), (1, .ext (.obj selBoxOvId)), (2, .ext (.obj selSessionId)),
         (3, .ext (.obj setSelId)), (4, .ext (.obj getSelCsId)), (5, .f32 scaledCellDpSize),
         (6, .ext (.obj cellWindowId)), (7, .i64 pixelOffsetFromCenter), (9, .ext (.obj modId)),
         (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for `SelectionBoxOverlayKt.SelectionBoxOverlay`. -/
theorem selectionBoxOverlay_recompositionSkip_sound
    (thumbCwId selSessionId setSelId getSelCsId cellWindowId modId : Nat)
    (scaledCellPixelSize : Float32) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      SelectionBoxOverlayKt_SelectionBoxOverlay_prog
      SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_14_prog
      260 cSkipLamSigSelectionBoxOverlay cSkipFactoryDescSelectionBoxOverlay
      "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" "SelectionBoxOverlay-h8_qAlU"
      cSkipDescSelectionBoxOverlay 7 32 6 160
      [.ext (.obj thumbCwId), .ext (.obj selSessionId), .ext (.obj setSelId),
       .ext (.obj getSelCsId), .f32 scaledCellPixelSize, .ext (.obj cellWindowId),
       .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj thumbCwId)), (1, .ext (.obj selSessionId)), (2, .ext (.obj setSelId)),
         (3, .ext (.obj getSelCsId)), (4, .f32 scaledCellPixelSize), (5, .ext (.obj cellWindowId)),
         (6, .ext (.obj modId)), (7, .ext .composer), (8, .i32 ch), (9, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj thumbCwId)), (1, .ext (.obj selSessionId)), (2, .ext (.obj setSelId)),
         (3, .ext (.obj getSelCsId)), (4, .f32 scaledCellPixelSize), (5, .ext (.obj cellWindowId)),
         (6, .ext (.obj modId)), (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 6. `FixedSelectingBoxOverlayKt` & `TransientSelectingBoxOverlayKt` -/

private abbrev cSkipLamSigFixedSelectingBoxOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay_L6O1Gz0$lambda$1:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescFixedSelectingBoxOverlay : String :=
  "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescFixedSelectingBoxOverlay : String :=
  "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigTransientSelectingBoxOverlay : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$1:(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescTransientSelectingBoxOverlay : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescTransientSelectingBoxOverlay : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for
    `FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay`.
    (Note: on the active composition path, `FixedSelectingBoxOverlay.kt:291-293` writes
    `confirmValueChangeStates[index].value`; this theorem certifies skip-path body bypass and
    prologue non-skipping soundness only.) -/
theorem fixedSelectingBoxOverlay_recompositionSkip_sound
    (selSessionId setSelId getSelCsId cellWindowId modId : Nat)
    (scaledCellPixelSize : Float32) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_1_prog
      260 cSkipLamSigFixedSelectingBoxOverlay cSkipFactoryDescFixedSelectingBoxOverlay
      "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt"
      "FixedSelectingBoxOverlay-L6O1Gz0"
      cSkipDescFixedSelectingBoxOverlay 6 32 5 143
      [.ext (.obj selSessionId), .ext (.obj setSelId), .ext (.obj getSelCsId),
       .f32 scaledCellPixelSize, .ext (.obj cellWindowId), .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj selSessionId)), (1, .ext (.obj setSelId)), (2, .ext (.obj getSelCsId)),
         (3, .f32 scaledCellPixelSize), (4, .ext (.obj cellWindowId)), (5, .ext (.obj modId)),
         (6, .ext .composer), (7, .i32 ch), (8, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj selSessionId)), (1, .ext (.obj setSelId)), (2, .ext (.obj getSelCsId)),
         (3, .f32 scaledCellPixelSize), (4, .ext (.obj cellWindowId)), (5, .ext (.obj modId)),
         (6, .i32 ch), (7, .i32 defM), (8, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for
    `TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay`. -/
theorem transientSelectingBoxOverlay_recompositionSkip_sound
    (selStateId cellWindowId modId : Nat) (scaledCellPixelSize : Float32)
    (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
      260 cSkipLamSigTransientSelectingBoxOverlay cSkipFactoryDescTransientSelectingBoxOverlay
      "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt"
      "TransientSelectingBoxOverlay-0ghyQm8"
      cSkipDescTransientSelectingBoxOverlay 4 8 3 109
      [.ext (.obj selStateId), .f32 scaledCellPixelSize,
       .ext (.obj cellWindowId), .ext (.obj modId)]
      (fun ch defM =>
        [(0, .ext (.obj selStateId)), (1, .f32 scaledCellPixelSize),
         (2, .ext (.obj cellWindowId)), (3, .ext (.obj modId)),
         (4, .ext .composer), (5, .i32 ch), (6, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj selStateId)), (1, .f32 scaledCellPixelSize),
         (2, .ext (.obj cellWindowId)), (3, .ext (.obj modId)),
         (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 7. `SelectingBoxKt.SelectingBox` & `SelectionHandleKt.SelectionHandle` -/

private abbrev cSkipLamSigSelectingBox : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectingBoxKt.SelectingBox_iJQMabo$lambda$1:(Landroidx/compose/ui/Modifier;JIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescSelectingBox : String :=
  "(Landroidx/compose/ui/Modifier;JII)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescSelectingBox : String :=
  "(Landroidx/compose/ui/Modifier;JLandroidx/compose/runtime/Composer;II)V"

private abbrev cSkipLamSigSelectionHandle : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionHandleKt.SelectionHandle_FNF3uiM$lambda$1:(ZLandroidx/compose/ui/Modifier;JIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev cSkipFactoryDescSelectionHandle : String :=
  "(ZLandroidx/compose/ui/Modifier;JII)Lkotlin/jvm/functions/Function2;"

private abbrev cSkipDescSelectionHandle : String :=
  "(ZLandroidx/compose/ui/Modifier;JLandroidx/compose/runtime/Composer;II)V"

/-- Two-sided recomposition skipping soundness for `SelectingBoxKt.SelectingBox`. -/
theorem selectingBox_recompositionSkip_sound
    (modId : Nat) (selectionColor : UInt64) (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      SelectingBoxKt_SelectingBox_prog
      SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
      260 cSkipLamSigSelectingBox cSkipFactoryDescSelectingBox
      "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" "SelectingBox-iJQMabo"
      cSkipDescSelectingBox 2 2 1 59
      [.ext (.obj modId), .i64 selectionColor]
      (fun ch defM =>
        [(0, .ext (.obj modId)), (1, .i64 selectionColor),
         (3, .ext .composer), (4, .i32 ch), (5, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj modId)), (1, .i64 selectionColor),
         (3, .i32 ch), (4, .i32 defM), (5, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- Two-sided recomposition skipping soundness for `SelectionHandleKt.SelectionHandle`. -/
theorem selectionHandle_recompositionSkip_sound
    (isSelected : Bool) (modId : Nat) (color : UInt64)
    (returnNullScope : Bool) (jh : Jvm.JvmHeap CSkipExt) :
    CellsTwoSidedSkipSpec
      SelectionHandleKt_SelectionHandle_prog
      SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
      260 cSkipLamSigSelectionHandle cSkipFactoryDescSelectionHandle
      "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" "SelectionHandle-FNF3uiM"
      cSkipDescSelectionHandle 3 2 2 79
      [.i32 (if isSelected then 1 else 0), .ext (.obj modId), .i64 color]
      (fun ch defM =>
        [(0, .i32 (if isSelected then 1 else 0)), (1, .ext (.obj modId)), (2, .i64 color),
         (4, .ext .composer), (5, .i32 ch), (6, .i32 defM)])
      (fun ch defM =>
        [(0, .i32 (if isSelected then 1 else 0)), (1, .ext (.obj modId)), (2, .i64 color),
         (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)])
      returnNullScope jh := by
  unfold CellsTwoSidedSkipSpec CellsSkipPathProtocol CellsExactRecomposeForwarding
    CellsNonSkipActiveBodySound CellsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask objs; jvm_prove
  · repeat' first | exact cSkipForAllFinZero | (refine cSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ## 8. Master Theorem Across All 17 Core `:ui-cells` Composables -/

/-- Master two-sided recomposition skipping soundness theorem across all **17** desktop core
    composables (**17** entry points + **17** `updateScope` lambdas = **34** lifted JVM bytecode
    programs; **111** per-parameter non-skipping dirty-slot checks) in `:ui-cells`:
    - Direction 1: When unchanged (`changed = 0`, all `Composer.changed*` return `0`,
      `inserting = false`), for both `returnNullScope = false/true` and both `defaultMask = 0` and
      defaulted-parameter `defaultMask`, execution takes `skipToGroupEnd()`, bypasses 100% of the
      body, balances the restart group, preserves `jvmHeap`, and its `updateScope` lambda forwards
      all arguments to the exact `(cls, method, desc)` with `Compose.updateChangedFlags (changed ||| 1)`.
    - Direction 2: When ANY prologue-checked parameter reports changed (`dirtySlot`), or
      `changed = 1` (force recompose), or `changed = 4` (caller-dirty slot 0), or `inserting = true`,
      `Composer.shouldExecute` returns `true` and execution enters the active body past the `ifeq`
      skip guard (`skipToGroupEndCount = 0`). -/
theorem uiCells_allComposables_twoSidedRecompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 p6 : Nat) (contentDesc : String) (onLongClick : CSkipVal)
    (fSize : Float32) (u64Arg : UInt64) (flagA flagB returnNullScope : Bool)
    (jh : Jvm.JvmHeap CSkipExt) :
    -- 1a. CellWindowKt.ThumbnailImmutableCellWindow
    CellsTwoSidedSkipSpec
      CellWindowKt_ThumbnailImmutableCellWindow_prog
      CellWindowKt_ThumbnailImmutableCellWindow_8d_DW2g_lambda_0_prog
      260 cSkipLamSigThumbnail cSkipFactoryDescThumbnail
      "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ThumbnailImmutableCellWindow-8d-DW2g"
      cSkipDescThumbnail 7 4 6 209
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3),
       .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh ∧
    -- 1b. CellWindowKt.ImmutableCellWindow
    CellsTwoSidedSkipSpec
      CellWindowKt_ImmutableCellWindow_prog
      CellWindowKt_ImmutableCellWindow_8d_DW2g_lambda_0_prog
      260 cSkipLamSigImmutable cSkipFactoryDescImmutable
      "com/alexvanyo/composelife/ui/cells/CellWindowKt" "ImmutableCellWindow-8d-DW2g"
      cSkipDescImmutable 7 4 6 201
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3),
       .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .f32 fSize), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh ∧
    -- 1c. CellWindowKt.MutableCellWindow
    CellsTwoSidedSkipSpec
      CellWindowKt_MutableCellWindow_prog
      CellWindowKt_MutableCellWindow__62KBrs_lambda_0_prog
      260 cSkipLamSigMutable cSkipFactoryDescMutable
      "com/alexvanyo/composelife/ui/cells/CellWindowKt" "MutableCellWindow-_62KBrs"
      cSkipDescMutable 8 4 7 231
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3), .ext (.obj p4),
       .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .ext (.obj p4)), (5, .f32 fSize), (6, .i64 u64Arg),
         (8, .i32 (if flagA then 1 else 0)), (9, .ext .composer), (10, .i32 ch), (11, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .ext (.obj p4)), (5, .f32 fSize), (6, .i64 u64Arg),
         (8, .i32 (if flagA then 1 else 0)), (9, .i32 ch), (10, .i32 defM), (11, .ext .composer)])
      returnNullScope jh ∧
    -- 2. CellWindowImplKt.CellWindowImpl
    CellsTwoSidedSkipSpec
      CellWindowImplKt_CellWindowImpl_prog
      CellWindowImplKt_CellWindowImpl__2aneaI_lambda_8_prog
      300 cSkipLamSigCellWindowImpl cSkipFactoryDescCellWindowImpl
      "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" "CellWindowImpl-_2aneaI"
      cSkipDescCellWindowImpl 9 16 8 215
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3), .ext (.obj p4),
       .ext (.obj p5), .f32 fSize, .i64 u64Arg, .i32 (if flagA then 1 else 0), .ext (.obj p6)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .ext (.obj p4)), (5, .ext (.obj p5)), (6, .f32 fSize), (7, .i64 u64Arg),
         (9, .i32 (if flagA then 1 else 0)), (10, .ext (.obj p6)),
         (11, .ext .composer), (12, .i32 ch), (13, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .ext (.obj p4)), (5, .ext (.obj p5)), (6, .f32 fSize), (7, .i64 u64Arg),
         (9, .i32 (if flagA then 1 else 0)), (10, .ext (.obj p6)),
         (11, .i32 ch), (12, .i32 defM), (13, .ext .composer)])
      returnNullScope jh ∧
    -- 3a. InteractableCellsKt.InteractableCells
    CellsTwoSidedSkipSpec
      InteractableCellsKt_InteractableCells_prog
      InteractableCellsKt_InteractableCells_hqcRQO0_lambda_2_prog
      260 cSkipLamSigInteractableCells cSkipFactoryDescInteractableCells
      "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" "InteractableCells-hqcRQO0"
      cSkipDescInteractableCells 7 32 6 149
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize,
       .ext (.obj p3), .i64 u64Arg, .ext (.obj p4)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
         (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
         (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh ∧
    -- 3b. InteractableCellKt.InteractableCell
    CellsTwoSidedSkipSpec
      InteractableCellKt_InteractableCell_prog
      InteractableCellKt_InteractableCell_lambda_4_prog
      260 cSkipLamSigInteractableCell cSkipFactoryDescInteractableCell
      "com/alexvanyo/composelife/ui/cells/InteractableCellKt" "InteractableCell"
      cSkipDescInteractableCell 6 32 5 153
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .str contentDesc,
       .ext (.obj p3), onLongClick]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .str contentDesc),
         (4, .ext (.obj p3)), (5, onLongClick), (6, .ext .composer), (7, .i32 ch), (8, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .str contentDesc),
         (4, .ext (.obj p3)), (5, onLongClick), (6, .i32 ch), (7, .i32 defM), (8, .ext .composer)])
      returnNullScope jh ∧
    -- 4a. NonInteractableCellsKt.NonInteractableCells
    CellsTwoSidedSkipSpec
      NonInteractableCellsKt_NonInteractableCells_prog
      NonInteractableCellsKt_NonInteractableCells_eFsUips_lambda_0_prog
      260 cSkipLamSigNonInteractable cSkipFactoryDescNonInteractable
      "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" "NonInteractableCells-eFsUips"
      cSkipDescNonInteractable 9 32 8 200
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize, .ext (.obj p3), .i64 u64Arg,
       .i32 (if flagA then 1 else 0), .ext (.obj p4), .i32 (if flagB then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
         (10, .ext .composer), (11, .i32 ch), (12, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
         (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])
      returnNullScope jh ∧
    -- 4b. NonInteractableCells_skikoKt.PlatformNonInteractableCells
    CellsTwoSidedSkipSpec
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
      260 cSkipLamSigPlatformNonInteractable cSkipFactoryDescNonInteractable
      "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt"
      "PlatformNonInteractableCells-eFsUips"
      cSkipDescNonInteractable 8 32 7 177
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize, .ext (.obj p3), .i64 u64Arg,
       .i32 (if flagA then 1 else 0), .ext (.obj p4), .i32 (if flagB then 1 else 0)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
         (10, .ext .composer), (11, .i32 ch), (12, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .i32 (if flagA then 1 else 0)),
         (8, .ext (.obj p4)), (9, .i32 (if flagB then 1 else 0)),
         (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])
      returnNullScope jh ∧
    -- 4c. CanvasNonInteractableCellsKt.CanvasNonInteractableCells
    CellsTwoSidedSkipSpec
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_prog
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_3_prog
      260 cSkipLamSigCanvasNonInteractable cSkipFactoryDescCanvasSksl
      "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt"
      "CanvasNonInteractableCells-LZQHP4Q"
      cSkipDescCanvasSksl 6 32 5 140
      [.ext (.obj p0), .f32 fSize, .ext (.obj p1), .ext (.obj p2), .i64 u64Arg, .ext (.obj p3)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
         (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .ext .composer), (8, .i32 ch), (9, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
         (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])
      returnNullScope jh ∧
    -- 4d. SKSLNonInteractableCellsKt.SKSLNonInteractableCells
    CellsTwoSidedSkipSpec
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_prog
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_5_prog
      260 cSkipLamSigSkslNonInteractable cSkipFactoryDescCanvasSksl
      "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt"
      "SKSLNonInteractableCells-LZQHP4Q"
      cSkipDescCanvasSksl 6 32 5 140
      [.ext (.obj p0), .f32 fSize, .ext (.obj p1), .ext (.obj p2), .i64 u64Arg, .ext (.obj p3)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
         (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .ext .composer), (8, .i32 ch), (9, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
         (4, .i64 u64Arg), (6, .ext (.obj p3)), (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])
      returnNullScope jh ∧
    -- 4e. CoilNonInteractableCellsKt.CoilNonInteractableCells
    CellsTwoSidedSkipSpec
      CoilNonInteractableCellsKt_CoilNonInteractableCells_prog
      CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_11_prog
      260 cSkipLamSigCoilNonInteractable cSkipFactoryDescCoilNonInteractable
      "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt"
      "CoilNonInteractableCells-UfhJqbk"
      cSkipDescCoilNonInteractable 7 32 6 165
      [.ext (.obj p0), .ext (.obj p1), .f32 fSize, .ext (.obj p2),
       .ext (.obj p3), .i64 u64Arg, .ext (.obj p4)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .f32 fSize), (3, .ext (.obj p2)),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
         (8, .ext .composer), (9, .i32 ch), (10, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .f32 fSize), (3, .ext (.obj p2)),
         (4, .ext (.obj p3)), (5, .i64 u64Arg), (7, .ext (.obj p4)),
         (8, .i32 ch), (9, .i32 defM), (10, .ext .composer)])
      returnNullScope jh ∧
    -- 5a. SelectionOverlayKt.SelectionOverlay
    CellsTwoSidedSkipSpec
      SelectionOverlayKt_SelectionOverlay_prog
      SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_12_prog
      260 cSkipLamSigSelectionOverlay cSkipFactoryDescSelectionOverlay
      "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" "SelectionOverlay-lp7fDWU"
      cSkipDescSelectionOverlay 9 64 8 199
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3), .ext (.obj p4),
       .f32 fSize, .ext (.obj p5), .i64 u64Arg, .ext (.obj p6)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .ext (.obj p4)), (5, .f32 fSize), (6, .ext (.obj p5)), (7, .i64 u64Arg),
         (9, .ext (.obj p6)), (10, .ext .composer), (11, .i32 ch), (12, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .ext (.obj p4)), (5, .f32 fSize), (6, .ext (.obj p5)), (7, .i64 u64Arg),
         (9, .ext (.obj p6)), (10, .i32 ch), (11, .i32 defM), (12, .ext .composer)])
      returnNullScope jh ∧
    -- 5b. SelectionBoxOverlayKt.SelectionBoxOverlay
    CellsTwoSidedSkipSpec
      SelectionBoxOverlayKt_SelectionBoxOverlay_prog
      SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_14_prog
      260 cSkipLamSigSelectionBoxOverlay cSkipFactoryDescSelectionBoxOverlay
      "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" "SelectionBoxOverlay-h8_qAlU"
      cSkipDescSelectionBoxOverlay 7 32 6 160
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .ext (.obj p3),
       .f32 fSize, .ext (.obj p4), .ext (.obj p5)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .f32 fSize), (5, .ext (.obj p4)), (6, .ext (.obj p5)),
         (7, .ext .composer), (8, .i32 ch), (9, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .ext (.obj p3)),
         (4, .f32 fSize), (5, .ext (.obj p4)), (6, .ext (.obj p5)),
         (7, .i32 ch), (8, .i32 defM), (9, .ext .composer)])
      returnNullScope jh ∧
    -- 6a. FixedSelectingBoxOverlayKt.FixedSelectingBoxOverlay
    CellsTwoSidedSkipSpec
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_1_prog
      260 cSkipLamSigFixedSelectingBoxOverlay cSkipFactoryDescFixedSelectingBoxOverlay
      "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt"
      "FixedSelectingBoxOverlay-L6O1Gz0"
      cSkipDescFixedSelectingBoxOverlay 6 32 5 143
      [.ext (.obj p0), .ext (.obj p1), .ext (.obj p2), .f32 fSize,
       .ext (.obj p3), .ext (.obj p4)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .ext (.obj p4)), (6, .ext .composer), (7, .i32 ch), (8, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .ext (.obj p1)), (2, .ext (.obj p2)), (3, .f32 fSize),
         (4, .ext (.obj p3)), (5, .ext (.obj p4)), (6, .i32 ch), (7, .i32 defM), (8, .ext .composer)])
      returnNullScope jh ∧
    -- 6b. TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay
    CellsTwoSidedSkipSpec
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
      260 cSkipLamSigTransientSelectingBoxOverlay cSkipFactoryDescTransientSelectingBoxOverlay
      "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt"
      "TransientSelectingBoxOverlay-0ghyQm8"
      cSkipDescTransientSelectingBoxOverlay 4 8 3 109
      [.ext (.obj p0), .f32 fSize, .ext (.obj p1), .ext (.obj p2)]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
         (4, .ext .composer), (5, .i32 ch), (6, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .f32 fSize), (2, .ext (.obj p1)), (3, .ext (.obj p2)),
         (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)])
      returnNullScope jh ∧
    -- 7a. SelectingBoxKt.SelectingBox
    CellsTwoSidedSkipSpec
      SelectingBoxKt_SelectingBox_prog
      SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
      260 cSkipLamSigSelectingBox cSkipFactoryDescSelectingBox
      "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" "SelectingBox-iJQMabo"
      cSkipDescSelectingBox 2 2 1 59
      [.ext (.obj p0), .i64 u64Arg]
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .i64 u64Arg), (3, .ext .composer), (4, .i32 ch), (5, .i32 defM)])
      (fun ch defM =>
        [(0, .ext (.obj p0)), (1, .i64 u64Arg), (3, .i32 ch), (4, .i32 defM), (5, .ext .composer)])
      returnNullScope jh ∧
    -- 7b. SelectionHandleKt.SelectionHandle
    CellsTwoSidedSkipSpec
      SelectionHandleKt_SelectionHandle_prog
      SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
      260 cSkipLamSigSelectionHandle cSkipFactoryDescSelectionHandle
      "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" "SelectionHandle-FNF3uiM"
      cSkipDescSelectionHandle 3 2 2 79
      [.i32 (if flagA then 1 else 0), .ext (.obj p0), .i64 u64Arg]
      (fun ch defM =>
        [(0, .i32 (if flagA then 1 else 0)), (1, .ext (.obj p0)), (2, .i64 u64Arg),
         (4, .ext .composer), (5, .i32 ch), (6, .i32 defM)])
      (fun ch defM =>
        [(0, .i32 (if flagA then 1 else 0)), (1, .ext (.obj p0)), (2, .i64 u64Arg),
         (4, .i32 ch), (5, .i32 defM), (6, .ext .composer)])
      returnNullScope jh :=
  ⟨thumbnailImmutableCellWindow_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg flagA returnNullScope jh,
   immutableCellWindow_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg flagA returnNullScope jh,
   mutableCellWindow_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg flagA returnNullScope jh,
   cellWindowImpl_recompositionSkip_sound p0 p1 p2 p3 p4 p5 p6 fSize u64Arg flagA returnNullScope jh,
   interactableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg returnNullScope jh,
   interactableCell_recompositionSkip_sound p0 p1 p2 p3 contentDesc onLongClick returnNullScope jh,
   nonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg flagA flagB returnNullScope jh,
   platformNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg flagA flagB returnNullScope jh,
   canvasNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg returnNullScope jh,
   skslNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 fSize u64Arg returnNullScope jh,
   coilNonInteractableCells_recompositionSkip_sound p0 p1 p2 p3 p4 fSize u64Arg returnNullScope jh,
   selectionOverlay_recompositionSkip_sound p0 p1 p2 p3 p4 p5 p6 fSize u64Arg returnNullScope jh,
   selectionBoxOverlay_recompositionSkip_sound p0 p1 p2 p3 p4 p5 fSize returnNullScope jh,
   fixedSelectingBoxOverlay_recompositionSkip_sound p0 p1 p2 p3 p4 fSize returnNullScope jh,
   transientSelectingBoxOverlay_recompositionSkip_sound p0 p1 p2 fSize returnNullScope jh,
   selectingBox_recompositionSkip_sound p0 u64Arg returnNullScope jh,
   selectionHandle_recompositionSkip_sound flagA p0 u64Arg returnNullScope jh⟩

end UiCells.KotlinJvmVerification
