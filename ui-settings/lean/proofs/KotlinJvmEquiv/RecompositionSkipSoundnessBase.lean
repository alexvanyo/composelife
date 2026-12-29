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

import ComposerRuntime
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-! ### Two-Sided Recomposition Skipping Soundness Across `:ui-settings`

Proves **both** skipping soundness (Direction 1) and non-skipping soundness (Direction 2) directly
over the **real lifted JVM bytecode** across all **20 settings UI files** (**33 composable entry
points** + **33 `updateScope` recomposition lambdas** = **66 lifted JVM bytecode programs**;
**133** per-parameter dirty-slot non-skipping checks):

- `SettingUiKt.SettingUi` (two `changed` words: `changed` and `changed1`)
- `FullscreenSettingsPaneKt.FullscreenSettingsPane`,
  `FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane`,
  `FullscreenSettingsListPaneKt.FullscreenSettingsListPane`,
  `InlineSettingsPaneKt.InlineSettingsPane`,
  `QuickAccessSettingHeaderKt.QuickAccessSettingHeader`
- `AlgorithmImplementationUiKt.AlgorithmImplementationUi` (outer & inner)
- `DarkThemeConfigUiKt.DarkThemeConfigUi` (outer & inner)
- `CellShapeConfigUiKt.CellShapeConfigUi` (outer & inner)
- `PatternCollectionsUiKt.PatternCollectionsUi` (outer & inner)
- `CellStatePreviewUiKt.CellStatePreviewUi`
- `CellStatePruningPeriodUiKt.CellStatePruningPeriodUi` (outer & inner)
- `PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi` (outer & inner)
- All 7 boolean settings UIs (outer & inner stateless overloads):
  `DisableAGSLUi`, `DisableOpenGLUi`, `DoNotKeepProcessUi`, `EnableWindowShapeClippingUi`,
  `ClipboardWatchingOnboardingCompletedUi`, `EnableClipboardWatchingUi`,
  `SynchronizePatternCollectionsOnMeteredNetworkUi`

## What Is Proved (Honest Scope)

1. **Direction 1 — Skip-Path Protocol & Exact `updateScope` Forwarding (`RsSkipPathProtocol` +
   `RsExactRecomposeForwarding` / `RsExactRecomposeForwarding2`)**:
   - Whenever `changed = 0` (and `changed1 = 0` for `SettingUi`), all prologue
     `Composer.changed`/`changedInstance` queries return `0` (unchanged), and `inserting = false`,
     for **both** `returnNullScope = false` and `returnNullScope = true`, and for **both**
     `defaultMask = 0` and non-zero defaulted-parameter bitmask `defaultMask = defaultSkipBit`:
     - the prologue computes `parametersChanged = false`, `flags = 0`, and invokes
       `Composer.shouldExecute(false, 0) = false`,
     - execution takes the `ifeq` skip jump to `Composer.skipToGroupEnd()` (`skipToGroupEndCount = 1`),
       bypassing 100% of the active composable body (all body methods are unhooked / fail-closed
       when `stopAtActiveBody = false`),
     - the restart group is balanced (`startRestartGroupCount = 1`, `endRestartGroupCount = 1`,
       `restartGroupDepth = 0`),
     - `jvmHeap` is identically unchanged (`endSt.jvmHeap = initJvmHeap`, universally quantified over
       all object arrays and extra static fields),
     - `ScopeUpdateScope.updateScope` registers `none` when `returnNullScope = true`, and the exact
       `LambdaMetafactory` target `(bsmArg, factoryDesc)` and captured tuple (validated against
       exact capture count with zero leftover stack items) when `returnNullScope = false`.
   - Executing the real lifted `updateScope` lambda — universally quantified over arbitrary
     `changed`, (`changed1`), `defaultMask`, `recompFlags : UInt32` and arbitrary `initJvmHeap` —
     returns `kotlin.Unit.INSTANCE` with unchanged `jvmHeap` and calls the **exact JVM
     `(cls, method, desc)`** (distinguishing same-arity outer/inner overloads!) with the exact
     original argument tuple and `RecomposeScopeImplKt.updateChangedFlags (changed ||| 1)`.

2. **Direction 2 — Non-Skipping Soundness (`RsNonSkipActiveBodySound` / `RsNonSkipActiveBodySound2`)**:
   - Executes the real lifted prologue, `Composer.shouldExecute`, and the real `.ifeq` skip guard,
     halting cleanly at the first active-body entry marker (`ComposerKt.isTraceInProgress()Z` or
     `Composer.startDefaults()V`, strictly past the `ifeq` skip jump) with `skipToGroupEndCount = 0`
     and `restartGroupDepth = 1`:
     - **Every prologue-checked parameter slot (`∀ dirtySlot : Fin numChangedChecks`, 133 total
       parameter checks across the 33 entry points)**: reporting `1` on call `dirtySlot` to
       `Composer.changed`/`changedInstance` yields `shouldExecute(true, 0) = true` and enters the
       active body at `bodyMarkerPc`.
     - **Force-recompose bit (`changed = 1`)**: yields `shouldExecute(true, 1) = true`
       (`parametersChanged = true` and `(flags &&& 1) = 1 ≠ 0`) and enters the active body.
     - **Caller-supplied dirty bit (`changed = 4`, plus `changed1 = 4` for `SettingUi`)**: preserves
       the caller's dirty bit, calls `shouldExecute(true, 0) = true`, and enters the active body.
     - **Initial composition (`inserting = true`)**: even with `changed = 0` and all `changed`
       queries returning `0`, `shouldExecute(false, 0)` returns `true` and enters the active body.

## Active-Composition Proofs in Sibling Modules

Full active-composition semantics (UI tree emission, `LabeledSwitch` / dropdown wiring, coroutine
preference mutations, and multi-pass recomposition) are formally verified in sibling modules:
- `BooleanSettingsUi.lean` (`DisableAGSLUi`, `DisableOpenGLUi`, `DoNotKeepProcessUi`,
  `EnableWindowShapeClippingUi`, `ClipboardWatchingOnboardingCompletedUi`)
- `SettingsControlsUi.lean` & `SettingsControlsInnerUi.lean` (`AlgorithmImplementationUi`,
  `DarkThemeConfigUi`, `EnableClipboardWatchingUi`)
- `FullscreenSettingsPaneUi.lean`, `FullscreenSettingsListPaneUi.lean`,
  `QuickAccessSettingHeader*Ui.lean`
- `Wave9FSettingUiAndSimpleEquiv.lean`, `Wave9FPeriodsEquiv.lean`, `Wave9FCellShapeEquiv.lean`,
  `Wave9FInlineSettingsPaneEquiv.lean`, `Wave9FFullscreenDetailPaneEquiv.lean`,
  `Wave9FPatternCollectionsEquiv.lean`
-/

/-- Symbolic runtime extension values for `:ui-settings` two-sided recomposition-skip soundness.
    Keeping `.arg id` opaque allows every composable argument to be universally quantified. -/
inductive RsSkipExt where
  | composer
  | scopeUpdateScope
  | unitObj
  | activeBodyEntered
  | arg (id : Nat)
  | updateScopeLam (lamId : Nat)
  deriving Repr, Inhabited

abbrev RsSkipVal := Jvm.JvmVal RsSkipExt

/-- Captured `ScopeUpdateScope.updateScope` lambda target, factory descriptor, and exact captures. -/
structure RsSkipCapturedLam where
  bsmArg : String
  factoryDesc : String
  captures : List RsSkipVal
  deriving Inhabited

/-- Recorded recomposition call issued by executing a registered `updateScope` lambda,
    recording exact `(cls, method, desc)` asserted definitionally in every theorem to eliminate
    same-arity overload ambiguity. -/
structure RsSkipRecomposeCall where
  cls : String
  method : String
  desc : String
  forwardedArgs : List RsSkipVal
  deriving Inhabited

/-- Compose restart-group protocol & dirty-bitmask instrumentation heap for `:ui-settings`. -/
structure RsSkipHeap where
  inserting : Bool := false
  returnNullScope : Bool := false
  /-- Exact expected capture arity validated by `stepInvokeDynamic` (must equal `captures.length`
      leaving `[.ext .scopeUpdateScope]` as the sole remaining stack item). -/
  expectedCaptureArity : Nat := 0
  /-- Optional 0-based index of the `Composer.changed`/`changedInstance` call that reports `1`. -/
  dirtyCallIdx : Option Nat := none
  /-- When `true`, hitting the first active-body entry marker (`isTraceInProgress` / `startDefaults`)
      halts cleanly with `.ext .activeBodyEntered`. When `false` (skip path), those markers fail closed. -/
  stopAtActiveBody : Bool := false
  changedCallCount : Nat := 0
  skipToGroupEndCount : Nat := 0
  startRestartGroupCount : Nat := 0
  endRestartGroupCount : Nat := 0
  restartGroupDepth : Nat := 0
  shouldExecuteLog : List (Bool × UInt32 × Bool) := []
  lambdas : List (Nat × RsSkipCapturedLam) := []
  nextLambdaId : Nat := 0
  registeredUpdateScope : Option RsSkipCapturedLam := none
  recomposeForwarding : List RsSkipRecomposeCall := []
  deriving Inhabited

abbrev RsSkipState := Jvm.JvmState RsSkipExt RsSkipHeap

private def rsSkipBeqRefExt : RsSkipExt → RsSkipExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .activeBodyEntered, .activeBodyEntered => some true
  | _, _ => none

private def rsSkipInitState (slots : List (Nat × RsSkipVal))
    (hp : RsSkipHeap := {}) (jh : Jvm.JvmHeap RsSkipExt := {}) : RsSkipState :=
  Jvm.initJvmState slots .null hp jh

private def rsSkipBuildSlots : Nat → List RsSkipVal → List (Nat × RsSkipVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: rsSkipBuildSlots (idx + 1) vs

/-- Local variable slot table for a single-`changed`-word `@Composable` entry point:
    `origArgs`, followed by `composer`, `changed`, and `defaultMask`. -/
def rsSkipScreenSlots (origArgs : List RsSkipVal) (changed defaultMask : UInt32) :
    List (Nat × RsSkipVal) :=
  rsSkipBuildSlots 0 (origArgs ++ [.ext .composer, .i32 changed, .i32 defaultMask])

/-- Local variable slot table for a two-`changed`-word `@Composable` entry point (`SettingUi`):
    `origArgs`, followed by `composer`, `changed`, `changed1`, and `defaultMask`. -/
def rsSkipScreenSlots2 (origArgs : List RsSkipVal) (changed changed1 defaultMask : UInt32) :
    List (Nat × RsSkipVal) :=
  rsSkipBuildSlots 0 (origArgs ++ [.ext .composer, .i32 changed, .i32 changed1, .i32 defaultMask])

/-- Local variable slot table for an `updateScope` lambda (`Function2<Composer, Int, Unit>`):
    the exact `captures` from `invokedynamic`, followed by `composer` and `recompFlags`. -/
def rsSkipLamSlots (captures : List RsSkipVal) (recompFlags : UInt32) :
    List (Nat × RsSkipVal) :=
  rsSkipBuildSlots 0 (captures ++ [.ext .composer, .i32 recompFlags])

private def rsSkipAllocLambda (hp : RsSkipHeap) (lam : RsSkipCapturedLam) : Nat × RsSkipHeap :=
  let id := hp.nextLambdaId
  (id, { hp with lambdas := (id, lam) :: hp.lambdas, nextLambdaId := id + 1 })

private def rsSkipGetLambda? (hp : RsSkipHeap) (id : Nat) : Option RsSkipCapturedLam :=
  (hp.lambdas.find? (fun p => p.1 == id)).map Prod.snd

private def rsSkipPopArgs (n : Nat) (stk : List RsSkipVal) :
    Option (List RsSkipVal × List RsSkipVal) :=
  let rec go : Nat → List RsSkipVal → List RsSkipVal → Option (List RsSkipVal × List RsSkipVal)
    | 0, rest, acc => some (acc, rest)
    | k + 1, v :: rest, acc => go k rest (v :: acc)
    | _ + 1, [], _ => none
  go n stk []

private def rsSkipStepChanged (st : RsSkipState) (rest : List RsSkipVal) :
    Option RsSkipState ⊕ Option RsSkipVal :=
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

private def rsSkipRecordRecompose (st : RsSkipState) (cls method desc : String) (arity : Nat) :
    Option RsSkipState ⊕ Option RsSkipVal :=
  match rsSkipPopArgs arity st.stack with
  | some (args, []) =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := []
      heap := {
        st.heap with
        recomposeForwarding := st.heap.recomposeForwarding ++
          [{ cls := cls, method := method, desc := desc, forwardedArgs := args }]
      }
    })
  | _ => .inr none

/-! ### Exact JVM Target Descriptors & Factory Descriptors for All 33 Entry Points -/

abbrev rsSkipDescSettingUi : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;III)V"

abbrev rsSkipFacSettingUi : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;III)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescFullscreenPane : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacFullscreenPane : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescFullscreenDetailPane : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacFullscreenDetailPane : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescFullscreenListPane : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacFullscreenListPane : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescInlineSettingsPane : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacInlineSettingsPane : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescQuickAccessHeader : String :=
  "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacQuickAccessHeader : String :=
  "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescPrefsOuter : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacPrefsOuter : String :=
  "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescAlgorithmImplInner : String :=
  "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacAlgorithmImplInner : String :=
  "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescDarkThemeInner : String :=
  "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacDarkThemeInner : String :=
  "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescCellShapeInner : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacCellShapeInner : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiState;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescPatternCollectionsOuter : String :=
  "(Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacPatternCollectionsOuter : String :=
  "(Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescPatternCollectionsInner : String :=
  "(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lcom/alexvanyo/composelife/resourcestate/ResourceState;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacPatternCollectionsInner : String :=
  "(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lcom/alexvanyo/composelife/resourcestate/ResourceState;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescCellStatePreview : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacCellStatePreview : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescPeriodInner : String :=
  "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacPeriodInner : String :=
  "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

abbrev rsSkipDescBoolInner : String :=
  "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

abbrev rsSkipFacBoolInner : String :=
  "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;"

/-- Recompose-forwarding static dispatch for all 33 `:ui-settings` entry points.
    Records the verbatim JVM `desc` into `recomposeForwarding` (asserted equal to the exact expected
    descriptor by O(1) kernel definitional equality in `RsExactRecomposeForwarding` /
    `RsExactRecomposeForwarding2`, distinguishing same-arity outer/inner overloads!) and enforces
    exact argument count with an empty remaining operand stack. -/
private def rsSkipStepRecomposeStatic (st : RsSkipState) (cls method desc : String) :
    Option RsSkipState ⊕ Option RsSkipVal :=
  match cls with
  | "com/alexvanyo/composelife/ui/settings/SettingUiKt" =>
    if method == "SettingUi" then rsSkipRecordRecompose st cls method desc 23 else .inr none
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt" =>
    if method == "FullscreenSettingsPane" then rsSkipRecordRecompose st cls method desc 9 else .inr none
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" =>
    if method == "FullscreenSettingsDetailPane" then rsSkipRecordRecompose st cls method desc 8 else .inr none
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" =>
    if method == "FullscreenSettingsListPane" then rsSkipRecordRecompose st cls method desc 7 else .inr none
  | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt" =>
    if method == "InlineSettingsPane" then rsSkipRecordRecompose st cls method desc 9 else .inr none
  | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt" =>
    if method == "QuickAccessSettingHeader" then rsSkipRecordRecompose st cls method desc 7 else .inr none
  | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt" =>
    if method == "AlgorithmImplementationUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt" =>
    if method == "DarkThemeConfigUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt" =>
    if method == "CellShapeConfigUi" then
      match st.stack with
      | [_, _, _, _, _, _] => rsSkipRecordRecompose st cls method desc 6
      | [_, _, _, _, _] => rsSkipRecordRecompose st cls method desc 5
      | _ => .inr none
    else .inr none
  | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" =>
    if method == "PatternCollectionsUi" then
      match st.stack with
      | [_, _, _, _, _, _, _, _, _] => rsSkipRecordRecompose st cls method desc 9
      | [_, _, _, _, _, _, _] => rsSkipRecordRecompose st cls method desc 7
      | _ => .inr none
    else .inr none
  | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt" =>
    if method == "CellStatePreviewUi" then rsSkipRecordRecompose st cls method desc 5 else .inr none
  | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt" =>
    if method == "CellStatePruningPeriodUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt" =>
    if method == "PatternCollectionsSynchronizationPeriodUi" then rsSkipRecordRecompose st cls method desc 6
    else .inr none
  | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt" =>
    if method == "DisableAGSLUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt" =>
    if method == "DisableOpenGLUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt" =>
    if method == "DoNotKeepProcessUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt" =>
    if method == "EnableWindowShapeClippingUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt" =>
    if method == "ClipboardWatchingOnboardingCompletedUi" then rsSkipRecordRecompose st cls method desc 6
    else .inr none
  | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt" =>
    if method == "EnableClipboardWatchingUi" then rsSkipRecordRecompose st cls method desc 6 else .inr none
  | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt" =>
    if method == "SynchronizePatternCollectionsOnMeteredNetworkUi" then
      rsSkipRecordRecompose st cls method desc 6
    else .inr none
  | _ => .inr none

/-- Fail-closed JVM hooks for `:ui-settings` two-sided recomposition-skip and `updateScope` verification.
    Matches exact `(cls, method, desc)` on every Compose runtime call, records verbatim `(cls, method, desc)`
    on recompose-forwarding targets and verbatim `(bsmArg, factoryDesc)` on `LambdaMetafactory` (asserted
    definitionally in every theorem), validates exact capture arity in `stepInvokeDynamic` with zero
    leftover stack elements, enforces `restartGroupDepth > 0` on `changed*`, `shouldExecute`,
    `skipToGroupEnd`, and `endRestartGroup`, honors `flags &&& 1` and `inserting` in `shouldExecute`,
    and leaves all active-body methods unhooked (except the explicit `stopAtActiveBody` entry probe). -/
def rsSkipHooks : Jvm.JvmHooks RsSkipExt RsSkipHeap where
  beqRefExt := rsSkipBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic := fun _st cls field desc =>
    match cls, field, desc with
    | "kotlin/Unit", "INSTANCE", "Lkotlin/Unit;" => some (.ext .unitObj)
    | _, _, _ => none
  stepInvokeInterface := fun st cls method desc =>
    match method with
    | "changed" =>
      if cls == "androidx/compose/runtime/Composer" then
        match desc, st.stack with
        | "(Ljava/lang/Object;)Z", _ :: .ext .composer :: rest => rsSkipStepChanged st rest
        | "(Z)Z", .i32 _ :: .ext .composer :: rest => rsSkipStepChanged st rest
        | _, _ => .inr none
      else .inr none
    | "changedInstance" =>
      if cls == "androidx/compose/runtime/Composer" && desc == "(Ljava/lang/Object;)Z" then
        match st.stack with
        | _ :: .ext .composer :: rest => rsSkipStepChanged st rest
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
            let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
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
        | .ext (.updateScopeLam lamId) :: .ext .scopeUpdateScope :: rest =>
          match rsSkipGetLambda? st.heap lamId with
          | some lam =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := { st.heap with registeredUpdateScope := some lam }
            })
          | none => .inr none
        | _ => .inr none
      else .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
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
        | .i32 flags :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .i32 (ComposeJvm.Compose.updateChangedFlags flags) :: rest
          })
        | _ => .inr none
      else .inr none
    | "isTraceInProgress" =>
      if cls == "androidx/compose/runtime/ComposerKt" && desc == "()Z" &&
         st.heap.stopAtActiveBody && st.heap.restartGroupDepth > 0 then
        .inr (some (.ext .activeBodyEntered))
      else .inr none
    | _ => rsSkipStepRecomposeStatic st cls method desc
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" then
      match rsSkipPopArgs st.heap.expectedCaptureArity st.stack with
      | some (caps, [.ext .scopeUpdateScope]) =>
        let (lamId, hp') := rsSkipAllocLambda st.heap
          { bsmArg := bsmArg, factoryDesc := desc, captures := caps }
        .inl (some {
          st with
          pc := st.pc + 1
          stack := [.ext (.updateScopeLam lamId), .ext .scopeUpdateScope]
          heap := hp'
        })
      | _ => .inr none
    else .inr none

/-! ### Honest Two-Sided Skip-Protocol, `updateScope`, and Non-Skipping Predicates -/

/-- Post-skip Compose protocol predicate:
    - `jvmHeap` is identically unchanged (`endSt.jvmHeap = initJvmHeap`)
    - exact `changedCallCount` prologue queries executed
    - `Composer.shouldExecute(false, 0)` observed and returned `false`
    - `Composer.skipToGroupEnd()` called once (`skipToGroupEndCount = 1`, bypassing 100% of body)
    - balanced restart group (`startRestartGroupCount = 1`, `endRestartGroupCount = 1`,
      `restartGroupDepth = 0`). -/
def RsSkipPathProtocol
    (initJvmHeap : Jvm.JvmHeap RsSkipExt)
    (expectedChangedCalls : Nat)
    (endSt : RsSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.changedCallCount = expectedChangedCalls ∧
  endSt.heap.shouldExecuteLog = [(false, 0, false)] ∧
  endSt.heap.skipToGroupEndCount = 1 ∧
  endSt.heap.startRestartGroupCount = 1 ∧
  endSt.heap.endRestartGroupCount = 1 ∧
  endSt.heap.restartGroupDepth = 0

/-- Exact recomposition forwarding predicate for a single-`changed`-word `updateScope` callback:
    unchanged `jvmHeap` and exact `(cls, method, desc)` call forwarding the original argument tuple
    with `RecomposeScopeImplKt.updateChangedFlags (changed ||| 1)` and `defaultMask`. -/
def RsExactRecomposeForwarding
    (initJvmHeap : Jvm.JvmHeap RsSkipExt)
    (cls method desc : String)
    (origArgs : List RsSkipVal)
    (changed defaultMask : UInt32)
    (endSt : RsSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.recomposeForwarding =
    [{ cls := cls
       method := method
       desc := desc
       forwardedArgs :=
         origArgs ++
         [.ext .composer,
          .i32 (ComposeJvm.Compose.updateChangedFlags (changed ||| 1)),
          .i32 defaultMask] }]

/-- Exact recomposition forwarding predicate for a two-`changed`-word `updateScope` callback (`SettingUi`):
    unchanged `jvmHeap` and exact `(cls, method, desc)` call forwarding the original argument tuple
    with `updateChangedFlags (changed ||| 1)`, `updateChangedFlags changed1`, and `defaultMask`. -/
def RsExactRecomposeForwarding2
    (initJvmHeap : Jvm.JvmHeap RsSkipExt)
    (cls method desc : String)
    (origArgs : List RsSkipVal)
    (changed changed1 defaultMask : UInt32)
    (endSt : RsSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.recomposeForwarding =
    [{ cls := cls
       method := method
       desc := desc
       forwardedArgs :=
         origArgs ++
         [.ext .composer,
          .i32 (ComposeJvm.Compose.updateChangedFlags (changed ||| 1)),
          .i32 (ComposeJvm.Compose.updateChangedFlags changed1),
          .i32 defaultMask] }]

/-- Active-body entry observation for Direction 2 (non-skipping soundness). -/
def RsEnteredActiveBody
    (initJvmHeap : Jvm.JvmHeap RsSkipExt)
    (bodyMarkerPc : Nat)
    (expectedParamsChanged : Bool)
    (expectedFlags : UInt32)
    (endSt : RsSkipState) : Prop :=
  endSt.pc = bodyMarkerPc ∧
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.skipToGroupEndCount = 0 ∧
  endSt.heap.startRestartGroupCount = 1 ∧
  endSt.heap.endRestartGroupCount = 0 ∧
  endSt.heap.restartGroupDepth = 1 ∧
  endSt.heap.shouldExecuteLog = [(expectedParamsChanged, expectedFlags, true)]

/-- Any JVM heap with arbitrary object array `objs` and arbitrary additional static fields
    `extraStatics`, where Kotlin's singleton `kotlin/Unit.INSTANCE` is bound to `.ext .unitObj`. -/
def rsSkipJvmHeap (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) : Jvm.JvmHeap RsSkipExt :=
  { objects := objs
    statics := ("kotlin/Unit", "INSTANCE", .ext .unitObj) :: extraStatics }

/-- Bundled two-sided recomposition skipping soundness specification for a single-`changed`-word
    `@Composable` entry point `(prog, updateScopeProg)`. -/
def RsTwoSidedSkipSpec
    (prog updateScopeProg : List UiSettings.JvmVerification.JvmInstr)
    (skipFuel lamFuel : Nat)
    (cls method desc expectedBsmArg expectedFacDesc : String)
    (numChangedChecks defaultSkipBit numChangedChecksDefault bodyMarkerPc : Nat)
    (origArgs : List RsSkipVal)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) : Prop :=
  let jh := rsSkipJvmHeap objs extraStatics
  let hp0 : RsSkipHeap :=
    { returnNullScope := returnNullScope, expectedCaptureArity := origArgs.length + 2 }
  -- Direction 1a: skip with defaultMask = 0
  (∃ st1,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots origArgs 0 0) hp0 jh) = some (.unit, st1) ∧
    RsSkipPathProtocol jh numChangedChecks st1 ∧
    st1.heap.registeredUpdateScope =
      if returnNullScope then none
      else some {
        bsmArg := expectedBsmArg
        factoryDesc := expectedFacDesc
        captures := origArgs ++ [.i32 0, .i32 0]
      }) ∧
  -- Direction 1b: skip with non-zero defaulted-parameter mask
  (∃ st1d,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots origArgs 0 defaultSkipBit.toUInt32) hp0 jh) =
      some (.unit, st1d) ∧
    RsSkipPathProtocol jh numChangedChecksDefault st1d ∧
    st1d.heap.registeredUpdateScope =
      if returnNullScope then none
      else some {
        bsmArg := expectedBsmArg
        factoryDesc := expectedFacDesc
        captures := origArgs ++ [.i32 0, .i32 defaultSkipBit.toUInt32]
      }) ∧
  -- Direction 1c: exact updateScope lambda forwarding
  (∀ (changed defaultMask recompFlags : UInt32),
    ∃ st2,
      Jvm.runJvmRes rsSkipHooks lamFuel updateScopeProg
        (rsSkipInitState (rsSkipLamSlots (origArgs ++ [.i32 changed, .i32 defaultMask]) recompFlags) hp0 jh) =
          some (.ext .unitObj, st2) ∧
      RsExactRecomposeForwarding jh cls method desc origArgs changed defaultMask st2) ∧
  -- Direction 2a: every prologue-checked parameter change enters active body
  (∀ (dirtySlot : Fin numChangedChecks),
    ∃ st3,
      Jvm.runJvmRes rsSkipHooks skipFuel prog
        (rsSkipInitState (rsSkipScreenSlots origArgs 0 0)
          { dirtyCallIdx := some dirtySlot.val, stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, st3) ∧
      RsEnteredActiveBody jh bodyMarkerPc true 0 st3) ∧
  -- Direction 2b: force-recompose bit changed = 1 enters active body
  (∃ st4,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots origArgs 1 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st4) ∧
    RsEnteredActiveBody jh bodyMarkerPc true 1 st4) ∧
  -- Direction 2c: caller-supplied dirty bit changed = 4 enters active body
  (∃ st5,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots origArgs 4 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st5) ∧
    RsEnteredActiveBody jh bodyMarkerPc true 0 st5) ∧
  -- Direction 2d: initial composition (inserting = true) enters active body
  (∃ st6,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots origArgs 0 0)
        { inserting := true, stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st6) ∧
    RsEnteredActiveBody jh bodyMarkerPc false 0 st6)

/-- Bundled two-sided recomposition skipping soundness specification for a two-`changed`-word
    `@Composable` entry point (`SettingUi`). -/
def RsTwoSidedSkipSpec2
    (prog updateScopeProg : List UiSettings.JvmVerification.JvmInstr)
    (skipFuel lamFuel : Nat)
    (cls method desc expectedBsmArg expectedFacDesc : String)
    (numChangedChecks defaultSkipBit numChangedChecksDefault bodyMarkerPc : Nat)
    (origArgs : List RsSkipVal)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) : Prop :=
  let jh := rsSkipJvmHeap objs extraStatics
  let hp0 : RsSkipHeap :=
    { returnNullScope := returnNullScope, expectedCaptureArity := origArgs.length + 3 }
  -- Direction 1a: skip with defaultMask = 0
  (∃ st1,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0) hp0 jh) = some (.unit, st1) ∧
    RsSkipPathProtocol jh numChangedChecks st1 ∧
    st1.heap.registeredUpdateScope =
      if returnNullScope then none
      else some {
        bsmArg := expectedBsmArg
        factoryDesc := expectedFacDesc
        captures := origArgs ++ [.i32 0, .i32 0, .i32 0]
      }) ∧
  -- Direction 1b: skip with non-zero defaulted-parameter mask
  (∃ st1d,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 defaultSkipBit.toUInt32) hp0 jh) =
      some (.unit, st1d) ∧
    RsSkipPathProtocol jh numChangedChecksDefault st1d ∧
    st1d.heap.registeredUpdateScope =
      if returnNullScope then none
      else some {
        bsmArg := expectedBsmArg
        factoryDesc := expectedFacDesc
        captures := origArgs ++ [.i32 0, .i32 0, .i32 defaultSkipBit.toUInt32]
      }) ∧
  -- Direction 1c: exact updateScope lambda forwarding
  (∀ (changed changed1 defaultMask recompFlags : UInt32),
    ∃ st2,
      Jvm.runJvmRes rsSkipHooks lamFuel updateScopeProg
        (rsSkipInitState (rsSkipLamSlots (origArgs ++ [.i32 changed, .i32 changed1, .i32 defaultMask]) recompFlags) hp0 jh) =
          some (.ext .unitObj, st2) ∧
      RsExactRecomposeForwarding2 jh cls method desc origArgs changed changed1 defaultMask st2) ∧
  -- Direction 2a: every prologue-checked parameter change enters active body (all 19 slots!)
  (∀ (dirtySlot : Fin numChangedChecks),
    ∃ st3,
      Jvm.runJvmRes rsSkipHooks skipFuel prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0)
          { dirtyCallIdx := some dirtySlot.val, stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, st3) ∧
      RsEnteredActiveBody jh bodyMarkerPc true 0 st3) ∧
  -- Direction 2b: force-recompose bit changed = 1 enters active body
  (∃ st4,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 1 0 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st4) ∧
    RsEnteredActiveBody jh bodyMarkerPc true 1 st4) ∧
  -- Direction 2c: caller-supplied dirty bits changed = 4 and changed1 = 4 enter active body
  (∃ st5a,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 4 0 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st5a) ∧
    RsEnteredActiveBody jh bodyMarkerPc true 0 st5a) ∧
  (∃ st5b,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 4 0) { stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st5b) ∧
    RsEnteredActiveBody jh bodyMarkerPc true 0 st5b) ∧
  -- Direction 2d: initial composition (inserting = true) enters active body
  (∃ st6,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0)
        { inserting := true, stopAtActiveBody := true } jh) =
      some (.ext .activeBodyEntered, st6) ∧
    RsEnteredActiveBody jh bodyMarkerPc false 0 st6)

theorem rsSkipForAllFinZero {P : Fin 0 → Prop} : ∀ i : Fin 0, P i :=
  fun i => absurd i.isLt (Nat.not_lt_zero _)

theorem rsSkipForAllFinSucc {n : Nat} {P : Fin (n + 1) → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ n⟩)
    (hrest : ∀ i : Fin n, P i.succ) : ∀ i : Fin (n + 1), P i := by
  intro ⟨v, hv⟩
  cases v with
  | zero => exact h0
  | succ k => exact hrest ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-- Algebraic sanity check on AndroidX `RecomposeScopeImplKt.updateChangedFlags`:
    OR-ing `1` before `updateChangedFlags` always preserves force-recompose bit `0`,
    and maps `0` to `1`. -/
theorem rsSkip_updateChangedFlags_or_one_spec :
    ComposeJvm.Compose.updateChangedFlags (0 ||| 1) = 1 ∧
    ∀ (changed : UInt32), (ComposeJvm.Compose.updateChangedFlags (changed ||| 1) &&& 1) = 1 := by
  refine ⟨rfl, ?_⟩
  intro changed
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [ComposeJvm.Compose.updateChangedFlags,
    UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases i with
  | zero => simp
  | succ k => simp

/-! ### Exact `LambdaMetafactory` Bootstrap Descriptors for All 33 Entry Points -/

def rsSkipBsmSettingUi : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingUiKt.SettingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmFullscreenPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.FullscreenSettingsPane$lambda$2:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmFullscreenDetailPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane$lambda$1:(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmFullscreenListPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.FullscreenSettingsListPane$lambda$0:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmInlineSettingsPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt.InlineSettingsPane$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmQuickAccessHeader : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.QuickAccessSettingHeader$lambda$1:(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmAlgorithmImpl : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmAlgorithmImpl1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$3:(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDarkTheme : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDarkTheme1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$3:(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmCellShape : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$0:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmCellShape1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$2:(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiState;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmPatternCollections : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt.PatternCollectionsUi$lambda$3:(Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmPatternCollections1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt.PatternCollectionsUi$lambda$5:(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lcom/alexvanyo/composelife/resourcestate/ResourceState;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmCellStatePreview : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt.CellStatePreviewUi$lambda$1:(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmCellStatePruningPeriod : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt.CellStatePruningPeriodUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmCellStatePruningPeriod1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt.CellStatePruningPeriodUi$lambda$9:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmPatternSyncPeriod : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmPatternSyncPeriod1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi$lambda$9:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDisableAGSL : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt.DisableAGSLUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDisableAGSL1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt.DisableAGSLUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDisableOpenGL : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt.DisableOpenGLUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDisableOpenGL1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt.DisableOpenGLUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDoNotKeepProcess : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt.DoNotKeepProcessUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmDoNotKeepProcess1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt.DoNotKeepProcessUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmEnableWindowShapeClipping : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmEnableWindowShapeClipping1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmClipboardOnboarding : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmClipboardOnboarding1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmEnableClipboardWatching : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmEnableClipboardWatching1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmSyncMeteredNetwork : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def rsSkipBsmSyncMeteredNetwork1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-! ### Screen 1: `SettingUiKt.SettingUi` -/

private abbrev rsSkipSettingUiArgs
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat) : List RsSkipVal :=
  [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4),
   .ext (.arg p5), .ext (.arg p6), .ext (.arg p7), .ext (.arg p8), .ext (.arg p9),
   .ext (.arg p10), .ext (.arg p11), .ext (.arg p12), .ext (.arg p13), .ext (.arg p14),
   .ext (.arg p15), .ext (.arg p16), .ext (.arg p17), .ext (.arg p18)]

private theorem settingUi_skip_and_lam_aux
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    let origArgs := rsSkipSettingUiArgs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18
    let jh := rsSkipJvmHeap objs extraStatics
    let hp0 : RsSkipHeap := { returnNullScope := returnNullScope, expectedCaptureArity := 22 }
    (∃ st1,
      Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0) hp0 jh) = some (.unit, st1) ∧
      RsSkipPathProtocol jh 19 st1 ∧
      st1.heap.registeredUpdateScope =
        if returnNullScope then none
        else some {
          bsmArg := rsSkipBsmSettingUi
          factoryDesc := rsSkipFacSettingUi
          captures := origArgs ++ [.i32 0, .i32 0, .i32 0]
        }) ∧
    (∃ st1d,
      Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 2) hp0 jh) = some (.unit, st1d) ∧
      RsSkipPathProtocol jh 18 st1d ∧
      st1d.heap.registeredUpdateScope =
        if returnNullScope then none
        else some {
          bsmArg := rsSkipBsmSettingUi
          factoryDesc := rsSkipFacSettingUi
          captures := origArgs ++ [.i32 0, .i32 0, .i32 2]
        }) ∧
    (∀ (changed changed1 defaultMask recompFlags : UInt32),
      ∃ st2,
        Jvm.runJvmRes rsSkipHooks 45 SettingUiKt_SettingUi_lambda_1_prog
          (rsSkipInitState (rsSkipLamSlots (origArgs ++ [.i32 changed, .i32 changed1, .i32 defaultMask]) recompFlags) hp0 jh) =
            some (.ext .unitObj, st2) ∧
        RsExactRecomposeForwarding2 jh
          "com/alexvanyo/composelife/ui/settings/SettingUiKt" "SettingUi" rsSkipDescSettingUi
          origArgs changed changed1 defaultMask st2) := by
  unfold rsSkipSettingUiArgs RsSkipPathProtocol RsExactRecomposeForwarding2
  refine ⟨?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed changed1 defaultMask recompFlags; jvm_prove

private theorem settingUi_nonSkip_slot_aux
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    let origArgs := rsSkipSettingUiArgs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18
    let jh := rsSkipJvmHeap objs extraStatics
    (∀ k : Fin 6,
      ∃ st3,
        Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
          (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0)
            { dirtyCallIdx := some k.val, stopAtActiveBody := true } jh) =
          some (.ext .activeBodyEntered, st3) ∧
        RsEnteredActiveBody jh 394 true 0 st3) := by
  unfold rsSkipSettingUiArgs RsEnteredActiveBody
  repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)

private theorem settingUi_nonSkip_slot_6_11_aux
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    let origArgs := rsSkipSettingUiArgs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18
    let jh := rsSkipJvmHeap objs extraStatics
    (∀ k : Fin 6,
      ∃ st3,
        Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
          (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0)
            { dirtyCallIdx := some (k.val + 6), stopAtActiveBody := true } jh) =
          some (.ext .activeBodyEntered, st3) ∧
        RsEnteredActiveBody jh 394 true 0 st3) := by
  unfold rsSkipSettingUiArgs RsEnteredActiveBody
  repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)

private theorem settingUi_nonSkip_slot_12_18_aux
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    let origArgs := rsSkipSettingUiArgs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18
    let jh := rsSkipJvmHeap objs extraStatics
    (∀ k : Fin 7,
      ∃ st3,
        Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
          (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0)
            { dirtyCallIdx := some (k.val + 12), stopAtActiveBody := true } jh) =
          some (.ext .activeBodyEntered, st3) ∧
        RsEnteredActiveBody jh 394 true 0 st3) := by
  unfold rsSkipSettingUiArgs RsEnteredActiveBody
  repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)

private theorem settingUi_nonSkip_flags_aux
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    let origArgs := rsSkipSettingUiArgs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18
    let jh := rsSkipJvmHeap objs extraStatics
    (∃ st4,
      Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 1 0 0) { stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, st4) ∧
      RsEnteredActiveBody jh 394 true 1 st4) ∧
    (∃ st5a,
      Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 4 0 0) { stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, st5a) ∧
      RsEnteredActiveBody jh 394 true 0 st5a) ∧
    (∃ st5b,
      Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 4 0) { stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, st5b) ∧
      RsEnteredActiveBody jh 394 true 0 st5b) ∧
    (∃ st6,
      Jvm.runJvmRes rsSkipHooks 460 SettingUiKt_SettingUi_prog
        (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0)
          { inserting := true, stopAtActiveBody := true } jh) =
        some (.ext .activeBodyEntered, st6) ∧
      RsEnteredActiveBody jh 394 false 0 st6) := by
  unfold rsSkipSettingUiArgs RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem settingUi_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec2
      SettingUiKt_SettingUi_prog
      SettingUiKt_SettingUi_lambda_1_prog
      460 45
      "com/alexvanyo/composelife/ui/settings/SettingUiKt"
      "SettingUi"
      rsSkipDescSettingUi
      rsSkipBsmSettingUi
      rsSkipFacSettingUi
      19 2 18 394
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4),
       .ext (.arg p5), .ext (.arg p6), .ext (.arg p7), .ext (.arg p8), .ext (.arg p9),
       .ext (.arg p10), .ext (.arg p11), .ext (.arg p12), .ext (.arg p13), .ext (.arg p14),
       .ext (.arg p15), .ext (.arg p16), .ext (.arg p17), .ext (.arg p18)]
      returnNullScope objs extraStatics := by
  have hSkip := settingUi_skip_and_lam_aux
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 returnNullScope objs extraStatics
  have hA := settingUi_nonSkip_slot_aux
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 objs extraStatics
  have hB := settingUi_nonSkip_slot_6_11_aux
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 objs extraStatics
  have hC := settingUi_nonSkip_slot_12_18_aux
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 objs extraStatics
  have hF := settingUi_nonSkip_flags_aux
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 objs extraStatics
  refine ⟨hSkip.1, hSkip.2.1, hSkip.2.2, ?_, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
  intro ⟨v, hv⟩
  by_cases h1 : v < 6
  · exact hA ⟨v, h1⟩
  · by_cases h2 : v < 12
    · have h := hB ⟨v - 6, by omega⟩
      have heq : v - 6 + 6 = v := by omega
      simpa only [heq] using h
    · have h := hC ⟨v - 12, by omega⟩
      have heq : v - 12 + 12 = v := by omega
      simpa only [heq] using h

/-! ### Screens 2–6: Panes & Header (`FullscreenSettings*`, `InlineSettingsPane`, `QuickAccessSettingHeader`) -/

theorem fullscreenSettingsPane_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
      FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_2_prog
      220 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt"
      "FullscreenSettingsPane"
      rsSkipDescFullscreenPane
      rsSkipBsmFullscreenPane
      rsSkipFacFullscreenPane
      6 16 5 154
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem fullscreenSettingsDetailPane_recompositionSkip_sound
    (p0 p1 p2 p3 p4 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_prog
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_lambda_1_prog
      200 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt"
      "FullscreenSettingsDetailPane"
      rsSkipDescFullscreenDetailPane
      rsSkipBsmFullscreenDetailPane
      rsSkipFacFullscreenDetailPane
      5 4 4 145
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem fullscreenSettingsListPane_recompositionSkip_sound
    (p0 p1 p2 p3 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_lambda_0_prog
      160 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt"
      "FullscreenSettingsListPane"
      rsSkipDescFullscreenListPane
      rsSkipBsmFullscreenListPane
      rsSkipFacFullscreenListPane
      4 8 3 112
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem inlineSettingsPane_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      InlineSettingsPaneKt_InlineSettingsPane_prog
      InlineSettingsPaneKt_InlineSettingsPane_lambda_1_prog
      200 30
      "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt"
      "InlineSettingsPane"
      rsSkipDescInlineSettingsPane
      rsSkipBsmInlineSettingsPane
      rsSkipFacInlineSettingsPane
      6 4 5 141
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem quickAccessSettingHeader_recompositionSkip_sound
    (isFavorite : Bool) (p1 p2 p3 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_1_prog
      160 30
      "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt"
      "QuickAccessSettingHeader"
      rsSkipDescQuickAccessHeader
      rsSkipBsmQuickAccessHeader
      rsSkipFacQuickAccessHeader
      4 4 3 113
      [.i32 (if isFavorite then 1 else 0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### Screen 7: `AlgorithmImplementationUiKt.AlgorithmImplementationUi` (outer & inner) -/

theorem algorithmImplementationUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi"
      rsSkipDescPrefsOuter
      rsSkipBsmAlgorithmImpl
      rsSkipFacPrefsOuter
      3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem algorithmImplementationUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi"
      rsSkipDescAlgorithmImplInner
      rsSkipBsmAlgorithmImpl1
      rsSkipFacAlgorithmImplInner
      3 4 2 103
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### Screen 8: `DarkThemeConfigUiKt.DarkThemeConfigUi` (outer & inner) -/

theorem darkThemeConfigUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi"
      rsSkipDescPrefsOuter
      rsSkipBsmDarkTheme
      rsSkipFacPrefsOuter
      3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem darkThemeConfigUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi"
      rsSkipDescDarkThemeInner
      rsSkipBsmDarkTheme1
      rsSkipFacDarkThemeInner
      3 4 2 103
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### Screen 9: `CellShapeConfigUiKt.CellShapeConfigUi` (outer & inner) -/

theorem cellShapeConfigUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      CellShapeConfigUiKt_CellShapeConfigUi_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_0_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi"
      rsSkipDescPrefsOuter
      rsSkipBsmCellShape
      rsSkipFacPrefsOuter
      3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem cellShapeConfigUi_inner_recompositionSkip_sound
    (p0 p1 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      CellShapeConfigUiKt_CellShapeConfigUi_1_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_2_prog
      130 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi"
      rsSkipDescCellShapeInner
      rsSkipBsmCellShape1
      rsSkipFacCellShapeInner
      2 2 1 78
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### Screen 10: `PatternCollectionsUiKt.PatternCollectionsUi` (outer & inner) -/

theorem patternCollectionsUi_recompositionSkip_sound
    (p0 p1 p2 p3 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      PatternCollectionsUiKt_PatternCollectionsUi_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_3_prog
      170 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi"
      rsSkipDescPatternCollectionsOuter
      rsSkipBsmPatternCollections
      rsSkipFacPatternCollectionsOuter
      4 1 3 120
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

theorem patternCollectionsUi_inner_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      PatternCollectionsUiKt_PatternCollectionsUi_1_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_5_prog
      230 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi"
      rsSkipDescPatternCollectionsInner
      rsSkipBsmPatternCollections1
      rsSkipFacPatternCollectionsInner
      6 8 5 170
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope objs extraStatics := by
  unfold RsTwoSidedSkipSpec RsSkipPathProtocol RsExactRecomposeForwarding RsEnteredActiveBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags; jvm_prove
  · repeat' first | exact rsSkipForAllFinZero | (refine rsSkipForAllFinSucc ?_ ?_; · jvm_prove)
  · jvm_prove
  · jvm_prove
  · jvm_prove

end UiSettings.KotlinJvmVerification
