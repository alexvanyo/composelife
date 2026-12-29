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

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Wave 9F Part 1: SettingUi, CellStatePreviewUi, SynchronizePatternCollectionsOnMeteredNetworkUi,
    and leaf Companion / Strings / Setting `<clinit>` classes (33 lifted methods) -/

/-- All 12 `QuickAccessSetting` variants supported by `SettingUiKt.getSetting`. -/
inductive W9fQuickAccessSetting where
  | algorithmImplementation
  | cellShapeConfig
  | synchronizePatternCollectionsOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | darkThemeConfig
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

/-- All 14 `Setting` variants dispatched by `SettingUiKt.SettingUi`. -/
inductive W9fSetting where
  | algorithmImplementation
  | cellStatePreview
  | darkThemeConfig
  | cellShapeConfig
  | synchronizePatternCollectionsOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | patternCollectionSources
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

def W9fQuickAccessSetting.toSetting : W9fQuickAccessSetting → W9fSetting
  | .algorithmImplementation => .algorithmImplementation
  | .cellShapeConfig => .cellShapeConfig
  | .synchronizePatternCollectionsOnMeteredNetwork => .synchronizePatternCollectionsOnMeteredNetwork
  | .patternCollectionsSynchronizationPeriod => .patternCollectionsSynchronizationPeriod
  | .darkThemeConfig => .darkThemeConfig
  | .disableAGSL => .disableAGSL
  | .disableOpenGL => .disableOpenGL
  | .doNotKeepProcess => .doNotKeepProcess
  | .enableClipboardWatching => .enableClipboardWatching
  | .clipboardWatchingOnboardingCompleted => .clipboardWatchingOnboardingCompleted
  | .enableWindowShapeClipping => .enableWindowShapeClipping
  | .cellStatePruningPeriod => .cellStatePruningPeriod

def W9fSetting.quickAccess? : W9fSetting → Option W9fQuickAccessSetting
  | .algorithmImplementation => some .algorithmImplementation
  | .cellStatePreview => none
  | .darkThemeConfig => some .darkThemeConfig
  | .cellShapeConfig => some .cellShapeConfig
  | .synchronizePatternCollectionsOnMeteredNetwork => some .synchronizePatternCollectionsOnMeteredNetwork
  | .patternCollectionsSynchronizationPeriod => some .patternCollectionsSynchronizationPeriod
  | .patternCollectionSources => none
  | .disableAGSL => some .disableAGSL
  | .disableOpenGL => some .disableOpenGL
  | .doNotKeepProcess => some .doNotKeepProcess
  | .enableClipboardWatching => some .enableClipboardWatching
  | .clipboardWatchingOnboardingCompleted => some .clipboardWatchingOnboardingCompleted
  | .enableWindowShapeClipping => some .enableWindowShapeClipping
  | .cellStatePruningPeriod => some .cellStatePruningPeriod

def W9fSetting.name : W9fSetting → String
  | .algorithmImplementation => "Setting_AlgorithmImplementation"
  | .cellStatePreview => "Setting_CellStatePreview"
  | .darkThemeConfig => "Setting_DarkThemeConfig"
  | .cellShapeConfig => "Setting_CellShapeConfig"
  | .synchronizePatternCollectionsOnMeteredNetwork => "Setting_SynchronizePatternCollectionsOnMeteredNetwork"
  | .patternCollectionsSynchronizationPeriod => "Setting_PatternCollectionsSynchronizationPeriod"
  | .patternCollectionSources => "Setting_PatternCollectionSources"
  | .disableAGSL => "Setting_DisableAGSL"
  | .disableOpenGL => "Setting_DisableOpenGL"
  | .doNotKeepProcess => "Setting_DoNotKeepProcess"
  | .enableClipboardWatching => "Setting_EnableClipboardWatching"
  | .clipboardWatchingOnboardingCompleted => "Setting_ClipboardWatchingOnboardingCompleted"
  | .enableWindowShapeClipping => "Setting_EnableWindowShapeClipping"
  | .cellStatePruningPeriod => "Setting_CellStatePruningPeriod"

def W9fSetting.uiTarget : W9fSetting → String
  | .algorithmImplementation => "AlgorithmImplementationUi"
  | .cellStatePreview => "CellStatePreviewUi"
  | .darkThemeConfig => "DarkThemeConfigUi"
  | .cellShapeConfig => "CellShapeConfigUi"
  | .synchronizePatternCollectionsOnMeteredNetwork => "SynchronizePatternCollectionsOnMeteredNetworkUi"
  | .patternCollectionsSynchronizationPeriod => "PatternCollectionsSynchronizationPeriodUi"
  | .patternCollectionSources => "PatternCollectionsUi"
  | .disableAGSL => "DisableAGSLUi"
  | .disableOpenGL => "DisableOpenGLUi"
  | .doNotKeepProcess => "DoNotKeepProcessUi"
  | .enableClipboardWatching => "EnableClipboardWatchingUi"
  | .clipboardWatchingOnboardingCompleted => "ClipboardWatchingOnboardingCompletedUi"
  | .enableWindowShapeClipping => "EnableWindowShapeClippingUi"
  | .cellStatePruningPeriod => "CellStatePruningPeriodUi"

/-- Domain extension values for Wave 9F Part 1 verification. -/
inductive W9fS1Ext where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | unitObj
  | modifier (tags : List String)
  | alignment (name : String)
  | arrangement (name : String)
  | measurePolicy (name : String)
  | uiNodeCompanion
  | uiNodeProp (name : String)
  | boxScope
  | colScope
  | materialTheme
  | colorScheme
  | localBgColor
  | boxedColor (argb : UInt64)
  | stringsSingleton
  | paramStr (key : String)
  | prefsHolder
  | prefsObj
  | composeLifePrefs
  | quickAccessSet (items : List W9fQuickAccessSetting)
  | settingVal (s : W9fSetting)
  | settingCompanion
  | quickAccessVal (q : W9fQuickAccessSetting)
  | uiCtx (tag : String)
  | cellState (pattern : String)
  | gameOfLifeState (pattern : String)
  | viewportState (offsetBits : UInt64) (scaleBits : UInt32)
  | emptyCoroutineContext
  | coroutineScope
  | coroutineSuspended
  | continuation
  | jobObj
  | boxedBool (b : Bool)
  | boxedInt (i : UInt32)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | composableLam (key : UInt32) (tag : String)
  deriving Repr, Inhabited

abbrev W9fS1Val := Jvm.JvmVal W9fS1Ext

/-- Verification heap for Wave 9F Part 1. -/
structure W9fS1Heap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  localBgColorVal : Option UInt64 := none
  syncOnMetered : Bool := false
  favorites : List W9fQuickAccessSetting := []
  suspendSetter : Bool := false
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  recomposedCalls : List String := []
  emittedPreview : Option (String × UInt32 × Bool) := none
  emittedSurface : Option (UInt64 × List String) := none
  emittedQuickHeader : Option (Bool × Bool) := none
  emittedSettingChild : Option String := none
  emittedSwitch : Option (String × Bool) := none
  launchedCount : Nat := 0
  lastLaunchedRef : Option Nat := none
  addedQuickAccess : Option W9fQuickAccessSetting := none
  removedQuickAccess : Option W9fQuickAccessSetting := none
  setSyncMeteredArg : Option Bool := none
  openInSettingsArg : Option W9fSetting := none
  deriving Repr, Inhabited

abbrev W9fS1State := Jvm.JvmState W9fS1Ext W9fS1Heap

private def w9fS1BeqRefExt : W9fS1Ext → W9fS1Ext → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .settingVal a, .settingVal b => some (a == b)
  | .quickAccessVal a, .quickAccessVal b => some (a == b)
  | _, _ => none

private def w9fS1InitState (slots : List (Nat × W9fS1Val))
    (hp : W9fS1Heap := {}) (jh : Jvm.JvmHeap W9fS1Ext := {}) : W9fS1State :=
  Jvm.initJvmState slots .null hp jh

private def w9fS1BuildSlots : Nat → List W9fS1Val → List (Nat × W9fS1Val)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: w9fS1BuildSlots (idx + 1) vs

private def w9fS1InvokeMethod (hooks : Jvm.JvmHooks W9fS1Ext W9fS1Heap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (args : List W9fS1Val)
    (st : W9fS1State) (rest : List W9fS1Val) (pushRet : Bool := true) :
    Option W9fS1State ⊕ Option W9fS1Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fS1InitState (w9fS1BuildSlots 0 args) st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    let stk' := if pushRet then ret :: rest else rest
    .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9fS1SurfaceColor : UInt64 := 0xFFFEF7FF00000000

/-- Level 0 hooks: Compose runtime, Material3 Surface/Box/Column, Coroutine runtime,
    and domain getters/setters without recursive lifted calls. -/
def w9fS1Hooks0 : Jvm.JvmHooks W9fS1Ext W9fS1Heap where
  beqRefExt := w9fS1BeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    (b == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" &&
      a == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed") ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/coroutines/Continuation") &&
      (a == "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$3$1$1")) ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/reflect/KFunction") &&
      a == "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$1$1")
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/Applier", .applier => true
    | _, _ => false
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "androidx/compose/foundation/layout/BoxScope", .boxScope => some (.ext e)
    | "androidx/compose/foundation/layout/ColumnScope", .colScope => some (.ext e)
    | "androidx/compose/runtime/CompositionLocal", .localBgColor => some (.ext e)
    | "androidx/compose/ui/graphics/Color", .boxedColor _ => some (.ext e)
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .composeLifePrefs => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/Setting", .settingVal _ => some (.ext e)
    | "java/lang/Boolean", .boxedBool _ => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => some (.ext e)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope => some (.ext e)
    | "kotlin/jvm/functions/Function0", .fn0 _ => some (.ext e)
    | "kotlin/jvm/functions/Function1", .fn1 _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .fn2 _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .composableLam _ _ => some (.ext e)
    | "kotlin/reflect/KFunction", .fn2 _ => some (.ext e)
    | _, _ => none
  resolveStatic := fun st cls field _desc =>
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls with
      | "androidx/compose/ui/Modifier" =>
        if field == "Companion" then some (.ext (.modifier [])) else none
      | "androidx/compose/ui/Alignment" =>
        if field == "Companion" then some (.ext (.alignment "Companion")) else none
      | "androidx/compose/foundation/layout/Arrangement" =>
        if field == "INSTANCE" then some (.ext (.arrangement "INSTANCE")) else none
      | "androidx/compose/foundation/layout/BoxScopeInstance" =>
        if field == "INSTANCE" then some (.ext .boxScope) else none
      | "androidx/compose/foundation/layout/ColumnScopeInstance" =>
        if field == "INSTANCE" then some (.ext .colScope) else none
      | "androidx/compose/ui/node/ComposeUiNode" =>
        if field == "Companion" then some (.ext .uiNodeCompanion) else none
      | "androidx/compose/material3/MaterialTheme" =>
        if field == "INSTANCE" then some (.ext .materialTheme) else none
      | "androidx/compose/runtime/Composer" =>
        if field == "Companion" then some (.ext .composerCompanion) else none
      | "kotlin/Unit" =>
        if field == "INSTANCE" then some (.ext .unitObj) else none
      | "kotlin/coroutines/EmptyCoroutineContext" =>
        if field == "INSTANCE" then some (.ext .emptyCoroutineContext) else none
      | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
        if field == "INSTANCE" then some (.ext .stringsSingleton) else none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed"
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
        if field == "$stable" then some (.i32 0) else none
      | "com/alexvanyo/composelife/ui/settings/Setting$Companion" =>
        if field == "$$INSTANCE" then some (.ext .settingCompanion) else none
      | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation" => some (.ext (.settingVal .algorithmImplementation))
      | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview" => some (.ext (.settingVal .cellStatePreview))
      | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig" => some (.ext (.settingVal .darkThemeConfig))
      | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig" => some (.ext (.settingVal .cellShapeConfig))
      | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork" =>
        some (.ext (.settingVal .synchronizePatternCollectionsOnMeteredNetwork))
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod" =>
        some (.ext (.settingVal .patternCollectionsSynchronizationPeriod))
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources" => some (.ext (.settingVal .patternCollectionSources))
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL" => some (.ext (.settingVal .disableAGSL))
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL" => some (.ext (.settingVal .disableOpenGL))
      | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess" => some (.ext (.settingVal .doNotKeepProcess))
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching" => some (.ext (.settingVal .enableClipboardWatching))
      | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted" =>
        some (.ext (.settingVal .clipboardWatchingOnboardingCompleted))
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping" => some (.ext (.settingVal .enableWindowShapeClipping))
      | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod" => some (.ext (.settingVal .cellStatePruningPeriod))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation" =>
        some (.ext (.quickAccessVal .algorithmImplementation))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig" =>
        some (.ext (.quickAccessVal .cellShapeConfig))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork" =>
        some (.ext (.quickAccessVal .synchronizePatternCollectionsOnMeteredNetwork))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod" =>
        some (.ext (.quickAccessVal .patternCollectionsSynchronizationPeriod))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig" =>
        some (.ext (.quickAccessVal .darkThemeConfig))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL" =>
        some (.ext (.quickAccessVal .disableAGSL))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL" =>
        some (.ext (.quickAccessVal .disableOpenGL))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess" =>
        some (.ext (.quickAccessVal .doNotKeepProcess))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching" =>
        some (.ext (.quickAccessVal .enableClipboardWatching))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted" =>
        some (.ext (.quickAccessVal .clipboardWatchingOnboardingCompleted))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping" =>
        some (.ext (.quickAccessVal .enableWindowShapeClipping))
      | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod" =>
        some (.ext (.quickAccessVal .cellStatePruningPeriod))
      | _ => none
  stepInvokeSpecial := fun st cls method desc =>
    if method == "<init>" then
      match cls with
      | "java/lang/Object" =>
        match st.stack with
        | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match st.stack with
        | _ :: .i32 _ :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match st.stack with
        | .i32 _ :: .str _ :: .str _ :: _ :: recv :: .i32 _ :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "receiver" recv
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed" =>
        match st.stack with
        | _ :: .i32 _ :: _ :: vpState :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "viewportState" vpState
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "java/lang/IllegalStateException" =>
        match st.stack with
        | .str msg :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "kotlin/KotlinNothingValueException" =>
        match st.stack with
        | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | _ => let _ := desc; .inr none
    else .inr none
  stepInvokeInterface := fun st cls method _desc =>
    if method == "startRestartGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | _ => .inr none
    else if method == "changed" || method == "changedInstance" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.allChanged then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "shouldExecute" then
      match st.stack with
      | .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "skipToGroupEnd" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes + 1 } })
      | _ => .inr none
    else if method == "startReplaceGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "endReplaceGroup" || method == "startReusableNode" || method == "useNode" || method == "endNode" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "createNode" || method == "updateRememberedValue" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "rememberedValue" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    else if method == "getInserting" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "getApplier" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | _ => .inr none
    else if method == "getCurrentCompositionLocalMap" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | _ => .inr none
    else if method == "consume" then
      match st.stack with
      | .ext .localBgColor :: .ext .composer :: rest =>
        let ret := match st.heap.localBgColorVal with | some c => .ext (.boxedColor c) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    else
      match cls with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
        match method, st.stack with
        | "getPreferences", .ext .prefsHolder :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .prefsObj :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/Setting" =>
        match method, st.stack with
        | "getQuickAccessSetting", .ext (.settingVal s) :: rest =>
          let ret := match s.quickAccess? with | some q => .ext (.quickAccessVal q) | none => .null
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | _, _ => .inr none
      | "java/util/Set" =>
        match method, st.stack with
        | "contains", .ext (.quickAccessVal q) :: .ext (.quickAccessSet qs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if qs.contains q then 1 else 0) :: rest })
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function1" =>
        match method, st.stack with
        | "invoke", .ext (.settingVal s) :: .ext (.fn1 "onOpenInSettings") :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                               heap := { st.heap with openInSettingsArg := some s } })
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function2" =>
        match method, st.stack with
        | "invoke", _ :: .ext (.boxedBool b) :: .ext (.fn2 "setSyncMetered") :: rest =>
          let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               heap := { st.heap with setSyncMeteredArg := some b } })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual := fun st cls method _desc =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      if method == "getEmpty" then
        match st.stack with
        | .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      match st.stack with
      | .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp method) :: rest })
      | _ => .inr none
    | "androidx/compose/ui/Alignment$Companion" =>
      match st.stack with
      | .ext (.alignment "Companion") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment method) :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/Arrangement" =>
      match st.stack with
      | .ext (.arrangement "INSTANCE") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement method) :: rest })
      | _ => .inr none
    | "androidx/compose/material3/MaterialTheme" =>
      if method == "getColorScheme" then
        match st.stack with
        | .i32 _ :: .ext .composer :: .ext .materialTheme :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .colorScheme :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/ColorScheme" =>
      if method == "getSurface-0d7_KjU" then
        match st.stack with
        | .ext .colorScheme :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 w9fS1SurfaceColor :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/graphics/Color" =>
      if method == "unbox-impl" then
        match st.stack with
        | .ext (.boxedColor c) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | _ => .inr none
      else .inr none
    | "java/lang/Boolean" =>
      if method == "booleanValue" then
        match st.stack with
        | .ext (.boxedBool b) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      match method, st.stack with
      | "getQuickAccessSettings", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.quickAccessSet st.heap.favorites) :: rest })
      | "getSynchronizePatternCollectionsOnMeteredNetwork", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.syncOnMetered then 1 else 0) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "areEqual" then
      match st.stack with
      | b :: a :: rest =>
        let eq :=
          match a, b with
          | .ext (.settingVal x), .ext (.settingVal y) => x == y
          | .ext (.quickAccessVal x), .ext (.quickAccessVal y) => x == y
          | .null, .null => true
          | _, _ => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "java/lang/Long" =>
            if method == "hashCode" then
              match st.stack with
              | .i64 _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Integer" =>
            if method == "valueOf" then
              match st.stack with
              | .i32 i :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt i) :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Boolean" | "kotlin/coroutines/jvm/internal/Boxing" =>
            if method == "valueOf" || method == "boxBoolean" then
              match st.stack with
              | .i32 b :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedBool (b != 0)) :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Float" =>
            if method == "floatToRawIntBits" then
              match st.stack with
              | .f32 f :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 f.toBits :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/ui/geometry/Offset" =>
            if method == "constructor-impl" then
              match st.stack with
              | .i64 bits :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/ui/unit/Dp" =>
            if method == "constructor-impl" then
              match st.stack with
              | .f32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/SizeKt" =>
            match method, st.stack with
            | "fillMaxWidth$default", _ :: .i32 _ :: .f32 _ :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["fillMaxWidth"])) :: rest })
            | "size-3ABfNKs", .f32 dp :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ [s!"size({dp.toBits})"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/ui/draw/ClipKt" =>
            match method, st.stack with
            | "clipToBounds", .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["clipToBounds"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/ui/platform/TestTagKt" =>
            match method, st.stack with
            | "testTag", .str tag :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ [s!"testTag({tag})"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/foundation/layout/BoxKt" =>
            match method, st.stack with
            | "maybeCachedBoxMeasurePolicy", .i32 _ :: .ext (.alignment _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Box") :: rest })
            | _, _ => .inr none
          | "androidx/compose/foundation/layout/ColumnKt" =>
            match method, st.stack with
            | "columnMeasurePolicy", .i32 _ :: .ext .composer :: _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Column") :: rest })
            | _, _ => .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            match method, st.stack with
            | "createCompositionCoroutineScope", .ext .composer :: .ext .emptyCoroutineContext :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest })
            | _, _ => .inr none
          | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
            match method, st.stack with
            | "rememberComposableLambda", .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key "lam") :: rest })
            | _, _ => .inr none
          | "androidx/compose/material3/SurfaceKt" =>
            match method, st.stack with
            | "Surface-T9BRK9s", .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: .f32 _ :: .f32 _ :: .i64 _ :: .i64 color :: _ :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedSurface := some (color, ts) } })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt" =>
            if method == "getLocalBackgroundColor" then
              .inl (some { st with pc := st.pc + 1, stack := .ext .localBgColor :: st.stack })
            else .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt" =>
            match method, st.stack with
            | "LabeledSwitch", .i32 _ :: .i32 _ :: .ext .composer :: _ :: .i32 _ :: _ :: _ :: .i32 chk :: .str lbl :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedSwitch := some (lbl, chk != 0) } })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/model/CellStateSerializationKt" =>
            match method, st.stack with
            | "toCellState-aW-9-wM$default", _ :: .i32 _ :: .i32 _ :: _ :: .i64 _ :: .str pat :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState pat) :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/model/GameOfLifeStateKt" =>
            match method, st.stack with
            | "GameOfLifeState", .ext (.cellState pat) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.gameOfLifeState pat) :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt" =>
            match method, st.stack with
            | "CellWindowViewportState-3MmeM6k", .f32 scale :: .i64 offsetBits :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.viewportState offsetBits scale.toBits) :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
            match method, st.stack with
            | "ThumbnailImmutableCellWindow-FJfuzF0",
                .i32 _ :: .ext .composer :: .i32 inOv :: .f32 cellDp :: _ :: _ :: .ext (.gameOfLifeState pat) :: .ext (.uiCtx "ThumbnailImmutableCellWindow") :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedPreview := some (pat, cellDp.toBits, inOv != 0) } })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
            match method, st.stack with
            | "parameterizedStringResource", .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" =>
            match method, st.stack with
            | "getSynchronizePatternCollectionsOnMeteredNetwork", .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "SyncMetered") :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/Setting_desktopKt" =>
            match method, st.stack with
            | "get_name", .ext (.settingVal s) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .str s.name :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt" =>
            match method, st.stack with
            | "QuickAccessSettingHeader", .i32 _ :: .i32 _ :: .ext .composer :: openCb :: _ :: _ :: .i32 isFav :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedQuickHeader := some (isFav != 0, !openCb.isNull) } })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" =>
            match st.stack with
            | .i32 _ :: .ext .composer :: .ext (.uiCtx _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedSettingChild := some method } })
            | _ => .inr none
          | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
            match method, st.stack with
            | "addQuickAccessSetting", _ :: .ext (.quickAccessVal q) :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with addedQuickAccess := some q } })
            | "removeQuickAccessSetting", _ :: .ext (.quickAccessVal q) :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with removedQuickAccess := some q } })
            | "setSynchronizePatternCollectionsOnMeteredNetwork", _ :: .i32 b :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with setSyncMeteredArg := some (b != 0) } })
            | _, _ => .inr none
          | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
            if method == "wrapContinuation" then
              match st.stack with
              | cont :: _ :: .i32 _ :: .str _ :: .str _ :: .str _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
              | _ => .inr none
            else .inr none
          | "kotlinx/coroutines/BuildersKt" =>
            if method == "launch$default" then
              match st.stack with
              | _ :: .i32 _ :: blk :: _ :: _ :: .ext .coroutineScope :: rest =>
                let refAddr := match blk with | .heapRef a => some a | _ => none
                .inl (some { st with pc := st.pc + 1, stack := .ext .jobObj :: rest,
                                     heap := { st.heap with launchedCount := st.heap.launchedCount + 1,
                                                            lastLaunchedRef := refAddr } })
              | _ => .inr none
            else .inr none
          | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
            if method == "throwNoWhenBranchMatchedException" then
              match st.stack with
              | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt" =>
            if method == "CellStatePreviewUi" then
              match st.stack with
              | .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["CellStatePreviewUi"] } })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt" =>
            if method == "SynchronizePatternCollectionsOnMeteredNetworkUi" then
              match st.stack with
              | .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["SyncMetered"] } })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/SettingUiKt" =>
            if method == "SettingUi" && st.stack.length >= 23 then
              .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 23,
                                   heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["SettingUi"] } })
            else .inr none
          | _ => .inr none
  stepInvokeDynamic := fun st method _bsmArg _desc =>
    if method == "makeConcatWithConstants" then
      match st.stack with
      | .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("SettingUi:" ++ s) :: rest })
      | _ => .inr none
    else if method == "LambdaMetafactory" then
      match st.stack with
      | .ext (.settingVal _) :: .ext (.fn1 _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "open") :: rest })
      | .ext (.fn2 _) :: .ext .coroutineScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "toggle") :: rest })
      | .ext (.quickAccessVal _) :: .ext .composeLifePrefs :: .ext .coroutineScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "setFav") :: rest })
      | .ext (.uiCtx "CellStatePruningPeriodUi") :: _ =>
        Jvm.stepInvokeDynamicPopN st 18 (fun _ => .ext (.fn2 "settingContent"))
      | .i32 _ :: .i32 _ :: .i32 _ :: _ =>
        Jvm.stepInvokeDynamicPopN st 22 (fun _ => .ext (.fn2 "recomposeSetting"))
      | .i32 _ :: .i32 _ :: _ :: .ext (.uiCtx "ThumbnailImmutableCellWindow") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "recomposePreview") :: rest })
      | .i32 _ :: .i32 _ :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "recomposeSync") :: rest })
      | _ => .inr none
    else .inr none

/-- Level 1 hooks: dispatches lifted `<init>`, `create`, `invokeSuspend`, and `$1$1.invoke` onto level 0. -/
def w9fS1Hooks1 : Jvm.JvmHooks W9fS1Ext W9fS1Heap :=
  { w9fS1Hooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls with
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$Companion" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fS1InvokeMethod w9fS1Hooks0 10 AlgorithmImplementationDropdownOption_Companion_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Companion" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fS1InvokeMethod w9fS1Hooks0 10 DarkThemeConfigDropdownOption_Companion_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fS1InvokeMethod w9fS1Hooks0 10 Strings_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1" =>
          match st.stack with
          | cont :: qa :: prefs :: isFav :: r@(.heapRef _) :: rest =>
            w9fS1InvokeMethod w9fS1Hooks0 25 SettingUiKt_SettingUi_1_1_1_1_1_init_prog
              [r, isFav, prefs, qa, cont] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$1$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest =>
            w9fS1InvokeMethod w9fS1Hooks0 20
              SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_1_init_prog
              [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$3$1$1" =>
          match st.stack with
          | cont :: enabled :: setter :: r@(.heapRef _) :: rest =>
            w9fS1InvokeMethod w9fS1Hooks0 20
              SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_init_prog
              [r, setter, enabled, cont] st rest false
          | _ => .inr none
        | _ => w9fS1Hooks0.stepInvokeSpecial st cls method desc
      else w9fS1Hooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1" =>
        match method, st.stack with
        | "invokeSuspend", arg :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks0 80 SettingUiKt_SettingUi_1_1_1_1_1_invokeSuspend_prog [r, arg] st rest
        | _, _ => w9fS1Hooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$1$1" =>
        match method, st.stack with
        | "invoke", cont :: enabled :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks0 60
            SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_1_invoke_prog
            [r, enabled, cont] st rest
        | _, _ => w9fS1Hooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$3$1$1" =>
        match method, st.stack with
        | "invokeSuspend", arg :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks0 60
            SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_invokeSuspend_prog
            [r, arg] st rest
        | _, _ => w9fS1Hooks0.stepInvokeVirtual st cls method desc
      | _ => w9fS1Hooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatches `create` (which calls `<init>` via level 1) and `invoke` (which calls `create` + `invokeSuspend`). -/
def w9fS1Hooks2 : Jvm.JvmHooks W9fS1Ext W9fS1Heap :=
  { w9fS1Hooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1", "create" =>
        match st.stack with
        | cont :: obj :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks1 30 SettingUiKt_SettingUi_1_1_1_1_1_create_prog [r, obj, cont] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$3$1$1", "create" =>
        match st.stack with
        | cont :: obj :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks1 30
            SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_create_prog
            [r, obj, cont] st rest
        | _ => .inr none
      | _, _ => w9fS1Hooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatches `invoke_1` bridge methods calling `invoke` (via level 2). -/
def w9fS1Hooks3 : Jvm.JvmHooks W9fS1Ext W9fS1Heap :=
  { w9fS1Hooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1", "invoke" =>
        match st.stack with
        | cont :: scope :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks2 120 SettingUiKt_SettingUi_1_1_1_1_1_invoke_prog [r, scope, cont] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$3$1$1", "invoke" =>
        match st.stack with
        | cont :: scope :: r@(.heapRef _) :: rest =>
          w9fS1InvokeMethod w9fS1Hooks2 120
            SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_invoke_prog
            [r, scope, cont] st rest
        | _ => .inr none
      | _, _ => w9fS1Hooks2.stepInvokeVirtual st cls method desc }

/-! #### Section 1: Leaf Companion / Strings / Setting `<clinit>` & `<init>` (7 methods) -/

theorem wave9f_leaf_companions_and_strings_equiv :
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 20 AlgorithmImplementationDropdownOption_Companion_init_prog
        (w9fS1InitState [(0, .heapRef 0)] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$Companion" []] }) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 20 AlgorithmImplementationDropdownOption_Companion_clinit_prog
        (w9fS1InitState []) = some (.unit, st) ∧
      st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$Companion" "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 20 DarkThemeConfigDropdownOption_Companion_init_prog
        (w9fS1InitState [(0, .heapRef 0)] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Companion" []] }) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 20 DarkThemeConfigDropdownOption_Companion_clinit_prog
        (w9fS1InitState []) = some (.unit, st) ∧
      st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Companion" "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 20 Setting_clinit_prog (w9fS1InitState []) = some (.unit, st) ∧
      st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/Setting" "Companion" = some (.ext .settingCompanion)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 20 Strings_init_prog
        (w9fS1InitState [(0, .heapRef 0)] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/resources/Strings" []] }) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 20 Strings_clinit_prog (w9fS1InitState []) = some (.unit, st) ∧
      st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/resources/Strings" "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

/-! #### Section 2: `CellStatePreviewUiKt` (2 methods) -/

private def expectedGliderPattern : String :=
  "\n                |.....\n                |..O..\n                |...O.\n                |.OOO.\n                |.....\n                "

theorem cellStatePreviewUi_execute_and_skip_equiv :
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 450 CellStatePreviewUiKt_CellStatePreviewUi_prog
        (w9fS1InitState [(0, .ext (.uiCtx "ThumbnailImmutableCellWindow")), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)]) =
      some (.unit, st) ∧
      st.heap.emittedPreview =
        some (expectedGliderPattern, ((Jvm.i32ToFloat32 96 / Jvm.i32ToFloat32 5) + Float32.ofBits 0).toBits, true) ∧
      st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 200 CellStatePreviewUiKt_CellStatePreviewUi_prog
        (w9fS1InitState [(0, .ext (.uiCtx "ThumbnailImmutableCellWindow")), (1, .ext (.modifier [])), (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { allChanged := false }) =
      some (.unit, st) ∧
      st.heap.skippedGroups = 1 ∧ st.heap.emittedPreview = none) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 40 CellStatePreviewUiKt_CellStatePreviewUi_lambda_1_prog
        (w9fS1InitState [(0, .ext (.uiCtx "ThumbnailImmutableCellWindow")), (1, .ext (.modifier [])), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) =
      some (.ext .unitObj, st) ∧
      st.heap.recomposedCalls = ["CellStatePreviewUi"]) := by
  jvm_prove

/-! #### Section 3: `SynchronizePatternCollectionsOnMeteredNetworkUiKt` (13 methods) -/

theorem syncMeteredNetworkUi_compose_and_recompose_equiv (enabled : Bool) :
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 260 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
        (w9fS1InitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 1)]
          { syncOnMetered := enabled }) =
      some (.unit, st) ∧
      st.heap.recomposedCalls = ["SyncMetered"] ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 350 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
        (w9fS1InitState [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.fn2 "setSyncMetered")), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 4)]) =
      some (.unit, st) ∧
      st.heap.emittedSwitch = some ("SyncMetered", enabled) ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 100 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
        (w9fS1InitState [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.fn2 "setSyncMetered")), (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { allChanged := false }) =
      some (.unit, st) ∧
      st.heap.skippedGroups = 1 ∧ st.heap.emittedSwitch = none) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_1_prog
        (w9fS1InitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧
      st.heap.recomposedCalls = ["SyncMetered"]) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 60 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_2_0_prog
        (w9fS1InitState [(0, .ext .coroutineScope), (1, .ext (.fn2 "setSyncMetered")), (2, .i32 (if enabled then 1 else 0))]) =
      some (.ext .unitObj, st) ∧
      st.heap.launchedCount = 1 ∧ st.heap.lastLaunchedRef = some 0) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_3_prog
        (w9fS1InitState [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.fn2 "setSyncMetered")), (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧
      st.heap.recomposedCalls = ["SyncMetered"]) := by
  cases enabled <;> jvm_prove

theorem syncMeteredNetworkUi_inner_bridges_equiv (enabled : Bool) :
    let cls11 := "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$1$1"
    let cls311 := "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt$SynchronizePatternCollectionsOnMeteredNetworkUi$3$1$1"
    let jh11 : Jvm.JvmHeap W9fS1Ext := { objects := #[.instance cls11 [("receiver", .ext .composeLifePrefs)]] }
    let jh311 : Jvm.JvmHeap W9fS1Ext := { objects := #[.instance cls311 [("$setSynchronizePatternCollectionsOnMeteredNetwork", .ext (.fn2 "setSyncMetered")), ("$enabled", .i32 (if enabled then 1 else 0)), ("label", .i32 0)]] }
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 30 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_1_init_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .composeLifePrefs)] {} { objects := #[.instance cls11 []] }) =
      some (.unit, st) ∧ st.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .composeLifePrefs)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 60 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_1_invoke_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .i32 (if enabled then 1 else 0)), (2, .ext .continuation)] {} jh11) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncMeteredArg = some enabled) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 80 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_1_invoke_1_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext (.boxedBool enabled)), (2, .ext .continuation)] {} jh11) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncMeteredArg = some enabled) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 30 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_init_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext (.fn2 "setSyncMetered")), (2, .i32 (if enabled then 1 else 0)), (3, .null)] {} { objects := #[.instance cls311 []] }) =
      some (.unit, st) ∧ st.jvmHeap.readField? (.heapRef 0) "$enabled" = some (.i32 (if enabled then 1 else 0))) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 60 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_invokeSuspend_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh311) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncMeteredArg = some enabled) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 40 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_create_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh311) =
      some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks2 120 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_invoke_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh311) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncMeteredArg = some enabled) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks3 140 SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_3_1_1_invoke_1_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh311) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncMeteredArg = some enabled) := by
  cases enabled <;> jvm_prove

/-! #### Section 4: `SettingUiKt` (11 methods) -/

/-- Exact equivalence of `SettingUiKt.getSetting` across all 12 `QuickAccessSetting` variants. -/
theorem settingUi_getSetting_equiv (q : W9fQuickAccessSetting) :
    ∃ st, Jvm.runJvmRes w9fS1Hooks0 140 SettingUiKt_getSetting_prog
        (w9fS1InitState [(0, .ext (.quickAccessVal q))]) =
      some (.ext (.settingVal q.toSetting), st) := by
  cases q <;> jvm_prove

private def settingUiOuterSlots (s : W9fSetting) (modVal : W9fS1Val) (openCb : W9fS1Val) (dflt : UInt32) :
    List (Nat × W9fS1Val) :=
  [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
    (2, .ext (.uiCtx "AlgorithmImplementationUi")), (3, .ext (.uiCtx "CellStatePreviewUi")),
    (4, .ext (.uiCtx "DarkThemeConfigUi")), (5, .ext (.uiCtx "CellShapeConfigUi")),
    (6, .ext (.uiCtx "SynchronizePatternCollectionsOnMeteredNetworkUi")),
    (7, .ext (.uiCtx "PatternCollectionsSynchronizationPeriodUi")),
    (8, .ext (.uiCtx "PatternCollectionsUi")), (9, .ext (.uiCtx "DisableAGSLUi")),
    (10, .ext (.uiCtx "DisableOpenGLUi")), (11, .ext (.uiCtx "DoNotKeepProcessUi")),
    (12, .ext (.uiCtx "EnableClipboardWatchingUi")),
    (13, .ext (.uiCtx "ClipboardWatchingOnboardingCompletedUi")),
    (14, .ext (.uiCtx "EnableWindowShapeClippingUi")),
    (15, .ext (.uiCtx "CellStatePruningPeriodUi")),
    (16, .ext (.settingVal s)), (17, modVal), (18, openCb),
    (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 dflt) ]

private def settingUiLam0Slots (s : W9fSetting) (openCb : W9fS1Val) : List (Nat × W9fS1Val) :=
  [ (0, .ext (.settingVal s)), (1, .ext .prefsHolder), (2, .ext .composeLifePrefs), (3, openCb),
    (4, .ext (.uiCtx "AlgorithmImplementationUi")), (5, .ext (.uiCtx "CellStatePreviewUi")),
    (6, .ext (.uiCtx "DarkThemeConfigUi")), (7, .ext (.uiCtx "CellShapeConfigUi")),
    (8, .ext (.uiCtx "SynchronizePatternCollectionsOnMeteredNetworkUi")),
    (9, .ext (.uiCtx "PatternCollectionsSynchronizationPeriodUi")),
    (10, .ext (.uiCtx "PatternCollectionsUi")), (11, .ext (.uiCtx "DisableAGSLUi")),
    (12, .ext (.uiCtx "DisableOpenGLUi")), (13, .ext (.uiCtx "DoNotKeepProcessUi")),
    (14, .ext (.uiCtx "EnableClipboardWatchingUi")),
    (15, .ext (.uiCtx "ClipboardWatchingOnboardingCompletedUi")),
    (16, .ext (.uiCtx "EnableWindowShapeClippingUi")),
    (17, .ext (.uiCtx "CellStatePruningPeriodUi")),
    (18, .ext .composer), (19, .i32 0) ]

/-- `SettingUi` emits a `Surface` tagged `"SettingUi:<name>"` using `LocalBackgroundColor` when present
    or `MaterialTheme.colorScheme.surface` otherwise, and skips cleanly when unchanged. -/
theorem settingUi_outer_and_recompose_equiv :
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 650 SettingUiKt_SettingUi_prog
        (w9fS1InitState (settingUiOuterSlots .algorithmImplementation .null .null 6)) =
      some (.unit, st) ∧
      st.heap.emittedSurface = some (w9fS1SurfaceColor, ["testTag(SettingUi:Setting_AlgorithmImplementation)"]) ∧
      st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 650 SettingUiKt_SettingUi_prog
        (w9fS1InitState (settingUiOuterSlots .cellStatePreview (.ext (.modifier [])) .null 0)
          { localBgColorVal := some 0xFF11223300000000 }) =
      some (.unit, st) ∧
      st.heap.emittedSurface = some (0xFF11223300000000, ["testTag(SettingUi:Setting_CellStatePreview)"]) ∧
      st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 450 SettingUiKt_SettingUi_prog
        (w9fS1InitState (settingUiOuterSlots .darkThemeConfig (.ext (.modifier [])) .null 0)
          { allChanged := false }) =
      some (.unit, st) ∧
      st.heap.skippedGroups = 1 ∧ st.heap.emittedSurface = none) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 60 SettingUiKt_SettingUi_lambda_1_prog
        (w9fS1InitState
          ((settingUiOuterSlots .algorithmImplementation (.ext (.modifier [])) .null 0).take 19 ++
           [(19, .i32 0), (20, .i32 0), (21, .i32 0), (22, .ext .composer), (23, .i32 0)])) =
      some (.ext .unitObj, st) ∧
      st.heap.recomposedCalls = ["SettingUi"]) := by
  jvm_prove

private def settingUiLam0Check (s : W9fSetting) : Prop :=
  ∃ st, Jvm.runJvmRes w9fS1Hooks0 850 SettingUiKt_SettingUi_lambda_0_prog
      (w9fS1InitState (settingUiLam0Slots s (.ext (.fn1 "onOpenInSettings")))
        { favorites := [.algorithmImplementation] }) =
    some (.ext .unitObj, st) ∧
    st.heap.emittedSettingChild = some s.uiTarget ∧
    st.heap.emittedQuickHeader = s.quickAccess?.map (fun q => (q == .algorithmImplementation, true))

private theorem settingUi_lam0_alg : settingUiLam0Check .algorithmImplementation := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_prev : settingUiLam0Check .cellStatePreview := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_dark : settingUiLam0Check .darkThemeConfig := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_shape : settingUiLam0Check .cellShapeConfig := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_syncm : settingUiLam0Check .synchronizePatternCollectionsOnMeteredNetwork := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_syncp : settingUiLam0Check .patternCollectionsSynchronizationPeriod := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_src : settingUiLam0Check .patternCollectionSources := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_agsl : settingUiLam0Check .disableAGSL := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_ogl : settingUiLam0Check .disableOpenGL := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_dnkp : settingUiLam0Check .doNotKeepProcess := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_clip : settingUiLam0Check .enableClipboardWatching := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_onb : settingUiLam0Check .clipboardWatchingOnboardingCompleted := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_win : settingUiLam0Check .enableWindowShapeClipping := by
  unfold settingUiLam0Check; jvm_prove
private theorem settingUi_lam0_prune : settingUiLam0Check .cellStatePruningPeriod := by
  unfold settingUiLam0Check; jvm_prove

/-- Exhaustive dispatch of `SettingUi$lambda$0` across all 14 `Setting` variants:
    renders `QuickAccessSettingHeader` iff `s.quickAccess?` is `some`, and invokes the exact child UI callable. -/
theorem settingUi_lambda0_all_14_settings_equiv (s : W9fSetting) :
    ∃ st, Jvm.runJvmRes w9fS1Hooks0 850 SettingUiKt_SettingUi_lambda_0_prog
        (w9fS1InitState (settingUiLam0Slots s (.ext (.fn1 "onOpenInSettings")))
          { favorites := [.algorithmImplementation] }) =
      some (.ext .unitObj, st) ∧
      st.heap.emittedSettingChild = some s.uiTarget ∧
      st.heap.emittedQuickHeader = s.quickAccess?.map (fun q => (q == .algorithmImplementation, true)) := by
  cases s with
  | algorithmImplementation => exact settingUi_lam0_alg
  | cellStatePreview => exact settingUi_lam0_prev
  | darkThemeConfig => exact settingUi_lam0_dark
  | cellShapeConfig => exact settingUi_lam0_shape
  | synchronizePatternCollectionsOnMeteredNetwork => exact settingUi_lam0_syncm
  | patternCollectionsSynchronizationPeriod => exact settingUi_lam0_syncp
  | patternCollectionSources => exact settingUi_lam0_src
  | disableAGSL => exact settingUi_lam0_agsl
  | disableOpenGL => exact settingUi_lam0_ogl
  | doNotKeepProcess => exact settingUi_lam0_dnkp
  | enableClipboardWatching => exact settingUi_lam0_clip
  | clipboardWatchingOnboardingCompleted => exact settingUi_lam0_onb
  | enableWindowShapeClipping => exact settingUi_lam0_win
  | cellStatePruningPeriod => exact settingUi_lam0_prune

/-- `SettingUi` callbacks (`lambda$0$0$0$0`, `lambda$0$0$1$0$0`) and `$1$1$1$1$1` coroutine bridge
    for both `isFavorite = true` (`addQuickAccessSetting`) and `isFavorite = false` (`removeQuickAccessSetting`). -/
theorem settingUi_callbacks_and_coroutine_equiv (isFav : Bool) :
    let cls := "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1"
    let jh : Jvm.JvmHeap W9fS1Ext :=
      { objects := #[.instance cls
          [("$isFavorite", .i32 (if isFav then 1 else 0)),
           ("$composeLifePreferences", .ext .composeLifePrefs),
           ("$quickAccessSetting", .ext (.quickAccessVal .darkThemeConfig)),
           ("label", .i32 0)]] }
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 60 SettingUiKt_SettingUi_lambda_0_0_0_0_prog
        (w9fS1InitState [(0, .ext .coroutineScope), (1, .ext .composeLifePrefs),
                         (2, .ext (.quickAccessVal .darkThemeConfig)), (3, .i32 (if isFav then 1 else 0))]) =
      some (.ext .unitObj, st) ∧ st.heap.launchedCount = 1 ∧ st.heap.lastLaunchedRef = some 0) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 30 SettingUiKt_SettingUi_lambda_0_0_1_0_0_prog
        (w9fS1InitState [(0, .ext (.fn1 "onOpenInSettings")), (1, .ext (.settingVal .darkThemeConfig))]) =
      some (.ext .unitObj, st) ∧ st.heap.openInSettingsArg = some .darkThemeConfig) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 30 SettingUiKt_SettingUi_1_1_1_1_1_init_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .i32 (if isFav then 1 else 0)),
                         (2, .ext .composeLifePrefs), (3, .ext (.quickAccessVal .darkThemeConfig)), (4, .null)]
          {} { objects := #[.instance cls []] }) =
      some (.unit, st) ∧ st.jvmHeap.readField? (.heapRef 0) "$isFavorite" = some (.i32 (if isFav then 1 else 0))) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks0 80 SettingUiKt_SettingUi_1_1_1_1_1_invokeSuspend_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh) =
      some (.ext .unitObj, st) ∧
      st.heap.addedQuickAccess = (if isFav then some .darkThemeConfig else none) ∧
      st.heap.removedQuickAccess = (if isFav then none else some .darkThemeConfig)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks1 40 SettingUiKt_SettingUi_1_1_1_1_1_create_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh) =
      some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks2 120 SettingUiKt_SettingUi_1_1_1_1_1_invoke_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh) =
      some (.ext .unitObj, st) ∧
      st.heap.addedQuickAccess = (if isFav then some .darkThemeConfig else none) ∧
      st.heap.removedQuickAccess = (if isFav then none else some .darkThemeConfig)) ∧
    (∃ st, Jvm.runJvmRes w9fS1Hooks3 140 SettingUiKt_SettingUi_1_1_1_1_1_invoke_1_prog
        (w9fS1InitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh) =
      some (.ext .unitObj, st) ∧
      st.heap.addedQuickAccess = (if isFav then some .darkThemeConfig else none) ∧
      st.heap.removedQuickAccess = (if isFav then none else some .darkThemeConfig)) := by
  cases isFav <;> jvm_prove

end UiSettings.KotlinJvmVerification
