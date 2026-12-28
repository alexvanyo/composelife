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

/-! ### Shared Model & 2-Level Hooks for All 17 `@InjectContext` Wrapper Classes -/

/-- Domain extension for the 17 `@InjectContext` settings wrapper classes.
    Each `Provider` carries its target class tag and resolves via `Provider.invoke()` to `.dep tag`,
    which `checkCast` validates strictly against the exact JVM target class name. -/
inductive ScwExt where
  | composer
  | scopeUpdateScope
  | unitObj
  | modifier (isDefault : Bool)
  | provider (tag : String)
  | dep (tag : String)
  | detailPaneState
  | scrollState (isDefault : Bool)
  | settingObj
  | fn0
  | fn1
  | recomposeLam (bsmArg : String)
  deriving Repr, Inhabited

abbrev ScwVal := Jvm.JvmVal ScwExt

/-- Verification heap for wrapper `invoke` execution, skip, default-arg, and recompose checks. -/
structure ScwHeap where
  allChanged : Bool := true
  inserting : Bool := false
  defaultsInvalid : Bool := false
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  invokedKtCalls : List (String × Bool) := []
  rememberedScrollCount : Nat := 0
  updatedScopes : Nat := 0
  deriving Repr, Inhabited

abbrev ScwState := Jvm.JvmState ScwExt ScwHeap

private def scwBeqRefExt : ScwExt → ScwExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def scwInitState (slots : List (Nat × ScwVal))
    (hp : ScwHeap := {}) (jh : Jvm.JvmHeap ScwExt := {}) : ScwState :=
  Jvm.initJvmState slots .null hp jh

private def scwPopArgs : Nat → List ScwVal → List ScwVal → Option (List ScwVal × List ScwVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => scwPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def scwPopUntilScope : List ScwVal → Option (List ScwVal × List ScwVal)
  | .ext .scopeUpdateScope :: rest => some ([], .ext .scopeUpdateScope :: rest)
  | v :: rest =>
    match scwPopUntilScope rest with
    | some (caps, tail) => some (v :: caps, tail)
    | none => none
  | [] => none

private def scwBuildSlots : Nat → List ScwVal → List (Nat × ScwVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: scwBuildSlots (idx + 1) vs

private def scwFindModDefault : List ScwVal → Bool
  | [] => false
  | .ext (.modifier d) :: _ => d
  | _ :: rest => scwFindModDefault rest

private def scwCheckDeps (expected : List String) (args : List ScwVal) : Bool :=
  match expected, args with
  | [], _ => true
  | t :: ts, .ext (.dep a) :: rest => (a == t) && scwCheckDeps ts rest
  | _, _ => false

private def scwCallVoid (hooks : Jvm.JvmHooks ScwExt ScwHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : ScwState) : Sum (Option ScwState) (Option ScwVal) :=
  match scwPopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (scwInitState (scwBuildSlots 0 args) st.heap st.jvmHeap) with
    | some (_, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | none => .inr none
  | none => .inr none

private def scwStepKtCall (ktTag : String) (expectedDeps : List String) (arity : Nat)
    (st : ScwState) : Sum (Option ScwState) (Option ScwVal) :=
  match scwPopArgs arity [] st.stack with
  | some (args, rest) =>
    if scwCheckDeps expectedDeps args then
      let isDefMod := scwFindModDefault args
      let hp' := { st.heap with invokedKtCalls := st.heap.invokedKtCalls ++ [(ktTag, isDefMod)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    else .inr none
  | none => .inr none

/-- Level 0 hooks: Compose runtime, `Provider.invoke`, `ScrollKt.rememberScrollState`,
    and strict dependency-checked `*Kt` target call recording. -/
def scwHooks0 : Jvm.JvmHooks ScwExt ScwHeap where
  beqRefExt := scwBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match e with
    | .dep tag => if cls == tag then some (.ext e) else none
    | .modifier _ => if cls == "androidx/compose/ui/Modifier" then some (.ext e) else none
    | _ => none
  resolveStatic := fun _st cls field _desc =>
    match cls with
    | "androidx/compose/ui/Modifier" =>
      match field with
      | "Companion" => some (.ext (.modifier true))
      | _ => none
    | "kotlin/Unit" =>
      match field with
      | "INSTANCE" => some (.ext .unitObj)
      | _ => none
    | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
      match field with
      | "$stable" => some (.i32 0)
      | _ => none
    | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
      match field with
      | "$stable" => some (.i32 0)
      | _ => none
    | _ => none
  stepInvokeSpecial := fun st cls method desc =>
    if method == "<init>" && cls == "java/lang/Object" then
      match desc, st.stack with
      | "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    else .inr none
  stepInvokeInterface := fun st cls method desc =>
    if method == "startRestartGroup" then
      match st.stack with
      | .i32 key :: .ext .composer :: rest =>
        let hp' := { st.heap with startedGroups := st.heap.startedGroups ++ [key] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest, heap := hp' })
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
        let hp' := { st.heap with skippedGroups := st.heap.skippedGroups + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | .ext (.recomposeLam _) :: .ext .scopeUpdateScope :: rest =>
        let hp' := { st.heap with updatedScopes := st.heap.updatedScopes + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    else if method == "startDefaults" || method == "endDefaults" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "getDefaultsInvalid" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.defaultsInvalid then 1 else 0) :: rest })
      | _ => .inr none
    else
      match cls with
      | "dev/zacsweers/metro/Provider" =>
        match method, desc, st.stack with
        | "invoke", "()Ljava/lang/Object;", .ext (.provider tag) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.dep tag) :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "androidx/compose/foundation/ScrollKt" =>
          match method, desc, st.stack with
          | "rememberScrollState", "(ILandroidx/compose/runtime/Composer;II)Landroidx/compose/foundation/ScrollState;",
              .i32 _ :: .i32 _ :: .ext .composer :: .i32 _ :: rest =>
            let hp' := { st.heap with rememberedScrollCount := st.heap.rememberedScrollCount + 1 }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollState true) :: rest, heap := hp' })
          | _, _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt" =>
          match method, desc with
          | "AlgorithmImplementationUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "AlgorithmImplementationUiKt.AlgorithmImplementationUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt" =>
          match method, desc with
          | "CellShapeConfigUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "CellShapeConfigUiKt.CellShapeConfigUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt" =>
          match method, desc with
          | "CellStatePreviewUi", "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "CellStatePreviewUiKt.CellStatePreviewUi" ["com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"] 5 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt" =>
          match method, desc with
          | "CellStatePruningPeriodUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "CellStatePruningPeriodUiKt.CellStatePruningPeriodUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt" =>
          match method, desc with
          | "ClipboardWatchingOnboardingCompletedUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt" =>
          match method, desc with
          | "DarkThemeConfigUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "DarkThemeConfigUiKt.DarkThemeConfigUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt" =>
          match method, desc with
          | "DisableAGSLUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "DisableAGSLUiKt.DisableAGSLUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt" =>
          match method, desc with
          | "DisableOpenGLUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "DisableOpenGLUiKt.DisableOpenGLUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt" =>
          match method, desc with
          | "DoNotKeepProcessUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "DoNotKeepProcessUiKt.DoNotKeepProcessUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt" =>
          match method, desc with
          | "EnableClipboardWatchingUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "EnableClipboardWatchingUiKt.EnableClipboardWatchingUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt" =>
          match method, desc with
          | "EnableWindowShapeClippingUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" =>
          match method, desc with
          | "FullscreenSettingsDetailPane", "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane" ["com/alexvanyo/composelife/ui/settings/SettingUi", "com/alexvanyo/composelife/data/PatternCollectionRepository"] 8 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt" =>
          match method, desc with
          | "InlineSettingsPane", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "InlineSettingsPaneKt.InlineSettingsPane" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/ui/settings/SettingUi"] 9 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt" =>
          match method, desc with
          | "PatternCollectionsSynchronizationPeriodUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" =>
          match method, desc with
          | "PatternCollectionsUi", "(Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "PatternCollectionsUiKt.PatternCollectionsUi" ["com/alexvanyo/composelife/data/PatternCollectionRepository", "kotlin/time/Clock", "com/alexvanyo/composelife/ui/util/TimeZoneHolder"] 7 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SettingUiKt" =>
          match method, desc with
          | "SettingUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;III)V" =>
            scwStepKtCall "SettingUiKt.SettingUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences", "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi", "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi", "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi", "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi", "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi", "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi", "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi", "com/alexvanyo/composelife/ui/settings/DisableAGSLUi", "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi", "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi", "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi", "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi", "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi", "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi"] 23 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt" =>
          match method, desc with
          | "SynchronizePatternCollectionsOnMeteredNetworkUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
            scwStepKtCall "SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi" ["com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"] 6 st
          | _, _ => .inr none
        | _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      match scwPopUntilScope st.stack with
      | some (_, rest) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam bsmArg) :: rest })
      | none => .inr none
    else .inr none

/-- Level 1 hooks: dispatch all 17 wrapper `<init>` and `invoke` calls directly to lifted bytecode. -/
def scwHooks1 : Jvm.JvmHooks ScwExt ScwHeap :=
  { scwHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" && cls == "java/lang/Object" then
        scwHooks0.stepInvokeSpecial st cls method desc
      else
        match cls with
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 AlgorithmImplementationUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 CellShapeConfigUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 CellStatePreviewUi_init_prog 2 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 CellStatePruningPeriodUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 ClipboardWatchingOnboardingCompletedUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 DarkThemeConfigUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 DisableAGSLUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 DisableOpenGLUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 DoNotKeepProcessUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 EnableClipboardWatchingUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 EnableWindowShapeClippingUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 FullscreenSettingsDetailPane_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 InlineSettingsPane_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 PatternCollectionsSynchronizationPeriodUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 PatternCollectionsUi_init_prog 4 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 120 SettingUi_init_prog 17 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => scwCallVoid scwHooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUi_init_prog 3 st
          | _, _ => .inr none
        | _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 AlgorithmImplementationUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 CellShapeConfigUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 CellStatePreviewUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 CellStatePruningPeriodUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 ClipboardWatchingOnboardingCompletedUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 DarkThemeConfigUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 DisableAGSLUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 DisableOpenGLUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 DoNotKeepProcessUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 EnableClipboardWatchingUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 EnableWindowShapeClippingUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" =>
        match method, desc with
        | "invoke", "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 FullscreenSettingsDetailPane_invoke_prog 7 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" =>
        match method, desc with
        | "invoke", "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 300 InlineSettingsPane_invoke_prog 8 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 PatternCollectionsSynchronizationPeriodUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 PatternCollectionsUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
        match method, desc with
        | "invoke", "(Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 320 SettingUi_invoke_prog 7 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => scwCallVoid scwHooks0 180 SynchronizePatternCollectionsOnMeteredNetworkUi_invoke_prog 5 st
        | _, _ => .inr none
      | _ => .inr none }

/-! ### Equivalence Theorems for All 17 Wrapper Classes (85 lifted bytecode defs) -/

private def scwHasDepProviders (jh : Jvm.JvmHeap ScwExt) (addr : Nat)
    (expected : List (String × String)) : Bool :=
  expected.all fun (f, tag) =>
    match jh.readField? (.heapRef addr) f with
    | some (.ext (.provider t)) => t == tag
    | _ => false

/-- Full verification of `AlgorithmImplementationUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem algorithmImplementationUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 AlgorithmImplementationUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 AlgorithmImplementationUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 AlgorithmImplementationUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 AlgorithmImplementationUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [4217733718] ∧
        st.heap.invokedKtCalls = [("AlgorithmImplementationUiKt.AlgorithmImplementationUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 AlgorithmImplementationUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("AlgorithmImplementationUiKt.AlgorithmImplementationUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 AlgorithmImplementationUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 AlgorithmImplementationUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("AlgorithmImplementationUiKt.AlgorithmImplementationUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `CellShapeConfigUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem cellShapeConfigUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 CellShapeConfigUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 CellShapeConfigUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 CellShapeConfigUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellShapeConfigUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [2062005846] ∧
        st.heap.invokedKtCalls = [("CellShapeConfigUiKt.CellShapeConfigUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellShapeConfigUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("CellShapeConfigUiKt.CellShapeConfigUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellShapeConfigUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 CellShapeConfigUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("CellShapeConfigUiKt.CellShapeConfigUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `CellStatePreviewUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem cellStatePreviewUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 CellStatePreviewUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 CellStatePreviewUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("$context_ThumbnailImmutableCellWindow", "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 CellStatePreviewUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow")), (2, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("$context_ThumbnailImmutableCellWindow", "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellStatePreviewUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" [("$context_ThumbnailImmutableCellWindow", .ext (.provider "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [2015709918] ∧
        st.heap.invokedKtCalls = [("CellStatePreviewUiKt.CellStatePreviewUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellStatePreviewUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" [("$context_ThumbnailImmutableCellWindow", .ext (.provider "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("CellStatePreviewUiKt.CellStatePreviewUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellStatePreviewUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" [("$context_ThumbnailImmutableCellWindow", .ext (.provider "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 CellStatePreviewUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" [("$context_ThumbnailImmutableCellWindow", .ext (.provider "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("CellStatePreviewUiKt.CellStatePreviewUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `CellStatePruningPeriodUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem cellStatePruningPeriodUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 CellStatePruningPeriodUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 CellStatePruningPeriodUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 CellStatePruningPeriodUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellStatePruningPeriodUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [97899486] ∧
        st.heap.invokedKtCalls = [("CellStatePruningPeriodUiKt.CellStatePruningPeriodUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellStatePruningPeriodUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("CellStatePruningPeriodUiKt.CellStatePruningPeriodUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 CellStatePruningPeriodUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 CellStatePruningPeriodUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("CellStatePruningPeriodUiKt.CellStatePruningPeriodUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `ClipboardWatchingOnboardingCompletedUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem clipboardWatchingOnboardingCompletedUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 ClipboardWatchingOnboardingCompletedUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 ClipboardWatchingOnboardingCompletedUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 ClipboardWatchingOnboardingCompletedUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 ClipboardWatchingOnboardingCompletedUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [1488872258] ∧
        st.heap.invokedKtCalls = [("ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 ClipboardWatchingOnboardingCompletedUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 ClipboardWatchingOnboardingCompletedUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 ClipboardWatchingOnboardingCompletedUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `DarkThemeConfigUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem darkThemeConfigUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 DarkThemeConfigUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 DarkThemeConfigUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 DarkThemeConfigUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DarkThemeConfigUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [475984854] ∧
        st.heap.invokedKtCalls = [("DarkThemeConfigUiKt.DarkThemeConfigUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DarkThemeConfigUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("DarkThemeConfigUiKt.DarkThemeConfigUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DarkThemeConfigUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 DarkThemeConfigUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("DarkThemeConfigUiKt.DarkThemeConfigUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `DisableAGSLUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem disableAGSLUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 DisableAGSLUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 DisableAGSLUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 DisableAGSLUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DisableAGSLUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [1247331990] ∧
        st.heap.invokedKtCalls = [("DisableAGSLUiKt.DisableAGSLUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DisableAGSLUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("DisableAGSLUiKt.DisableAGSLUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DisableAGSLUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 DisableAGSLUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("DisableAGSLUiKt.DisableAGSLUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `DisableOpenGLUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem disableOpenGLUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 DisableOpenGLUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 DisableOpenGLUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 DisableOpenGLUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DisableOpenGLUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [2412774934] ∧
        st.heap.invokedKtCalls = [("DisableOpenGLUiKt.DisableOpenGLUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DisableOpenGLUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("DisableOpenGLUiKt.DisableOpenGLUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DisableOpenGLUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 DisableOpenGLUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("DisableOpenGLUiKt.DisableOpenGLUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `DoNotKeepProcessUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem doNotKeepProcessUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 DoNotKeepProcessUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 DoNotKeepProcessUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 DoNotKeepProcessUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DoNotKeepProcessUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [3375496652] ∧
        st.heap.invokedKtCalls = [("DoNotKeepProcessUiKt.DoNotKeepProcessUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DoNotKeepProcessUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("DoNotKeepProcessUiKt.DoNotKeepProcessUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 DoNotKeepProcessUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 DoNotKeepProcessUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("DoNotKeepProcessUiKt.DoNotKeepProcessUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `EnableClipboardWatchingUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem enableClipboardWatchingUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 EnableClipboardWatchingUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 EnableClipboardWatchingUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 EnableClipboardWatchingUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 EnableClipboardWatchingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [1864180918] ∧
        st.heap.invokedKtCalls = [("EnableClipboardWatchingUiKt.EnableClipboardWatchingUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 EnableClipboardWatchingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("EnableClipboardWatchingUiKt.EnableClipboardWatchingUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 EnableClipboardWatchingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 EnableClipboardWatchingUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("EnableClipboardWatchingUiKt.EnableClipboardWatchingUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `EnableWindowShapeClippingUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem enableWindowShapeClippingUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 EnableWindowShapeClippingUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 EnableWindowShapeClippingUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 EnableWindowShapeClippingUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 EnableWindowShapeClippingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [4014280886] ∧
        st.heap.invokedKtCalls = [("EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 EnableWindowShapeClippingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 EnableWindowShapeClippingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 EnableWindowShapeClippingUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `FullscreenSettingsDetailPane` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem fullscreenSettingsDetailPane_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 FullscreenSettingsDetailPane_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 FullscreenSettingsDetailPane_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), (2, .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("$context_SettingUi", "com/alexvanyo/composelife/ui/settings/SettingUi"), ("$context_PatternCollectionRepository", "com/alexvanyo/composelife/data/PatternCollectionRepository")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 FullscreenSettingsDetailPane_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), (2, .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("$context_SettingUi", "com/alexvanyo/composelife/ui/settings/SettingUi"), ("$context_PatternCollectionRepository", "com/alexvanyo/composelife/data/PatternCollectionRepository")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 FullscreenSettingsDetailPane_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext (.modifier false)), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" [("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), ("$context_PatternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [758455652] ∧
        st.heap.invokedKtCalls = [("FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 FullscreenSettingsDetailPane_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .null), (4, .ext .composer), (5, .i32 0), (6, .i32 4)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" [("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), ("$context_PatternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 FullscreenSettingsDetailPane_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext (.modifier false)), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" [("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), ("$context_PatternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 FullscreenSettingsDetailPane_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .detailPaneState), (2, .ext .fn0), (3, .ext (.modifier false)), (4, .i32 0), (5, .i32 0), (6, .ext .composer), (7, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" [("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), ("$context_PatternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `InlineSettingsPane` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem inlineSettingsPane_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 InlineSettingsPane_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 InlineSettingsPane_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("$context_SettingUi", "com/alexvanyo/composelife/ui/settings/SettingUi")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 InlineSettingsPane_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("$context_SettingUi", "com/alexvanyo/composelife/ui/settings/SettingUi")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 300 InlineSettingsPane_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .fn0), (2, .ext .fn1), (3, .ext (.modifier false)), (4, .ext (.scrollState false)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [4164416401] ∧
        st.heap.invokedKtCalls = [("InlineSettingsPaneKt.InlineSettingsPane", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 300 InlineSettingsPane_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .fn0), (2, .ext .fn1), (3, .null), (4, .null), (5, .ext .composer), (6, .i32 0), (7, .i32 12)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("InlineSettingsPaneKt.InlineSettingsPane", true)] ∧
        st.heap.updatedScopes = 1 ∧ st.heap.rememberedScrollCount = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 300 InlineSettingsPane_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .fn0), (2, .ext .fn1), (3, .ext (.modifier false)), (4, .ext (.scrollState false)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 300 InlineSettingsPane_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .fn0), (2, .ext .fn1), (3, .ext (.modifier false)), (4, .ext (.scrollState false)), (5, .i32 0), (6, .i32 0), (7, .ext .composer), (8, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("$context_SettingUi", .ext (.provider "com/alexvanyo/composelife/ui/settings/SettingUi"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("InlineSettingsPaneKt.InlineSettingsPane", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `PatternCollectionsSynchronizationPeriodUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem patternCollectionsSynchronizationPeriodUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 PatternCollectionsSynchronizationPeriodUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 PatternCollectionsSynchronizationPeriodUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 PatternCollectionsSynchronizationPeriodUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 PatternCollectionsSynchronizationPeriodUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [3133190646] ∧
        st.heap.invokedKtCalls = [("PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 PatternCollectionsSynchronizationPeriodUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 PatternCollectionsSynchronizationPeriodUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 PatternCollectionsSynchronizationPeriodUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

/-- Full verification of `PatternCollectionsUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem patternCollectionsUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 PatternCollectionsUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 PatternCollectionsUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), (2, .ext (.provider "kotlin/time/Clock")), (3, .ext (.provider "com/alexvanyo/composelife/ui/util/TimeZoneHolder"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("patternCollectionRepository", "com/alexvanyo/composelife/data/PatternCollectionRepository"), ("$context_Clock", "kotlin/time/Clock"), ("$context_TimeZoneHolder", "com/alexvanyo/composelife/ui/util/TimeZoneHolder")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 PatternCollectionsUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), (2, .ext (.provider "kotlin/time/Clock")), (3, .ext (.provider "com/alexvanyo/composelife/ui/util/TimeZoneHolder")), (4, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("patternCollectionRepository", "com/alexvanyo/composelife/data/PatternCollectionRepository"), ("$context_Clock", "kotlin/time/Clock"), ("$context_TimeZoneHolder", "com/alexvanyo/composelife/ui/util/TimeZoneHolder")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 PatternCollectionsUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" [("patternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), ("$context_Clock", .ext (.provider "kotlin/time/Clock")), ("$context_TimeZoneHolder", .ext (.provider "com/alexvanyo/composelife/ui/util/TimeZoneHolder"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [2427975686] ∧
        st.heap.invokedKtCalls = [("PatternCollectionsUiKt.PatternCollectionsUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 PatternCollectionsUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" [("patternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), ("$context_Clock", .ext (.provider "kotlin/time/Clock")), ("$context_TimeZoneHolder", .ext (.provider "com/alexvanyo/composelife/ui/util/TimeZoneHolder"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("PatternCollectionsUiKt.PatternCollectionsUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 PatternCollectionsUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" [("patternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), ("$context_Clock", .ext (.provider "kotlin/time/Clock")), ("$context_TimeZoneHolder", .ext (.provider "com/alexvanyo/composelife/ui/util/TimeZoneHolder"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 PatternCollectionsUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" [("patternCollectionRepository", .ext (.provider "com/alexvanyo/composelife/data/PatternCollectionRepository")), ("$context_Clock", .ext (.provider "kotlin/time/Clock")), ("$context_TimeZoneHolder", .ext (.provider "com/alexvanyo/composelife/ui/util/TimeZoneHolder"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("PatternCollectionsUiKt.PatternCollectionsUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

private def settingUiExpectedProviders : List (String × String) :=
  [ ("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"),
    ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences"),
    ("$context_AlgorithmImplementationUi", "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi"),
    ("$context_CellStatePreviewUi", "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi"),
    ("$context_DarkThemeConfigUi", "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi"),
    ("$context_CellShapeConfigUi", "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi"),
    ("$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi"),
    ("$context_PatternCollectionsSynchronizationPeriodUi", "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi"),
    ("$context_PatternCollectionsUi", "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi"),
    ("$context_DisableAGSLUi", "com/alexvanyo/composelife/ui/settings/DisableAGSLUi"),
    ("$context_DisableOpenGLUi", "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi"),
    ("$context_DoNotKeepProcessUi", "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi"),
    ("$context_EnableClipboardWatchingUi", "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi"),
    ("$context_ClipboardWatchingOnboardingCompletedUi", "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi"),
    ("$context_EnableWindowShapeClippingUi", "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi"),
    ("$context_CellStatePruningPeriodUi", "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi") ]

/-- Dedicated fast hooks for `SettingUi.invoke` (16 providers + 23-arg `SettingUiKt.SettingUi` call)
    avoiding O(16²) string comparisons in the kernel. -/
private def settingUiInvokeHooks0 : Jvm.JvmHooks ScwExt ScwHeap :=
  { scwHooks0 with
    stepGetField := fun st _cls field _desc =>
      match st.stack with
      | .heapRef 0 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.provider field) :: rest })
      | _ => .inr none
    checkCast := Jvm.defaultCheckCast fun cls e =>
      match e with
      | .dep _ => some (.ext e)
      | .modifier _ => if cls == "androidx/compose/ui/Modifier" then some (.ext e) else none
      | _ => none
    stepInvokeInterface := fun st cls method desc =>
      if method == "invoke" then
        match st.stack with
        | .ext (.provider tag) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.dep tag) :: rest })
        | _ => .inr none
      else scwHooks0.stepInvokeInterface st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "checkNotNullParameter" then
        scwHooks0.stepInvokeStatic st cls method desc
      else
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match cls with
          | "com/alexvanyo/composelife/ui/settings/SettingUiKt" =>
            match method with
            | "SettingUi" =>
              match scwPopArgs 23 [] st.stack with
              | some (args, rest) =>
                let isDefMod := scwFindModDefault args
                let hp' := { st.heap with invokedKtCalls := st.heap.invokedKtCalls ++ [("SettingUiKt.SettingUi", isDefMod)] }
                .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
              | none => .inr none
            | _ => .inr none
          | _ => .inr none }

private def settingUiInvokeHooks1 : Jvm.JvmHooks ScwExt ScwHeap :=
  { settingUiInvokeHooks0 with
    stepInvokeVirtual := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
        match method with
        | "invoke" => scwCallVoid settingUiInvokeHooks0 320 SettingUi_invoke_prog 7 st
        | _ => .inr none
      | _ => .inr none }

/-- Verification of `SettingUi` `<clinit>`, `<init>`, and synthetic `<init>`. -/
theorem settingUi_wrapper_init_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 SettingUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 120 SettingUi_init_prog
        (scwInitState ((0, .heapRef 0) :: settingUiExpectedProviders.zipIdx.map fun ((_, t), i) => (i + 1, .ext (.provider t)))
          {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 settingUiExpectedProviders = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 120 SettingUi_init_1_prog
        (scwInitState (((0, .heapRef 0) :: settingUiExpectedProviders.zipIdx.map fun ((_, t), i) => (i + 1, .ext (.provider t))) ++ [(17, .null)])
          {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 settingUiExpectedProviders = true) := by
  jvm_prove

/-- Verification of `SettingUi.invoke` on explicit-arg execute path. -/
theorem settingUi_wrapper_invoke_exec_equiv :
    ∃ st, Jvm.runJvmRes settingUiInvokeHooks0 320 SettingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .settingObj), (2, .ext (.modifier false)), (3, .ext .fn1), (4, .ext .composer), (5, .i32 0), (6, .i32 0)]) = some (.unit, st) ∧
        st.heap.startedGroups = [3644236365] ∧
        st.heap.invokedKtCalls = [("SettingUiKt.SettingUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1 := by
  jvm_prove

/-- Verification of `SettingUi.invoke` on default-arg execute path. -/
theorem settingUi_wrapper_invoke_default_equiv :
    ∃ st, Jvm.runJvmRes settingUiInvokeHooks0 320 SettingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .settingObj), (2, .null), (3, .null), (4, .ext .composer), (5, .i32 0), (6, .i32 6)]) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("SettingUiKt.SettingUi", true)] ∧
        st.heap.updatedScopes = 1 := by
  jvm_prove

/-- Verification of `SettingUi.invoke` skip path. -/
theorem settingUi_wrapper_skip_equiv :
    ∃ st, Jvm.runJvmRes settingUiInvokeHooks0 320 SettingUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .settingObj), (2, .ext (.modifier false)), (3, .ext .fn1), (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          ({ allChanged := false })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1 := by
  jvm_prove

/-- Verification of `SettingUi.invoke$lambda$0` recomposition path. -/
theorem settingUi_wrapper_recompose_equiv :
    ∃ st, Jvm.runJvmRes settingUiInvokeHooks1 320 SettingUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext .settingObj), (2, .ext (.modifier false)), (3, .ext .fn1), (4, .i32 0), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("SettingUiKt.SettingUi", false)] ∧
        st.heap.updatedScopes = 1 := by
  jvm_prove

/-- Full verification of `SynchronizePatternCollectionsOnMeteredNetworkUi` (all 5 methods: `<clinit>`, `<init>`, synthetic `<init>`,
    `invoke` on execute/default-arg/skip paths, and recomposition `invoke$lambda$0`). -/
theorem synchronizePatternCollectionsOnMeteredNetworkUi_wrapper_equiv :
    (∃ st, Jvm.runJvmRes scwHooks0 10 SynchronizePatternCollectionsOnMeteredNetworkUi_clinit_prog (scwInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUi_init_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 40 SynchronizePatternCollectionsOnMeteredNetworkUi_init_1_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), (2, .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences")), (3, .null)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" []] })) = some (.unit, st) ∧
        scwHasDepProviders st.jvmHeap 0 [("preferencesHolder", "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"), ("composeLifePreferences", "com/alexvanyo/composelife/preferences/ComposeLifePreferences")] = true) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 SynchronizePatternCollectionsOnMeteredNetworkUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.startedGroups = [3868958326] ∧
        st.heap.invokedKtCalls = [("SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi", false)] ∧
        st.heap.skippedGroups = 0 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 SynchronizePatternCollectionsOnMeteredNetworkUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 1)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [("SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi", true)] ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks0 180 SynchronizePatternCollectionsOnMeteredNetworkUi_invoke_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0), (4, .i32 0)] ({ allChanged := false }) ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.unit, st) ∧
        st.heap.invokedKtCalls = [] ∧
        st.heap.skippedGroups = 1 ∧
        st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes scwHooks1 180 SynchronizePatternCollectionsOnMeteredNetworkUi_invoke_lambda_0_prog
        (scwInitState [(0, .heapRef 0), (1, .ext (.modifier false)), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)] {} ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" [("preferencesHolder", .ext (.provider "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder")), ("composeLifePreferences", .ext (.provider "com/alexvanyo/composelife/preferences/ComposeLifePreferences"))]] })) = some (.ext .unitObj, st) ∧
        st.heap.invokedKtCalls = [("SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi", false)] ∧
        st.heap.updatedScopes = 1) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
