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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-- All 14 `Setting` variants in `com.alexvanyo.composelife.ui.settings.Setting`. -/
inductive SettingKind where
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

/-- All 12 `QuickAccessSetting` variants in `com.alexvanyo.composelife.preferences.QuickAccessSetting`. -/
inductive QuickAccessKind where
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

/-- Specification of `Setting.quickAccessSetting`. -/
def SettingKind.toQuickAccess? : SettingKind → Option QuickAccessKind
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

/-- Specification of `QuickAccessSetting.setting`. -/
def QuickAccessKind.toSetting : QuickAccessKind → SettingKind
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

/-- Specification of the UI child name dispatched for each `Setting`. -/
def SettingKind.uiName : SettingKind → String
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

/-- Domain extension for `SettingUiKt`. -/
inductive SettingUiUserExt where
  | prefsHolder
  | prefs
  | loadedPrefs
  | quickAccessSet
  | ctxObj (name : String)
  | settingObj (k : SettingKind)
  | quickAccessObj (k : QuickAccessKind)
  | onOpenFn (id : Nat)
  | localBgColor
  | boxedColor (bits : UInt64)
  | coroutineScope
  | emptyCoroutineCtx
  | suspendBlock (isFav : Bool) (q : QuickAccessKind)
  | job
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `SettingUiKt`. -/
structure SettingUiUserHeap where
  localBg : Option UInt64 := none
  surfaceBg : UInt64 := 0xFF11223300000000
  isFavInSet : Bool := false
  launchedFavorite : Option (Bool × QuickAccessKind) := none
  openedSetting : Option SettingKind := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev SettingUiExt := ComposeExt SettingUiUserExt
abbrev SettingUiHeap := ComposeHeap SettingUiUserExt SettingUiUserHeap

private def settingUiLam0000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingUiKt.SettingUi$lambda$0$0$0$0:(Lkotlinx/coroutines/CoroutineScope;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;Z)Lkotlin/Unit;"
private def settingUiLam00100Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingUiKt.SettingUi$lambda$0$0$1$0$0:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/settings/Setting;)Lkotlin/Unit;"
private def settingUiLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingUiKt.SettingUi$lambda$0:(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def settingUiLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingUiKt.SettingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def settingUiUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt", "getLocalBackgroundColor" => some 0
  | "androidx/compose/material3/ColorScheme", "getSurface-0d7_KjU" => some 0
  | "androidx/compose/ui/graphics/Color", "unbox-impl" => some 0
  | "androidx/compose/material3/SurfaceKt", "Surface-T9BRK9s" => some 11
  | "androidx/compose/ui/platform/TestTagKt", "testTag" => some 2
  | "androidx/compose/runtime/EffectsKt", "createCompositionCoroutineScope" => some 2
  | "com/alexvanyo/composelife/ui/settings/Setting_desktopKt", "get_name" => some 1
  | "com/alexvanyo/composelife/ui/settings/Setting", "getQuickAccessSetting" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getQuickAccessSettings" => some 0
  | "java/util/Set", "contains" => some 1
  | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt", "QuickAccessSettingHeader" => some 7
  | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt", _ => some 3
  | "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1", "<init>" => some 4
  | "kotlinx/coroutines/BuildersKt", "launch$default" => some 6
  | "kotlin/jvm/functions/Function1", "invoke" => some 1
  | "com/alexvanyo/composelife/ui/settings/SettingUiKt", "SettingUi" => some 23
  | _, _ => none

private def settingFromCls? (cls : String) : Option SettingKind :=
  match cls with
  | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation" => some .algorithmImplementation
  | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview" => some .cellStatePreview
  | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig" => some .darkThemeConfig
  | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig" => some .cellShapeConfig
  | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork" =>
    some .synchronizePatternCollectionsOnMeteredNetwork
  | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod" =>
    some .patternCollectionsSynchronizationPeriod
  | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources" => some .patternCollectionSources
  | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL" => some .disableAGSL
  | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL" => some .disableOpenGL
  | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess" => some .doNotKeepProcess
  | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching" => some .enableClipboardWatching
  | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted" =>
    some .clipboardWatchingOnboardingCompleted
  | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping" => some .enableWindowShapeClipping
  | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod" => some .cellStatePruningPeriod
  | _ => none

private def quickAccessFromCls? (cls : String) : Option QuickAccessKind :=
  match cls with
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation" => some .algorithmImplementation
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig" => some .cellShapeConfig
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork" =>
    some .synchronizePatternCollectionsOnMeteredNetwork
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod" =>
    some .patternCollectionsSynchronizationPeriod
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig" => some .darkThemeConfig
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL" => some .disableAGSL
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL" => some .disableOpenGL
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess" => some .doNotKeepProcess
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching" => some .enableClipboardWatching
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted" =>
    some .clipboardWatchingOnboardingCompleted
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping" =>
    some .enableWindowShapeClipping
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod" => some .cellStatePruningPeriod
  | _ => none

/-- Compose JVM hooks for `SettingUiKt`. -/
def settingUiHooks : Jvm.JvmHooks SettingUiExt SettingUiHeap :=
  mkComposeHooks
    (isSubtypeOf := fun sub sup =>
      sub == sup ||
      (sub == "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1" &&
        sup == "kotlin/jvm/functions/Function2") ||
      sup == "java/lang/Object")
    (userCheckCast := fun cls u =>
      match u, cls with
      | .localBgColor, "androidx/compose/runtime/CompositionLocal" => some (.ext (.user u))
      | .boxedColor _, "androidx/compose/ui/graphics/Color" => some (.ext (.user u))
      | .settingObj _, "com/alexvanyo/composelife/ui/settings/Setting" => some (.ext (.user u))
      | .emptyCoroutineCtx, "kotlin/coroutines/CoroutineContext" => some (.ext (.user u))
      | .coroutineScope, "kotlinx/coroutines/CoroutineScope" => some (.ext (.user u))
      | .suspendBlock _ _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | _, _ => none)
    (userArity := settingUiUserArity)
    (userLambdaArity := fun pc _ =>
      match pc with
      | 303 => some 3
      | 375 => some 2
      | 480 => some 18
      | 521 => some 22
      | _ => none)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext (.user .emptyCoroutineCtx))
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi", "$stable" =>
        some (.i32 0)
      | c, "INSTANCE" =>
        match settingFromCls? c with
        | some s => some (.ext (.user (.settingObj s)))
        | none =>
          match quickAccessFromCls? c with
          | some q => some (.ext (.user (.quickAccessObj q)))
          | none => st.jvmHeap.getStatic? cls field
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/SettingUiKt$SettingUi$1$1$1$1$1", "<init>",
          [_, .i32 isFav, _, .ext (.user (.quickAccessObj q)), _] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with launchedFavorite := some (isFav != 0, q) } })
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/material3/ColorScheme", "getSurface-0d7_KjU", [_] =>
        some (some (.i64 st.heap.user.surfaceBg), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/Color", "unbox-impl", [.ext (.user (.boxedColor bits))] =>
        some (some (.i64 bits), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getQuickAccessSettings",
          [.ext (.user .loadedPrefs)] =>
        some (some (.ext (.user .quickAccessSet)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/Composer", "consume", [_, .ext (.user .localBgColor)] =>
        match st.heap.user.localBg with
        | some bits => some (some (.ext (.user (.boxedColor bits))), st.jvmHeap, st.heap)
        | none => some (some .null, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/Setting", "getQuickAccessSetting",
          [.ext (.user (.settingObj k))] =>
        match k.toQuickAccess? with
        | some q => some (some (.ext (.user (.quickAccessObj q))), st.jvmHeap, st.heap)
        | none => some (some .null, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences",
          [.ext (.user .prefsHolder)] =>
        some (some (.ext (.user .loadedPrefs)), st.jvmHeap, st.heap)
      | "java/util/Set", "contains", [.ext (.user .quickAccessSet), .ext (.user (.quickAccessObj _))] =>
        some (some (.i32 (if st.heap.user.isFavInSet then 1 else 0)), st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function1", "invoke",
          [.ext (.user (.onOpenFn _)), .ext (.user (.settingObj k))] =>
        some (some (.ext .unitObj), st.jvmHeap,
          { st.heap with user := { st.heap.user with openedSetting := some k } })
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt", "getLocalBackgroundColor", [] =>
        some (some (.ext (.user .localBgColor)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/Setting_desktopKt", "get_name",
          [.ext (.user (.settingObj k))] =>
        some (some (.str k.uiName), st.jvmHeap, st.heap)
      | "androidx/compose/ui/platform/TestTagKt", "testTag", [modVal, .str tag] =>
        match extractMods? modVal with
        | some ms => some (some (.ext (.modifier (ms ++ [.custom "testTag" [tag]]))), st.jvmHeap, st.heap)
        | none => none
      | "androidx/compose/runtime/EffectsKt", "createCompositionCoroutineScope", [_, _] =>
        some (some (.ext (.user .coroutineScope)), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SurfaceKt", "Surface-T9BRK9s",
          [modVal, _, .i64 color, _, _, _, _, contentVal, _, _, _] =>
        match extractMods? modVal with
        | some ms =>
          let contentSig := match contentVal with
            | .ext (.composableLambda _ t _) | .ext (.lambda t _) => t
            | _ => ""
          let props := [("color", toString color), ("content", contentSig)]
          some (none, st.jvmHeap, emitNode st.heap (.custom "Surface" props ms []))
        | none => none
      | "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt", "QuickAccessSettingHeader",
          [.i32 isFav, _, _, onOpenVal, _, _, _] =>
        let hasOpen := match onOpenVal with | .null => "false" | _ => "true"
        let props :=
          [ ("isFavorite", if isFav != 0 then "true" else "false"),
            ("hasOnOpenInSettings", hasOpen) ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "QuickAccessSettingHeader" props [] []))
      | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt", m, [_, _, _] =>
        some (none, st.jvmHeap, emitNode st.heap (.custom m [] [] []))
      | "kotlinx/coroutines/BuildersKt", "launch$default", [_, _, _, _, _, _] =>
        some (some (.ext (.user .job)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/SettingUiKt", "SettingUi", args =>
        if args.length == 23 then
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
        else none
      | _, _, _ => none)

def settingUiContentSlots
    (k : SettingKind) (onOpenVal : Jvm.JvmVal SettingUiExt) :
    List (Nat × Jvm.JvmVal SettingUiExt) :=
  [ (0, .ext (.user (.settingObj k))),
    (1, .ext (.user .prefsHolder)),
    (2, .ext (.user .prefs)),
    (3, onOpenVal),
    (4, .ext (.user (.ctxObj "alg"))),
    (5, .ext (.user (.ctxObj "preview"))),
    (6, .ext (.user (.ctxObj "dark"))),
    (7, .ext (.user (.ctxObj "shape"))),
    (8, .ext (.user (.ctxObj "syncMetered"))),
    (9, .ext (.user (.ctxObj "syncPeriod"))),
    (10, .ext (.user (.ctxObj "sources"))),
    (11, .ext (.user (.ctxObj "agsl"))),
    (12, .ext (.user (.ctxObj "opengl"))),
    (13, .ext (.user (.ctxObj "donotkeep"))),
    (14, .ext (.user (.ctxObj "clip"))),
    (15, .ext (.user (.ctxObj "clipOnboard"))),
    (16, .ext (.user (.ctxObj "winClip"))),
    (17, .ext (.user (.ctxObj "prune"))),
    (18, .ext .composer),
    (19, .i32 0) ]

private def settingUiSurfaceSlots
    (k : SettingKind) (mods : List ModAttr) : List (Nat × Jvm.JvmVal SettingUiExt) :=
  [ (0, .ext (.user .prefsHolder)),
    (1, .ext (.user .prefs)),
    (2, .ext (.user (.ctxObj "alg"))),
    (3, .ext (.user (.ctxObj "preview"))),
    (4, .ext (.user (.ctxObj "dark"))),
    (5, .ext (.user (.ctxObj "shape"))),
    (6, .ext (.user (.ctxObj "syncMetered"))),
    (7, .ext (.user (.ctxObj "syncPeriod"))),
    (8, .ext (.user (.ctxObj "sources"))),
    (9, .ext (.user (.ctxObj "agsl"))),
    (10, .ext (.user (.ctxObj "opengl"))),
    (11, .ext (.user (.ctxObj "donotkeep"))),
    (12, .ext (.user (.ctxObj "clip"))),
    (13, .ext (.user (.ctxObj "clipOnboard"))),
    (14, .ext (.user (.ctxObj "winClip"))),
    (15, .ext (.user (.ctxObj "prune"))),
    (16, .ext (.user (.settingObj k))),
    (17, .ext (.modifier mods)),
    (18, .null),
    (19, .ext .composer),
    (20, .i32 0),
    (21, .i32 0),
    (22, .i32 0) ]

local macro "def_setting_surface" nm:ident k:term : command => `(
  private theorem $nm (localBg : Option UInt64) (surfBg : UInt64) (mods : List ModAttr) :
      ∃ endSt,
        Jvm.runJvmRes settingUiHooks 700 SettingUiKt_SettingUi_prog
          (initComposeState (settingUiSurfaceSlots $k mods) { user := { localBg := localBg, surfaceBg := surfBg } }) =
          some (.unit, endSt) ∧
        endSt.heap.rootNodes =
          [ .custom "Surface"
              [ ("color", toString (localBg.getD surfBg)),
                ("content", settingUiLam0Sig) ]
              (mods ++ [.custom "testTag" ["SettingUi:" ++ ($k : SettingKind).uiName]]) [] ] := by
    cases localBg with
    | none => exact runComposeUiClean_ui (sk := false) (hasUpd := true) rfl rfl
    | some c => exact runComposeUiClean_ui (sk := false) (hasUpd := true) rfl rfl
)

def_setting_surface settingUi_surf_alg .algorithmImplementation
def_setting_surface settingUi_surf_preview .cellStatePreview
def_setting_surface settingUi_surf_dark .darkThemeConfig
def_setting_surface settingUi_surf_shape .cellShapeConfig
def_setting_surface settingUi_surf_syncMetered .synchronizePatternCollectionsOnMeteredNetwork
def_setting_surface settingUi_surf_syncPeriod .patternCollectionsSynchronizationPeriod
def_setting_surface settingUi_surf_sources .patternCollectionSources
def_setting_surface settingUi_surf_agsl .disableAGSL
def_setting_surface settingUi_surf_opengl .disableOpenGL
def_setting_surface settingUi_surf_donotkeep .doNotKeepProcess
def_setting_surface settingUi_surf_clip .enableClipboardWatching
def_setting_surface settingUi_surf_clipOnboard .clipboardWatchingOnboardingCompleted
def_setting_surface settingUi_surf_winClip .enableWindowShapeClipping
def_setting_surface settingUi_surf_prune .cellStatePruningPeriod

/-- UI Theorem 1: `SettingUi` emits a `Surface` with `color = LocalBackgroundColor.current ?: MaterialTheme.colorScheme.surface`
    and `Modifier.testTag("SettingUi:${setting._name}")`. -/
theorem settingUi_surface_color_and_tag_equiv
    (k : SettingKind) (localBg : Option UInt64) (surfBg : UInt64) (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes settingUiHooks 700 SettingUiKt_SettingUi_prog
        (initComposeState (settingUiSurfaceSlots k mods)
          { user := { localBg := localBg, surfaceBg := surfBg } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [ .custom "Surface"
            [ ("color", toString (localBg.getD surfBg)),
              ("content", settingUiLam0Sig) ]
            (mods ++ [.custom "testTag" ["SettingUi:" ++ k.uiName]]) [] ] := by
  cases k with
  | algorithmImplementation => exact settingUi_surf_alg localBg surfBg mods
  | cellStatePreview => exact settingUi_surf_preview localBg surfBg mods
  | darkThemeConfig => exact settingUi_surf_dark localBg surfBg mods
  | cellShapeConfig => exact settingUi_surf_shape localBg surfBg mods
  | synchronizePatternCollectionsOnMeteredNetwork => exact settingUi_surf_syncMetered localBg surfBg mods
  | patternCollectionsSynchronizationPeriod => exact settingUi_surf_syncPeriod localBg surfBg mods
  | patternCollectionSources => exact settingUi_surf_sources localBg surfBg mods
  | disableAGSL => exact settingUi_surf_agsl localBg surfBg mods
  | disableOpenGL => exact settingUi_surf_opengl localBg surfBg mods
  | doNotKeepProcess => exact settingUi_surf_donotkeep localBg surfBg mods
  | enableClipboardWatching => exact settingUi_surf_clip localBg surfBg mods
  | clipboardWatchingOnboardingCompleted => exact settingUi_surf_clipOnboard localBg surfBg mods
  | enableWindowShapeClipping => exact settingUi_surf_winClip localBg surfBg mods
  | cellStatePruningPeriod => exact settingUi_surf_prune localBg surfBg mods

def settingUiRouteExpected (k : SettingKind) (isFav hasOpen : Bool) : List UiNode :=
  [ .layout "Column" []
      ((if k.toQuickAccess?.isSome then
          [ .custom "QuickAccessSettingHeader"
              [ ("isFavorite", if isFav then "true" else "false"),
                ("hasOnOpenInSettings", if hasOpen then "true" else "false") ] [] [] ]
        else []) ++
       [ .custom k.uiName [] [] [] ]) ]


end UiSettings.KotlinJvmVerification
