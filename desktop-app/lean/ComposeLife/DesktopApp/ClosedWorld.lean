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

namespace ComposeLife.DesktopApp.ClosedWorld

/-!
# Closed-World Interface & Abstract-Class Manifest & Dispatch Guard for `:desktop-app`

Even when a Kotlin interface or abstract class is not `sealed`, the shipped `:desktop-app`
application runs on a fixed runtime classpath. This module declares the exact finite set of
concrete (non-interface, non-abstract) runtime implementations/subclasses on `:desktop-app`'s
classpath for every closed-world verified interface or abstract class, together with the explicit
`ClosedWorldRuntimeAssumptions` hypothesis threaded through top-level app theorems.

Note for abstract classes: concrete methods and `<init>` constructors defined directly on an
abstract class are lifted and verified from the abstract class's own `.class` bytecode, while
listing the abstract class in `closedWorldInterfaceImpls` additionally guards that every concrete
subclass implementing its abstract or overridden methods is lifted and verified.

Runtime classpath enforcement:
`DesktopMainVerificationTests.desktopApp_closedWorldInterfaces_matchRuntimeClasspath` runs
`JvmClosedWorldInterfaceAuditor.auditClosedWorldInterfaces` against this file and the live
`:desktop-app` runtime classpath (walking both `extends` and `implements` transitively), failing
the build if:
1. Any concrete (non-interface, non-abstract) class `C <: T` exists on the runtime classpath
   outside `T`'s entry in `closedWorldInterfaceImpls`.
2. Any implementation/subclass listed in `closedWorldInterfaceImpls` is not lifted & verified in
   a Lean module's `kotlinBytecodeClassPaths` / `dependencyBytecodeClassPaths` (and therefore
   checked by `LeanReplayAuditor` + `#audit_jvm_equiv_axioms`).
3. Any listed entry is stale (no longer present as a concrete subtype on the runtime classpath).
-/

/-- Closed-world mapping from verified in-project JVM interface or abstract-class internal names
    to the complete finite set of concrete runtime implementations/subclasses on `:desktop-app`'s
    application classpath. -/
def closedWorldInterfaceImpls : List (String × List String) := [
  -- Abstract classes
  ("com/alexvanyo/composelife/algorithm/Equivalence$Wrapper", [
    "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper",
    "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper",
  ]),
  ("com/alexvanyo/composelife/model/CellCursorIterator", [
    "com/alexvanyo/composelife/model/AllCellsIterator",
    "com/alexvanyo/composelife/model/WindowCellsIterator",
  ]),
  ("com/alexvanyo/composelife/model/CellState", [
    "com/alexvanyo/composelife/model/CellStateImpl",
    "com/alexvanyo/composelife/model/FlatHashLifeCellState",
    "com/alexvanyo/composelife/model/HashLifeCellState",
  ]),
  ("com/alexvanyo/composelife/model/MacroCell", [
    "com/alexvanyo/composelife/model/MacroCell$CellNode",
    "com/alexvanyo/composelife/model/MacroCell$Level4Node",
  ]),
  ("com/alexvanyo/composelife/parameterizedstring/ParameterizedString", [
    "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString",
  ]),
  ("com/alexvanyo/composelife/patterns/GameOfLifeTestPattern", [
    "com/alexvanyo/composelife/patterns/BeaconPattern",
    "com/alexvanyo/composelife/patterns/BeeHivePattern",
    "com/alexvanyo/composelife/patterns/BlinkerPattern",
    "com/alexvanyo/composelife/patterns/BlockPattern",
    "com/alexvanyo/composelife/patterns/BlomPattern",
    "com/alexvanyo/composelife/patterns/EmptyPattern",
    "com/alexvanyo/composelife/patterns/GliderPattern",
    "com/alexvanyo/composelife/patterns/GosperGliderGunPattern",
    "com/alexvanyo/composelife/patterns/HatPattern",
    "com/alexvanyo/composelife/patterns/HoneycombPattern",
    "com/alexvanyo/composelife/patterns/LightweightSpaceshipPattern",
    "com/alexvanyo/composelife/patterns/Pattern52448M",
    "com/alexvanyo/composelife/patterns/PondPattern",
    "com/alexvanyo/composelife/patterns/PulsarPattern",
    "com/alexvanyo/composelife/patterns/RPentominoPattern",
    "com/alexvanyo/composelife/patterns/SingleCellPattern",
    "com/alexvanyo/composelife/patterns/SixLongLinePattern",
    "com/alexvanyo/composelife/patterns/ToadPattern",
    "com/alexvanyo/composelife/patterns/TubPattern",
  ]),
  ("com/alexvanyo/composelife/patterns/OscillatorPattern", [
    "com/alexvanyo/composelife/patterns/BeaconPattern",
    "com/alexvanyo/composelife/patterns/BlinkerPattern",
    "com/alexvanyo/composelife/patterns/PulsarPattern",
    "com/alexvanyo/composelife/patterns/ToadPattern",
  ]),
  ("com/alexvanyo/composelife/ui/util/DragGestureNode", [
    "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
  ]),
  -- Interfaces
  ("com/alexvanyo/composelife/DesktopApplicationGraph", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl",
  ]),
  ("com/alexvanyo/composelife/DesktopApplicationGraph$Factory", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Companion",
    "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl",
  ]),
  ("com/alexvanyo/composelife/DesktopUiGraph", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl",
  ]),
  ("com/alexvanyo/composelife/DesktopUiGraph$Factory", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl",
  ]),
  ("com/alexvanyo/composelife/algorithm/Equivalence", [
    "com/alexvanyo/composelife/algorithm/HashLifeCacheKt#canonicalCellNodeEquivalence$lambda$0",
  ]),
  ("com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", [
    "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm",
    "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm",
    "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm",
    "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm",
    "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm",
  ]),
  ("com/alexvanyo/composelife/data/CellStateRepository", [
    "com/alexvanyo/composelife/data/CellStateRepositoryImpl",
  ]),
  ("com/alexvanyo/composelife/data/PatternCollectionRepository", [
    "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl",
  ]),
  ("com/alexvanyo/composelife/database/ComposeLifeDatabase", [
    "com/alexvanyo/composelife/database/database/ComposeLifeDatabaseImpl",
  ]),
  ("com/alexvanyo/composelife/database/ComposeLifeDriver", [
    "com/alexvanyo/composelife/database/DesktopComposeLifeDriver",
  ]),
  ("com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", [
    "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers",
  ]),
  ("com/alexvanyo/composelife/filesystem/AsyncFileSystem", [
    "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem",
  ]),
  ("com/alexvanyo/composelife/logging/Logger", [
    "com/alexvanyo/composelife/logging/SystemLogger",
  ]),
  ("com/alexvanyo/composelife/model/DeserializationResult", [
    "com/alexvanyo/composelife/model/DeserializationResult$Successful",
    "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
  ]),
  ("com/alexvanyo/composelife/model/FixedFormatCellStateSerializer", [
    "com/alexvanyo/composelife/model/Life105CellStateSerializer",
    "com/alexvanyo/composelife/model/Life106CellStateSerializer",
    "com/alexvanyo/composelife/model/MacrocellCellStateSerializer",
    "com/alexvanyo/composelife/model/PlaintextCellStateSerializer",
    "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer",
  ]),
  ("com/alexvanyo/composelife/model/GameOfLifeState", [
    "com/alexvanyo/composelife/model/ImmutableGameOfLifeState",
    "com/alexvanyo/composelife/model/MutableGameOfLifeStateImpl",
    "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl",
  ]),
  ("com/alexvanyo/composelife/model/MutableGameOfLifeState", [
    "com/alexvanyo/composelife/model/MutableGameOfLifeStateImpl",
    "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl",
  ]),
  ("com/alexvanyo/composelife/model/TemporalGameOfLifeState", [
    "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl",
  ]),
  ("com/alexvanyo/composelife/navigation/BackstackState", [
    "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4",
  ]),
  ("com/alexvanyo/composelife/navigation/BackstackValueSurrogate", [
    "com/alexvanyo/composelife/navigation/ValueAsSurrogate",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate",
    "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate",
    "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate",
    "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate",
  ]),
  ("com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", [
    "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
  ]),
  ("com/alexvanyo/composelife/navigation/NavDisplayState", [
    "com/alexvanyo/composelife/navigation/NavDisplayKt$rememberNavDisplayState$3",
  ]),
  ("com/alexvanyo/composelife/navigation/NavigationEntry", [
    "com/alexvanyo/composelife/navigation/BackstackEntry",
  ]),
  ("com/alexvanyo/composelife/navigation/NavigationState", [
    "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4",
    "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1",
  ]),
  ("com/alexvanyo/composelife/navigation3/scene/SceneStrategy", [
    "com/alexvanyo/composelife/navigation3/scene/SceneStrategy#then$lambda$0",
    "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy",
    "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy",
    "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy",
  ]),
  ("com/alexvanyo/composelife/preferences/ComposeLifePreferences", [
    "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences",
    "com/alexvanyo/composelife/preferences/TestComposeLifePreferences",
  ]),
  ("com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform", [
    "com/alexvanyo/composelife/preferences/PreferencesProtoTransform",
    "com/alexvanyo/composelife/preferences/TestComposeLifePreferences$update$2$1",
  ]),
  ("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", [
    "com/alexvanyo/composelife/preferences/TestComposeLifePreferences",
    "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$preferencesHolder$1$1",
  ]),
  ("com/alexvanyo/composelife/preferences/PreferencesDataStore", [
    "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore",
  ]),
  ("com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl",
  ]),
  ("com/alexvanyo/composelife/scopes/ApplicationGraphArguments", [
    "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$applicationGraph$1$1",
  ]),
  ("com/alexvanyo/composelife/scopes/UiGraphArguments", [
    "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1",
  ]),
  ("com/alexvanyo/composelife/sessionvalue/SessionValueHolder", [
    "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder",
    "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl",
  ]),
  ("com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState", [
    "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$4$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$3$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/ComposeLifeNavigation", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
    "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
  ]),
  ("com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl",
  ]),
  ("com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph$Factory", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/ActionControlRowState", [
    "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState", [
    "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/ClipboardPreviewState", [
    "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1$clipboardPreviewStates$1$1",
    "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1$clipboardPreviewStates$2$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled", [
    "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding", [
    "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingOnboardingState$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation", [
    "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit",
    "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings",
    "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/InlineEditPaneState", [
    "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberInlineEditPaneState$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/action/PinnedClipboardPreviewState", [
    "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1$pinnedClipboardPreviewStates$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState", [
    "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1",
  ]),
  ("com/alexvanyo/composelife/ui/cells/CellStateDropState", [
    "com/alexvanyo/composelife/ui/cells/CellStateDropState$ApplicableDropAvailable",
    "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview",
    "com/alexvanyo/composelife/ui/cells/CellStateDropState$None",
  ]),
  ("com/alexvanyo/composelife/ui/cells/CellWindowInteractionState", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1$cellWindowInteractionState$2$1",
    "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt$CellWindowInteractionState$1",
  ]),
  ("com/alexvanyo/composelife/ui/cells/CellWindowUiState", [
    "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$InteractableState",
    "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$ThumbnailState",
    "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState",
  ]),
  ("com/alexvanyo/composelife/ui/cells/CellWindowViewportState", [
    "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt$CellWindowViewportState$1",
    "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl",
  ]),
  ("com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder", [
    "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl",
  ]),
  ("com/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1$cellWindowInteractionState$2$1",
  ]),
  ("com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState", [
    "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl",
  ]),
  ("com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1$cellWindowInteractionState$2$1",
    "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl",
  ]),
  ("com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState", [
    "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$2",
  ]),
  ("com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig", [
    "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed",
    "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable",
    "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/SpatialController", [
    "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt$rememberSpatialController$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/DetailEntry", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/DialogableEntry", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo",
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/DropdownOption", [
    "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw",
    "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase",
    "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None",
    "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan",
    "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select",
    "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$FlatLeanHashLifeAlgorithm",
    "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$HashLifeAlgorithm",
    "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$LeanHashLifeAlgorithm",
    "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$NaiveAlgorithm",
    "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Dark",
    "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$FollowSystem",
    "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Light",
    "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption$RoundRectangle",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/EditableSliderState", [
    "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/ListEntry", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
  ]),
  ("com/alexvanyo/composelife/ui/mobile/component/SliderBijection", [
    "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection",
    "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection",
    "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt$IdentitySliderBijection$1",
    "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection",
    "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection",
  ]),
  ("com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState", [
    "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1",
  ]),
  ("com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi", [
    "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$currentShapeConfigUiState$1",
  ]),
  ("com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
  ]),
  ("com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState", [
    "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
  ]),
  ("com/alexvanyo/composelife/ui/settings/Setting", [
    "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation",
    "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig",
    "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview",
    "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod",
    "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted",
    "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig",
    "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL",
    "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL",
    "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess",
    "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching",
    "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping",
    "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources",
    "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod",
    "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork",
  ]),
  ("com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", [
    "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1",
  ]),
  ("com/alexvanyo/composelife/ui/util/AnimatedContentState", [
    "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1",
  ]),
  ("com/alexvanyo/composelife/ui/util/ClipboardReader", [
    "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl",
    "com/alexvanyo/composelife/ui/util/DesktopClipboardReader",
    "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter",
  ]),
  ("com/alexvanyo/composelife/ui/util/ClipboardReaderWriter", [
    "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl",
    "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter",
  ]),
  ("com/alexvanyo/composelife/ui/util/ClipboardWriter", [
    "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl",
    "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter",
    "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter",
  ]),
  ("com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder", [
    "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt$rememberCompletablePredictiveBackStateHolder$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolderImpl", [
    "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt$rememberCompletablePredictiveBackStateHolder$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/util/DraggableAnchors2D", [
    "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d",
    "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D",
  ]),
  ("com/alexvanyo/composelife/ui/util/FullscreenModeManager", [
    "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager",
  ]),
  ("com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScope", [
    "com/alexvanyo/composelife/ui/util/AnimatePlacementKt$animatePlacement$layoutDirectionAwareScope$1$1",
    "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt$asLayoutDirectionAwareScope$1",
  ]),
  ("com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1",
    "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1",
    "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1",
  ]),
  ("com/alexvanyo/composelife/ui/util/TargetState", [
    "com/alexvanyo/composelife/ui/util/TargetState$InProgress",
    "com/alexvanyo/composelife/ui/util/TargetState$Single",
  ]),
  ("com/alexvanyo/composelife/ui/util/TimeZoneHolder", [
    "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder",
  ]),
  ("com/alexvanyo/composelife/ui/util/WindowShape", [
    "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt$currentWindowShape$1$1",
  ]),
  ("com/alexvanyo/composelife/updatable/Updatable", [
    "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl",
    "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1",
    "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator",
    "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences",
    "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore",
    "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl",
    "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder",
    "com/alexvanyo/composelife/updatable/PowerableUpdatable",
  ]),
]

/-- Look up the closed-world concrete implementation list declared for interface `iface`. -/
def closedWorldImplsOf (iface : String) : Option (List String) :=
  (closedWorldInterfaceImpls.find? (fun p => p.1 == iface)).map Prod.snd

/-- Classpath-level closed-world exhaustiveness premise (the sole runtime classpath trust boundary):
    every concrete runtime class `cls` implementing any manifested interface `iface` belongs to
    `closedWorldImplsOf iface`.

    Enforced at build/test time by `JvmClosedWorldInterfaceAuditor.auditClosedWorldInterfaces`
    (`DesktopMainVerificationTests.desktopApp_closedWorldInterfaces_matchRuntimeClasspath`) over
    `:desktop-app`'s full non-test runtime classpath (walking `extends`, `implements`, and
    `LambdaMetafactory` SAM proxies transitively, and rejecting `java.lang.reflect.Proxy`). -/
structure ClasspathClosed (runtimeImplements : String → String → Prop) : Prop where
  classpathClosed :
    ∀ iface cls impls,
      closedWorldImplsOf iface = some impls →
      runtimeImplements cls iface →
      cls ∈ impls

/-- A Lean-proved witness for a single concrete implementation `cls` of a manifested interface:
    carries the actual Lean proof `proof : prop` of the verified bytecode theorem / contract
    for `cls` (eliminating unproven per-implementation assumptions). -/
structure ClosedWorldImplWitness where
  cls : String
  prop : Prop
  proof : prop

/-- A complete constructive dispatch witness for a manifested interface `iface`:
    1. `iface` appears in `closedWorldInterfaceImpls` with concrete implementation list `impls`.
    2. Every concrete runtime implementation `c ∈ impls` has a matching entry in `witnesses`
       carrying an actual Lean proof of its verified bytecode theorem / contract. -/
structure ClosedWorldInterfaceWitness where
  iface : String
  witnesses : List ClosedWorldImplWitness
  inManifest :
    ∃ impls, closedWorldImplsOf iface = some impls ∧
      ∀ c ∈ impls, ∃ w ∈ witnesses, w.cls = c

/-- Predicate satisfied when a concrete class `cls` has a proved Lean witness in registry `reg`
    for manifested interface `iface`. -/
def SatisfiesWitnessRegistry (reg : List ClosedWorldInterfaceWitness)
    (cls iface : String) : Prop :=
  ∃ iw ∈ reg, iw.iface = iface ∧ ∃ w ∈ iw.witnesses, w.cls = cls ∧ w.prop

/-- **Constructive Closed-World Witness Discharge**:
    Given ONLY `ClasspathClosed runtimeImplements` (enforced by `JvmClosedWorldInterfaceAuditor`)
    and a Lean-proved `ClosedWorldInterfaceWitness` `iw` (whose `witnesses` carry real Lean proofs
    for every concrete implementation in `closedWorldImplsOf iw.iface`), ANY runtime receiver `cls`
    implementing `iw.iface` necessarily matches a concrete witness `w ∈ iw.witnesses` whose
    verified Lean proposition `w.prop` is **proved** — with ZERO unproven per-implementation
    assumptions. -/
theorem closedWorld_witness_dispatch_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    (iw : ClosedWorldInterfaceWitness)
    {cls : String}
    (himpl : runtimeImplements cls iw.iface) :
    ∃ w ∈ iw.witnesses, w.cls = cls ∧ w.prop := by
  rcases iw.inManifest with ⟨impls, hmanifest, hcov⟩
  have hmem : cls ∈ impls := hcp.classpathClosed iw.iface cls impls hmanifest himpl
  rcases hcov cls hmem with ⟨w, hwMem, hwCls⟩
  exact ⟨w, hwMem, hwCls, w.proof⟩

/-- Lifts `closedWorld_witness_dispatch_sound` to a verified witness registry `reg`:
    for any manifested interface `iw ∈ reg`, under `ClasspathClosed runtimeImplements`, every
    runtime implementor `cls` satisfies `SatisfiesWitnessRegistry reg cls iw.iface`. -/
theorem closedWorld_registry_dispatch_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    (reg : List ClosedWorldInterfaceWitness)
    {iw : ClosedWorldInterfaceWitness}
    (hiw : iw ∈ reg)
    {cls : String}
    (himpl : runtimeImplements cls iw.iface) :
    SatisfiesWitnessRegistry reg cls iw.iface := by
  rcases closedWorld_witness_dispatch_sound hcp iw himpl with ⟨w, hwMem, hwCls, hprop⟩
  exact ⟨iw, hiw, rfl, w, hwMem, hwCls, hprop⟩

/-- Explicit closed-world runtime hypothesis for a running application instance:
    1. `classpathClosed`: every runtime receiver implementing any manifested interface `iface`
       has concrete JVM class `cls` inside `closedWorldImplsOf iface` (guarded at build/test time
       by `JvmClosedWorldInterfaceAuditor` over `:desktop-app`'s final runtime classpath).
    2. `manifestVerified`: every manifested concrete implementation satisfies its verified Lean
       contract `satisfies` (discharged constructively for `:desktop-app`'s witnessed interfaces
       in `proofs/KotlinJvmEquiv/ClosedWorldWitnesses.lean`, and audited across all owning modules
       via `LeanReplayAuditor` + `#audit_jvm_equiv_axioms`). -/
structure ClosedWorldRuntimeAssumptions
    (runtimeImplements : String → String → Prop)
    (satisfies : String → String → Prop) : Prop where
  classpathClosed :
    ∀ iface cls impls,
      closedWorldImplsOf iface = some impls →
      runtimeImplements cls iface →
      cls ∈ impls
  manifestVerified :
    ∀ iface cls impls,
      closedWorldImplsOf iface = some impls →
      cls ∈ impls →
      satisfies cls iface

/-- Construct `ClosedWorldRuntimeAssumptions` directly from `ClasspathClosed` and a verified
    witness registry `reg` covering a predicate-selected subset of manifested interfaces
    (for every interface covered by `reg`, `manifestVerified` is discharged from the actual Lean
    proofs in `reg`, not assumed). -/
theorem ClosedWorldRuntimeAssumptions.ofWitnessRegistry
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    (reg : List ClosedWorldInterfaceWitness)
    (hcover : ∀ iface impls, closedWorldImplsOf iface = some impls →
      ∃ iw ∈ reg, iw.iface = iface) :
    ClosedWorldRuntimeAssumptions runtimeImplements (SatisfiesWitnessRegistry reg) where
  classpathClosed := hcp.classpathClosed
  manifestVerified := by
    intro iface cls impls hmanifest hmem
    rcases hcover iface impls hmanifest with ⟨iw, hiw, hiface⟩
    rcases iw.inManifest with ⟨impls', hmanifest', hcov⟩
    rw [hiface] at hmanifest'
    rw [hmanifest] at hmanifest'
    injection hmanifest' with heq
    subst heq
    rcases hcov cls hmem with ⟨w, hwMem, hwCls⟩
    exact ⟨iw, hiw, hiface, w, hwMem, hwCls, w.proof⟩

/-- Canonical manifest-derived `runtimeImplements` relation (used for concrete non-vacuity
    witnesses demonstrating `ClasspathClosed` is constructively inhabited). -/
def manifestRuntimeImplements (cls iface : String) : Prop :=
  ∃ impls, closedWorldImplsOf iface = some impls ∧ cls ∈ impls

theorem classpathClosed_manifestRuntimeImplements :
    ClasspathClosed manifestRuntimeImplements where
  classpathClosed := by
    intro iface cls impls hmanifest himpl
    rcases himpl with ⟨impls', hmanifest', hmem⟩
    rw [hmanifest] at hmanifest'
    injection hmanifest' with heq
    subst heq
    exact hmem

/-- Closed-world discharge theorem: under `ClosedWorldRuntimeAssumptions`, any runtime object
    implementing a manifested interface `iface` — even when `iface` is not `sealed` in Kotlin —
    necessarily satisfies `iface`'s verified contract. -/
theorem closedWorld_dispatch_sound
    {runtimeImplements satisfies : String → String → Prop}
    (hcw : ClosedWorldRuntimeAssumptions runtimeImplements satisfies)
    {iface cls : String} {impls : List String}
    (hmanifest : closedWorldImplsOf iface = some impls)
    (himpl : runtimeImplements cls iface) :
    satisfies cls iface :=
  hcw.manifestVerified iface cls impls hmanifest
    (hcw.classpathClosed iface cls impls hmanifest himpl)

/-- Every interface in `closedWorldInterfaceImpls` has at least one concrete verified
    implementation on the application classpath. -/
theorem closedWorldInterfaceImpls_nonempty :
    ∀ entry ∈ closedWorldInterfaceImpls, entry.2 ≠ [] := by
  decide

private def cwBytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat == b.toNat then cwBytesLt as bs
    else false

private theorem cwBytesLt_irrefl (xs : List UInt8) : cwBytesLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [cwBytesLt, ih]

private theorem cwBytesLt_trans {xs ys zs : List UInt8}
    (h1 : cwBytesLt xs ys = true) (h2 : cwBytesLt ys zs = true) :
    cwBytesLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => simp [cwBytesLt] at h1
    | cons b bs =>
      cases zs with
      | nil => simp [cwBytesLt] at h2
      | cons c cs => rfl
  | cons a as ih =>
    cases ys with
    | nil => simp [cwBytesLt] at h1
    | cons b bs =>
      cases zs with
      | nil => simp [cwBytesLt] at h2
      | cons c cs =>
        simp only [cwBytesLt] at h1 h2 ⊢
        by_cases hab : a.toNat < b.toNat
        · by_cases hbc : b.toNat < c.toNat
          · have hac : a.toNat < c.toNat := Nat.lt_trans hab hbc
            simp [hac]
          · simp only [hbc, ite_false] at h2
            split at h2
            · rename_i hbeq
              have hbcEq : b.toNat = c.toNat := by simpa using hbeq
              have hac : a.toNat < c.toNat := hbcEq ▸ hab
              simp [hac]
            · cases h2
        · simp only [hab, ite_false] at h1
          split at h1
          · rename_i haeq
            have habEq : a.toNat = b.toNat := by simpa using haeq
            by_cases hbc : b.toNat < c.toNat
            · have hac : a.toNat < c.toNat := habEq ▸ hbc
              simp [hac]
            · simp only [hbc, ite_false] at h2
              split at h2
              · rename_i hbeq
                have hbcEq : b.toNat = c.toNat := by simpa using hbeq
                have hacEq : a.toNat = c.toNat := habEq.trans hbcEq
                simp [hacEq, ih h1 h2]
              · cases h2
          · cases h1

private theorem cwBytesLt_ne {xs ys : List UInt8} (h : cwBytesLt xs ys = true) : xs ≠ ys := by
  intro heq
  subst heq
  rw [cwBytesLt_irrefl] at h
  cases h

private def cwStrictlySorted : List (List UInt8) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => cwBytesLt a b && cwStrictlySorted (b :: rest)

private theorem cwStrictlySorted_pairwise {xs : List (List UInt8)}
    (h : cwStrictlySorted xs = true) :
    xs.Pairwise (fun a b => cwBytesLt a b = true) := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact .cons (by simp) .nil
    | cons b bs =>
      simp only [cwStrictlySorted, Bool.and_eq_true] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · exact cwBytesLt_trans h.1 ((List.pairwise_cons.mp hpw).1 y hy')

private def cwSortedDisjoint : Nat → List (List UInt8) → List (List UInt8) → Bool
  | 0, [], _ => true
  | 0, _, [] => true
  | 0, _ :: _, _ :: _ => false
  | _ + 1, [], _ => true
  | _ + 1, _, [] => true
  | fuel + 1, a :: as, b :: bs =>
    if cwBytesLt a b then cwSortedDisjoint fuel as (b :: bs)
    else if cwBytesLt b a then cwSortedDisjoint fuel (a :: as) bs
    else false

private theorem cwSortedDisjoint_spec {fuel : Nat} {xs ys : List (List UInt8)}
    (hxs : xs.Pairwise (fun a b => cwBytesLt a b = true))
    (hys : ys.Pairwise (fun a b => cwBytesLt a b = true))
    (hdisj : cwSortedDisjoint fuel xs ys = true) :
    ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => intro _ hx; cases hx
    | cons a as =>
      cases ys with
      | nil => intro _ _ _ hy; cases hy
      | cons b bs => simp [cwSortedDisjoint] at hdisj
  | succ fuel ih =>
    cases xs with
    | nil => intro _ hx; cases hx
    | cons a as =>
      cases ys with
      | nil => intro _ _ _ hy; cases hy
      | cons b bs =>
        simp only [cwSortedDisjoint] at hdisj
        by_cases hab : cwBytesLt a b = true
        · simp only [hab, ite_true] at hdisj
          have hxs_t := (List.pairwise_cons.mp hxs).2
          have hsub := ih hxs_t hys hdisj
          intro x hx y hy
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact cwBytesLt_ne hab
            · exact cwBytesLt_ne (cwBytesLt_trans hab ((List.pairwise_cons.mp hys).1 y hy'))
          · exact hsub x hx' y hy
        · simp only [hab] at hdisj
          by_cases hba : cwBytesLt b a = true
          · simp only [hba, ite_true] at hdisj
            have hys_t := (List.pairwise_cons.mp hys).2
            have hsub := ih hxs hys_t hdisj
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact Ne.symm (cwBytesLt_ne hba)
              · exact Ne.symm (cwBytesLt_ne (cwBytesLt_trans hba ((List.pairwise_cons.mp hxs).1 x hx')))
            · exact hsub x hx y hy'
          · simp only [hba] at hdisj
            cases hdisj

private def cwStrBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private theorem cwNodup_of_split_sorted (fuel : Nat) (xs ys : List String)
    (hxs : cwStrictlySorted (xs.map cwStrBytes) = true)
    (hys : cwStrictlySorted (ys.map cwStrBytes) = true)
    (hdisj : cwSortedDisjoint fuel (xs.map cwStrBytes) (ys.map cwStrBytes) = true) :
    (xs ++ ys).Nodup := by
  have hpwX := cwStrictlySorted_pairwise hxs
  have hpwY := cwStrictlySorted_pairwise hys
  have hndX : (xs.map cwStrBytes).Nodup := hpwX.imp (fun h => cwBytesLt_ne h)
  have hndY : (ys.map cwStrBytes).Nodup := hpwY.imp (fun h => cwBytesLt_ne h)
  have hxy := cwSortedDisjoint_spec hpwX hpwY hdisj
  have hndMap : ((xs ++ ys).map cwStrBytes).Nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨hndX, hndY, hxy⟩
  exact (List.pairwise_map.mp hndMap).imp (fun h heq => h (congrArg cwStrBytes heq))

set_option maxRecDepth 2048 in
/-- No interface or abstract-class key is duplicated in `closedWorldInterfaceImpls`,
    ensuring `closedWorldImplsOf` maps every manifested type unambiguously. -/
theorem closedWorldInterfaceImpls_nodup_keys :
    (closedWorldInterfaceImpls.map Prod.fst).Nodup := by
  have hsplit : closedWorldInterfaceImpls.map Prod.fst =
      (closedWorldInterfaceImpls.take 8).map Prod.fst ++
      (closedWorldInterfaceImpls.drop 8).map Prod.fst := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit]
  exact cwNodup_of_split_sorted 120 _ _ rfl rfl rfl

end ComposeLife.DesktopApp.ClosedWorld
