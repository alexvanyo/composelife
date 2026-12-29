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
  ("com/alexvanyo/composelife/model/CellCursorIterator", [
    "com/alexvanyo/composelife/model/AllCellsIterator",
    "com/alexvanyo/composelife/model/WindowCellsIterator",
  ]),
  ("com/alexvanyo/composelife/model/CellState", [
    "com/alexvanyo/composelife/model/CellStateImpl",
    "com/alexvanyo/composelife/model/FlatHashLifeCellState",
    "com/alexvanyo/composelife/model/HashLifeCellState",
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
  ("com/alexvanyo/composelife/preferences/PreferencesDataStore", [
    "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore",
  ]),
  ("com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", [
    "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl",
  ]),
  ("com/alexvanyo/composelife/scopes/ApplicationGraphArguments", [
    "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$applicationGraph$1$1",
  ]),
  ("com/alexvanyo/composelife/sessionvalue/SessionValueHolder", [
    "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder",
    "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl",
  ]),
  ("com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1",
  ]),
  ("com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState", [
    "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1",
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
]

/-- Look up the closed-world concrete implementation list declared for interface `iface`. -/
def closedWorldImplsOf (iface : String) : Option (List String) :=
  (closedWorldInterfaceImpls.find? (fun p => p.1 == iface)).map Prod.snd

/-- Explicit closed-world runtime hypothesis for a running application instance:
    1. Every runtime receiver implementing any manifested interface `iface` has concrete JVM
       class `cls` inside `closedWorldImplsOf iface` (guarded at build/test time by
       `JvmClosedWorldInterfaceAuditor` over `:desktop-app`'s final runtime classpath).
    2. Every manifested concrete implementation satisfies its verified Lean contract `satisfies`. -/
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

end ComposeLife.DesktopApp.ClosedWorld
