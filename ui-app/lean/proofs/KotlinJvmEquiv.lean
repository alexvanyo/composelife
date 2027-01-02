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

import Jvm.Audit
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.InfoItemUi
import proofs.KotlinJvmEquiv.InfoItemLifecycleUi
import proofs.KotlinJvmEquiv.ActionCardNavigationBarBaseUi
import proofs.KotlinJvmEquiv.ActionCardNavigationBarUi
import proofs.KotlinJvmEquiv.ActionCardNavigationBarLifecycleUi
import proofs.KotlinJvmEquiv.InlineActionCardNavigation
import proofs.KotlinJvmEquiv.ComposeLifeNavigationData
import proofs.KotlinJvmEquiv.SpeedBijectionsAndEnums
import proofs.KotlinJvmEquiv.AppStateAndNavController
import proofs.KotlinJvmEquiv.ComposeLifeUiNavigationEquiv
import proofs.KotlinJvmEquiv.InteractiveUniverseEquiv
import proofs.KotlinJvmEquiv.ActionCardStateEquiv
import proofs.KotlinJvmEquiv.SettingsAndPreferencesWiringEquiv
import proofs.KotlinJvmEquiv.CellUniversePaneEquiv
import proofs.KotlinJvmEquiv.ComposeLifeAppEntryEquiv
import proofs.KotlinJvmEquiv.AppStrings
import proofs.KotlinJvmEquiv.AppHelpersAndInfoItem
import proofs.KotlinJvmEquiv.OverlayAndMeasurePolicies
import proofs.KotlinJvmEquiv.OverlayAndActionCardLayoutBounds
import proofs.KotlinJvmEquiv.LayoutContainmentTheorems
import proofs.KotlinJvmEquiv.CellUniverseTransformFlow
import proofs.KotlinJvmEquiv.DeserializationAndInfoCard
import proofs.KotlinJvmEquiv.Wave9ACallablesClipboardAndBehavioralEquiv
import proofs.KotlinJvmEquiv.Wave9BClipboardParserAndProgressIndicatorEquiv
import proofs.KotlinJvmEquiv.Wave9CInteractiveCellUniverseStateEquiv
import proofs.KotlinJvmEquiv.Wave9CGameOfLifeProgressIndicatorEquiv
import proofs.KotlinJvmEquiv.Wave9EMetroFactoriesPart1Equiv
import proofs.KotlinJvmEquiv.Wave9EMetroFactoriesPart2Equiv
import proofs.KotlinJvmEquiv.Wave9EAppGeneratedCallablesEquiv
import proofs.KotlinJvmEquiv.Wave9EActionGeneratedCallablesEquiv
import proofs.KotlinJvmEquiv.Wave9FInteractiveAndActionCardEquiv
import proofs.KotlinJvmEquiv.Wave9FClipboardPreviewAndEditPaneEquiv
import proofs.KotlinJvmEquiv.Wave9FInlineSpeedPaneEquiv
import proofs.KotlinJvmEquiv.Wave9FActionControlRowEquiv
import proofs.KotlinJvmEquiv.Wave9FActionControlRowSingletonsEquiv
import proofs.KotlinJvmEquiv.Wave9FClipboardWatchingSectionEquiv
import proofs.KotlinJvmEquiv.Wave9FInlineEditPaneCtxStateEquiv
import proofs.KotlinJvmEquiv.Wave9FInlineEditPaneCtxEnabledEquiv
import proofs.KotlinJvmEquiv.ThemeContrastAndRolesEquiv

set_option maxRecDepth 2048 in
#audit_jvm_equiv_axioms UiApp.KotlinJvmVerification UiApp.KotlinJvmBytecode
