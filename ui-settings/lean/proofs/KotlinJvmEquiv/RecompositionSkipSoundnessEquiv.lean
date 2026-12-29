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

import proofs.KotlinJvmEquiv.RecompositionSkipSoundnessBase

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-! ### Screen 11: `CellStatePreviewUiKt.CellStatePreviewUi` -/

theorem cellStatePreviewUi_recompositionSkip_sound
    (p0 p1 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      CellStatePreviewUiKt_CellStatePreviewUi_prog
      CellStatePreviewUiKt_CellStatePreviewUi_lambda_1_prog
      120 25
      "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt"
      "CellStatePreviewUi"
      rsSkipDescCellStatePreview
      rsSkipBsmCellStatePreview
      rsSkipFacCellStatePreview
      2 1 1 70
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

/-! ### Screens 12 & 13: `CellStatePruningPeriodUiKt` & `PatternCollectionsSynchronizationPeriodUiKt` -/

theorem cellStatePruningPeriodUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi"
      rsSkipDescPrefsOuter
      rsSkipBsmCellStatePruningPeriod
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

theorem cellStatePruningPeriodUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_9_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi"
      rsSkipDescPeriodInner
      rsSkipBsmCellStatePruningPeriod1
      rsSkipFacPeriodInner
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

theorem patternCollectionsSyncPeriodUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi"
      rsSkipDescPrefsOuter
      rsSkipBsmPatternSyncPeriod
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

theorem patternCollectionsSyncPeriodUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_9_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi"
      rsSkipDescPeriodInner
      rsSkipBsmPatternSyncPeriod1
      rsSkipFacPeriodInner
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

/-! ### Screens 14–20: All 7 Boolean Settings UIs (outer & inner stateless overloads) -/

theorem disableAGSLUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DisableAGSLUiKt_DisableAGSLUi_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi"
      rsSkipDescPrefsOuter
      rsSkipBsmDisableAGSL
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

theorem disableAGSLUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DisableAGSLUiKt_DisableAGSLUi_1_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi"
      rsSkipDescBoolInner
      rsSkipBsmDisableAGSL1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

theorem disableOpenGLUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DisableOpenGLUiKt_DisableOpenGLUi_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi"
      rsSkipDescPrefsOuter
      rsSkipBsmDisableOpenGL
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

theorem disableOpenGLUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DisableOpenGLUiKt_DisableOpenGLUi_1_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi"
      rsSkipDescBoolInner
      rsSkipBsmDisableOpenGL1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

theorem doNotKeepProcessUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi"
      rsSkipDescPrefsOuter
      rsSkipBsmDoNotKeepProcess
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

theorem doNotKeepProcessUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi"
      rsSkipDescBoolInner
      rsSkipBsmDoNotKeepProcess1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

theorem enableWindowShapeClippingUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi"
      rsSkipDescPrefsOuter
      rsSkipBsmEnableWindowShapeClipping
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

theorem enableWindowShapeClippingUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi"
      rsSkipDescBoolInner
      rsSkipBsmEnableWindowShapeClipping1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

theorem clipboardWatchingOnboardingCompletedUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi"
      rsSkipDescPrefsOuter
      rsSkipBsmClipboardOnboarding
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

theorem clipboardWatchingOnboardingCompletedUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi"
      rsSkipDescBoolInner
      rsSkipBsmClipboardOnboarding1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

theorem enableClipboardWatchingUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi"
      rsSkipDescPrefsOuter
      rsSkipBsmEnableClipboardWatching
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

theorem enableClipboardWatchingUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi"
      rsSkipDescBoolInner
      rsSkipBsmEnableClipboardWatching1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

theorem synchronizePatternCollectionsOnMeteredNetworkUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi"
      rsSkipDescPrefsOuter
      rsSkipBsmSyncMeteredNetwork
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

theorem synchronizePatternCollectionsOnMeteredNetworkUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RsTwoSidedSkipSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi"
      rsSkipDescBoolInner
      rsSkipBsmSyncMeteredNetwork1
      rsSkipFacBoolInner
      3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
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

/-! ### Master Theorem: All 20 Settings UI Files (33 Entry Points + 33 `updateScope` Lambdas) -/

/-- Master Two-Sided Recomposition Skipping Soundness theorem across all **20** settings UI files
    (**33** composable entry points + **33** `updateScope` callbacks = **66** real lifted JVM
    bytecode programs; **133** per-parameter non-skipping dirty-slot checks) in `:ui-settings`. -/
theorem uiSettings_allScreens_twoSidedRecompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (b : Bool) (returnNullScope : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    -- 1. SettingUi
    RsTwoSidedSkipSpec2
      SettingUiKt_SettingUi_prog SettingUiKt_SettingUi_lambda_1_prog 460 45
      "com/alexvanyo/composelife/ui/settings/SettingUiKt" "SettingUi"
      rsSkipDescSettingUi rsSkipBsmSettingUi rsSkipFacSettingUi 19 2 18 394
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4),
       .ext (.arg p5), .ext (.arg p6), .ext (.arg p7), .ext (.arg p8), .ext (.arg p9),
       .ext (.arg p10), .ext (.arg p11), .ext (.arg p12), .ext (.arg p13), .ext (.arg p14),
       .ext (.arg p15), .ext (.arg p16), .ext (.arg p17), .ext (.arg p18)]
      returnNullScope objs extraStatics ∧
    -- 2. FullscreenSettingsPane
    RsTwoSidedSkipSpec
      FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
      FullscreenSettingsPaneKt_FullscreenSettingsPane_lambda_2_prog 220 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt"
      "FullscreenSettingsPane" rsSkipDescFullscreenPane rsSkipBsmFullscreenPane
      rsSkipFacFullscreenPane 6 16 5 154
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope objs extraStatics ∧
    -- 3. FullscreenSettingsDetailPane
    RsTwoSidedSkipSpec
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_prog
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_lambda_1_prog 200 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt"
      "FullscreenSettingsDetailPane" rsSkipDescFullscreenDetailPane rsSkipBsmFullscreenDetailPane
      rsSkipFacFullscreenDetailPane 5 4 4 145
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4)]
      returnNullScope objs extraStatics ∧
    -- 4. FullscreenSettingsListPane
    RsTwoSidedSkipSpec
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_lambda_0_prog 160 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt"
      "FullscreenSettingsListPane" rsSkipDescFullscreenListPane rsSkipBsmFullscreenListPane
      rsSkipFacFullscreenListPane 4 8 3 112
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope objs extraStatics ∧
    -- 5. InlineSettingsPane
    RsTwoSidedSkipSpec
      InlineSettingsPaneKt_InlineSettingsPane_prog
      InlineSettingsPaneKt_InlineSettingsPane_lambda_1_prog 200 30
      "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt"
      "InlineSettingsPane" rsSkipDescInlineSettingsPane rsSkipBsmInlineSettingsPane
      rsSkipFacInlineSettingsPane 6 4 5 141
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope objs extraStatics ∧
    -- 6. QuickAccessSettingHeader
    RsTwoSidedSkipSpec
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_1_prog 160 30
      "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt"
      "QuickAccessSettingHeader" rsSkipDescQuickAccessHeader rsSkipBsmQuickAccessHeader
      rsSkipFacQuickAccessHeader 4 4 3 113
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope objs extraStatics ∧
    -- 7. AlgorithmImplementationUi (outer & inner)
    RsTwoSidedSkipSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi" rsSkipDescPrefsOuter rsSkipBsmAlgorithmImpl
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog 160 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi" rsSkipDescAlgorithmImplInner rsSkipBsmAlgorithmImpl1
      rsSkipFacAlgorithmImplInner 3 4 2 103
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 8. DarkThemeConfigUi (outer & inner)
    RsTwoSidedSkipSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi" rsSkipDescPrefsOuter rsSkipBsmDarkTheme
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog 160 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi" rsSkipDescDarkThemeInner rsSkipBsmDarkTheme1
      rsSkipFacDarkThemeInner 3 4 2 103
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 9. CellShapeConfigUi (outer & inner)
    RsTwoSidedSkipSpec
      CellShapeConfigUiKt_CellShapeConfigUi_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_0_prog 140 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi" rsSkipDescPrefsOuter rsSkipBsmCellShape
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      CellShapeConfigUiKt_CellShapeConfigUi_1_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_2_prog 130 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi" rsSkipDescCellShapeInner rsSkipBsmCellShape1
      rsSkipFacCellShapeInner 2 2 1 78
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope objs extraStatics ∧
    -- 10. PatternCollectionsUi (outer & inner)
    RsTwoSidedSkipSpec
      PatternCollectionsUiKt_PatternCollectionsUi_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_3_prog 170 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi" rsSkipDescPatternCollectionsOuter rsSkipBsmPatternCollections
      rsSkipFacPatternCollectionsOuter 4 1 3 120
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      PatternCollectionsUiKt_PatternCollectionsUi_1_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_5_prog 230 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi" rsSkipDescPatternCollectionsInner rsSkipBsmPatternCollections1
      rsSkipFacPatternCollectionsInner 6 8 5 170
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope objs extraStatics ∧
    -- 11. CellStatePreviewUi
    RsTwoSidedSkipSpec
      CellStatePreviewUiKt_CellStatePreviewUi_prog
      CellStatePreviewUiKt_CellStatePreviewUi_lambda_1_prog 120 25
      "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt"
      "CellStatePreviewUi" rsSkipDescCellStatePreview rsSkipBsmCellStatePreview
      rsSkipFacCellStatePreview 2 1 1 70
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope objs extraStatics ∧
    -- 12. CellStatePruningPeriodUi (outer & inner)
    RsTwoSidedSkipSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi" rsSkipDescPrefsOuter rsSkipBsmCellStatePruningPeriod
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_9_prog 160 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi" rsSkipDescPeriodInner rsSkipBsmCellStatePruningPeriod1
      rsSkipFacPeriodInner 3 4 2 103
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 13. PatternCollectionsSynchronizationPeriodUi (outer & inner)
    RsTwoSidedSkipSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi" rsSkipDescPrefsOuter rsSkipBsmPatternSyncPeriod
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_9_prog 160 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi" rsSkipDescPeriodInner rsSkipBsmPatternSyncPeriod1
      rsSkipFacPeriodInner 3 4 2 103
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 14. DisableAGSLUi (outer & inner)
    RsTwoSidedSkipSpec
      DisableAGSLUiKt_DisableAGSLUi_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi" rsSkipDescPrefsOuter rsSkipBsmDisableAGSL
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      DisableAGSLUiKt_DisableAGSLUi_1_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi" rsSkipDescBoolInner rsSkipBsmDisableAGSL1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 15. DisableOpenGLUi (outer & inner)
    RsTwoSidedSkipSpec
      DisableOpenGLUiKt_DisableOpenGLUi_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi" rsSkipDescPrefsOuter rsSkipBsmDisableOpenGL
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      DisableOpenGLUiKt_DisableOpenGLUi_1_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi" rsSkipDescBoolInner rsSkipBsmDisableOpenGL1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 16. DoNotKeepProcessUi (outer & inner)
    RsTwoSidedSkipSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi" rsSkipDescPrefsOuter rsSkipBsmDoNotKeepProcess
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi" rsSkipDescBoolInner rsSkipBsmDoNotKeepProcess1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 17. EnableWindowShapeClippingUi (outer & inner)
    RsTwoSidedSkipSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi" rsSkipDescPrefsOuter rsSkipBsmEnableWindowShapeClipping
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi" rsSkipDescBoolInner rsSkipBsmEnableWindowShapeClipping1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 18. ClipboardWatchingOnboardingCompletedUi (outer & inner)
    RsTwoSidedSkipSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi" rsSkipDescPrefsOuter rsSkipBsmClipboardOnboarding
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi" rsSkipDescBoolInner rsSkipBsmClipboardOnboarding1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 19. EnableClipboardWatchingUi (outer & inner)
    RsTwoSidedSkipSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi" rsSkipDescPrefsOuter rsSkipBsmEnableClipboardWatching
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi" rsSkipDescBoolInner rsSkipBsmEnableClipboardWatching1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    -- 20. SynchronizePatternCollectionsOnMeteredNetworkUi (outer & inner)
    RsTwoSidedSkipSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi" rsSkipDescPrefsOuter rsSkipBsmSyncMeteredNetwork
      rsSkipFacPrefsOuter 3 1 2 87
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics ∧
    RsTwoSidedSkipSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi" rsSkipDescBoolInner rsSkipBsmSyncMeteredNetwork1
      rsSkipFacBoolInner 3 4 2 92
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope objs extraStatics :=
  ⟨settingUi_recompositionSkip_sound p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 returnNullScope objs extraStatics,
   fullscreenSettingsPane_recompositionSkip_sound p0 p1 p2 p3 p4 p5 returnNullScope objs extraStatics,
   fullscreenSettingsDetailPane_recompositionSkip_sound p0 p1 p2 p3 p4 returnNullScope objs extraStatics,
   fullscreenSettingsListPane_recompositionSkip_sound p0 p1 p2 p3 returnNullScope objs extraStatics,
   inlineSettingsPane_recompositionSkip_sound p0 p1 p2 p3 p4 p5 returnNullScope objs extraStatics,
   quickAccessSettingHeader_recompositionSkip_sound b p1 p2 p3 returnNullScope objs extraStatics,
   algorithmImplementationUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   algorithmImplementationUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   darkThemeConfigUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   darkThemeConfigUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   cellShapeConfigUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   cellShapeConfigUi_inner_recompositionSkip_sound p0 p1 returnNullScope objs extraStatics,
   patternCollectionsUi_recompositionSkip_sound p0 p1 p2 p3 returnNullScope objs extraStatics,
   patternCollectionsUi_inner_recompositionSkip_sound p0 p1 p2 p3 p4 p5 returnNullScope objs extraStatics,
   cellStatePreviewUi_recompositionSkip_sound p0 p1 returnNullScope objs extraStatics,
   cellStatePruningPeriodUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   cellStatePruningPeriodUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   patternCollectionsSyncPeriodUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   patternCollectionsSyncPeriodUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   disableAGSLUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   disableAGSLUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics,
   disableOpenGLUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   disableOpenGLUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics,
   doNotKeepProcessUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   doNotKeepProcessUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics,
   enableWindowShapeClippingUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   enableWindowShapeClippingUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics,
   clipboardWatchingOnboardingCompletedUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   clipboardWatchingOnboardingCompletedUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics,
   enableClipboardWatchingUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   enableClipboardWatchingUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics,
   synchronizePatternCollectionsOnMeteredNetworkUi_recompositionSkip_sound p0 p1 p2 returnNullScope objs extraStatics,
   synchronizePatternCollectionsOnMeteredNetworkUi_inner_recompositionSkip_sound b p1 p2 returnNullScope objs extraStatics⟩

end UiSettings.KotlinJvmVerification
