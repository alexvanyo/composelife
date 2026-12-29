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
import proofs.KotlinJvmEquiv.ComposeUnitIntEquiv
import proofs.KotlinJvmEquiv.ComposeDpEquiv
import proofs.KotlinJvmEquiv.ComposeGeomAndMathEquiv
import proofs.KotlinJvmEquiv.KotlinStdlibEquiv
import proofs.KotlinJvmEquiv.ComposeUiRuntimeEquiv
import proofs.KotlinJvmEquiv.ComposeIntRectEquiv
import proofs.KotlinJvmEquiv.ComposeRectEquiv
import proofs.KotlinJvmEquiv.CoroutineAbiEquiv
import proofs.KotlinJvmEquiv.ComposeColorEquiv
import proofs.KotlinJvmEquiv.ComposeConstraintsAndUnitsEquiv
import proofs.KotlinJvmEquiv.ComposeOffsetVelocityColorCompanionEquiv
import proofs.KotlinJvmEquiv.KotlinMathLazyResultStateMutexEquiv
import proofs.KotlinJvmEquiv.KotlinUnsignedAndComparisonsEquiv
import proofs.KotlinJvmEquiv.ComposeLayoutMeasureAndModifiersEquiv
import proofs.KotlinJvmEquiv.ComposeLayoutUniversalBoundsEquiv
import proofs.KotlinJvmEquiv.ScDrfLazyAndMutexImplEquiv
import proofs.KotlinJvmEquiv.ScDrfComposeSnapshotsEquiv
import proofs.KotlinJvmEquiv.MetroRuntimeScDrfEquiv
import proofs.KotlinJvmEquiv.ComposeSizeKtAndRangesEquiv
import proofs.KotlinJvmEquiv.Material3TokensEquiv
import proofs.KotlinJvmEquiv.Material3ColorSchemeEquiv
import proofs.KotlinJvmEquiv.Material3UiComponentsEquiv
import proofs.KotlinJvmEquiv.Material3SurfaceEquiv
import proofs.KotlinJvmEquiv.Material3CardEquiv
import proofs.KotlinJvmEquiv.Material3CardWrappersEquiv
import proofs.KotlinJvmEquiv.Material3TextEquiv
import proofs.KotlinJvmEquiv.Material3EndToEndEquiv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
#audit_jvm_equiv_axioms ExternalDeps.KotlinJvmVerification ExternalDeps.KotlinJvmBytecode
