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
import proofs.KotlinJvmEquiv.BitComputation
import proofs.KotlinJvmEquiv.HashLifeComputation
import proofs.KotlinJvmEquiv.GameOfLifeStep
import proofs.KotlinJvmEquiv.MacroCellCoordinates
import proofs.KotlinJvmEquiv.CellWindow
import proofs.KotlinJvmEquiv.DeserializationResult
import proofs.KotlinJvmEquiv.CellState
import proofs.KotlinJvmEquiv.HashLifeCache
import proofs.KotlinJvmEquiv.SerializerBridge
import proofs.KotlinJvmEquiv.FlatHashLifeBridge
import proofs.KotlinJvmEquiv.FlatHashLifeIterators
import proofs.KotlinJvmEquiv.FlatHashLifePastBounds
import proofs.KotlinJvmEquiv.HashLifeBridge
import proofs.KotlinJvmEquiv.HashLifeBridgeInductive
import proofs.KotlinJvmEquiv.NaiveAlgorithm
import proofs.KotlinJvmEquiv.AlgorithmContracts
import proofs.KotlinJvmEquiv.LifeAndPlaintextResults
import proofs.KotlinJvmEquiv.RleAndMacrocellResults
import proofs.KotlinJvmEquiv.DeserializationResultData
import proofs.KotlinJvmEquiv.MacroCellAndFrames
import proofs.KotlinJvmEquiv.CellStateIteratorsAndAlgs
import proofs.KotlinJvmEquiv.FlatHashLifeArenaFields
import proofs.KotlinJvmEquiv.FlatHashLifeArenaOps
import proofs.KotlinJvmEquiv.TemporalGameOfLifeStateCore
import proofs.KotlinJvmEquiv.TemporalGameOfLifeStateImpl
import proofs.KotlinJvmEquiv.TemporalCoroutineCancellation
import proofs.KotlinJvmEquiv.CellStateParserKtEquiv
import proofs.KotlinJvmEquiv.AlgorithmMetroFactories
import proofs.KotlinJvmEquiv.RemainingAlgorithmFactories
import proofs.KotlinJvmEquiv.HashLifeCachesExtra
import proofs.KotlinJvmEquiv.ConfigurableAlgorithm
import proofs.KotlinJvmEquiv.FlatLeanHashLifeAlgorithmEquiv
import proofs.KotlinJvmEquiv.HashLifeAlgorithmEquiv
import proofs.KotlinJvmEquiv.LeanHashLifeAlgorithmEquiv
import proofs.KotlinJvmEquiv.AlgorithmBridgeHelpers
import proofs.KotlinJvmEquiv.HashLifeStepBytecodeSoundness
import proofs.KotlinJvmEquiv.LeanHashLifeStepBytecodeSoundness
import proofs.KotlinJvmEquiv.AlgorithmSwitchingEquiv

#audit_jvm_equiv_axioms Algorithm.KotlinJvmVerification Algorithm.KotlinJvmBytecode
