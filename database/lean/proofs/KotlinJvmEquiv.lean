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
import proofs.KotlinJvmEquiv.IdsAndAdapters
import proofs.KotlinJvmEquiv.QueriesWrappers
import proofs.KotlinJvmEquiv.CellStateQueries
import proofs.KotlinJvmEquiv.PatternCollectionQueries
import proofs.KotlinJvmEquiv.EntitiesEquiv
import proofs.KotlinJvmEquiv.DriverAndLifecycleEquiv
import proofs.KotlinJvmEquiv.MetroFactoriesEquiv
import proofs.KotlinJvmEquiv.BindingsAndHintsEquiv

/-!
# Root JVM Bytecode Equivalence Audit for `:database`

Aggregates all JVM bytecode formal verification theorems across all 75 lifted
`:database` classes (389 methods) and verifies zero custom axioms and 100%
lifted-program coverage via `#audit_jvm_equiv_axioms`.
-/

#audit_jvm_equiv_axioms Database.KotlinJvmVerification Database.KotlinJvmBytecode
