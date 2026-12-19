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
import proofs.KotlinJvmEquiv.Common
import proofs.KotlinJvmEquiv.BasicStringData
import proofs.KotlinJvmEquiv.PrimitiveArgsData
import proofs.KotlinJvmEquiv.ParameterizedStringFactories
import proofs.KotlinJvmEquiv.ParameterizedStringResolve
import proofs.KotlinJvmEquiv.ParameterizedStringCompose

/-!
# Root JVM Bytecode Equivalence Audit for `:parameterized-string`

Aggregates all JVM bytecode formal verification theorems across the 10 lifted
`:parameterized-string` classes (94 methods, 1,086 JVM instructions):
- `ParameterizedString$BasicString` (15 methods)
- `ParameterizedStringArgument$ParameterizedStringArg` (13 methods)
- `ParameterizedStringArgument$StringArg` (11 methods)
- `ParameterizedStringArgument$IntArg` (11 methods)
- `ParameterizedStringArgument$FloatArg` (11 methods)
- `ParameterizedStringArgument$DoubleArg` (11 methods)
- `ParameterizedStringArgument$CharArg` (11 methods)
- `ParameterizedString_jbKt` (6 methods)
- `ParameterizedString_jbNonAndroidKt` (1 method)
- `ParameterizedString_desktopKt` (4 methods)

and verifies zero custom axioms and 100% lifted-program coverage via
`#audit_jvm_equiv_axioms`.
-/

#audit_jvm_equiv_axioms ParameterizedString.KotlinJvmVerification ParameterizedString.KotlinJvmBytecode
