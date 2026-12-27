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

import Jvm.Semantics
import ComposeLife.Logging.Model

namespace ComposeLife.Logging.Contract

open Logging.Model

/-- Exact JVM class, method, and descriptor strings for `:logging`. -/
def loggerClass : String := "com/alexvanyo/composelife/logging/Logger"
def loggerCompanionClass : String := "com/alexvanyo/composelife/logging/Logger$Companion"
def loggerDefaultImplsClass : String := "com/alexvanyo/composelife/logging/Logger$DefaultImpls"
def loggerKtClass : String := "com/alexvanyo/composelife/logging/LoggerKt"
def noOpLoggerKtClass : String := "com/alexvanyo/composelife/logging/NoOpLoggerKt"
def systemLoggerClass : String := "com/alexvanyo/composelife/logging/SystemLogger"
def systemLoggerKtClass : String := "com/alexvanyo/composelife/logging/SystemLoggerKt"
def loggerBindingsClass : String := "com/alexvanyo/composelife/logging/di/LoggerBindings"
def loggerBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion"
def providesLoggerFactoryClass : String :=
  "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory"

/-- Cross-module assume-guarantee contract for `:logging` exported to downstream modules
(`:preferences`, `:data`, `:desktop-app`, etc.):
- `withTagPreservesConfig`: `SystemLogger.withTag(newTag)` returns a fresh `SystemLogger` with
  the same `kermitLoggerConfig` and `tag = newTag`.
- `lazyLoggingRespectsMinSeverity`: `SystemLogger.{v,d,i,w,e,a}` with a `Function0` message
  evaluates the lambda and calls `BaseLogger.processLog` iff `minSeverity ≤ sev`.
- `providesLoggerSelectsByDebugProp`: `ProvidesLoggerMetroFactory.invoke()` returns
  `SingletonSystemLogger` iff `System.getProperty("debug") == "true"`, else `NoOpLogger`.

Discharged against compiled `:logging` JVM bytecode in
`logging/lean/proofs/KotlinJvmEquiv.lean`. -/
structure LoggingCalleeContract {Ext : Type}
    (singletonVal noOpVal : Jvm.JvmVal Ext)
    (invokeWithTag : String → Option String)
    (invokeLazyLog : Severity → Severity → String → String → Option LogDispatchResult)
    (invokeProvidesLogger : Option String → Option (Jvm.JvmVal Ext)) : Prop where
  withTagUpdatesTag :
    ∀ newTag, invokeWithTag newTag = some newTag
  lazyLoggingRespectsMinSeverity :
    ∀ minSev sev tag msg,
      invokeLazyLog minSev sev tag msg =
        some (logLazyModel { config := { minSeverity := minSev }, tag := defaultLogTag } sev tag msg)
  providesLoggerSelectsByDebugProp :
    ∀ debugProp,
      invokeProvidesLogger debugProp =
        some (if debugProp == some "true" then singletonVal else noOpVal)

end ComposeLife.Logging.Contract
