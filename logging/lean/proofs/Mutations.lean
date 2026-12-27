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

import models.LoggingModel

namespace Logging.Mutations
open Logging.Model

/-- Non-vacuity witness: exercises `providesLoggerModel`, `withTagModel`, and both enabled and
filtered `logLazyModel` calls. -/
theorem logging_lifecycle_nonvacuous :
    let debugLogger := withTagModel (providesLoggerModel (some "true")) "Sim"
    let prodLogger := providesLoggerModel none
    let warnOnly : SystemLoggerModel :=
      { config := { minSeverity := .warn, writerCount := 1 }, tag := "Sim" }
    debugLogger.config.writerCount = 1 ∧
    debugLogger.tag = "Sim" ∧
    prodLogger.config.writerCount = 0 ∧
    (logLazyModel warnOnly .debug "Sim" "skip").lambdaEvaluated = false ∧
    (logLazyModel warnOnly .error "Sim" "boom").emitted = true := by
  decide +kernel

/-- Mutant 1: evaluating the message lambda eagerly even when filtered out violates
`logLazy_skips_lambda_when_below_minSeverity`. -/
def mutantLogAlwaysEvalLambda (logger : SystemLoggerModel) (sev : Severity) (tag msg : String) :
    LogDispatchResult :=
  if shouldLog logger.config.minSeverity sev then
    { emitted := true, lambdaEvaluated := true, severity := some sev, tag := some tag, message := some msg }
  else
    { emitted := false, lambdaEvaluated := true, severity := none, tag := none, message := none }

theorem mutantLogAlwaysEvalLambda_violates_lazy_skip :
    let warnOnly : SystemLoggerModel := { config := { minSeverity := .warn }, tag := "T" }
    (mutantLogAlwaysEvalLambda warnOnly .debug "T" "msg").lambdaEvaluated ≠ false := by
  decide +kernel

/-- Mutant 2: `providesLogger` returning `SingletonSystemLogger` even when `"debug"` is unset
violates `providesLogger_non_true_selects_noOp`. -/
def mutantProvidesLoggerAlwaysSingleton (_debugProp : Option String) : SystemLoggerModel :=
  singletonSystemLoggerModel

theorem mutantProvidesLoggerAlwaysSingleton_violates_noOp :
    mutantProvidesLoggerAlwaysSingleton none ≠ noOpLoggerModel := by
  decide +kernel

end Logging.Mutations
