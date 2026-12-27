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

namespace Logging
open Logging.Model

theorem shouldLog_refl_Impl (sev : Severity) :
    shouldLog sev sev = true := by
  cases sev <;> decide +kernel

theorem shouldLog_trans_Impl (a b c : Severity)
    (hab : shouldLog a b = true) (hbc : shouldLog b c = true) :
    shouldLog a c = true := by
  simp only [shouldLog, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem shouldLog_verbose_always_Impl (sev : Severity) :
    shouldLog .verbose sev = true := by
  cases sev <;> decide +kernel

theorem shouldLog_assert_only_assert_Impl (sev : Severity) :
    shouldLog .assert sev = true ↔ sev = .assert := by
  cases sev <;> decide +kernel

theorem withTag_preserves_config_Impl (logger : SystemLoggerModel) (newTag : String) :
    (withTagModel logger newTag).config = logger.config ∧
    (withTagModel logger newTag).tag = newTag :=
  ⟨rfl, rfl⟩

theorem logLazy_skips_lambda_when_below_minSeverity_Impl
    (logger : SystemLoggerModel) (sev : Severity) (tag msg : String)
    (hSkip : shouldLog logger.config.minSeverity sev = false) :
    let res := logLazyModel logger sev tag msg
    res.emitted = false ∧ res.lambdaEvaluated = false := by
  simp [logLazyModel, hSkip]

theorem logLazy_evaluates_lambda_when_enabled_Impl
    (logger : SystemLoggerModel) (sev : Severity) (tag msg : String)
    (hLog : shouldLog logger.config.minSeverity sev = true) :
    let res := logLazyModel logger sev tag msg
    res.emitted = true ∧
    res.lambdaEvaluated = true ∧
    res.severity = some sev ∧
    res.tag = some tag ∧
    res.message = some msg := by
  simp [logLazyModel, hLog]

theorem logEager_matches_shouldLog_Impl
    (logger : SystemLoggerModel) (sev : Severity) (tag msg : String) :
    (logEagerModel logger sev tag msg).emitted = shouldLog logger.config.minSeverity sev := by
  unfold logEagerModel
  cases shouldLog logger.config.minSeverity sev <;> rfl

theorem providesLogger_debug_true_selects_singleton_Impl :
    providesLoggerModel (some "true") = singletonSystemLoggerModel := rfl

theorem providesLogger_non_true_selects_noOp_Impl (prop : Option String)
    (hNe : prop ≠ some "true") :
    providesLoggerModel prop = noOpLoggerModel := by
  unfold providesLoggerModel
  have hbeq : (prop == some "true") = false := by
    cases h : (prop == some "true")
    · rfl
    · exact False.elim (hNe (eq_of_beq h))
  simp [hbeq]

theorem noOpLogger_has_zero_writers_Impl :
    noOpLoggerModel.config.writerCount = 0 ∧
    singletonSystemLoggerModel.config.writerCount = 1 :=
  ⟨rfl, rfl⟩

end Logging
