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
import proofs.LoggingModelProofs

namespace Logging
open Logging.Model

theorem shouldLog_refl (sev : Severity) :
    shouldLog sev sev = true :=
  shouldLog_refl_Impl sev

theorem shouldLog_trans (a b c : Severity)
    (hab : shouldLog a b = true) (hbc : shouldLog b c = true) :
    shouldLog a c = true :=
  shouldLog_trans_Impl a b c hab hbc

theorem shouldLog_verbose_always (sev : Severity) :
    shouldLog .verbose sev = true :=
  shouldLog_verbose_always_Impl sev

theorem shouldLog_assert_only_assert (sev : Severity) :
    shouldLog .assert sev = true ↔ sev = .assert :=
  shouldLog_assert_only_assert_Impl sev

theorem withTag_preserves_config (logger : SystemLoggerModel) (newTag : String) :
    (withTagModel logger newTag).config = logger.config ∧
    (withTagModel logger newTag).tag = newTag :=
  withTag_preserves_config_Impl logger newTag

theorem logLazy_skips_lambda_when_below_minSeverity
    (logger : SystemLoggerModel) (sev : Severity) (tag msg : String)
    (hSkip : shouldLog logger.config.minSeverity sev = false) :
    let res := logLazyModel logger sev tag msg
    res.emitted = false ∧ res.lambdaEvaluated = false :=
  logLazy_skips_lambda_when_below_minSeverity_Impl logger sev tag msg hSkip

theorem logLazy_evaluates_lambda_when_enabled
    (logger : SystemLoggerModel) (sev : Severity) (tag msg : String)
    (hLog : shouldLog logger.config.minSeverity sev = true) :
    let res := logLazyModel logger sev tag msg
    res.emitted = true ∧
    res.lambdaEvaluated = true ∧
    res.severity = some sev ∧
    res.tag = some tag ∧
    res.message = some msg :=
  logLazy_evaluates_lambda_when_enabled_Impl logger sev tag msg hLog

theorem logEager_matches_shouldLog
    (logger : SystemLoggerModel) (sev : Severity) (tag msg : String) :
    (logEagerModel logger sev tag msg).emitted = shouldLog logger.config.minSeverity sev :=
  logEager_matches_shouldLog_Impl logger sev tag msg

theorem providesLogger_debug_true_selects_singleton :
    providesLoggerModel (some "true") = singletonSystemLoggerModel :=
  providesLogger_debug_true_selects_singleton_Impl

theorem providesLogger_non_true_selects_noOp (prop : Option String)
    (hNe : prop ≠ some "true") :
    providesLoggerModel prop = noOpLoggerModel :=
  providesLogger_non_true_selects_noOp_Impl prop hNe

theorem noOpLogger_has_zero_writers :
    noOpLoggerModel.config.writerCount = 0 ∧
    singletonSystemLoggerModel.config.writerCount = 1 :=
  noOpLogger_has_zero_writers_Impl

end Logging
