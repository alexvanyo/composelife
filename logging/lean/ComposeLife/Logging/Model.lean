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

namespace Logging.Model

/-- Kermit log severity levels in ascending ordinal order (`0..5`). -/
inductive Severity where
  | verbose
  | debug
  | info
  | warn
  | error
  | assert
  deriving DecidableEq, Repr, Inhabited

/-- Enum ordinal of a `Severity` matching `co.touchlab.kermit.Severity`. -/
def Severity.ordinal : Severity → Nat
  | .verbose => 0
  | .debug => 1
  | .info => 2
  | .warn => 3
  | .error => 4
  | .assert => 5

/-- Whether a log event at `sev` passes a logger configured with `minSev`. -/
def shouldLog (minSev sev : Severity) : Bool :=
  decide (minSev.ordinal ≤ sev.ordinal)

/-- Abstract model of a Kermit `LoggerConfig` (`StaticConfig`). -/
structure LoggerConfigModel where
  minSeverity : Severity := .verbose
  writerCount : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- Default tag for `SystemLogger` (`"ComposeLife"`). -/
def defaultLogTag : String := "ComposeLife"

/-- Abstract model of `SystemLogger`. -/
structure SystemLoggerModel where
  config : LoggerConfigModel
  tag : String
  deriving DecidableEq, Repr, Inhabited

/-- Model of `SingletonSystemLogger = SystemLogger()` (1 platform writer, `Verbose`, `"ComposeLife"`). -/
def singletonSystemLoggerModel : SystemLoggerModel :=
  { config := { minSeverity := .verbose, writerCount := 1 }, tag := defaultLogTag }

/-- Model of `NoOpLogger = SystemLogger(StaticConfig(logWriterList = emptyList()))`. -/
def noOpLoggerModel : SystemLoggerModel :=
  { config := { minSeverity := .verbose, writerCount := 0 }, tag := defaultLogTag }

/-- Model of `SystemLogger.withTag(newTag)`. -/
def withTagModel (logger : SystemLoggerModel) (newTag : String) : SystemLoggerModel :=
  { config := logger.config, tag := newTag }

/-- Recorded log dispatch outcome for a single logging call. -/
structure LogDispatchResult where
  emitted : Bool
  lambdaEvaluated : Bool
  severity : Option Severity
  tag : Option String
  message : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Model of `SystemLogger.{v,d,i,w,e,a}(throwable, tag, message: () -> String)`.
The message lambda is evaluated lazily if and only if `shouldLog logger.config.minSeverity sev`. -/
def logLazyModel (logger : SystemLoggerModel) (sev : Severity) (tag msg : String) :
    LogDispatchResult :=
  if shouldLog logger.config.minSeverity sev then
    { emitted := true, lambdaEvaluated := true, severity := some sev, tag := some tag, message := some msg }
  else
    { emitted := false, lambdaEvaluated := false, severity := none, tag := none, message := none }

/-- Model of `SystemLogger.{v,d,i,w,e,a}(messageString, throwable, tag)`. -/
def logEagerModel (logger : SystemLoggerModel) (sev : Severity) (tag msg : String) :
    LogDispatchResult :=
  if shouldLog logger.config.minSeverity sev then
    { emitted := true, lambdaEvaluated := false, severity := some sev, tag := some tag, message := some msg }
  else
    { emitted := false, lambdaEvaluated := false, severity := none, tag := none, message := none }

/-- Model of `LoggerBindings.Companion.providesLogger()` on desktop JVM:
selects `SingletonSystemLogger` iff `System.getProperty("debug") == "true"`, else `NoOpLogger`. -/
def providesLoggerModel (debugProp : Option String) : SystemLoggerModel :=
  if debugProp == some "true" then singletonSystemLoggerModel else noOpLoggerModel

end Logging.Model
