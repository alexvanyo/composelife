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

import models.TracingModel

namespace Tracing.Mutations
open Tracing.Model

/-- Non-vacuity witness: exercises default driver creation, enabled/disabled tracing sections,
and exception recording with guaranteed resource closure. -/
theorem tracing_lifecycle_nonvacuous :
    let drv := createTraceDriverDefaultModel "/custom" "/tmp" 7 true true
    let normal := traceModel true false "step"
    let failed := traceCoroutineModel true true true "tick"
    drv.directory = .tmpDir "/tmp" ∧
    drv.sequenceId = 1 ∧
    drv.context = .ioDispatcher ∧
    normal.sectionOpened = true ∧
    normal.closeableClosed = true ∧
    normal.exceptionRecorded = none ∧
    failed.contextPropagated = true ∧
    failed.closeableClosed = true ∧
    failed.exceptionRecorded = some "tick.exception" := by
  decide +kernel

/-- Mutant 1: forgetting to close the `AutoCloseable` when `block` throws violates
`trace_always_resourceSafe`. -/
def mutantTraceLeakOnThrow (catEnabled blockThrows : Bool) (name : String) : TraceSectionResult :=
  { sectionOpened := catEnabled
    metadataDispatched := catEnabled
    contextPropagated := false
    closeableClosed := !blockThrows
    exceptionRecorded := if blockThrows then some (name ++ ".exception") else none }

theorem mutantTraceLeakOnThrow_violates_resourceSafe :
    ¬ ResourceSafe (mutantTraceLeakOnThrow true true "step") := by
  unfold ResourceSafe
  decide +kernel

/-- Mutant 2: omitting the `".exception"` suffix in `recordExceptionAndThrow` violates
`trace_exception_suffix`. -/
def mutantTraceWrongExceptionName (catEnabled : Bool) (name : String) : TraceSectionResult :=
  { sectionOpened := catEnabled
    metadataDispatched := catEnabled
    contextPropagated := false
    closeableClosed := true
    exceptionRecorded := some name }

theorem mutantTraceWrongExceptionName_violates_suffix :
    (mutantTraceWrongExceptionName true "step").exceptionRecorded ≠ some ("step" ++ ".exception") := by
  decide +kernel

end Tracing.Mutations
