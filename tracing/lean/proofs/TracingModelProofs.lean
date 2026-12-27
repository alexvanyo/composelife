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

namespace Tracing
open Tracing.Model

theorem createTraceDriver_sequenceId_is_one_Impl (dir : TraceDirectory) (ctx : TraceContext) :
    (createTraceDriverModel dir ctx).sequenceId = 1 := rfl

theorem createTraceDriverDefault_both_defaults_Impl (customPath tmpPath : String) (ctxId : Nat) :
    createTraceDriverDefaultModel customPath tmpPath ctxId true true =
      { directory := .tmpDir tmpPath, sequenceId := 1, context := .ioDispatcher } := rfl

theorem createTraceDriverDefault_both_explicit_Impl (customPath tmpPath : String) (ctxId : Nat) :
    createTraceDriverDefaultModel customPath tmpPath ctxId false false =
      { directory := .explicit customPath, sequenceId := 1, context := .custom ctxId } := rfl

theorem instant_always_resourceSafe_Impl (blockThrows : Bool) :
    ResourceSafe (instantModel blockThrows) := by
  cases blockThrows <;> rfl

theorem trace_always_resourceSafe_Impl (catEnabled blockThrows : Bool) (name : String) :
    ResourceSafe (traceModel catEnabled blockThrows name) := by
  cases catEnabled <;> cases blockThrows <;> rfl

theorem trace_disabled_skips_section_Impl (blockThrows : Bool) (name : String) :
    let res := traceModel false blockThrows name
    res.sectionOpened = false ∧
    res.metadataDispatched = false ∧
    res.closeableClosed = true := by
  cases blockThrows <;> simp [traceModel]

theorem trace_enabled_opens_and_dispatches_Impl (blockThrows : Bool) (name : String) :
    let res := traceModel true blockThrows name
    res.sectionOpened = true ∧
    res.metadataDispatched = true ∧
    res.closeableClosed = true := by
  cases blockThrows <;> simp [traceModel]

theorem trace_exception_suffix_Impl (catEnabled : Bool) (name : String) :
    (traceModel catEnabled true name).exceptionRecorded = some (name ++ ".exception") := rfl

theorem traceCoroutine_always_resourceSafe_Impl
    (catEnabled hasElem blockThrows : Bool) (name : String) :
    ResourceSafe (traceCoroutineModel catEnabled hasElem blockThrows name) := by
  cases catEnabled <;> cases hasElem <;> cases blockThrows <;> rfl

theorem traceCoroutine_propagates_iff_hasElement_Impl
    (catEnabled hasElem blockThrows : Bool) (name : String) :
    (traceCoroutineModel catEnabled hasElem blockThrows name).contextPropagated = hasElem := rfl

end Tracing
