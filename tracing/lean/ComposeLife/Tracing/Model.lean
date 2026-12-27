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

namespace Tracing.Model

/-- Directory specification for `createTraceDriver`: either an explicit `File` path or the JVM
default `File(System.getProperty("java.io.tmpdir"))`. -/
inductive TraceDirectory where
  | explicit (path : String)
  | tmpDir (resolvedPath : String)
  deriving DecidableEq, Repr, Inhabited

/-- Coroutine context specification for `createTraceDriver`: either a caller-supplied context or
the default `Dispatchers.IO`. -/
inductive TraceContext where
  | custom (id : Nat)
  | ioDispatcher
  deriving DecidableEq, Repr, Inhabited

/-- Configuration passed to `androidx.tracing.wire.TraceDriver(TraceSink(...))`. -/
structure TraceDriverConfig where
  directory : TraceDirectory
  sequenceId : Nat := 1
  context : TraceContext
  deriving DecidableEq, Repr, Inhabited

/-- Model of `createTraceDriver(directory, coroutineContext)` on desktop JVM: always configures
`TraceSink` with `sequenceId = 1`. -/
def createTraceDriverModel (dir : TraceDirectory) (ctx : TraceContext) : TraceDriverConfig :=
  { directory := dir, sequenceId := 1, context := ctx }

/-- Model of `createTraceDriver$default` default-parameter resolution. -/
def createTraceDriverDefaultModel
    (customPath tmpPath : String) (customCtxId : Nat)
    (useDefaultDir useDefaultCtx : Bool) : TraceDriverConfig :=
  let dir := if useDefaultDir then .tmpDir tmpPath else .explicit customPath
  let ctx := if useDefaultCtx then .ioDispatcher else .custom customCtxId
  createTraceDriverModel dir ctx

/-- Outcome of executing a traced section (`instant`, `trace`, or `traceCoroutine`). -/
structure TraceSectionResult where
  sectionOpened : Bool
  metadataDispatched : Bool
  contextPropagated : Bool
  closeableClosed : Bool
  exceptionRecorded : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Model of `Tracer.instant(category, name, token, metadataBlock)`.
Always opens an instant event and always closes the returned `AutoCloseable` on both normal and
exceptional exits. -/
def instantModel (blockThrows : Bool) : TraceSectionResult :=
  { sectionOpened := true
    metadataDispatched := false
    contextPropagated := false
    closeableClosed := true
    exceptionRecorded := if blockThrows then some "thrown" else none }

/-- Model of `Tracer.trace(category, name, block)`.
When the category is enabled, begins a section and dispatches metadata before invoking `block`;
on throw, records `name ++ ".exception"`; in all cases closes the `AutoCloseable` in `finally`. -/
def traceModel (categoryEnabled blockThrows : Bool) (name : String) : TraceSectionResult :=
  { sectionOpened := categoryEnabled
    metadataDispatched := categoryEnabled
    contextPropagated := false
    closeableClosed := true
    exceptionRecorded := if blockThrows then some (name ++ ".exception") else none }

/-- Model of `Tracer.traceCoroutine(category, name, block)`.
Propagates the coroutine context element via `withContext` iff `hasContextElement = true`;
on throw, records `name ++ ".exception"`; always closes the `AutoCloseable` in `finally`. -/
def traceCoroutineModel (categoryEnabled hasContextElement blockThrows : Bool) (name : String) :
    TraceSectionResult :=
  { sectionOpened := categoryEnabled
    metadataDispatched := categoryEnabled
    contextPropagated := hasContextElement
    closeableClosed := true
    exceptionRecorded := if blockThrows then some (name ++ ".exception") else none }

/-- Resource-safety invariant: every tracing wrapper closes its `AutoCloseable` regardless of
whether the category is enabled, context is propagated, or the user block throws. -/
def ResourceSafe (res : TraceSectionResult) : Prop :=
  res.closeableClosed = true

end Tracing.Model
