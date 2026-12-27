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
import ComposeLife.Tracing.Model

namespace ComposeLife.Tracing.Contract

open Tracing.Model

/-- Exact JVM class, method, and descriptor strings for `:tracing`. -/
def createTraceDriverDesktopKtClass : String :=
  "com/alexvanyo/composelife/tracing/CreateTraceDriver_desktopKt"
def tracerKtClass : String := "com/alexvanyo/composelife/tracing/TracerKt"
def tracerKtInstant1Class : String := "com/alexvanyo/composelife/tracing/TracerKt$instant$1"
def tracerDesktopKtClass : String := "com/alexvanyo/composelife/tracing/Tracer_desktopKt"
def tracerDesktopKtTraceCoro1Class : String :=
  "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$1"
def tracerDesktopKtTraceCoroInlinedClass : String :=
  "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1"

/-- Cross-module assume-guarantee contract for `:tracing` exported to downstream modules
(`:desktop-app`, `:algorithm`, etc.):
- `createTraceDriverUsesSeqIdOne`: `createTraceDriver(dir, ctx)` constructs a `TraceSink` with
  `sequenceId = 1` and passes it to `TraceDriver`.
- `createTraceDriverDefaultResolvesDefaults`: `createTraceDriver$default` resolves `java.io.tmpdir`
  when bit 0 is set and `Dispatchers.IO` when bit 1 is set.
- `instantAlwaysCloses`: `Tracer.instant` closes its `AutoCloseable` on both normal return and
  exception throw.
- `traceAlwaysClosesAndRecordsException`: `Tracer.trace` closes its `AutoCloseable` on all paths
  and records `name ++ ".exception"` when `block` throws.
- `traceCoroutineAlwaysCloses`: `Tracer.traceCoroutine` propagates any non-null context element via
  `withContext` and closes its `AutoCloseable` on both normal and exceptional exits.

Discharged against compiled `:tracing` JVM bytecode in
`tracing/lean/proofs/KotlinJvmEquiv.lean`. -/
structure TracingCalleeContract
    (invokeCreateDriver : String → Nat → Option TraceDriverConfig)
    (invokeCreateDriverDefault : String → String → Nat → Bool → Bool → Option TraceDriverConfig)
    (invokeInstant : Bool → Option TraceSectionResult)
    (invokeTrace : Bool → Bool → String → Option TraceSectionResult)
    (invokeTraceCoroutine : Bool → Bool → Bool → String → Option TraceSectionResult) : Prop where
  createTraceDriverUsesSeqIdOne :
    ∀ path ctxId,
      invokeCreateDriver path ctxId =
        some (createTraceDriverModel (.explicit path) (.custom ctxId))
  createTraceDriverDefaultResolvesDefaults :
    ∀ customPath tmpPath customCtxId useDefDir useDefCtx,
      invokeCreateDriverDefault customPath tmpPath customCtxId useDefDir useDefCtx =
        some (createTraceDriverDefaultModel customPath tmpPath customCtxId useDefDir useDefCtx)
  instantAlwaysCloses :
    ∀ blockThrows,
      invokeInstant blockThrows = some (instantModel blockThrows) ∧
      ResourceSafe (instantModel blockThrows)
  traceAlwaysClosesAndRecordsException :
    ∀ catEnabled blockThrows name,
      invokeTrace catEnabled blockThrows name = some (traceModel catEnabled blockThrows name) ∧
      ResourceSafe (traceModel catEnabled blockThrows name)
  traceCoroutineAlwaysCloses :
    ∀ catEnabled hasElem blockThrows name,
      invokeTraceCoroutine catEnabled hasElem blockThrows name =
        some (traceCoroutineModel catEnabled hasElem blockThrows name) ∧
      ResourceSafe (traceCoroutineModel catEnabled hasElem blockThrows name)

end ComposeLife.Tracing.Contract
