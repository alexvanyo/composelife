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

namespace Dispatchers.Model

/-- Domain model of coroutine dispatchers and contexts exposed by `ComposeLifeDispatchers`. -/
inductive DispatcherContext where
  | default
  | main
  | mainImmediate
  | unconfined
  | io
  | ioLimited (parallelism : UInt32)
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- Abstract record of all coroutine contexts exposed by a `ComposeLifeDispatchers` implementation. -/
structure DispatchersConfig where
  defaultCtx : DispatcherContext
  mainCtx : DispatcherContext
  mainImmediateCtx : DispatcherContext
  unconfinedCtx : DispatcherContext
  ioCtx : DispatcherContext
  cellTickerCtx : DispatcherContext
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `DefaultComposeLifeDispatchers` property bindings. -/
def defaultDispatchersConfig : DispatchersConfig where
  defaultCtx := .default
  mainCtx := .main
  mainImmediateCtx := .mainImmediate
  unconfinedCtx := .unconfined
  ioCtx := .io
  cellTickerCtx := .empty

/-- Pure model of `DefaultComposeLifeDispatchers.IOWithLimitedParallelism(parallelism)`. -/
def defaultIoWithLimitedParallelism (parallelism : UInt32) : DispatcherContext :=
  .ioLimited parallelism

/-- Pure model of `DefaultComposeLifeDispatchers$MetroFactory.newInstance()` / `invoke()`. -/
def factoryNewInstance : DispatchersConfig := defaultDispatchersConfig

/-- Distinctness predicate ensuring the 6 standard coroutine contexts exposed by
`DefaultComposeLifeDispatchers` are pairwise distinct. -/
def DispatchersPairwiseDistinct (cfg : DispatchersConfig) : Prop :=
  cfg.defaultCtx ≠ cfg.mainCtx ∧
  cfg.defaultCtx ≠ cfg.mainImmediateCtx ∧
  cfg.defaultCtx ≠ cfg.unconfinedCtx ∧
  cfg.defaultCtx ≠ cfg.ioCtx ∧
  cfg.defaultCtx ≠ cfg.cellTickerCtx ∧
  cfg.mainCtx ≠ cfg.mainImmediateCtx ∧
  cfg.mainCtx ≠ cfg.unconfinedCtx ∧
  cfg.mainCtx ≠ cfg.ioCtx ∧
  cfg.mainCtx ≠ cfg.cellTickerCtx ∧
  cfg.mainImmediateCtx ≠ cfg.unconfinedCtx ∧
  cfg.mainImmediateCtx ≠ cfg.ioCtx ∧
  cfg.mainImmediateCtx ≠ cfg.cellTickerCtx ∧
  cfg.unconfinedCtx ≠ cfg.ioCtx ∧
  cfg.unconfinedCtx ≠ cfg.cellTickerCtx ∧
  cfg.ioCtx ≠ cfg.cellTickerCtx

/-- Specification invariant for `DefaultComposeLifeDispatchers`: every property delegates to its
corresponding `kotlinx.coroutines.Dispatchers` / `EmptyCoroutineContext` singleton. -/
def DefaultDispatchersSpec (cfg : DispatchersConfig) : Prop :=
  cfg.defaultCtx = .default ∧
  cfg.mainCtx = .main ∧
  cfg.mainImmediateCtx = .mainImmediate ∧
  cfg.unconfinedCtx = .unconfined ∧
  cfg.ioCtx = .io ∧
  cfg.cellTickerCtx = .empty

end Dispatchers.Model
