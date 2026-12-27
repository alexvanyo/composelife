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
import ComposeLife.Dispatchers.Model

namespace ComposeLife.Dispatchers.Contract

open Dispatchers.Model

/-- Exact JVM class, method, and descriptor strings for `:dispatchers`. -/
def composeLifeDispatchersClass : String :=
  "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
def defaultComposeLifeDispatchersClass : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers"
def metroFactoryClass : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory"
def metroFactoryCompanionClass : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory$Companion"
def coroutineContextDesc : String := "()Lkotlin/coroutines/CoroutineContext;"
def ioLimitedDesc : String := "(I)Lkotlinx/coroutines/CoroutineDispatcher;"

/-- Cross-module assume-guarantee contract for `DefaultComposeLifeDispatchers` exported to
downstream modules (`:algorithm`, `:data`, `:desktop-app`, etc.):
- `getDefaultReturnsDefault`: `Default` returns `Dispatchers.Default`.
- `getMainReturnsMain`: `Main` returns `Dispatchers.Main`.
- `getMainImmediateReturnsMainImmediate`: `MainImmediate` returns `Dispatchers.Main.immediate`.
- `getUnconfinedReturnsUnconfined`: `Unconfined` returns `Dispatchers.Unconfined`.
- `getIOReturnsIO`: `IO` returns `Dispatchers.IO`.
- `getCellTickerReturnsEmpty`: `CellTicker` returns `EmptyCoroutineContext`.
- `ioLimitedDelegatesToIO`: `IOWithLimitedParallelism(p)` delegates to
  `Dispatchers.IO.limitedParallelism(p)`.

Discharged against compiled `:dispatchers` JVM bytecode in
`dispatchers/lean/proofs/KotlinJvmEquiv.lean`. -/
structure DispatchersCalleeContract {Ext Heap : Type}
    (defaultVal mainVal mainImmediateVal unconfinedVal ioVal emptyVal : Jvm.JvmVal Ext)
    (ioLimitedVal : UInt32 → Jvm.JvmVal Ext)
    (invokeGetDefault : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeGetMain : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeGetMainImmediate : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeGetUnconfined : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeGetIO : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeGetCellTicker : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeIoLimited : UInt32 → Heap → Option (Jvm.JvmVal Ext × Heap)) : Prop where
  getDefaultReturnsDefault :
    ∀ hp, ∃ hp', invokeGetDefault hp = some (defaultVal, hp')
  getMainReturnsMain :
    ∀ hp, ∃ hp', invokeGetMain hp = some (mainVal, hp')
  getMainImmediateReturnsMainImmediate :
    ∀ hp, ∃ hp', invokeGetMainImmediate hp = some (mainImmediateVal, hp')
  getUnconfinedReturnsUnconfined :
    ∀ hp, ∃ hp', invokeGetUnconfined hp = some (unconfinedVal, hp')
  getIOReturnsIO :
    ∀ hp, ∃ hp', invokeGetIO hp = some (ioVal, hp')
  getCellTickerReturnsEmpty :
    ∀ hp, ∃ hp', invokeGetCellTicker hp = some (emptyVal, hp')
  ioLimitedDelegatesToIO :
    ∀ p hp, ∃ hp', invokeIoLimited p hp = some (ioLimitedVal p, hp')

end ComposeLife.Dispatchers.Contract
