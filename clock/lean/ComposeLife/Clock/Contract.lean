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
import ComposeLife.Clock.Model

namespace ComposeLife.Clock.Contract

open Clock.Model

/-- Exact JVM class, method, and descriptor strings for `:clock`. -/
def clockBindingsClass : String := "com/alexvanyo/composelife/clock/di/ClockBindings"
def clockBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/clock/di/ClockBindings$Companion"
def providesClockMetroFactoryClass : String :=
  "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory"
def clockClass : String := "kotlin/time/Clock"
def clockSystemClass : String := "kotlin/time/Clock$System"
def providesClockInternalMethod : String := "providesClock$ComposeLife_clock"
def providesClockMethod : String := "providesClock"
def providesClockDesc : String := "()Lkotlin/time/Clock;"
def createMethod : String := "create"
def createDesc : String :=
  "()Lcom/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory;"
def invokeMethod : String := "invoke"
def invokeDesc : String := "()Lkotlin/time/Clock;"
def invokeBridgeDesc : String := "()Ljava/lang/Object;"

/-- Cross-module assume-guarantee contract for `:clock` DI bindings exported to downstream
modules (`:data`, `:desktop-app`, etc.):
- `providesClockReturnsSystem`: `ClockBindings.Companion.providesClock()` returns `Clock.System`.
- `factoryCreateReturnsSingleton`: `ProvidesClockMetroFactory.create()` returns the singleton
  factory instance stored in `INSTANCE`.
- `factoryProvidesClockReturnsSystem`: `ProvidesClockMetroFactory.providesClock()` delegates to
  `ClockBindings.Companion` and returns `Clock.System`.
- `factoryInvokeReturnsSystem`: `ProvidesClockMetroFactory.invoke()` and its bridge overload
  return `Clock.System`.

Discharged against compiled `:clock` JVM bytecode in `clock/lean/proofs/KotlinJvmEquiv.lean`. -/
structure ClockCalleeContract {Ext Heap : Type}
    (clockSystemVal : Jvm.JvmVal Ext)
    (factoryInstanceVal : Jvm.JvmVal Ext)
    (invokeProvidesClock : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryCreate : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryProvidesClock : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryInvoke : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryBridgeInvoke : Heap → Option (Jvm.JvmVal Ext × Heap)) : Prop where
  providesClockReturnsSystem :
    ∀ hp, ∃ hp', invokeProvidesClock hp = some (clockSystemVal, hp')
  factoryCreateReturnsSingleton :
    ∀ hp, ∃ hp', invokeFactoryCreate hp = some (factoryInstanceVal, hp')
  factoryProvidesClockReturnsSystem :
    ∀ hp, ∃ hp', invokeFactoryProvidesClock hp = some (clockSystemVal, hp')
  factoryInvokeReturnsSystem :
    ∀ hp, ∃ hp', invokeFactoryInvoke hp = some (clockSystemVal, hp')
  factoryBridgeInvokeReturnsSystem :
    ∀ hp, ∃ hp', invokeFactoryBridgeInvoke hp = some (clockSystemVal, hp')

end ComposeLife.Clock.Contract
