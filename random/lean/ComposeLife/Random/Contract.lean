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
import ComposeLife.Random.Model

namespace ComposeLife.Random.Contract

open Random.Model

/-- Exact JVM class, method, and descriptor strings for `:random`. -/
def randomBindingsClass : String := "com/alexvanyo/composelife/random/di/RandomBindings"
def randomBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/random/di/RandomBindings$Companion"
def providesRandomMetroFactoryClass : String :=
  "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory"
def randomClass : String := "kotlin/random/Random"
def randomDefaultClass : String := "kotlin/random/Random$Default"
def providesRandomInternalMethod : String := "providesRandom$ComposeLife_random"
def providesRandomMethod : String := "providesRandom"
def providesRandomDesc : String := "()Lkotlin/random/Random;"
def createMethod : String := "create"
def createDesc : String :=
  "()Lcom/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory;"
def invokeMethod : String := "invoke"
def invokeDesc : String := "()Lkotlin/random/Random;"
def invokeBridgeDesc : String := "()Ljava/lang/Object;"

/-- Cross-module assume-guarantee contract for `:random` DI bindings exported to downstream
modules (`:data`, `:desktop-app`, etc.):
- `providesRandomReturnsDefault`: `RandomBindings.Companion.providesRandom()` returns `Random.Default`.
- `factoryCreateReturnsSingleton`: `ProvidesRandomMetroFactory.create()` returns the singleton
  factory instance stored in `INSTANCE`.
- `factoryProvidesRandomReturnsDefault`: `ProvidesRandomMetroFactory.providesRandom()` delegates to
  `RandomBindings.Companion` and returns `Random.Default`.
- `factoryInvokeReturnsDefault`: `ProvidesRandomMetroFactory.invoke()` and its bridge overload
  return `Random.Default`.

Discharged against compiled `:random` JVM bytecode in `random/lean/proofs/KotlinJvmEquiv.lean`. -/
structure RandomCalleeContract {Ext Heap : Type}
    (randomDefaultVal : Jvm.JvmVal Ext)
    (factoryInstanceVal : Jvm.JvmVal Ext)
    (invokeProvidesRandom : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryCreate : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryProvidesRandom : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryInvoke : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeFactoryBridgeInvoke : Heap → Option (Jvm.JvmVal Ext × Heap)) : Prop where
  providesRandomReturnsDefault :
    ∀ hp, ∃ hp', invokeProvidesRandom hp = some (randomDefaultVal, hp')
  factoryCreateReturnsSingleton :
    ∀ hp, ∃ hp', invokeFactoryCreate hp = some (factoryInstanceVal, hp')
  factoryProvidesRandomReturnsDefault :
    ∀ hp, ∃ hp', invokeFactoryProvidesRandom hp = some (randomDefaultVal, hp')
  factoryInvokeReturnsDefault :
    ∀ hp, ∃ hp', invokeFactoryInvoke hp = some (randomDefaultVal, hp')
  factoryBridgeInvokeReturnsDefault :
    ∀ hp, ∃ hp', invokeFactoryBridgeInvoke hp = some (randomDefaultVal, hp')

end ComposeLife.Random.Contract
