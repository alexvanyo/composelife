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

namespace ComposeLife.Serialization.Contract

/-- Exact JVM class, method, and descriptor for `UuidSaverKt.getUuidSaver()`. -/
def uuidSaverClass : String := "com/alexvanyo/composelife/serialization/UuidSaverKt"
def uuidSaverMethod : String := "getUuidSaver"
def uuidSaverDesc : String := "()Landroidx/compose/runtime/saveable/Saver;"

/-- Exact JVM class, method, and descriptor for `KSerializerSaverKt.saver$default`. -/
def kSerializerSaverClass : String := "com/alexvanyo/composelife/serialization/KSerializerSaverKt"
def kSerializerSaverDefaultMethod : String := "saver$default"
def kSerializerSaverDefaultDesc : String :=
  "(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;ILjava/lang/Object;)Landroidx/compose/runtime/saveable/Saver;"

/-- Exact JVM class for `SurrogatingSerializerKt`. -/
def surrogatingSerializerClass : String :=
  "com/alexvanyo/composelife/serialization/SurrogatingSerializerKt"

/-- Cross-module assume-guarantee contract for `UuidSaverKt.getUuidSaver()` and
`KSerializerSaverKt.saver$default`: each returns a non-null Compose `Saver` reference
whose round-trip save/restore semantics are proved in `:serialization`. -/
def SaverCalleeContract {Ext Heap : Type}
    (isSaver : Jvm.JvmVal Ext → Prop)
    (invoke : Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (jh : Jvm.JvmHeap Ext) (hp : Heap),
    ∃ ret jh' hp',
      invoke jh hp = some (ret, jh', hp') ∧
      isSaver ret

end ComposeLife.Serialization.Contract
