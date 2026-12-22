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
import ComposeLife.Geometry.Extensions

namespace ComposeLife.Geometry.Contract

/-- Exact JVM class, method, and descriptor for `IntOffset.getMooreNeighbors()`. -/
def mooreNeighborsClass : String := "com/alexvanyo/composelife/geometry/GeometryExtensionsKt"
def mooreNeighborsMethod : String := "getMooreNeighbors--gyyYBs"
def mooreNeighborsDesc : String := "(J)Ljava/util/Set;"

/-- Cross-module assume-guarantee contract for `GeometryExtensionsKt.getMooreNeighbors--gyyYBs`:
given any packed `IntOffset` `o`, invoking the method returns a `Set` reference whose extracted
packed `IntOffset` elements equal `Geometry.KotlinModel.getMooreNeighborsModel o`.
Discharged against the compiled `:geometry` JVM bytecode in `geometry/lean/proofs/KotlinJvmEquiv/GeometryExtensions.lean`
and consumed without re-stubbing by dependent modules such as `:algorithm`. -/
def MooreNeighborsCalleeContract {Ext Heap : Type}
    (inv : Jvm.JvmHeap Ext → Prop)
    (extractSet : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option (List UInt64))
    (invoke : UInt64 → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (o : UInt64) (jh : Jvm.JvmHeap Ext) (hp : Heap),
    inv jh →
    ∃ ret jh' hp',
      invoke o jh hp = some (ret, jh', hp') ∧
      extractSet jh' ret = some (Geometry.KotlinModel.getMooreNeighborsModel o)

end ComposeLife.Geometry.Contract
