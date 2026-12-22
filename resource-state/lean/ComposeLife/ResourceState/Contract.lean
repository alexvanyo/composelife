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
import ComposeLife.ResourceState.Model

namespace ComposeLife.ResourceState.Contract

open ResourceState.Model

/-- Exact JVM class, field, method, and descriptor strings for `ResourceState.{Loading, Success, Failure}`. -/
def resourceStateClass : String := "com/alexvanyo/composelife/resourcestate/ResourceState"
def loadingClass : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
def loadingInstanceField : String := "INSTANCE"
def loadingInstanceDesc : String := "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;"
def loadingToStringMethod : String := "toString"
def loadingToStringDesc : String := "()Ljava/lang/String;"
def successClass : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
def successInitMethod : String := "<init>"
def successInitDesc : String := "(Ljava/lang/Object;)V"
def successGetValueMethod : String := "getValue"
def successGetValueDesc : String := "()Ljava/lang/Object;"
def successCopyMethod : String := "copy"
def successCopyDesc : String :=
  "(Ljava/lang/Object;)Lcom/alexvanyo/composelife/resourcestate/ResourceState$Success;"
def failureClass : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
def failureInitMethod : String := "<init>"
def failureInitDesc : String := "(Ljava/lang/Throwable;)V"
def failureGetThrowableMethod : String := "getThrowable"
def failureGetThrowableDesc : String := "()Ljava/lang/Throwable;"
def failureCopyMethod : String := "copy"
def failureCopyDesc : String :=
  "(Ljava/lang/Throwable;)Lcom/alexvanyo/composelife/resourcestate/ResourceState$Failure;"

/-- Cross-module assume-guarantee contract for `ResourceState.{Loading, Success, Failure}` dispatch:
    - `Loading.<clinit>` publishes the singleton `INSTANCE` and `Loading.toString()` yields `"Loading"`.
    - `Success.getValue()` extracts the stored payload and `Success.copy(v)` allocates a `Success(v)`.
    - `Failure.getThrowable()` extracts the stored `Throwable` and `Failure.copy(t)` allocates a `Failure(t)`.
    Discharged against compiled `:resource-state` JVM bytecode in
    `resource-state/lean/proofs/KotlinJvmEquiv/ResourceStateTypes.lean`. -/
structure ResourceStateCalleeContract {Ext Heap : Type}
    (boxThrowable : ThrowableModel → Jvm.JvmVal Ext)
    (invokeLoadingClinit : Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeLoadingToString : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeSuccessGetValue : Nat → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeSuccessCopy : Jvm.JvmVal Ext → String → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeFailureGetThrowable : Nat → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeFailureCopy : Jvm.JvmVal Ext → ThrowableModel → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop where
  loadingClinit :
    ∀ (jh : Jvm.JvmHeap Ext) (hp : Heap),
      ∃ jh' hp',
        invokeLoadingClinit jh hp = some (.unit, jh', hp') ∧
        jh'.getStatic? loadingClass loadingInstanceField = some (.heapRef jh.objects.size)
  loadingToString :
    ∀ (selfVal : Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      ∃ jh' hp',
        invokeLoadingToString selfVal jh hp = some (.str "Loading", jh', hp')
  successGetValue :
    ∀ (selfAddr : Nat) (v : Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      jh.get? selfAddr = some (.instance successClass [("value", v)]) →
      ∃ jh' hp',
        invokeSuccessGetValue selfAddr jh hp = some (v, jh', hp')
  successCopy :
    ∀ (selfVal : Jvm.JvmVal Ext) (v : String) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      ∃ jh' hp',
        invokeSuccessCopy selfVal v jh hp = some (.heapRef jh.objects.size, jh', hp') ∧
        jh'.get? jh.objects.size = some (.instance successClass [("value", .str v)])
  failureGetThrowable :
    ∀ (selfAddr : Nat) (t : ThrowableModel) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      jh.get? selfAddr = some (.instance failureClass [("throwable", boxThrowable t)]) →
      ∃ jh' hp',
        invokeFailureGetThrowable selfAddr jh hp = some (boxThrowable t, jh', hp')
  failureCopy :
    ∀ (selfVal : Jvm.JvmVal Ext) (t : ThrowableModel) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      ∃ jh' hp',
        invokeFailureCopy selfVal t jh hp = some (.heapRef jh.objects.size, jh', hp') ∧
        jh'.get? jh.objects.size = some (.instance failureClass [("throwable", boxThrowable t)])

end ComposeLife.ResourceState.Contract
