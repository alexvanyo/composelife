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

import Jvm
import models.DispatchersModel

namespace Dispatchers.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:dispatchers`. -/
inductive DispatchersExt where
  | dispatcher (kind : Dispatchers.Model.DispatcherContext)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for `:dispatchers` JVM bytecode execution. -/
structure DispatchersHeap where
  dummy : Unit := ()
  deriving Repr, Inhabited

abbrev DispatchersVal := Jvm.JvmVal DispatchersExt
abbrev DispatchersState := Jvm.JvmState DispatchersExt DispatchersHeap

def clsComposeLifeDispatchers : String :=
  "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
def clsDefaultComposeLifeDispatchers : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers"
def clsMetroContribution : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15"
def clsMetroFactory : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory"
def clsMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory$Companion"

def initDispatchersJvmState (slots : List (Nat × DispatchersVal))
    (hp : DispatchersHeap := {}) (jh : Jvm.JvmHeap DispatchersExt := {}) : DispatchersState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def dispatchersIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers",
      "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
  | "kotlinx/coroutines/MainCoroutineDispatcher", "kotlinx/coroutines/CoroutineDispatcher"
  | "kotlinx/coroutines/MainCoroutineDispatcher", "kotlin/coroutines/CoroutineContext"
  | "kotlinx/coroutines/CoroutineDispatcher", "kotlin/coroutines/CoroutineContext"
  | "kotlin/coroutines/EmptyCoroutineContext", "kotlin/coroutines/CoroutineContext"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def dispatchersCheckInstanceOf (cls : String) (v : DispatchersVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/coroutines/CoroutineContext", .dispatcher _ => true
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .default => true
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .main => true
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .mainImmediate => true
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .unconfined => true
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .io => true
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher (.ioLimited _) => true
    | "kotlinx/coroutines/MainCoroutineDispatcher", .dispatcher .main => true
    | "kotlinx/coroutines/MainCoroutineDispatcher", .dispatcher .mainImmediate => true
    | "kotlin/coroutines/EmptyCoroutineContext", .dispatcher .empty => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def dispatchersCheckCast (cls : String) (v : DispatchersVal) : Option DispatchersVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/coroutines/CoroutineContext", .dispatcher _ => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .default => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .main => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .mainImmediate => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .unconfined => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher .io => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .dispatcher (.ioLimited _) => some (.ext ext)
    | "kotlinx/coroutines/MainCoroutineDispatcher", .dispatcher .main => some (.ext ext)
    | "kotlinx/coroutines/MainCoroutineDispatcher", .dispatcher .mainImmediate => some (.ext ext)
    | "kotlin/coroutines/EmptyCoroutineContext", .dispatcher .empty => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Sentinel-only reference equality on `DispatchersExt`. -/
def beqRefDispatchersExt : DispatchersExt → DispatchersExt → Option Bool
  | .dispatcher a, .dispatcher b => some (a == b)
  | _, _ => none

def dispatchersExtDisjointFromHeap : DispatchersExt → Bool
  | .dispatcher _ => true
  | _ => false

/-- 2-level `invokespecial` dispatcher for `:dispatchers` base hooks. -/
def dispatchersStepInvokeSpecial (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:dispatchers` base hooks (`kotlinx.coroutines.Dispatchers`
and `CoroutineDispatcher.limitedParallelism$default`). -/
def dispatchersStepInvokeStatic (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "kotlinx/coroutines/Dispatchers" =>
    match method, desc, st.stack with
    | "getDefault", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher .default) :: rest })
    | "getMain", "()Lkotlinx/coroutines/MainCoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher .main) :: rest })
    | "getUnconfined", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher .unconfined) :: rest })
    | "getIO", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher .io) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/CoroutineDispatcher" =>
    match method, desc, st.stack with
    | "limitedParallelism$default",
        "(Lkotlinx/coroutines/CoroutineDispatcher;ILjava/lang/String;ILjava/lang/Object;)Lkotlinx/coroutines/CoroutineDispatcher;",
        _marker :: _mask :: _name :: .i32 parallelism :: .ext (.dispatcher .io) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.dispatcher (.ioLimited parallelism)) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:dispatchers` base hooks
(`MainCoroutineDispatcher.getImmediate`). -/
def dispatchersStepInvokeVirtual (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "kotlinx/coroutines/MainCoroutineDispatcher" =>
    match method, desc, st.stack with
    | "getImmediate", "()Lkotlinx/coroutines/MainCoroutineDispatcher;",
        .ext (.dispatcher .main) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher .mainImmediate) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:dispatchers` leaf operations. -/
def dispatchersBaseHooks : Jvm.JvmHooks DispatchersExt DispatchersHeap where
  isSubtypeOf := dispatchersIsSubtypeOf
  checkInstanceOf := dispatchersCheckInstanceOf
  checkCast := dispatchersCheckCast
  beqRefExt := beqRefDispatchersExt
  extDisjointFromHeap := dispatchersExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext (.dispatcher .empty))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := dispatchersStepInvokeSpecial
  stepInvokeStatic := dispatchersStepInvokeStatic
  stepInvokeVirtual := dispatchersStepInvokeVirtual

end Dispatchers.JvmVerification
