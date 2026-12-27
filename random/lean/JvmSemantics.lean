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
import models.RandomModel

namespace Random.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:random`. -/
inductive RandomExt where
  | randomDefault
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for `:random` JVM bytecode execution. -/
structure RandomHeap where
  dummy : Unit := ()
  deriving Repr, Inhabited

abbrev RandomVal := Jvm.JvmVal RandomExt
abbrev RandomState := Jvm.JvmState RandomExt RandomHeap

def clsRandomBindings : String := "com/alexvanyo/composelife/random/di/RandomBindings"
def clsRandomBindingsCompanion : String :=
  "com/alexvanyo/composelife/random/di/RandomBindings$Companion"
def clsProvidesRandomMetroFactory : String :=
  "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory"

def initRandomJvmState (slots : List (Nat × RandomVal))
    (hp : RandomHeap := {}) (jh : Jvm.JvmHeap RandomExt := {}) : RandomState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def randomIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "kotlin/random/Random$Default", "kotlin/random/Random"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def randomCheckInstanceOf (cls : String) (v : RandomVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/random/Random", .randomDefault => true
    | "kotlin/random/Random$Default", .randomDefault => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def randomCheckCast (cls : String) (v : RandomVal) : Option RandomVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/random/Random", .randomDefault => some (.ext ext)
    | "kotlin/random/Random$Default", .randomDefault => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Sentinel-only reference equality on `RandomExt`. -/
def beqRefRandomExt : RandomExt → RandomExt → Option Bool
  | .randomDefault, .randomDefault => some true
  | _, _ => none

def randomExtDisjointFromHeap : RandomExt → Bool
  | .randomDefault => true
  | _ => false

/-- 2-level `invokespecial` dispatcher for `:random` base hooks. -/
def randomStepInvokeSpecial (st : RandomState) (cls method desc : String) :
    Sum (Option RandomState) (Option RandomVal) :=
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

/-- Non-recursive base hooks for `:random` leaf operations. -/
def randomBaseHooks : Jvm.JvmHooks RandomExt RandomHeap where
  isSubtypeOf := randomIsSubtypeOf
  checkInstanceOf := randomCheckInstanceOf
  checkCast := randomCheckCast
  beqRefExt := beqRefRandomExt
  extDisjointFromHeap := randomExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/random/Random", "Default" => some (.ext .randomDefault)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := randomStepInvokeSpecial

end Random.JvmVerification
