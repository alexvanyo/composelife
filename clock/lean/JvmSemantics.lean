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
import models.ClockModel

namespace Clock.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:clock`. -/
inductive ClockExt where
  | clockSystem
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for `:clock` JVM bytecode execution. -/
structure ClockHeap where
  dummy : Unit := ()
  deriving Repr, Inhabited

abbrev ClockVal := Jvm.JvmVal ClockExt
abbrev ClockState := Jvm.JvmState ClockExt ClockHeap

def clsClockBindings : String := "com/alexvanyo/composelife/clock/di/ClockBindings"
def clsClockBindingsCompanion : String :=
  "com/alexvanyo/composelife/clock/di/ClockBindings$Companion"
def clsProvidesClockMetroFactory : String :=
  "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory"

def initClockJvmState (slots : List (Nat × ClockVal))
    (hp : ClockHeap := {}) (jh : Jvm.JvmHeap ClockExt := {}) : ClockState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def clockIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "kotlin/time/Clock$System", "kotlin/time/Clock"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def clockCheckInstanceOf (cls : String) (v : ClockVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/time/Clock", .clockSystem => true
    | "kotlin/time/Clock$System", .clockSystem => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def clockCheckCast (cls : String) (v : ClockVal) : Option ClockVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/time/Clock", .clockSystem => some (.ext ext)
    | "kotlin/time/Clock$System", .clockSystem => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Sentinel-only reference equality on `ClockExt`. -/
def beqRefClockExt : ClockExt → ClockExt → Option Bool
  | .clockSystem, .clockSystem => some true
  | _, _ => none

def clockExtDisjointFromHeap : ClockExt → Bool
  | .clockSystem => true
  | _ => false

/-- 2-level `invokespecial` dispatcher for `:clock` base hooks. -/
def clockStepInvokeSpecial (st : ClockState) (cls method desc : String) :
    Sum (Option ClockState) (Option ClockVal) :=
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

/-- Non-recursive base hooks for `:clock` leaf operations. -/
def clockBaseHooks : Jvm.JvmHooks ClockExt ClockHeap where
  isSubtypeOf := clockIsSubtypeOf
  checkInstanceOf := clockCheckInstanceOf
  checkCast := clockCheckCast
  beqRefExt := beqRefClockExt
  extDisjointFromHeap := clockExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/time/Clock$System", "INSTANCE" => some (.ext .clockSystem)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := clockStepInvokeSpecial

end Clock.JvmVerification
