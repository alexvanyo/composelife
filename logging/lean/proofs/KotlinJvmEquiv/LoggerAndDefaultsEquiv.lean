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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.SystemLoggerEquiv

namespace Logging.KotlinJvmVerification
open Logging.JvmVerification
open Logging.KotlinJvmBytecode
open Logging.Model

set_option maxRecDepth 4000

/-! ### Layered Hooks for `Logger`, `Logger$DefaultImpls`, and `LoggerKt` -/

def loggerDefaultHooks : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { slHooks3 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/Logger$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 10 Logger_Companion_init_prog
              (initLoggingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => slHooks3.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/Logger" =>
        match method, desc, st.stack with
        | "v$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_v_default_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "d$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_d_default_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "i$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_i_default_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "w$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_w_default_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "e$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_e_default_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "a$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_a_default_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "v$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
            sup :: mask :: tag :: thr :: msg :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_v_default_1_prog
              (initLoggingJvmState [(0, self), (1, msg), (2, thr), (3, tag), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "d$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
            sup :: mask :: tag :: thr :: msg :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_d_default_1_prog
              (initLoggingJvmState [(0, self), (1, msg), (2, thr), (3, tag), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "i$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
            sup :: mask :: tag :: thr :: msg :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_i_default_1_prog
              (initLoggingJvmState [(0, self), (1, msg), (2, thr), (3, tag), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "w$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
            sup :: mask :: tag :: thr :: msg :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_w_default_1_prog
              (initLoggingJvmState [(0, self), (1, msg), (2, thr), (3, tag), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "e$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
            sup :: mask :: tag :: thr :: msg :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_e_default_1_prog
              (initLoggingJvmState [(0, self), (1, msg), (2, thr), (3, tag), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "a$default",
            "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
            sup :: mask :: tag :: thr :: msg :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 40 Logger_a_default_1_prog
              (initLoggingJvmState [(0, self), (1, msg), (2, thr), (3, tag), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/logging/SystemLoggerKt" =>
        match method, desc, st.stack with
        | "getSingletonSystemLogger", "()Lcom/alexvanyo/composelife/logging/SystemLogger;", rest =>
          match Jvm.runJvmRes loggingBaseHooks 10 SystemLoggerKt_getSingletonSystemLogger_prog
              (initLoggingJvmState [] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => slHooks3.stepInvokeStatic st cls method desc }

def loggerKtHooks1 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { loggerDefaultHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/LoggerKt" =>
        match method, desc, st.stack with
        | "v", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;)V",
            msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_v_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "d", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;)V",
            msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_d_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "i", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;)V",
            msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_i_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "w", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;)V",
            msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_w_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "e", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;)V",
            msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_e_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "a", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;)V",
            msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_a_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => loggerDefaultHooks.stepInvokeStatic st cls method desc }

def loggerKtHooks2 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { loggerKtHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/LoggerKt" =>
        match method, desc, st.stack with
        | "v$default", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_v_default_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "d$default", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_d_default_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "i$default", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_i_default_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "w$default", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_w_default_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "e$default", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_e_default_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "a$default", "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            sup :: mask :: msg :: thr :: tag :: comp :: rest =>
          match Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_a_default_prog
              (initLoggingJvmState [(0, comp), (1, tag), (2, thr), (3, msg), (4, mask), (5, sup)]
                st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => loggerKtHooks1.stepInvokeStatic st cls method desc
      | _ => loggerKtHooks1.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero loggingBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero loggerDefaultHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero loggerKtHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero loggerKtHooks2 := ⟨rfl⟩

/-! ### 1. `Logger$Companion` and `Logger.<clinit>` (3 methods) -/

theorem logger_companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap LoggingExt).allocFast (.instance clsLoggerCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 Logger_Companion_init_prog
        (initLoggingJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem logger_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_Companion_clinit_prog
        (initLoggingJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLoggerCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem logger_clinit_equiv :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := #[.instance clsLoggerCompanion []]
        statics := [(clsLoggerCompanion, "$$INSTANCE", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 Logger_clinit_prog
        (initLoggingJvmState [] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLogger "Companion" = some (.heapRef 0) := by
  jvm_prove

/-! ### 2. `Logger.*$default` and `Logger$DefaultImpls.*$default` (24 methods) -/

/-- Canonical heap for `Logger.*$default`:
`0` = `Logger(tag = defaultTag)`, `1` = `Throwable`, `2` = `Function0`. -/
def loggerDefaultHeap (defaultTag : String) : Jvm.JvmHeap LoggingExt :=
  { objects := #[
      .instance clsLogger [("tag", .str defaultTag)],
      .instance "java/lang/Throwable" [],
      .instance clsFn0 [("result", .str "m"), ("invoked", .bool false)]
    ]
    statics := [] }

theorem logger_v_default_equiv (defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 1 else 0) ||| (if defTag then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_v_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .str explicitTag), (3, .heapRef 2),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("v", true, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag), .heapRef 2) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_v_default_super_throws (tag : String) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers loggingBaseHooks [] (fun _ _ => none) 20 Logger_v_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .null), (2, .str tag), (3, .heapRef 2),
           (4, .i32 0), (5, .ext (.anyRef 0))] {} (loggerDefaultHeap tag)) =
        some (.thrown (.heapRef 3), endSt) := by
  jvm_to_fast
  dsimp only [initLoggingJvmState, Jvm.initJvmState, loggerDefaultHeap]; jvm_auto_step

theorem logger_d_default_equiv (defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 1 else 0) ||| (if defTag then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_d_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .str explicitTag), (3, .heapRef 2),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("d", true, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag), .heapRef 2) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_i_default_equiv (defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 1 else 0) ||| (if defTag then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_i_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .str explicitTag), (3, .heapRef 2),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("i", true, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag), .heapRef 2) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_w_default_equiv (defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 1 else 0) ||| (if defTag then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_w_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .str explicitTag), (3, .heapRef 2),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("w", true, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag), .heapRef 2) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_e_default_equiv (defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 1 else 0) ||| (if defTag then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_e_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .str explicitTag), (3, .heapRef 2),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("e", true, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag), .heapRef 2) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_a_default_equiv (defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 1 else 0) ||| (if defTag then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_a_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .str explicitTag), (3, .heapRef 2),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("a", true, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag), .heapRef 2) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_v_default_1_equiv (msg defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 2 else 0) ||| (if defTag then 4 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_v_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .str explicitTag),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("v", false, .str msg, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag)) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_d_default_1_equiv (msg defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 2 else 0) ||| (if defTag then 4 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_d_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .str explicitTag),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("d", false, .str msg, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag)) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_i_default_1_equiv (msg defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 2 else 0) ||| (if defTag then 4 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_i_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .str explicitTag),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("i", false, .str msg, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag)) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_w_default_1_equiv (msg defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 2 else 0) ||| (if defTag then 4 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_w_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .str explicitTag),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("w", false, .str msg, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag)) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_e_default_1_equiv (msg defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 2 else 0) ||| (if defTag then 4 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_e_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .str explicitTag),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("e", false, .str msg, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag)) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_a_default_1_equiv (msg defaultTag explicitTag : String) (defThr defTag : Bool) :
    let mask : UInt32 := (if defThr then 2 else 0) ||| (if defTag then 4 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 35 Logger_a_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .str explicitTag),
           (4, .i32 mask), (5, .null)] {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall =
        some ("a", false, .str msg, if defThr then .null else .heapRef 1,
          .str (if defTag then defaultTag else explicitTag)) := by
  cases defThr <;> cases defTag <;> jvm_prove

theorem logger_defaultImpls_v_default_equiv (defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_v_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .null), (3, .heapRef 2), (4, .i32 3), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("v", true, .null, .str defaultTag, .heapRef 2) := by
  jvm_prove

theorem logger_defaultImpls_d_default_equiv (defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_d_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .null), (3, .heapRef 2), (4, .i32 3), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("d", true, .null, .str defaultTag, .heapRef 2) := by
  jvm_prove

theorem logger_defaultImpls_i_default_equiv (defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_i_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .null), (3, .heapRef 2), (4, .i32 3), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("i", true, .null, .str defaultTag, .heapRef 2) := by
  jvm_prove

theorem logger_defaultImpls_w_default_equiv (defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_w_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .null), (3, .heapRef 2), (4, .i32 3), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("w", true, .null, .str defaultTag, .heapRef 2) := by
  jvm_prove

theorem logger_defaultImpls_e_default_equiv (defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_e_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .null), (3, .heapRef 2), (4, .i32 3), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("e", true, .null, .str defaultTag, .heapRef 2) := by
  jvm_prove

theorem logger_defaultImpls_a_default_equiv (defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_a_default_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .null), (3, .heapRef 2), (4, .i32 3), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("a", true, .null, .str defaultTag, .heapRef 2) := by
  jvm_prove

theorem logger_defaultImpls_v_default_1_equiv (msg defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_v_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .null), (4, .i32 6), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("v", false, .str msg, .null, .str defaultTag) := by
  jvm_prove

theorem logger_defaultImpls_d_default_1_equiv (msg defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_d_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .null), (4, .i32 6), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("d", false, .str msg, .null, .str defaultTag) := by
  jvm_prove

theorem logger_defaultImpls_i_default_1_equiv (msg defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_i_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .null), (4, .i32 6), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("i", false, .str msg, .null, .str defaultTag) := by
  jvm_prove

theorem logger_defaultImpls_w_default_1_equiv (msg defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_w_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .null), (4, .i32 6), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("w", false, .str msg, .null, .str defaultTag) := by
  jvm_prove

theorem logger_defaultImpls_e_default_1_equiv (msg defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_e_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .null), (4, .i32 6), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("e", false, .str msg, .null, .str defaultTag) := by
  jvm_prove

theorem logger_defaultImpls_a_default_1_equiv (msg defaultTag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 15 Logger_DefaultImpls_a_default_1_prog
        (initLoggingJvmState
          [(0, .heapRef 0), (1, .str msg), (2, .heapRef 1), (3, .null), (4, .i32 6), (5, .null)]
          {} (loggerDefaultHeap defaultTag)) = some (.unit, endSt) ∧
      endSt.heap.lastLoggerInterfaceCall = some ("a", false, .str msg, .null, .str defaultTag) := by
  jvm_prove

/-! ### 3. `LoggerKt` Companion Extension Methods & `@JvmOverloads` (24 methods) -/

/-- Canonical heap for `LoggerKt`: extends `slLogHeap 0 msg` with `11` = `Logger$Companion` and
static `SystemLoggerKt.SingletonSystemLogger = .heapRef 8`. -/
def loggerKtHeap (msg : String) : Jvm.JvmHeap LoggingExt :=
  let base := slLogHeap 0 msg
  { objects := base.objects.push (.instance clsLoggerCompanion [])
    statics := (clsSystemLoggerKt, "SingletonSystemLogger", .heapRef 8) :: base.statics }

theorem loggerKt_v_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_v_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem loggerKt_d_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_d_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem loggerKt_i_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_i_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem loggerKt_w_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_w_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem loggerKt_e_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_e_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem loggerKt_a_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerDefaultHooks 25 LoggerKt_a_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem loggerKt_v_default_equiv (tag msg : String) (defTag defThr : Bool) :
    let mask : UInt32 := (if defTag then 1 else 0) ||| (if defThr then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_v_default_prog
        (initLoggingJvmState
          [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9), (4, .i32 mask), (5, .null)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" =
        some (.str (if defTag then "ComposeLife" else tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" =
        some (if defThr then .null else .heapRef 10) := by
  cases defTag <;> cases defThr <;> jvm_prove

theorem loggerKt_d_default_equiv (tag msg : String) (defTag defThr : Bool) :
    let mask : UInt32 := (if defTag then 1 else 0) ||| (if defThr then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_d_default_prog
        (initLoggingJvmState
          [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9), (4, .i32 mask), (5, .null)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" =
        some (.str (if defTag then "ComposeLife" else tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" =
        some (if defThr then .null else .heapRef 10) := by
  cases defTag <;> cases defThr <;> jvm_prove

theorem loggerKt_i_default_equiv (tag msg : String) (defTag defThr : Bool) :
    let mask : UInt32 := (if defTag then 1 else 0) ||| (if defThr then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_i_default_prog
        (initLoggingJvmState
          [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9), (4, .i32 mask), (5, .null)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" =
        some (.str (if defTag then "ComposeLife" else tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" =
        some (if defThr then .null else .heapRef 10) := by
  cases defTag <;> cases defThr <;> jvm_prove

theorem loggerKt_w_default_equiv (tag msg : String) (defTag defThr : Bool) :
    let mask : UInt32 := (if defTag then 1 else 0) ||| (if defThr then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_w_default_prog
        (initLoggingJvmState
          [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9), (4, .i32 mask), (5, .null)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" =
        some (.str (if defTag then "ComposeLife" else tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" =
        some (if defThr then .null else .heapRef 10) := by
  cases defTag <;> cases defThr <;> jvm_prove

theorem loggerKt_e_default_equiv (tag msg : String) (defTag defThr : Bool) :
    let mask : UInt32 := (if defTag then 1 else 0) ||| (if defThr then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_e_default_prog
        (initLoggingJvmState
          [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9), (4, .i32 mask), (5, .null)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" =
        some (.str (if defTag then "ComposeLife" else tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" =
        some (if defThr then .null else .heapRef 10) := by
  cases defTag <;> cases defThr <;> jvm_prove

theorem loggerKt_a_default_equiv (tag msg : String) (defTag defThr : Bool) :
    let mask : UInt32 := (if defTag then 1 else 0) ||| (if defThr then 2 else 0)
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks1 25 LoggerKt_a_default_prog
        (initLoggingJvmState
          [(0, .heapRef 11), (1, .str tag), (2, .heapRef 10), (3, .heapRef 9), (4, .i32 mask), (5, .null)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" =
        some (.str (if defTag then "ComposeLife" else tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" =
        some (if defThr then .null else .heapRef 10) := by
  cases defTag <;> cases defThr <;> jvm_prove

theorem loggerKt_v_1_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_v_1_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_v_2_equiv (msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_v_2_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_d_1_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_d_1_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_d_2_equiv (msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_d_2_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_i_1_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_i_1_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_i_2_equiv (msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_i_2_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_w_1_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_w_1_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_w_2_equiv (msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_w_2_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_e_1_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_e_1_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_e_2_equiv (msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_e_2_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_a_1_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_a_1_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .str tag), (2, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

theorem loggerKt_a_2_equiv (msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggerKtHooks2 25 LoggerKt_a_2_prog
        (initLoggingJvmState [(0, .heapRef 11), (1, .heapRef 9)]
          {} (loggerKtHeap msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastThrowable" = some .null := by
  jvm_prove

end Logging.KotlinJvmVerification
