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

namespace Logging.KotlinJvmVerification
open Logging.JvmVerification
open Logging.KotlinJvmBytecode
open Logging.Model

set_option maxRecDepth 4000

/-! ### Layered Intra-Module Dispatch Hooks for `SystemLogger` -/

def slHooks1 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { loggingBaseHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/SystemLogger" =>
        match method, desc, st.stack with
        | "getTag", "()Ljava/lang/String;", self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 10 SystemLogger_getTag_prog
              (initLoggingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (rv, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "v", "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
            msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_v_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "d", "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
            msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_d_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "i", "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
            msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_i_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "w", "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
            msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_w_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "e", "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
            msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_e_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "a", "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
            msg :: tag :: thr :: self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_a_prog
              (initLoggingJvmState [(0, self), (1, thr), (2, tag), (3, msg)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => loggingBaseHooks.stepInvokeVirtual st cls method desc }

def slHooks2 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { slHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/SystemLogger" =>
        match method, desc, st.stack with
        | "<init>", "(Lco/touchlab/kermit/LoggerConfig;Ljava/lang/String;)V",
            tagVal :: cfgVal :: self :: rest =>
          match Jvm.runJvmRes slHooks1 40 SystemLogger_init_prog
              (initLoggingJvmState [(0, self), (1, cfgVal), (2, tagVal)] st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => slHooks1.stepInvokeSpecial st cls method desc }

def slHooks3 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { slHooks2 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/SystemLogger" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lco/touchlab/kermit/LoggerConfig;Ljava/lang/String;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
            mk :: mask :: tagVal :: cfgVal :: self :: rest =>
          match Jvm.runJvmRes slHooks2 60 SystemLogger_init_1_prog
              (initLoggingJvmState [(0, self), (1, cfgVal), (2, tagVal), (3, mask), (4, mk)]
                st.heap st.jvmHeap) with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => slHooks2.stepInvokeSpecial st cls method desc
      | _ => slHooks2.stepInvokeSpecial st cls method desc }

local instance : Jvm.HasDefaultIsZero loggingBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero slHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero slHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero slHooks3 := ⟨rfl⟩

/-! ### `SystemLogger` Verification (17 methods) -/

theorem systemLogger_getTag_equiv (tag : String) :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := #[.instance clsSystemLogger [("tag", .str tag)]], statics := [] }
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 SystemLogger_getTag_prog
        (initLoggingJvmState [(0, .heapRef 0)] {} jh0) = some (.str tag, endSt) ∧
      endSt.jvmHeap = jh0 := by
  jvm_prove

theorem systemLogger_init_equiv (tag : String) :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := #[.instance clsSystemLogger [], .instance clsStaticConfig []], statics := [] }
    ∃ endSt,
      Jvm.runJvmRes slHooks1 40 SystemLogger_init_prog
        (initLoggingJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .str tag)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "kermitLoggerConfig" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "kermitLogger" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 2 =
        some (.instance clsKermitLogger [("config", .heapRef 1), ("tag", .str tag), ("logged", .bool false)]) := by
  jvm_prove

theorem systemLogger_init_1_explicit_equiv (tag : String) :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := Array.mk (severityObjs ++ [.instance clsSystemLogger [], .instance clsStaticConfig []])
        statics := severityStatics }
    ∃ endSt,
      Jvm.runJvmRes slHooks2 60 SystemLogger_init_1_prog
        (initLoggingJvmState [(0, .heapRef 6), (1, .heapRef 7), (2, .str tag), (3, .i32 0), (4, .null)]
          {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "kermitLoggerConfig" = some (.heapRef 7) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "tag" = some (.str tag) := by
  jvm_prove

theorem systemLogger_init_1_defaults_equiv :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := Array.mk (severityObjs ++ [.instance clsSystemLogger []])
        statics := severityStatics }
    ∃ endSt,
      Jvm.runJvmRes slHooks2 60 SystemLogger_init_1_prog
        (initLoggingJvmState [(0, .heapRef 6), (1, .null), (2, .null), (3, .i32 3), (4, .null)]
          {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "kermitLoggerConfig" = some (.heapRef 7) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "tag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "minSeverity" = some (.heapRef 0) := by
  jvm_prove

theorem systemLogger_init_2_equiv :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := Array.mk (severityObjs ++ [.instance clsSystemLogger []])
        statics := severityStatics }
    ∃ endSt,
      Jvm.runJvmRes slHooks3 20 SystemLogger_init_2_prog
        (initLoggingJvmState [(0, .heapRef 6)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "kermitLoggerConfig" = some (.heapRef 7) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "tag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 7) "minSeverity" = some (.heapRef 0) := by
  jvm_prove

theorem systemLogger_withTag_equiv (oldTag newTag : String) :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := #[
          .instance clsSystemLogger [("kermitLoggerConfig", .heapRef 1), ("tag", .str oldTag)],
          .instance clsStaticConfig []
        ]
        statics := [] }
    ∃ endSt,
      Jvm.runJvmRes slHooks2 30 SystemLogger_withTag_prog
        (initLoggingJvmState [(0, .heapRef 0), (1, .str newTag)] {} jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "kermitLoggerConfig" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tag" = some (.str newTag) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "kermitLogger" = some (.heapRef 3) := by
  jvm_prove

/-- Canonical heap for `SystemLogger` logging methods:
`0..5` = `Severity` enum constants, `6` = `StaticConfig(minSeverity = minSevAddr)`,
`7` = `co/touchlab/kermit/Logger(config = 6)`, `8` = `SystemLogger(kermitLogger = 7)`,
`9` = `Function0` returning `msg`, `10` = `Throwable`. -/
def slLogHeap (minSevAddr : Nat) (msg : String) : Jvm.JvmHeap LoggingExt :=
  { objects := Array.mk (severityObjs ++
      [ .instance clsStaticConfig [("minSeverity", .heapRef minSevAddr)]
      , .instance clsKermitLogger [("config", .heapRef 6), ("logged", .bool false)]
      , .instance clsSystemLogger
          [("kermitLogger", .heapRef 7), ("kermitLoggerConfig", .heapRef 6), ("tag", .str "ComposeLife")]
      , .instance clsFn0 [("result", .str msg), ("invoked", .bool false)]
      , .instance "java/lang/Throwable" [] ])
    statics := severityStatics }

theorem systemLogger_v_logs_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_v_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .heapRef 10), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 0 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool true) := by
  jvm_prove

theorem systemLogger_v_skips_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_v_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 1 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool false) := by
  jvm_prove

theorem systemLogger_d_logs_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_d_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .heapRef 10), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 1 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool true) := by
  jvm_prove

theorem systemLogger_d_skips_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_d_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 2 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool false) := by
  jvm_prove

theorem systemLogger_i_logs_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_i_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .heapRef 10), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 2 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool true) := by
  jvm_prove

theorem systemLogger_i_skips_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_i_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 3 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool false) := by
  jvm_prove

theorem systemLogger_w_logs_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_w_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .heapRef 10), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 3 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool true) := by
  jvm_prove

theorem systemLogger_w_skips_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_w_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 4 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool false) := by
  jvm_prove

theorem systemLogger_e_logs_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_e_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .heapRef 10), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 4 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool true) := by
  jvm_prove

theorem systemLogger_e_skips_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_e_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 5 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool false) := by
  jvm_prove

theorem systemLogger_a_logs_equiv (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_a_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .heapRef 10), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap 5 msg)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "invoked" = some (.bool true) := by
  jvm_prove

theorem systemLogger_v_1_logs_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_v_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .heapRef 10), (3, .str tag)]
          {} (slLogHeap 0 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem systemLogger_v_1_skips_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_v_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .null), (3, .str tag)]
          {} (slLogHeap 1 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) := by
  jvm_prove

theorem systemLogger_d_1_logs_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_d_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .heapRef 10), (3, .str tag)]
          {} (slLogHeap 1 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem systemLogger_d_1_skips_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_d_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .null), (3, .str tag)]
          {} (slLogHeap 2 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) := by
  jvm_prove

theorem systemLogger_i_1_logs_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_i_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .heapRef 10), (3, .str tag)]
          {} (slLogHeap 2 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem systemLogger_i_1_skips_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_i_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .null), (3, .str tag)]
          {} (slLogHeap 3 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) := by
  jvm_prove

theorem systemLogger_w_1_logs_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_w_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .heapRef 10), (3, .str tag)]
          {} (slLogHeap 3 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem systemLogger_w_1_skips_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_w_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .null), (3, .str tag)]
          {} (slLogHeap 4 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) := by
  jvm_prove

theorem systemLogger_e_1_logs_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_e_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .heapRef 10), (3, .str tag)]
          {} (slLogHeap 4 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

theorem systemLogger_e_1_skips_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_e_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .null), (3, .str tag)]
          {} (slLogHeap 5 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool false) := by
  jvm_prove

theorem systemLogger_a_1_logs_equiv (msg tag : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 SystemLogger_a_1_prog
        (initLoggingJvmState [(0, .heapRef 8), (1, .str msg), (2, .heapRef 10), (3, .str tag)]
          {} (slLogHeap 5 "")) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logged" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastSeverity" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastTag" = some (.str tag) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "lastMessage" = some (.str msg) := by
  jvm_prove

/-- Parametric severity-gating theorem over all `6 × 6` `(minSev, sev)` pairs for lazy
`SystemLogger.{v,d,i,w,e,a}` matching `Logging.Model.logLazyModel`. -/
def systemLoggerLazyProg : Severity → List JvmInstr
  | .verbose => SystemLogger_v_prog
  | .debug => SystemLogger_d_prog
  | .info => SystemLogger_i_prog
  | .warn => SystemLogger_w_prog
  | .error => SystemLogger_e_prog
  | .assert => SystemLogger_a_prog

def extractLogDispatchResult (st : LoggingState) : LogDispatchResult :=
  let emitted :=
    match st.jvmHeap.readField? (.heapRef 7) "logged" with
    | some (.bool true) => true
    | _ => false
  let lamEval :=
    match st.jvmHeap.readField? (.heapRef 9) "invoked" with
    | some (.bool true) => true
    | _ => false
  let sev? :=
    match st.jvmHeap.readField? (.heapRef 7) "lastSeverity" with
    | some (.heapRef 0) => some .verbose
    | some (.heapRef 1) => some .debug
    | some (.heapRef 2) => some .info
    | some (.heapRef 3) => some .warn
    | some (.heapRef 4) => some .error
    | some (.heapRef 5) => some .assert
    | _ => none
  let tag? :=
    match st.jvmHeap.readField? (.heapRef 7) "lastTag" with
    | some (.str t) => some t
    | _ => none
  let msg? :=
    match st.jvmHeap.readField? (.heapRef 7) "lastMessage" with
    | some (.str m) => some m
    | _ => none
  { emitted := emitted, lambdaEvaluated := lamEval, severity := sev?, tag := tag?, message := msg? }

theorem systemLogger_lazy_all_severities_equiv (minSev sev : Severity) (tag msg : String) :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 60 (systemLoggerLazyProg sev)
        (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
          {} (slLogHeap minSev.ordinal msg)) = some (.unit, endSt) ∧
      extractLogDispatchResult endSt =
        logLazyModel { config := { minSeverity := minSev }, tag := defaultLogTag } sev tag msg := by
  cases minSev <;> cases sev <;> jvm_prove

end Logging.KotlinJvmVerification
