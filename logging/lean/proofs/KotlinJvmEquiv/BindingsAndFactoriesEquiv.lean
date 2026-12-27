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
import ComposeLife.Logging.Contract

namespace Logging.KotlinJvmVerification
open Logging.JvmVerification
open Logging.KotlinJvmBytecode
open Logging.Model
open ComposeLife.Logging.Contract

set_option maxRecDepth 4000

/-! ### Layered Hooks for `NoOpLoggerKt`, `SystemLoggerKt`, `LoggerBindings`, and `ProvidesLoggerMetroFactory` -/

def bindingsHooks1 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { slHooks3 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 10 LoggerBindings_Companion_init_prog
              (initLoggingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes loggingBaseHooks 10
              LoggerBindings_Companion_ProvidesLoggerMetroFactory_init_prog
              (initLoggingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => slHooks3.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/SystemLoggerKt" =>
        match method, desc, st.stack with
        | "getSingletonSystemLogger", "()Lcom/alexvanyo/composelife/logging/SystemLogger;", rest =>
          match Jvm.runJvmRes loggingBaseHooks 10 SystemLoggerKt_getSingletonSystemLogger_prog
              (initLoggingJvmState [] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/logging/NoOpLoggerKt" =>
        match method, desc, st.stack with
        | "getNoOpLogger", "()Lcom/alexvanyo/composelife/logging/Logger;", rest =>
          match Jvm.runJvmRes loggingBaseHooks 10 NoOpLoggerKt_getNoOpLogger_prog
              (initLoggingJvmState [] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => slHooks3.stepInvokeStatic st cls method desc }

def bindingsHooks2 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { bindingsHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion" =>
        match method, desc, st.stack with
        | "providesLogger$ComposeLife_logging", "()Lcom/alexvanyo/composelife/logging/Logger;",
            self :: rest =>
          match Jvm.runJvmRes bindingsHooks1 25
              LoggerBindings_Companion_providesLogger_ComposeLife_logging_prog
              (initLoggingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => bindingsHooks1.stepInvokeVirtual st cls method desc }

def bindingsHooks3 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { bindingsHooks2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory" =>
        match method, desc, st.stack with
        | "providesLogger", "()Lcom/alexvanyo/composelife/logging/Logger;", rest =>
          match Jvm.runJvmRes bindingsHooks2 15
              LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
              (initLoggingJvmState [] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => bindingsHooks2.stepInvokeStatic st cls method desc }

def bindingsHooks4 : Jvm.JvmHooks LoggingExt LoggingHeap :=
  { bindingsHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/logging/Logger;", self :: rest =>
          match Jvm.runJvmRes bindingsHooks3 15
              LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog
              (initLoggingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => bindingsHooks3.stepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero loggingBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero slHooks3 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero bindingsHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero bindingsHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero bindingsHooks3 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero bindingsHooks4 := ⟨rfl⟩

/-- Canonical initialized static heap for DI bindings & factories:
`0` = `SingletonSystemLogger`, `1` = `NoOpLogger`, `2` = `LoggerBindings$Companion`,
`3` = `ProvidesLoggerMetroFactory`. -/
def loggerBindingsInitHeap : Jvm.JvmHeap LoggingExt :=
  { objects := #[
      .instance clsSystemLogger [("tag", .str "ComposeLife")],
      .instance clsSystemLogger [("tag", .str "ComposeLife")],
      .instance clsLoggerBindingsCompanion [],
      .instance clsProvidesLoggerFactory []
    ]
    statics := [
      (clsSystemLoggerKt, "SingletonSystemLogger", .heapRef 0),
      (clsNoOpLoggerKt, "NoOpLogger", .heapRef 1),
      (clsLoggerBindingsCompanion, "$$INSTANCE", .heapRef 2),
      (clsLoggerBindings, "Companion", .heapRef 2),
      (clsProvidesLoggerFactory, "INSTANCE", .heapRef 3)
    ] }

/-! ### 1. `SystemLoggerKt` and `NoOpLoggerKt` (4 methods) -/

theorem systemLoggerKt_getSingletonSystemLogger_equiv :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 SystemLoggerKt_getSingletonSystemLogger_prog
        (initLoggingJvmState [] {} loggerBindingsInitHeap) = some (.heapRef 0, endSt) := by
  jvm_prove

theorem systemLoggerKt_clinit_equiv :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := Array.mk severityObjs, statics := severityStatics }
    ∃ endSt,
      Jvm.runJvmRes slHooks3 25 SystemLoggerKt_clinit_prog
        (initLoggingJvmState [] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSystemLoggerKt "SingletonSystemLogger" = some (.heapRef 6) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "tag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 6) "kermitLoggerConfig" = some (.heapRef 7) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "minSeverity" = some (.heapRef 0) := by
  jvm_prove

theorem noOpLoggerKt_getNoOpLogger_equiv :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 NoOpLoggerKt_getNoOpLogger_prog
        (initLoggingJvmState [] {} loggerBindingsInitHeap) = some (.heapRef 1, endSt) := by
  jvm_prove

theorem noOpLoggerKt_clinit_equiv :
    let jh0 : Jvm.JvmHeap LoggingExt :=
      { objects := Array.mk severityObjs, statics := severityStatics }
    ∃ endSt,
      Jvm.runJvmRes slHooks3 30 NoOpLoggerKt_clinit_prog
        (initLoggingJvmState [] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsNoOpLoggerKt "NoOpLogger" = some (.heapRef 6) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "tag" = some (.str "ComposeLife") ∧
      endSt.jvmHeap.readField? (.heapRef 6) "kermitLoggerConfig" = some (.heapRef 7) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logWriterList" = some (.heapRef 8) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "size" = some (.i32 0) := by
  jvm_prove

/-! ### 2. `LoggerBindings`, `LoggerBindings$Companion`, `ProvidesLoggerMetroFactory`, Metro Hint (11 methods) -/

theorem loggerBindings_companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap LoggingExt).allocFast (.instance clsLoggerBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 LoggerBindings_Companion_init_prog
        (initLoggingJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem loggerBindings_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes bindingsHooks1 15 LoggerBindings_Companion_clinit_prog
        (initLoggingJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLoggerBindingsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem loggerBindings_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10 LoggerBindings_clinit_prog
        (initLoggingJvmState [] {} loggerBindingsInitHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLoggerBindings "Companion" = some (.heapRef 2) := by
  jvm_prove

theorem loggerBindings_companion_providesLogger_equiv (debugProp : Option String) :
    ∃ endSt,
      Jvm.runJvmRes bindingsHooks1 25
        LoggerBindings_Companion_providesLogger_ComposeLife_logging_prog
        (initLoggingJvmState [(0, .heapRef 2)] { debugProp := debugProp } loggerBindingsInitHeap) =
        some (if debugProp == some "true" then .heapRef 0 else .heapRef 1, endSt) := by
  cases debugProp with
  | none => jvm_prove
  | some s =>
    cases h : (s == "true") with
    | true =>
      have hs : s = "true" := eq_of_beq h
      subst hs
      jvm_prove
    | false =>
      have hne : (some s == some "true") = false := by
        change (s == "true") = false; exact h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [initLoggingJvmState, Jvm.initJvmState]
      jvm_step_n 4
      have hbeq : Jvm.JvmVal.beqVal bindingsHooks1.beqExt (.str s) (.str "true") = false := h
      rw [hbeq]
      jvm_auto_step

theorem providesLoggerFactory_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap LoggingExt).allocFast (.instance clsProvidesLoggerFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10
        LoggerBindings_Companion_ProvidesLoggerMetroFactory_init_prog
        (initLoggingJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem providesLoggerFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes bindingsHooks1 15
        LoggerBindings_Companion_ProvidesLoggerMetroFactory_clinit_prog
        (initLoggingJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesLoggerFactory "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem providesLoggerFactory_create_equiv :
    ∃ endSt,
      Jvm.runJvmRes loggingBaseHooks 10
        LoggerBindings_Companion_ProvidesLoggerMetroFactory_create_prog
        (initLoggingJvmState [] {} loggerBindingsInitHeap) = some (.heapRef 3, endSt) := by
  jvm_prove

theorem providesLoggerFactory_providesLogger_equiv (debugProp : Option String) :
    ∃ endSt,
      Jvm.runJvmRes bindingsHooks2 15
        LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
        (initLoggingJvmState [] { debugProp := debugProp } loggerBindingsInitHeap) =
        some (if debugProp == some "true" then .heapRef 0 else .heapRef 1, endSt) := by
  cases debugProp with
  | none => jvm_prove
  | some s =>
    cases h : (s == "true") with
    | true =>
      have hs : s = "true" := eq_of_beq h
      subst hs
      jvm_prove
    | false =>
      have hne : (some s == some "true") = false := by
        change (s == "true") = false; exact h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨innerSt, hinner⟩ := loggerBindings_companion_providesLogger_equiv (some s)
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hinner
      refine ⟨{ pc := 2, stack := [.heapRef 1],
                locals := (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap).locals,
                jvmHeap := innerSt.jvmHeap, heap := innerSt.heap }, ?_⟩
      have hstep0 :
          Jvm.runJvmRes bindingsHooks2 15
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
            (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap) =
          Jvm.runJvmRes bindingsHooks2 14
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
            { pc := 1, stack := [.heapRef 2],
              locals := (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap).locals,
              jvmHeap := loggerBindingsInitHeap, heap := { debugProp := some s } } := by
        rfl
      have hstep1 :
          Jvm.runJvmRes bindingsHooks2 14
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
            { pc := 1, stack := [.heapRef 2],
              locals := (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap).locals,
              jvmHeap := loggerBindingsInitHeap, heap := { debugProp := some s } } =
          Jvm.runJvmRes bindingsHooks2 13
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
            { pc := 2, stack := [.heapRef 1],
              locals := (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap).locals,
              jvmHeap := innerSt.jvmHeap, heap := innerSt.heap } := by
        let st1 : LoggingState :=
          { pc := 1, stack := [.heapRef 2],
            locals := (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap).locals,
            jvmHeap := loggerBindingsInitHeap, heap := { debugProp := some s } }
        have h1 :
            Jvm.runJvmRes bindingsHooks2 14
              LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog st1 =
            match (match Jvm.runJvmRes bindingsHooks1 25
                LoggerBindings_Companion_providesLogger_ComposeLife_logging_prog
                (initLoggingJvmState [(0, .heapRef 2)] { debugProp := some s } loggerBindingsInitHeap) with
              | some (rv, e) =>
                Sum.inl (some { pc := 2, stack := [rv], locals := st1.locals,
                                jvmHeap := e.jvmHeap, heap := e.heap })
              | none => Sum.inr (none : Option LoggingVal)) with
            | Sum.inl (some st') =>
              Jvm.runJvmRes bindingsHooks2 13
                LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog st'
            | Sum.inl none => none
            | Sum.inr (some r) => some (r, st1)
            | Sum.inr none => none := by
          jvm_rfl
        rw [h1, hinner]
      rw [hstep0, hstep1]
      rfl

theorem providesLoggerFactory_invoke_equiv (debugProp : Option String) :
    ∃ endSt,
      Jvm.runJvmRes bindingsHooks3 15
        LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog
        (initLoggingJvmState [(0, .heapRef 3)] { debugProp := debugProp } loggerBindingsInitHeap) =
        some (if debugProp == some "true" then .heapRef 0 else .heapRef 1, endSt) := by
  cases debugProp with
  | none => jvm_prove
  | some s =>
    cases h : (s == "true") with
    | true =>
      have hs : s = "true" := eq_of_beq h
      subst hs
      jvm_prove
    | false =>
      have hne : (some s == some "true") = false := by
        change (s == "true") = false; exact h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨innerSt, hinner⟩ := providesLoggerFactory_providesLogger_equiv (some s)
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hinner
      refine ⟨{ pc := 1, stack := [.heapRef 1],
                locals := (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap).locals,
                jvmHeap := innerSt.jvmHeap, heap := innerSt.heap }, ?_⟩
      let st0 : LoggingState :=
        initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap
      have hstep0 :
          Jvm.runJvmRes bindingsHooks3 15
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog st0 =
          Jvm.runJvmRes bindingsHooks3 14
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog
            { pc := 1, stack := [.heapRef 1], locals := st0.locals,
              jvmHeap := innerSt.jvmHeap, heap := innerSt.heap } := by
        have h1 :
            Jvm.runJvmRes bindingsHooks3 15
              LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog st0 =
            match (match Jvm.runJvmRes bindingsHooks2 15
                LoggerBindings_Companion_ProvidesLoggerMetroFactory_providesLogger_prog
                (initLoggingJvmState [] { debugProp := some s } loggerBindingsInitHeap) with
              | some (rv, e) =>
                Sum.inl (some { pc := 1, stack := [rv], locals := st0.locals,
                                jvmHeap := e.jvmHeap, heap := e.heap })
              | none => Sum.inr (none : Option LoggingVal)) with
            | Sum.inl (some st') =>
              Jvm.runJvmRes bindingsHooks3 14
                LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog st'
            | Sum.inl none => none
            | Sum.inr (some r) => some (r, st0)
            | Sum.inr none => none := by
          jvm_rfl
        rw [h1, hinner]
      rw [hstep0]
      rfl

theorem providesLoggerFactory_invoke_1_equiv (debugProp : Option String) :
    ∃ endSt,
      Jvm.runJvmRes bindingsHooks4 15
        LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog
        (initLoggingJvmState [(0, .heapRef 3)] { debugProp := debugProp } loggerBindingsInitHeap) =
        some (if debugProp == some "true" then .heapRef 0 else .heapRef 1, endSt) := by
  cases debugProp with
  | none => jvm_prove
  | some s =>
    cases h : (s == "true") with
    | true =>
      have hs : s = "true" := eq_of_beq h
      subst hs
      jvm_prove
    | false =>
      have hne : (some s == some "true") = false := by
        change (s == "true") = false; exact h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨innerSt, hinner⟩ := providesLoggerFactory_invoke_equiv (some s)
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hinner
      refine ⟨{ pc := 2, stack := [.heapRef 1],
                locals := (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap).locals,
                jvmHeap := innerSt.jvmHeap, heap := innerSt.heap }, ?_⟩
      have hstep0 :
          Jvm.runJvmRes bindingsHooks4 15
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog
            (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap) =
          Jvm.runJvmRes bindingsHooks4 14
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog
            { pc := 1, stack := [.heapRef 3],
              locals := (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap).locals,
              jvmHeap := loggerBindingsInitHeap, heap := { debugProp := some s } } := by
        rfl
      have hstep1 :
          Jvm.runJvmRes bindingsHooks4 14
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog
            { pc := 1, stack := [.heapRef 3],
              locals := (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap).locals,
              jvmHeap := loggerBindingsInitHeap, heap := { debugProp := some s } } =
          Jvm.runJvmRes bindingsHooks4 13
            LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog
            { pc := 2, stack := [.heapRef 1],
              locals := (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap).locals,
              jvmHeap := innerSt.jvmHeap, heap := innerSt.heap } := by
        let st1 : LoggingState :=
          { pc := 1, stack := [.heapRef 3],
            locals := (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap).locals,
            jvmHeap := loggerBindingsInitHeap, heap := { debugProp := some s } }
        have h1 :
            Jvm.runJvmRes bindingsHooks4 14
              LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog st1 =
            match (match Jvm.runJvmRes bindingsHooks3 15
                LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog
                (initLoggingJvmState [(0, .heapRef 3)] { debugProp := some s } loggerBindingsInitHeap) with
              | some (rv, e) =>
                Sum.inl (some { pc := 2, stack := [rv], locals := st1.locals,
                                jvmHeap := e.jvmHeap, heap := e.heap })
              | none => Sum.inr (none : Option LoggingVal)) with
            | Sum.inl (some st') =>
              Jvm.runJvmRes bindingsHooks4 13
                LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_1_prog st'
            | Sum.inl none => none
            | Sum.inr (some r) => some (r, st1)
            | Sum.inr none => none := by
          jvm_rfl
        rw [h1, hinner]
      rw [hstep0, hstep1]
      rfl

theorem metroHint_loggerBindings_throws_neverCalled (tag : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers loggingBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeLoggingDiLoggerBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initLoggingJvmState [(0, .ext (.anyRef tag))] {} {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initLoggingJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 3. Cross-Module Contract Discharge -/

theorem logging_contract_discharged :
    LoggingCalleeContract
      (.heapRef 0)
      (.heapRef 1)
      (fun newTag =>
        let jh0 : Jvm.JvmHeap LoggingExt :=
          { objects := #[
              .instance clsSystemLogger [("kermitLoggerConfig", .heapRef 1), ("tag", .str defaultLogTag)],
              .instance clsStaticConfig []
            ]
            statics := [] }
        match Jvm.runJvmRes slHooks2 30 SystemLogger_withTag_prog
            (initLoggingJvmState [(0, .heapRef 0), (1, .str newTag)] {} jh0) with
        | some (rv, endSt) =>
          match endSt.jvmHeap.readField? rv "tag" with
          | some (.str t) => some t
          | _ => none
        | none => none)
      (fun minSev sev tag msg =>
        (Jvm.runJvmRes loggingBaseHooks 60 (systemLoggerLazyProg sev)
          (initLoggingJvmState [(0, .heapRef 8), (1, .null), (2, .str tag), (3, .heapRef 9)]
            {} (slLogHeap minSev.ordinal msg))).map (fun p => extractLogDispatchResult p.2))
      (fun debugProp =>
        (Jvm.runJvmRes bindingsHooks3 15
          LoggerBindings_Companion_ProvidesLoggerMetroFactory_invoke_prog
          (initLoggingJvmState [(0, .heapRef 3)] { debugProp := debugProp }
            loggerBindingsInitHeap)).map Prod.fst) where
  withTagUpdatesTag newTag := by
    obtain ⟨endSt, hrun, _, htag, _⟩ := systemLogger_withTag_equiv defaultLogTag newTag
    simp [hrun, htag]
  lazyLoggingRespectsMinSeverity minSev sev tag msg := by
    obtain ⟨endSt, hrun, hres⟩ := systemLogger_lazy_all_severities_equiv minSev sev tag msg
    simp [hrun, hres]
  providesLoggerSelectsByDebugProp debugProp := by
    obtain ⟨endSt, hrun⟩ := providesLoggerFactory_invoke_equiv debugProp
    simp [hrun]

end Logging.KotlinJvmVerification
