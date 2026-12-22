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

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-- Java `String.hashCode()` (`s[0]*31^(n-1) + ... + s[n-1]` mod 2^32). -/
private def sbeStringHashCode (s : String) : UInt32 :=
  s.toList.foldl (fun h c => h * 31 + UInt32.ofNat c.toNat) 0

/-! ### Part 1: Slider Bijections (`GenerationsPerStepSliderBijection`,
    `TargetStepsPerSecondSliderBijection`) & `EditableSlider$1` (16 methods) -/

/-- Domain extension for slider bijections (`java/lang/Double`) and `EditableSlider$1` (`Composer`). -/
inductive SbeSpeedExt where
  | boxedDouble (v : Float)
  | composer
  deriving Repr, Inhabited

/-- Heap tracking for `InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1`. -/
structure SbeEditableSliderHeap where
  shouldExec : Bool := true
  traceActive : Bool := false
  skipped : Bool := false
  traceStarted : Bool := false
  traceEnded : Bool := false
  deriving Repr, DecidableEq, Inhabited

abbrev SbeSpeedVal := Jvm.JvmVal SbeSpeedExt

/-- IEEE-754 double constant `2.0` (`0x4000000000000000 = 4611686018427387904`). -/
def sbeDoubleTwo : Float := Float.ofBits 4611686018427387904

private def sbeSpeedBaseHooks
    (log2F32 : Float32 → Float32)
    (log2F64 : Float → Float)
    (powF64 : Float → Float → Float)
    (roundToIntF64 : Float → UInt32) :
    Jvm.JvmHooks SbeSpeedExt SbeEditableSliderHeap where
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    (a == "java/lang/Double" && (b == "java/lang/Number" || b == "java/lang/Comparable"))
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "java/lang/Number", .boxedDouble v
    | "java/lang/Comparable", .boxedDouble v
    | "java/lang/Double", .boxedDouble v => some (.ext (.boxedDouble v))
    | "androidx/compose/runtime/Composer", .composer => some (.ext .composer)
    | _, _ => none
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some .unit
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Number", "doubleValue", "()D", .ext (.boxedDouble v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 v :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/math/MathKt", "log2", "(F)F", .f32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (log2F32 v) :: rest })
    | "kotlin/math/MathKt", "log2", "(D)D", .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (log2F64 v) :: rest })
    | "java/lang/Math", "pow", "(DD)D", .f64 exp :: .f64 base :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (powF64 base exp) :: rest })
    | "kotlin/math/MathKt", "roundToInt", "(D)I", .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (roundToIntF64 v) :: rest })
    | "java/lang/Double", "valueOf", "(D)Ljava/lang/Double;", .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble v) :: rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V",
        .str _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.traceActive then 1 else 0) :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: _dirty2 :: _dirty1 :: _key :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with traceStarted := true } })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with traceEnded := true } })
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        flags :: nonDefault :: .ext .composer :: rest =>
      match nonDefault.asI32?, flags.asI32? with
      | some _, some _ =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.shouldExec then 1 else 0) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skipped := true } })
    | _, _, _, _ => .inr none

/-- Full hooks for Part 1, dispatching bridge methods and `<clinit>` constructors to the lifted bytecode. -/
def sbeSpeedHooks
    (log2F32 : Float32 → Float32)
    (log2F64 : Float → Float)
    (powF64 : Float → Float → Float)
    (roundToIntF64 : Float → UInt32) :
    Jvm.JvmHooks SbeSpeedExt SbeEditableSliderHeap :=
  let base := sbeSpeedBaseHooks log2F32 log2F64 powF64 roundToIntF64
  { base with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection", "<init>", "()V",
          .allocRef c1 :: .allocRef c2 :: rest =>
        if c1 == cls && c2 == cls then
          let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
          match Jvm.runJvmResFast base 10 GenerationsPerStepSliderBijection_init_prog 0
              GenerationsPerStepSliderBijection_init_prog
              (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap jh1) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection", "<init>", "()V",
          .allocRef c1 :: .allocRef c2 :: rest =>
        if c1 == cls && c2 == cls then
          let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
          match Jvm.runJvmResFast base 10 TargetStepsPerSecondSliderBijection_init_prog 0
              TargetStepsPerSecondSliderBijection_init_prog
              (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap jh1) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1",
          "<init>", "()V", .allocRef c1 :: .allocRef c2 :: rest =>
        if c1 == cls && c2 == cls then
          let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
          match Jvm.runJvmResFast base 10
              InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_init_prog 0
              InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_init_prog
              (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap jh1) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | _, _, _, _ => base.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection",
          "valueToSlider", "(I)F", v :: recv :: rest =>
        match Jvm.runJvmResFast base 10 GenerationsPerStepSliderBijection_valueToSlider_prog 0
            GenerationsPerStepSliderBijection_valueToSlider_prog
            (Jvm.initJvmState [(0, recv), (1, v)] .null st.heap st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection",
          "sliderToValue", "(F)Ljava/lang/Integer;", .f32 s :: recv :: rest =>
        match Jvm.runJvmResFast base 15 GenerationsPerStepSliderBijection_sliderToValue_prog 0
            GenerationsPerStepSliderBijection_sliderToValue_prog
            (Jvm.initJvmState [(0, recv), (1, .f32 s)] .null st.heap st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection",
          "valueToSlider", "(D)F", .f64 v :: recv :: rest =>
        match Jvm.runJvmResFast base 10 TargetStepsPerSecondSliderBijection_valueToSlider_prog 0
            TargetStepsPerSecondSliderBijection_valueToSlider_prog
            (Jvm.initJvmState [(0, recv), (1, .f64 v)] .null st.heap st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection",
          "sliderToValue", "(F)Ljava/lang/Double;", .f32 s :: recv :: rest =>
        match Jvm.runJvmResFast base 15 TargetStepsPerSecondSliderBijection_sliderToValue_prog 0
            TargetStepsPerSecondSliderBijection_sliderToValue_prog
            (Jvm.initJvmState [(0, recv), (1, .f32 s)] .null st.heap st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1",
          "invoke", "(Landroidx/compose/runtime/Composer;I)V", changed :: comp :: recv :: rest =>
        match Jvm.runJvmResFast base 40
            InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_invoke_prog 0
            InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_invoke_prog
            (Jvm.initJvmState [(0, recv), (1, comp), (2, changed)] .null st.heap st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | _, _, _, _ => base.stepInvokeVirtual st cls method desc }

local instance (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) :
    Jvm.HasDefaultIsZero (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) := ⟨rfl⟩

theorem generationsPerStepSliderBijection_init_and_clinit_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
        GenerationsPerStepSliderBijection_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null {}
          { objects := #[.instance "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection" []] }) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 20
        GenerationsPerStepSliderBijection_clinit_prog
        (Jvm.initJvmState [] .null {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection" [])) := by
  constructor
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem generationsPerStepSliderBijection_valueToSlider_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) (v : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
        GenerationsPerStepSliderBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 v)] .null {}) =
        some (.f32 (log2F32 (Jvm.i32ToFloat32 v)), endSt) ∧
      endSt.jvmHeap = {}) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
        GenerationsPerStepSliderBijection_valueToSlider_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .boxedInt v)] .null {}) =
        some (.f32 (log2F32 (Jvm.i32ToFloat32 v)), endSt) ∧
      endSt.jvmHeap = {}) := by
  constructor
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem generationsPerStepSliderBijection_sliderToValue_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) (s : Float32) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
        GenerationsPerStepSliderBijection_sliderToValue_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null {}) =
        some (.boxedInt (roundToIntF64 (powF64 sbeDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {}) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
        GenerationsPerStepSliderBijection_sliderToValue_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null {}) =
        some (.boxedInt (roundToIntF64 (powF64 sbeDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {}) := by
  constructor
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem generationsPerStepSliderBijection_roundTrip
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32)
    (hVal : ∀ v : UInt32, roundToIntF64 (powF64 sbeDoubleTwo (log2F32 (Jvm.i32ToFloat32 v)).toFloat) = v)
    (hSlider : ∀ s : Float32, log2F32 (Jvm.i32ToFloat32 (roundToIntF64 (powF64 sbeDoubleTwo s.toFloat))) = s)
    (v : UInt32) (s : Float32) :
    (∃ endSt,
      (Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
          GenerationsPerStepSliderBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 v)] .null {}) >>= fun (slider, st1) =>
        Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
          GenerationsPerStepSliderBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, slider)] .null {} st1.jvmHeap)) =
        some (.boxedInt v, endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
          GenerationsPerStepSliderBijection_sliderToValue_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null {}) >>= fun (boxed, st1) =>
        Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
          GenerationsPerStepSliderBijection_valueToSlider_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, boxed)] .null {} st1.jvmHeap)) =
        some (.f32 s, endSt)) := by
  obtain ⟨⟨st1, h1, h1Eq⟩, _⟩ := generationsPerStepSliderBijection_valueToSlider_equiv log2F32 log2F64 powF64 roundToIntF64 v
  obtain ⟨⟨st2, h2, _⟩, _⟩ := generationsPerStepSliderBijection_sliderToValue_equiv log2F32 log2F64 powF64 roundToIntF64 (log2F32 (Jvm.i32ToFloat32 v))
  obtain ⟨_, ⟨st3, h3, h3Eq⟩⟩ := generationsPerStepSliderBijection_sliderToValue_equiv log2F32 log2F64 powF64 roundToIntF64 s
  obtain ⟨_, ⟨st4, h4, _⟩⟩ := generationsPerStepSliderBijection_valueToSlider_equiv log2F32 log2F64 powF64 roundToIntF64 (roundToIntF64 (powF64 sbeDoubleTwo s.toFloat))
  constructor
  · refine ⟨st2, ?_⟩
    rw [h1]; dsimp only [Bind.bind, Option.bind]; rw [h1Eq, h2, hVal]
  · refine ⟨st4, ?_⟩
    rw [h3]; dsimp only [Bind.bind, Option.bind]; rw [h3Eq, h4, hSlider]

theorem targetStepsPerSecondSliderBijection_init_and_clinit_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
        TargetStepsPerSecondSliderBijection_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null {}
          { objects := #[.instance "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection" []] }) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 20
        TargetStepsPerSecondSliderBijection_clinit_prog
        (Jvm.initJvmState [] .null {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection" [])) := by
  constructor
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem targetStepsPerSecondSliderBijection_valueToSlider_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) (v : Float) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
        TargetStepsPerSecondSliderBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null {}) =
        some (.f32 (log2F64 v).toFloat32, endSt) ∧
      endSt.jvmHeap = {}) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
        TargetStepsPerSecondSliderBijection_valueToSlider_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.boxedDouble v))] .null {}) =
        some (.f32 (log2F64 v).toFloat32, endSt) ∧
      endSt.jvmHeap = {}) := by
  constructor
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem targetStepsPerSecondSliderBijection_sliderToValue_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) (s : Float32) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
        TargetStepsPerSecondSliderBijection_sliderToValue_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null {}) =
        some (.ext (.boxedDouble (powF64 sbeDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {}) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
        TargetStepsPerSecondSliderBijection_sliderToValue_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null {}) =
        some (.ext (.boxedDouble (powF64 sbeDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {}) := by
  constructor
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem targetStepsPerSecondSliderBijection_roundTrip
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32)
    (hSlider : ∀ s : Float32, (log2F64 (powF64 sbeDoubleTwo s.toFloat)).toFloat32 = s)
    (hVal : ∀ v : Float, powF64 sbeDoubleTwo (log2F64 v).toFloat32.toFloat = v)
    (s : Float32) (v : Float) :
    (∃ endSt,
      (Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
          TargetStepsPerSecondSliderBijection_sliderToValue_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null {}) >>= fun (boxed, st1) =>
        Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
          TargetStepsPerSecondSliderBijection_valueToSlider_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, boxed)] .null {} st1.jvmHeap)) =
        some (.f32 s, endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
          TargetStepsPerSecondSliderBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null {}) >>= fun (slider, st1) =>
        Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 15
          TargetStepsPerSecondSliderBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, slider)] .null {} st1.jvmHeap)) =
        some (.ext (.boxedDouble v), endSt)) := by
  obtain ⟨_, ⟨st1, h1, h1Eq⟩⟩ := targetStepsPerSecondSliderBijection_sliderToValue_equiv log2F32 log2F64 powF64 roundToIntF64 s
  obtain ⟨_, ⟨st2, h2, _⟩⟩ := targetStepsPerSecondSliderBijection_valueToSlider_equiv log2F32 log2F64 powF64 roundToIntF64 (powF64 sbeDoubleTwo s.toFloat)
  obtain ⟨⟨st3, h3, h3Eq⟩, _⟩ := targetStepsPerSecondSliderBijection_valueToSlider_equiv log2F32 log2F64 powF64 roundToIntF64 v
  obtain ⟨⟨st4, h4, _⟩, _⟩ := targetStepsPerSecondSliderBijection_sliderToValue_equiv log2F32 log2F64 powF64 roundToIntF64 (log2F64 v).toFloat32
  constructor
  · refine ⟨st2, ?_⟩
    rw [h1]; dsimp only [Bind.bind, Option.bind]; rw [h1Eq, h2, hSlider]
  · refine ⟨st4, ?_⟩
    rw [h3]; dsimp only [Bind.bind, Option.bind]; rw [h3Eq, h4, hVal]

theorem editableSlider1_init_and_clinit_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 10
        InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null {}
          { objects := #[.instance
              "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1" []] }) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 20
        InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_clinit_prog
        (Jvm.initJvmState [] .null {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic?
        "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1"
        "INSTANCE" = some (.heapRef 0)) := by
  constructor
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem editableSlider1_invoke_equiv
    (log2F32 : Float32 → Float32) (log2F64 : Float → Float)
    (powF64 : Float → Float → Float) (roundToIntF64 : Float → UInt32)
    (shouldExec traceActive : Bool) :
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 40
        InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_invoke_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] .null
          { shouldExec := shouldExec, traceActive := traceActive }) = some (.unit, endSt) ∧
      endSt.heap.skipped = !shouldExec ∧
      endSt.heap.traceStarted = (shouldExec && traceActive) ∧
      endSt.heap.traceEnded = (shouldExec && traceActive)) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 40
        InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_invoke_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 2)] .null
          { shouldExec := shouldExec, traceActive := traceActive }) = some (.unit, endSt) ∧
      endSt.heap.skipped = !shouldExec ∧
      endSt.heap.traceStarted = (shouldExec && traceActive) ∧
      endSt.heap.traceEnded = (shouldExec && traceActive)) ∧
    (∃ endSt,
      Jvm.runJvmRes (sbeSpeedHooks log2F32 log2F64 powF64 roundToIntF64) 40
        InlineSpeedPaneKt_GenerationsPerStepControl__inlined_EditableSlider_1_invoke_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .boxedInt 0)] .null
          { shouldExec := shouldExec, traceActive := traceActive }) = some (.unit, endSt) ∧
      endSt.heap.skipped = !shouldExec ∧
      endSt.heap.traceStarted = (shouldExec && traceActive) ∧
      endSt.heap.traceEnded = (shouldExec && traceActive)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (cases shouldExec <;> cases traceActive <;>
      (jvm_to_fast
       · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
       · exact ⟨rfl, rfl, rfl⟩))

/-! ### Part 2: `InteractiveCellUniverseOverlayLayoutTypes*` + `SealedEnum` + `_SealedEnumKt` (40 methods) -/

/-- Mathematical model of `InteractiveCellUniverseOverlayLayoutTypes`. -/
inductive OverlayLayoutTypeModel where
  | topInsets
  | bottomInsets
  | cellUniverseInfoCard
  | cellUniverseActionCard
  deriving Repr, DecidableEq, Inhabited

/-- Canonical ordinal assigned by `InteractiveCellUniverseOverlayLayoutTypesSealedEnum.ordinalOf`. -/
def overlayLayoutTypeOrdinal : OverlayLayoutTypeModel → UInt32
  | .topInsets => 0
  | .bottomInsets => 1
  | .cellUniverseInfoCard => 2
  | .cellUniverseActionCard => 3

/-- Canonical name assigned by `InteractiveCellUniverseOverlayLayoutTypesSealedEnum.nameOf`. -/
def overlayLayoutTypeName : OverlayLayoutTypeModel → String
  | .topInsets => "InteractiveCellUniverseOverlayLayoutTypes_TopInsets"
  | .bottomInsets => "InteractiveCellUniverseOverlayLayoutTypes_BottomInsets"
  | .cellUniverseInfoCard => "InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard"
  | .cellUniverseActionCard => "InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard"

/-- Canonical ordered list of all 4 `InteractiveCellUniverseOverlayLayoutTypes` entries. -/
def allOverlayLayoutTypes : List OverlayLayoutTypeModel :=
  [.topInsets, .bottomInsets, .cellUniverseInfoCard, .cellUniverseActionCard]

private def sbeOverlayNameHash : OverlayLayoutTypeModel → UInt32
  | .topInsets => 682477460
  | .bottomInsets => 4285791608
  | .cellUniverseInfoCard => 1988069692
  | .cellUniverseActionCard => 2418540356

inductive SbeOverlayExt where
  | overlay (v : OverlayLayoutTypeModel)
  deriving Repr, DecidableEq, Inhabited

abbrev SbeOverlayVal := Jvm.JvmVal SbeOverlayExt

private def sbeOverlayCheckInstanceOf (cls : String) (v : SbeOverlayVal) : Bool :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes", .ext (.overlay _) => true
  | "java/lang/Object", .ext (.overlay _) => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets",
      .ext (.overlay .topInsets) => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets",
      .ext (.overlay .bottomInsets) => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard",
      .ext (.overlay .cellUniverseInfoCard) => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard",
      .ext (.overlay .cellUniverseActionCard) => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def sbeOverlayIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets",
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes" => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets",
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes" => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard",
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes" => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard",
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes" => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum",
      "com/livefront/sealedenum/SealedEnum" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def sbeOverlayHooks : Jvm.JvmHooks SbeOverlayExt Unit where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := sbeOverlayIsSubtypeOf
  checkInstanceOf := sbeOverlayCheckInstanceOf
  checkCast := fun cls v =>
    match v with
    | .null => some .null
    | _ => if sbeOverlayCheckInstanceOf cls v then some v else none
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets", "INSTANCE" =>
      some (.ext (.overlay .topInsets))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets", "INSTANCE" =>
      some (.ext (.overlay .bottomInsets))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard", "INSTANCE" =>
      some (.ext (.overlay .cellUniverseInfoCard))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard", "INSTANCE" =>
      some (.ext (.overlay .cellUniverseActionCard))
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.str "LazyThreadSafetyMode.PUBLICATION")
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum", "<init>", "()V",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
      | _ => .inr none
    | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
        .ext (.overlay b) :: .ext (.overlay a) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (overlayLayoutTypeOrdinal a - overlayLayoutTypeOrdinal b) :: rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalArgumentException" fields) =>
        let jh' := st.jvmHeap.set addr (.instance "java/lang/IllegalArgumentException" (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        fnVal :: modeVal :: rest =>
      let (lazyAddr, h') := st.jvmHeap.alloc (.instance "kotlin/Lazy" [("mode", modeVal), ("fn", fnVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef lazyAddr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (sbeStringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", other :: .str s :: rest =>
      let eq := match other with | .str t => s == t | _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum", "ordinalOf",
        "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes;)I",
        .ext (.overlay x) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (overlayLayoutTypeOrdinal x) :: rest })
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum", "nameOf",
        "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes;)Ljava/lang/String;",
        .ext (.overlay x) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (overlayLayoutTypeName x) :: rest })
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum", "valueOf",
        "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes;",
        .str s :: _self :: rest =>
      match allOverlayLayoutTypes.find? (fun x => overlayLayoutTypeName x == s) with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .ext (.overlay x) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum", "compare",
        "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes;)I",
        .ext (.overlay b) :: .ext (.overlay a) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (overlayLayoutTypeOrdinal a - overlayLayoutTypeOrdinal b) :: rest })
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum", "getValues",
        "()Ljava/util/List;", _self :: rest =>
      match st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum"
          "values$delegate" with
      | some (.heapRef lazyAddr) =>
        match st.jvmHeap.get? lazyAddr with
        | some (.instance "kotlin/Lazy" fields) =>
          match fields.lookup "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _ => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/Lazy" fields) =>
        match fields.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      let (fnAddr, h') := st.jvmHeap.alloc
        (.instance "kotlin/jvm/functions/Function0" [("target", .str bsmArg)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef fnAddr :: st.stack, jvmHeap := h' })
    else .inr none

local instance : Jvm.HasDefaultIsZero sbeOverlayHooks := ⟨rfl⟩

theorem overlayLayoutTypes_companion_and_clinit_equiv (compVal : SbeOverlayVal) :
    let jhComp := (({} : Jvm.JvmHeap SbeOverlayExt).alloc
      (.instance "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion" [])).2
    let jhStatic := ({} : Jvm.JvmHeap SbeOverlayExt).setStatic
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion" "$$INSTANCE" compVal
    (∃ endSt,
      Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_Companion_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_Companion_clinit_prog
        (Jvm.initJvmState [] .null ()) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion"
        "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_clinit_prog
        (Jvm.initJvmState [] .null () jhStatic) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes"
        "Companion" = some compVal) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem overlayLayoutTypes_dataObjects_equiv :
    let mkHeap (cls : String) := ((({} : Jvm.JvmHeap SbeOverlayExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let hBottom := mkHeap "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets"
    let hAction := mkHeap "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard"
    let hInfo := mkHeap "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard"
    let hTop := mkHeap "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets"
    -- BottomInsets (5 methods)
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_BottomInsets_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () hBottom) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_BottomInsets_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "BottomInsets", s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_BottomInsets_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3189715566, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_BottomInsets_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () hBottom) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_BottomInsets_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () hBottom) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_BottomInsets_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s)) ∧
    -- CellUniverseActionCard (5 methods)
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () hAction) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "CellUniverseActionCard", s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3173382330, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () hAction) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () hAction) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseActionCard_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s)) ∧
    -- CellUniverseInfoCard (5 methods)
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () hInfo) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "CellUniverseInfoCard", s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3128518706, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () hInfo) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () hInfo) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_CellUniverseInfoCard_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s)) ∧
    -- TopInsets (5 methods)
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_TopInsets_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () hTop) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_TopInsets_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "TopInsets", s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 5 InteractiveCellUniverseOverlayLayoutTypes_TopInsets_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3513362014, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_TopInsets_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () hTop) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypes_TopInsets_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () hTop) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypes_TopInsets_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step)

private theorem sbeStepOverlayStringHashCode {pc : Nat} {s : String} {h : UInt32}
    {rest : List SbeOverlayVal} {locs : Nat → SbeOverlayVal} {jh : Jvm.JvmHeap SbeOverlayExt}
    (hh : sbeStringHashCode s = h) :
    Jvm.stepInstr sbeOverlayHooks (.invokevirtual "java/lang/String" "hashCode" "()I")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 h :: rest, locs, jh, ()⟩) := by
  change Sum.inl (some (⟨pc + 1, .i32 (sbeStringHashCode s) :: rest, locs, jh, ()⟩ : Jvm.JvmState SbeOverlayExt Unit)) = _
  rw [hh]

theorem overlayLayoutTypesSealedEnum_valueOf_equiv (self : SbeOverlayVal) (x : OverlayLayoutTypeModel) :
    ∃ endSt,
      Jvm.runJvmRes sbeOverlayHooks 50 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, self), (1, .str (overlayLayoutTypeName x))] .null ()) =
        some (.ext (.overlay x), endSt) := by
  have hhc : sbeStringHashCode (overlayLayoutTypeName x) = sbeOverlayNameHash x := by
    cases x <;> decide
  cases x <;> (
    jvm_to_fast
    dsimp only [Jvm.initJvmState, List.foldl, overlayLayoutTypeName]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr sbeOverlayHooks rfl (by simp)
      (sbeStepOverlayStringHashCode hhc) rfl]
    jvm_auto_step)

theorem overlayLayoutTypesSealedEnum_core_equiv (self : SbeOverlayVal)
    (x a b : OverlayLayoutTypeModel) :
    let jhInit := (({} : Jvm.JvmHeap SbeOverlayExt).alloc
      (.instance "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum" [])).2
    let jhVals := ((({} : Jvm.JvmHeap SbeOverlayExt).alloc (.instance "java/util/List" [])).2.alloc
      (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2.setStatic
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum" "values$delegate" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 10 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () jhInit) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_getValues_prog
      (Jvm.initJvmState [(0, self)] .null () jhVals) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 50 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.overlay x))] .null ()) =
      some (.i32 (overlayLayoutTypeOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 50 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.overlay x))] .null ()) =
      some (.str (overlayLayoutTypeName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_compare_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.overlay a)), (2, .ext (.overlay b))] .null ()) =
      some (.i32 (overlayLayoutTypeOrdinal a - overlayLayoutTypeOrdinal b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 50 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_values_delegate_lambda_0_prog
      (Jvm.initJvmState [] .null ()) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.objArray "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes"
        (allOverlayLayoutTypes.map (fun v => .ext (.overlay v))).toArray)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.overlay x))] .null ()) =
      some (.i32 (overlayLayoutTypeOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.overlay x))] .null ()) =
      some (.str (overlayLayoutTypeName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .str (overlayLayoutTypeName x))] .null ()) =
      some (.ext (.overlay x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.overlay a)), (2, .ext (.overlay b))] .null ()) =
      some (.i32 (overlayLayoutTypeOrdinal a - overlayLayoutTypeOrdinal b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 20 InteractiveCellUniverseOverlayLayoutTypesSealedEnum_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum"
        "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum"
        "values$delegate" = some (.heapRef 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, overlayLayoutTypeOrdinal]; jvm_auto_step)
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, overlayLayoutTypeName]; jvm_auto_step)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, overlayLayoutTypeName]; jvm_auto_step)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem overlayLayoutTypesSealedEnumKt_equiv (compAddr : Nat) (x : OverlayLayoutTypeModel) :
    let jhInst := ({} : Jvm.JvmHeap SbeOverlayExt).setStatic
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum" "INSTANCE" (.heapRef 99)
    let jhVals := (((({} : Jvm.JvmHeap SbeOverlayExt).alloc (.instance "java/util/List" [])).2.alloc
      (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2.setStatic
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum" "INSTANCE" (.heapRef 99)).setStatic
      "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum" "values$delegate" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypes_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .ext (.overlay x))] .null () jhInst) = some (.i32 (overlayLayoutTypeOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypes_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .ext (.overlay x))] .null () jhInst) = some (.str (overlayLayoutTypeName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypes_SealedEnumKt_getValues_prog
      (Jvm.initJvmState [(0, .heapRef compAddr)] .null () jhVals) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypes_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef compAddr)] .null () jhInst) = some (.heapRef 99, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeOverlayHooks 15 InteractiveCellUniverseOverlayLayoutTypes_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef compAddr), (1, .str (overlayLayoutTypeName x))] .null () jhInst) =
      some (.ext (.overlay x), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, overlayLayoutTypeName]; jvm_auto_step)

theorem overlayLayoutTypesSealedEnum_bijection (x : OverlayLayoutTypeModel) :
    allOverlayLayoutTypes[(overlayLayoutTypeOrdinal x).toNat]? = some x ∧
    allOverlayLayoutTypes.find? (fun y => overlayLayoutTypeName y == overlayLayoutTypeName x) = some x := by
  cases x <;> decide

/-! ### Part 3: `CellUniverseActionCardLayoutTypes*` + `SealedEnum` + `_SealedEnumKt` (30 methods) -/

/-- Mathematical model of `CellUniverseActionCardLayoutTypes`. -/
inductive ActionCardLayoutTypeModel where
  | actionControlRow
  | navContainer
  deriving Repr, DecidableEq, Inhabited

/-- Canonical ordinal assigned by `CellUniverseActionCardLayoutTypesSealedEnum.ordinalOf`. -/
def actionCardLayoutTypeOrdinal : ActionCardLayoutTypeModel → UInt32
  | .actionControlRow => 0
  | .navContainer => 1

/-- Canonical name assigned by `CellUniverseActionCardLayoutTypesSealedEnum.nameOf`. -/
def actionCardLayoutTypeName : ActionCardLayoutTypeModel → String
  | .actionControlRow => "CellUniverseActionCardLayoutTypes_ActionControlRow"
  | .navContainer => "CellUniverseActionCardLayoutTypes_NavContainer"

/-- Canonical ordered list of all 2 `CellUniverseActionCardLayoutTypes` entries. -/
def allActionCardLayoutTypes : List ActionCardLayoutTypeModel :=
  [.actionControlRow, .navContainer]

inductive SbeActionCardExt where
  | cardLayout (v : ActionCardLayoutTypeModel)
  deriving Repr, DecidableEq, Inhabited

abbrev SbeActionCardVal := Jvm.JvmVal SbeActionCardExt

private def sbeActionCardCheckInstanceOf (cls : String) (v : SbeActionCardVal) : Bool :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes", .ext (.cardLayout _) => true
  | "java/lang/Object", .ext (.cardLayout _) => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow",
      .ext (.cardLayout .actionControlRow) => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer",
      .ext (.cardLayout .navContainer) => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def sbeActionCardIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow",
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes" => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer",
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes" => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum",
      "com/livefront/sealedenum/SealedEnum" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def sbeActionCardHooks : Jvm.JvmHooks SbeActionCardExt Unit where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := sbeActionCardIsSubtypeOf
  checkInstanceOf := sbeActionCardCheckInstanceOf
  checkCast := fun cls v =>
    match v with
    | .null => some .null
    | _ => if sbeActionCardCheckInstanceOf cls v then some v else none
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow", "INSTANCE" =>
      some (.ext (.cardLayout .actionControlRow))
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer", "INSTANCE" =>
      some (.ext (.cardLayout .navContainer))
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.str "LazyThreadSafetyMode.PUBLICATION")
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$Companion", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum", "<init>", "()V",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
      | _ => .inr none
    | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
        .ext (.cardLayout b) :: .ext (.cardLayout a) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (actionCardLayoutTypeOrdinal a - actionCardLayoutTypeOrdinal b) :: rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalArgumentException" fields) =>
        let jh' := st.jvmHeap.set addr (.instance "java/lang/IllegalArgumentException" (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        fnVal :: modeVal :: rest =>
      let (lazyAddr, h') := st.jvmHeap.alloc (.instance "kotlin/Lazy" [("mode", modeVal), ("fn", fnVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef lazyAddr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum", "ordinalOf",
        "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes;)I",
        .ext (.cardLayout x) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (actionCardLayoutTypeOrdinal x) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum", "nameOf",
        "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes;)Ljava/lang/String;",
        .ext (.cardLayout x) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (actionCardLayoutTypeName x) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum", "valueOf",
        "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes;",
        .str s :: _self :: rest =>
      match allActionCardLayoutTypes.find? (fun x => actionCardLayoutTypeName x == s) with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .ext (.cardLayout x) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum", "compare",
        "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes;Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes;)I",
        .ext (.cardLayout b) :: .ext (.cardLayout a) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (actionCardLayoutTypeOrdinal a - actionCardLayoutTypeOrdinal b) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum", "getValues",
        "()Ljava/util/List;", _self :: rest =>
      match st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum"
          "values$delegate" with
      | some (.heapRef lazyAddr) =>
        match st.jvmHeap.get? lazyAddr with
        | some (.instance "kotlin/Lazy" fields) =>
          match fields.lookup "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _ => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/Lazy" fields) =>
        match fields.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      let (fnAddr, h') := st.jvmHeap.alloc
        (.instance "kotlin/jvm/functions/Function0" [("target", .str bsmArg)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef fnAddr :: st.stack, jvmHeap := h' })
    else .inr none

local instance : Jvm.HasDefaultIsZero sbeActionCardHooks := ⟨rfl⟩

theorem actionCardLayoutTypes_companion_and_dataObjects_equiv (compVal : SbeActionCardVal) :
    let jhComp := (({} : Jvm.JvmHeap SbeActionCardExt).alloc
      (.instance "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$Companion" [])).2
    let jhStatic := ({} : Jvm.JvmHeap SbeActionCardExt).setStatic
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$Companion" "$$INSTANCE" compVal
    let mkHeap (cls : String) := ((({} : Jvm.JvmHeap SbeActionCardExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let hRow := mkHeap "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow"
    let hNav := mkHeap "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer"
    -- Interface & Companion (3 methods)
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_Companion_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhComp) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_Companion_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$Companion" "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_clinit_prog (Jvm.initJvmState [] .null () jhStatic) = some (.unit, s) ∧
      s.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes" "Companion" = some compVal) ∧
    -- ActionControlRow (5 methods)
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_ActionControlRow_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () hRow) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 5 CellUniverseActionCardLayoutTypes_ActionControlRow_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "ActionControlRow", s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 5 CellUniverseActionCardLayoutTypes_ActionControlRow_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3392168656, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 20 CellUniverseActionCardLayoutTypes_ActionControlRow_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () hRow) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 20 CellUniverseActionCardLayoutTypes_ActionControlRow_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () hRow) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_ActionControlRow_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s)) ∧
    -- NavContainer (5 methods)
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_NavContainer_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () hNav) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 5 CellUniverseActionCardLayoutTypes_NavContainer_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "NavContainer", s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 5 CellUniverseActionCardLayoutTypes_NavContainer_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3696955867, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 20 CellUniverseActionCardLayoutTypes_NavContainer_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () hNav) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 20 CellUniverseActionCardLayoutTypes_NavContainer_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () hNav) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypes_NavContainer_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem actionCardLayoutTypesSealedEnum_core_equiv (self : SbeActionCardVal)
    (x a b : ActionCardLayoutTypeModel) :
    let jhInit := (({} : Jvm.JvmHeap SbeActionCardExt).alloc
      (.instance "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum" [])).2
    let jhVals := ((({} : Jvm.JvmHeap SbeActionCardExt).alloc (.instance "java/util/List" [])).2.alloc
      (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2.setStatic
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum" "values$delegate" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 10 CellUniverseActionCardLayoutTypesSealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () jhInit) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypesSealedEnum_getValues_prog
      (Jvm.initJvmState [(0, self)] .null () jhVals) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 35 CellUniverseActionCardLayoutTypesSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.cardLayout x))] .null ()) =
      some (.i32 (actionCardLayoutTypeOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 35 CellUniverseActionCardLayoutTypesSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.cardLayout x))] .null ()) =
      some (.str (actionCardLayoutTypeName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 35 CellUniverseActionCardLayoutTypesSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, self), (1, .str (actionCardLayoutTypeName x))] .null ()) =
      some (.ext (.cardLayout x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypesSealedEnum_compare_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.cardLayout a)), (2, .ext (.cardLayout b))] .null ()) =
      some (.i32 (actionCardLayoutTypeOrdinal a - actionCardLayoutTypeOrdinal b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 35 CellUniverseActionCardLayoutTypesSealedEnum_values_delegate_lambda_0_prog
      (Jvm.initJvmState [] .null ()) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.objArray "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes"
        (allActionCardLayoutTypes.map (fun v => .ext (.cardLayout v))).toArray)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypesSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.cardLayout x))] .null ()) =
      some (.i32 (actionCardLayoutTypeOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypesSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.cardLayout x))] .null ()) =
      some (.str (actionCardLayoutTypeName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypesSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .str (actionCardLayoutTypeName x))] .null ()) =
      some (.ext (.cardLayout x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypesSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.cardLayout a)), (2, .ext (.cardLayout b))] .null ()) =
      some (.i32 (actionCardLayoutTypeOrdinal a - actionCardLayoutTypeOrdinal b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 20 CellUniverseActionCardLayoutTypesSealedEnum_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum"
        "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum"
        "values$delegate" = some (.heapRef 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, actionCardLayoutTypeOrdinal]; jvm_auto_step)
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, actionCardLayoutTypeName]; jvm_auto_step)
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, actionCardLayoutTypeName]; jvm_auto_step)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, actionCardLayoutTypeName]; jvm_auto_step)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem actionCardLayoutTypesSealedEnumKt_equiv (compAddr : Nat) (x : ActionCardLayoutTypeModel) :
    let jhInst := ({} : Jvm.JvmHeap SbeActionCardExt).setStatic
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum" "INSTANCE" (.heapRef 99)
    let jhVals := (((({} : Jvm.JvmHeap SbeActionCardExt).alloc (.instance "java/util/List" [])).2.alloc
      (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2.setStatic
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum" "INSTANCE" (.heapRef 99)).setStatic
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum" "values$delegate" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypes_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .ext (.cardLayout x))] .null () jhInst) = some (.i32 (actionCardLayoutTypeOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypes_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .ext (.cardLayout x))] .null () jhInst) = some (.str (actionCardLayoutTypeName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypes_SealedEnumKt_getValues_prog
      (Jvm.initJvmState [(0, .heapRef compAddr)] .null () jhVals) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypes_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef compAddr)] .null () jhInst) = some (.heapRef 99, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeActionCardHooks 15 CellUniverseActionCardLayoutTypes_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef compAddr), (1, .str (actionCardLayoutTypeName x))] .null () jhInst) =
      some (.ext (.cardLayout x), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, actionCardLayoutTypeName]; jvm_auto_step)

theorem actionCardLayoutTypesSealedEnum_bijection (x : ActionCardLayoutTypeModel) :
    allActionCardLayoutTypes[(actionCardLayoutTypeOrdinal x).toNat]? = some x ∧
    allActionCardLayoutTypes.find? (fun y => actionCardLayoutTypeName y == actionCardLayoutTypeName x) = some x := by
  cases x <;> decide

/-! ### Part 4: `ToolDropdownOption*` + `SealedEnum` + `_SealedEnumKt` (57 methods) -/

/-- Mathematical model of `ToolDropdownOption`. -/
inductive ToolDropdownOptionModel where
  | pan
  | draw
  | erase
  | select
  | noneOpt
  deriving Repr, DecidableEq, Inhabited

/-- Canonical ordinal assigned by `ToolDropdownOptionSealedEnum.ordinalOf`. -/
def toolDropdownOptionOrdinal : ToolDropdownOptionModel → UInt32
  | .pan => 0
  | .draw => 1
  | .erase => 2
  | .select => 3
  | .noneOpt => 4

/-- Canonical name assigned by `ToolDropdownOptionSealedEnum.nameOf`. -/
def toolDropdownOptionName : ToolDropdownOptionModel → String
  | .pan => "ToolDropdownOption_Pan"
  | .draw => "ToolDropdownOption_Draw"
  | .erase => "ToolDropdownOption_Erase"
  | .select => "ToolDropdownOption_Select"
  | .noneOpt => "ToolDropdownOption_None"

/-- Canonical ordered list of all 5 `ToolDropdownOption` entries. -/
def allToolDropdownOptions : List ToolDropdownOptionModel :=
  [.pan, .draw, .erase, .select, .noneOpt]

private def sbeToolNameHash : ToolDropdownOptionModel → UInt32
  | .pan => 165955708
  | .draw => 849318213
  | .erase => 559984325
  | .select => 568761533
  | .noneOpt => 849613625

inductive SbeToolExt where
  | tool (v : ToolDropdownOptionModel)
  | stringsSingleton
  | editPaneSingletons
  | paramStr (key : String)
  | iconLambda (key : String)
  deriving Repr, DecidableEq, Inhabited

abbrev SbeToolVal := Jvm.JvmVal SbeToolExt

private def sbeToolCheckInstanceOf (cls : String) (v : SbeToolVal) : Bool :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption", .ext (.tool _) => true
  | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", .ext (.tool _) => true
  | "java/lang/Object", .ext (.tool _) => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan", .ext (.tool .pan) => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw", .ext (.tool .draw) => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase", .ext (.tool .erase) => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select", .ext (.tool .select) => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None", .ext (.tool .noneOpt) => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def sbeToolIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan",
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw",
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase",
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select",
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None",
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption",
      "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => true
  | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum",
      "com/livefront/sealedenum/SealedEnum" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def sbeToolBaseHooks : Jvm.JvmHooks SbeToolExt Unit where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := sbeToolIsSubtypeOf
  checkInstanceOf := sbeToolCheckInstanceOf
  checkCast := fun cls v =>
    match v with
    | .null => some .null
    | _ => if sbeToolCheckInstanceOf cls v then some v else none
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan", "INSTANCE" =>
      some (.ext (.tool .pan))
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw", "INSTANCE" =>
      some (.ext (.tool .draw))
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase", "INSTANCE" =>
      some (.ext (.tool .erase))
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select", "INSTANCE" =>
      some (.ext (.tool .select))
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None", "INSTANCE" =>
      some (.ext (.tool .noneOpt))
    | "com/alexvanyo/composelife/ui/app/resources/Strings", "INSTANCE" =>
      some (.ext .stringsSingleton)
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt", "INSTANCE" =>
      some (.ext .editPaneSingletons)
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.str "LazyThreadSafetyMode.PUBLICATION")
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption", "getLeadingIcon",
        "()Lkotlin/jvm/functions/Function2;", _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Companion", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select", "<init>", "()V",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum", "<init>", "()V",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest }) else .inr none
      | _ => .inr none
    | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
        .ext (.tool b) :: .ext (.tool a) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (toolDropdownOptionOrdinal a - toolDropdownOptionOrdinal b) :: rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalArgumentException" fields) =>
        let jh' := st.jvmHeap.set addr (.instance "java/lang/IllegalArgumentException" (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getDraw",
        "(Lcom/alexvanyo/composelife/ui/app/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Draw") :: rest })
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getErase",
        "(Lcom/alexvanyo/composelife/ui/app/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Erase") :: rest })
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getNone",
        "(Lcom/alexvanyo/composelife/ui/app/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "None") :: rest })
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getPan",
        "(Lcom/alexvanyo/composelife/ui/app/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Pan") :: rest })
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt", "getSelect",
        "(Lcom/alexvanyo/composelife/ui/app/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Select") :: rest })
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        fnVal :: modeVal :: rest =>
      let (lazyAddr, h') := st.jvmHeap.alloc (.instance "kotlin/Lazy" [("mode", modeVal), ("fn", fnVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef lazyAddr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (sbeStringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", other :: .str s :: rest =>
      let eq := match other with | .str t => s == t | _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt",
        "getLambda$2146446317$ComposeLife_ui_app", "()Lkotlin/jvm/functions/Function2;",
        .ext .editPaneSingletons :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iconLambda "Draw") :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt",
        "getLambda$914332403$ComposeLife_ui_app", "()Lkotlin/jvm/functions/Function2;",
        .ext .editPaneSingletons :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iconLambda "Erase") :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt",
        "getLambda$853891041$ComposeLife_ui_app", "()Lkotlin/jvm/functions/Function2;",
        .ext .editPaneSingletons :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iconLambda "None") :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt",
        "getLambda$-1805247254$ComposeLife_ui_app", "()Lkotlin/jvm/functions/Function2;",
        .ext .editPaneSingletons :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iconLambda "Pan") :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt",
        "getLambda$548815909$ComposeLife_ui_app", "()Lkotlin/jvm/functions/Function2;",
        .ext .editPaneSingletons :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iconLambda "Select") :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum", "ordinalOf",
        "(Lcom/alexvanyo/composelife/ui/app/action/ToolDropdownOption;)I",
        .ext (.tool x) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (toolDropdownOptionOrdinal x) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum", "nameOf",
        "(Lcom/alexvanyo/composelife/ui/app/action/ToolDropdownOption;)Ljava/lang/String;",
        .ext (.tool x) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (toolDropdownOptionName x) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum", "valueOf",
        "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/app/action/ToolDropdownOption;",
        .str s :: _self :: rest =>
      match allToolDropdownOptions.find? (fun x => toolDropdownOptionName x == s) with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .ext (.tool x) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum", "compare",
        "(Lcom/alexvanyo/composelife/ui/app/action/ToolDropdownOption;Lcom/alexvanyo/composelife/ui/app/action/ToolDropdownOption;)I",
        .ext (.tool b) :: .ext (.tool a) :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (toolDropdownOptionOrdinal a - toolDropdownOptionOrdinal b) :: rest })
    | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum", "getValues",
        "()Ljava/util/List;", _self :: rest =>
      match st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum"
          "values$delegate" with
      | some (.heapRef lazyAddr) =>
        match st.jvmHeap.get? lazyAddr with
        | some (.instance "kotlin/Lazy" fields) =>
          match fields.lookup "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _ => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/Lazy" fields) =>
        match fields.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      let (fnAddr, h') := st.jvmHeap.alloc
        (.instance "kotlin/jvm/functions/Function0" [("target", .str bsmArg)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef fnAddr :: st.stack, jvmHeap := h' })
    else .inr none

private def sbeToolHooks : Jvm.JvmHooks SbeToolExt Unit :=
  { sbeToolBaseHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption",
          "access$getLeadingIcon$jd",
          "(Lcom/alexvanyo/composelife/ui/app/action/ToolDropdownOption;)Lkotlin/jvm/functions/Function2;",
          obj :: rest =>
        match Jvm.runJvmResFast sbeToolBaseHooks 10 ToolDropdownOption_access_getLeadingIcon_jd_prog 0
            ToolDropdownOption_access_getLeadingIcon_jd_prog
            (Jvm.initJvmState [(0, obj)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => sbeToolBaseHooks.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero sbeToolHooks := ⟨rfl⟩

theorem toolDropdownOption_interface_and_companion_equiv (compVal : SbeToolVal) (x : ToolDropdownOptionModel) :
    let jhComp := (({} : Jvm.JvmHeap SbeToolExt).alloc
      (.instance "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Companion" [])).2
    let jhStatic := ({} : Jvm.JvmHeap SbeToolExt).setStatic
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Companion" "$$INSTANCE" compVal
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_access_getLeadingIcon_jd_prog
      (Jvm.initJvmState [(0, .ext (.tool x))] .null ()) = some (.null, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOption_DefaultImpls_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .ext (.tool x))] .null ()) = some (.null, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_Companion_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () jhComp) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_Companion_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Companion" "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_clinit_prog
      (Jvm.initJvmState [] .null () jhStatic) = some (.unit, s) ∧
      s.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" "Companion" = some compVal) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem toolDropdownOption_draw_equiv :
    let cls := "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw"
    let jh1 := ((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let jhStat := (jh1.setStatic cls "displayText" (.ext (.paramStr "Draw"))).setStatic cls "leadingIcon" (.ext (.iconLambda "Draw"))
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_Draw_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Draw_getDisplayText_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.paramStr "Draw"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Draw_getLeadingIcon_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.iconLambda "Draw"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Draw_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "Draw", s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Draw_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 652194435, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Draw_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Draw_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Draw_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cls "displayText" = some (.ext (.paramStr "Draw")) ∧
      s.jvmHeap.getStatic? cls "leadingIcon" = some (.ext (.iconLambda "Draw"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem toolDropdownOption_erase_equiv :
    let cls := "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase"
    let jh1 := ((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let jhStat := (jh1.setStatic cls "displayText" (.ext (.paramStr "Erase"))).setStatic cls "leadingIcon" (.ext (.iconLambda "Erase"))
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_Erase_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Erase_getDisplayText_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.paramStr "Erase"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Erase_getLeadingIcon_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.iconLambda "Erase"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Erase_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "Erase", s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Erase_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 3039081799, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Erase_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Erase_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Erase_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cls "displayText" = some (.ext (.paramStr "Erase")) ∧
      s.jvmHeap.getStatic? cls "leadingIcon" = some (.ext (.iconLambda "Erase"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem toolDropdownOption_none_equiv :
    let cls := "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None"
    let jh1 := ((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let jhStat := (jh1.setStatic cls "displayText" (.ext (.paramStr "None"))).setStatic cls "leadingIcon" (.ext (.iconLambda "None"))
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_None_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_None_getDisplayText_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.paramStr "None"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_None_getLeadingIcon_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.iconLambda "None"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_None_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "None", s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_None_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 652489847, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_None_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_None_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_None_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cls "displayText" = some (.ext (.paramStr "None")) ∧
      s.jvmHeap.getStatic? cls "leadingIcon" = some (.ext (.iconLambda "None"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem toolDropdownOption_pan_equiv :
    let cls := "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan"
    let jh1 := ((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let jhStat := (jh1.setStatic cls "displayText" (.ext (.paramStr "Pan"))).setStatic cls "leadingIcon" (.ext (.iconLambda "Pan"))
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_Pan_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Pan_getDisplayText_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.paramStr "Pan"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Pan_getLeadingIcon_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.iconLambda "Pan"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Pan_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "Pan", s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Pan_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 1822164862, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Pan_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Pan_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Pan_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cls "displayText" = some (.ext (.paramStr "Pan")) ∧
      s.jvmHeap.getStatic? cls "leadingIcon" = some (.ext (.iconLambda "Pan"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem toolDropdownOption_select_equiv :
    let cls := "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select"
    let jh1 := ((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    let jhStat := (jh1.setStatic cls "displayText" (.ext (.paramStr "Select"))).setStatic cls "leadingIcon" (.ext (.iconLambda "Select"))
    (∃ s, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOption_Select_init_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Select_getDisplayText_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.paramStr "Select"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Select_getLeadingIcon_prog (Jvm.initJvmState [(0, .heapRef 0)] .null () jhStat) = some (.ext (.iconLambda "Select"), s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Select_toString_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.str "Select", s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 5 ToolDropdownOption_Select_hashCode_prog (Jvm.initJvmState [(0, .heapRef 0)] .null ()) = some (.i32 111371899, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Select_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] .null () jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Select_equals_prog (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null () jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOption_Select_clinit_prog (Jvm.initJvmState [] .null ()) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cls "displayText" = some (.ext (.paramStr "Select")) ∧
      s.jvmHeap.getStatic? cls "leadingIcon" = some (.ext (.iconLambda "Select"))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

private theorem sbeStepToolStringHashCode {pc : Nat} {s : String} {h : UInt32}
    {rest : List SbeToolVal} {locs : Nat → SbeToolVal} {jh : Jvm.JvmHeap SbeToolExt}
    (hh : sbeStringHashCode s = h) :
    Jvm.stepInstr sbeToolHooks (.invokevirtual "java/lang/String" "hashCode" "()I")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 h :: rest, locs, jh, ()⟩) := by
  change Sum.inl (some (⟨pc + 1, .i32 (sbeStringHashCode s) :: rest, locs, jh, ()⟩ : Jvm.JvmState SbeToolExt Unit)) = _
  rw [hh]

theorem toolDropdownOptionSealedEnum_valueOf_equiv (self : SbeToolVal) (x : ToolDropdownOptionModel) :
    ∃ endSt,
      Jvm.runJvmRes sbeToolHooks 60 ToolDropdownOptionSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, self), (1, .str (toolDropdownOptionName x))] .null ()) =
        some (.ext (.tool x), endSt) := by
  have hhc : sbeStringHashCode (toolDropdownOptionName x) = sbeToolNameHash x := by
    cases x <;> decide
  cases x <;> (
    jvm_to_fast
    dsimp only [Jvm.initJvmState, List.foldl, toolDropdownOptionName]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr sbeToolHooks rfl (by simp)
      (sbeStepToolStringHashCode hhc) rfl]
    jvm_auto_step)

theorem toolDropdownOptionSealedEnum_core_equiv (self : SbeToolVal)
    (x a b : ToolDropdownOptionModel) :
    let jhInit := (({} : Jvm.JvmHeap SbeToolExt).alloc
      (.instance "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum" [])).2
    let jhVals := ((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance "java/util/List" [])).2.alloc
      (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2.setStatic
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum" "values$delegate" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 10 ToolDropdownOptionSealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () jhInit) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOptionSealedEnum_getValues_prog
      (Jvm.initJvmState [(0, self)] .null () jhVals) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 60 ToolDropdownOptionSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.tool x))] .null ()) =
      some (.i32 (toolDropdownOptionOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 60 ToolDropdownOptionSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.tool x))] .null ()) =
      some (.str (toolDropdownOptionName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOptionSealedEnum_compare_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.tool a)), (2, .ext (.tool b))] .null ()) =
      some (.i32 (toolDropdownOptionOrdinal a - toolDropdownOptionOrdinal b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 60 ToolDropdownOptionSealedEnum_values_delegate_lambda_0_prog
      (Jvm.initJvmState [] .null ()) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.objArray "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption"
        (allToolDropdownOptions.map (fun v => .ext (.tool v))).toArray)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOptionSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.tool x))] .null ()) =
      some (.i32 (toolDropdownOptionOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOptionSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.tool x))] .null ()) =
      some (.str (toolDropdownOptionName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOptionSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, self), (1, .str (toolDropdownOptionName x))] .null ()) =
      some (.ext (.tool x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOptionSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, self), (1, .ext (.tool a)), (2, .ext (.tool b))] .null ()) =
      some (.i32 (toolDropdownOptionOrdinal a - toolDropdownOptionOrdinal b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 20 ToolDropdownOptionSealedEnum_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum"
        "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum"
        "values$delegate" = some (.heapRef 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, toolDropdownOptionOrdinal]; jvm_auto_step)
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, toolDropdownOptionName]; jvm_auto_step)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, toolDropdownOptionName]; jvm_auto_step)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem toolDropdownOptionSealedEnumKt_equiv (compAddr : Nat) (x : ToolDropdownOptionModel) :
    let jhInst := ({} : Jvm.JvmHeap SbeToolExt).setStatic
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum" "INSTANCE" (.heapRef 99)
    let jhVals := (((({} : Jvm.JvmHeap SbeToolExt).alloc (.instance "java/util/List" [])).2.alloc
      (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2.setStatic
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum" "INSTANCE" (.heapRef 99)).setStatic
      "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum" "values$delegate" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOption_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .ext (.tool x))] .null () jhInst) = some (.i32 (toolDropdownOptionOrdinal x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOption_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .ext (.tool x))] .null () jhInst) = some (.str (toolDropdownOptionName x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOption_SealedEnumKt_getValues_prog
      (Jvm.initJvmState [(0, .heapRef compAddr)] .null () jhVals) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOption_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef compAddr)] .null () jhInst) = some (.heapRef 99, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeToolHooks 15 ToolDropdownOption_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef compAddr), (1, .str (toolDropdownOptionName x))] .null () jhInst) =
      some (.ext (.tool x), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases x <;> (jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, toolDropdownOptionName]; jvm_auto_step)

theorem toolDropdownOptionSealedEnum_bijection (x : ToolDropdownOptionModel) :
    allToolDropdownOptions[(toolDropdownOptionOrdinal x).toNat]? = some x ∧
    allToolDropdownOptions.find? (fun y => toolDropdownOptionName y == toolDropdownOptionName x) = some x := by
  cases x <;> decide

/-! ### Part 5: `CellUniverseInfoCardContent` & `CellUniverseInfoCardStateKt` (11 methods) -/

/-- Abstract `TargetState<Boolean, *>` model tracking the base target and optional `or` boolean flag. -/
structure SbeTargetStateModel where
  base : Bool
  orFlag : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Specification of `TargetStateKt.or(ts, b)`. -/
def sbeTargetStateOr (ts : SbeTargetStateModel) (b : Bool) : SbeTargetStateModel :=
  { ts with orFlag := ts.orFlag || b }

inductive SbeInfoCardExt where
  | targetState (ts : SbeTargetStateModel)
  | setExpandedFn (id : Nat)
  | composer
  | infoItem (checked : Bool)
  | infoItemList (items : List Bool)
  | infoItemIter
  deriving Repr, DecidableEq, Inhabited

structure SbeInfoCardHeap where
  iterRem : List Bool := []
  lastExpanded : Option Bool := none
  traceActive : Bool := false
  traceStarted : Bool := false
  traceEnded : Bool := false
  deriving Repr, DecidableEq, Inhabited

abbrev SbeInfoCardVal := Jvm.JvmVal SbeInfoCardExt

private def sbeInfoCardCheckInstanceOf (cls : String) (v : SbeInfoCardVal) : Bool :=
  match cls, v with
  | "java/util/Collection", .ext (.infoItemList _) => true
  | "java/lang/Iterable", .ext (.infoItemList _) => true
  | "java/util/List", .ext (.infoItemList _) => true
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", .ext (.infoItem _) => true
  | "java/lang/Object", .ext _ => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def sbeInfoCardIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1",
      "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def sbeInfoCardBaseHooks : Jvm.JvmHooks SbeInfoCardExt SbeInfoCardHeap where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := sbeInfoCardIsSubtypeOf
  checkInstanceOf := sbeInfoCardCheckInstanceOf
  checkCast := fun cls v =>
    match v with
    | .null => some .null
    | _ => if sbeInfoCardCheckInstanceOf cls v then some v else none
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/util/TargetStateKt", "or",
        "(Lcom/alexvanyo/composelife/ui/util/TargetState;Z)Lcom/alexvanyo/composelife/ui/util/TargetState;",
        condVal :: .ext (.targetState ts) :: rest =>
      match condVal.asI32? with
      | some c =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.targetState (sbeTargetStateOr ts (c != 0))) :: rest })
      | none => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
        .str _ :: _key :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.traceActive then 1 else 0) :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: _dirty2 :: _dirty1 :: _key :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with traceStarted := true } })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with traceEnded := true } })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "isChecked", "()Z",
        .ext (.infoItem b) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/util/Collection", "isEmpty", "()Z", .ext (.infoItemList items) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if items.isEmpty then 1 else 0) :: rest })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.infoItemList items) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .infoItemIter :: rest, heap := { st.heap with iterRem := items } })
    | "java/util/Iterator", "hasNext", "()Z", .ext .infoItemIter :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.iterRem.isEmpty then 0 else 1) :: rest })
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .ext .infoItemIter :: rest =>
      match st.heap.iterRem with
      | b :: rem =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.infoItem b) :: rest, heap := { st.heap with iterRem := rem } })
      | [] => .inr none
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedBool b :: .ext (.setExpandedFn _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .unit :: rest, heap := { st.heap with lastExpanded := some b } })
    | _, _, _, _ => .inr none

private def sbeInfoCardHooks : Jvm.JvmHooks SbeInfoCardExt SbeInfoCardHeap :=
  let h1 : Jvm.JvmHooks SbeInfoCardExt SbeInfoCardHeap :=
    { sbeInfoCardBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1",
            "<init>", "(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/util/TargetState;)V",
            tsVal :: fnVal :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast sbeInfoCardBaseHooks 15
              CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_init_prog 0
              CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_init_prog
              (Jvm.initJvmState [(0, .heapRef addr), (1, fnVal), (2, tsVal)] .null st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | _ => .inr none
        | _, _, _, _ => sbeInfoCardBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState", "setIsExpanded", "(Z)V",
            bVal :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast sbeInfoCardBaseHooks 15
              CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_setIsExpanded_prog 0
              CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_setIsExpanded_prog
              (Jvm.initJvmState [(0, .heapRef addr), (1, bVal)] .null st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState", "getExpandedTargetState",
            "()Lcom/alexvanyo/composelife/ui/util/TargetState;", .heapRef addr :: rest =>
          match Jvm.runJvmResFast sbeInfoCardBaseHooks 15
              CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_getExpandedTargetState_prog 0
              CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_getExpandedTargetState_prog
              (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _, _, _ => sbeInfoCardBaseHooks.stepInvokeInterface st cls method desc }
  { h1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent", "getExpandedTargetState",
          "()Lcom/alexvanyo/composelife/ui/util/TargetState;", .heapRef addr :: rest =>
        match Jvm.runJvmResFast h1 15 CellUniverseInfoCardContent_getExpandedTargetState_prog 0
            CellUniverseInfoCardContent_getExpandedTargetState_prog
            (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap st.jvmHeap) with
        | some (ret, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero sbeInfoCardHooks := ⟨rfl⟩

theorem rememberCellUniverseInfoCardState_equiv
    (fnId : Nat) (ts : SbeTargetStateModel) (b : Bool) (traceActive : Bool) :
    (∃ endSt,
      Jvm.runJvmRes sbeInfoCardHooks 40 CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_prog
        (Jvm.initJvmState [(0, .ext (.setExpandedFn fnId)), (1, .ext (.targetState ts)),
          (2, .ext .composer), (3, .i32 0)] .null { traceActive := traceActive }) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.traceStarted = traceActive ∧
      endSt.heap.traceEnded = traceActive ∧
      (∃ st2,
        Jvm.runJvmRes sbeInfoCardHooks 15
          CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_getExpandedTargetState_prog
          (Jvm.initJvmState [(0, .heapRef 0)] .null endSt.heap endSt.jvmHeap) =
          some (.ext (.targetState ts), st2)) ∧
      (∃ st3,
        Jvm.runJvmRes sbeInfoCardHooks 15
          CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_setIsExpanded_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 (if b then 1 else 0))] .null endSt.heap endSt.jvmHeap) =
          some (.unit, st3) ∧
        st3.heap.lastExpanded = some b)) ∧
    (∃ endSt,
      Jvm.runJvmRes sbeInfoCardHooks 15
        CellUniverseInfoCardStateKt_rememberCellUniverseInfoCardState_1_init_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.setExpandedFn fnId)), (2, .ext (.targetState ts))] .null {}
          { objects := #[.instance
              "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1" []] }) =
        some (.unit, endSt)) := by
  constructor
  · cases traceActive <;> cases b <;> (
      jvm_to_fast
      · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
        · jvm_to_fast
          · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
          · rfl)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem cellUniverseInfoCardContent_basic_equiv
    (fnId : Nat) (ts : SbeTargetStateModel) (items : List Bool) (b : Bool) :
    let jh0 : Jvm.JvmHeap SbeInfoCardExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1"
            [("$setIsExpanded", .ext (.setExpandedFn fnId)), ("$expandedTargetState", .ext (.targetState ts))],
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" []
        ] }
    let jhInit : Jvm.JvmHeap SbeInfoCardExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1"
            [("$setIsExpanded", .ext (.setExpandedFn fnId)), ("$expandedTargetState", .ext (.targetState ts))],
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent"
            [("cellUniverseInfoCardState", .heapRef 0), ("cellUniverseInfoItemContents", .ext (.infoItemList items))]
        ] }
    (∃ endSt, Jvm.runJvmRes sbeInfoCardHooks 20 CellUniverseInfoCardContent_init_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.infoItemList items))] .null {} jh0) =
      some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeInfoCardHooks 10 CellUniverseInfoCardContent_getCellUniverseInfoItemContents_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} jhInit) = some (.ext (.infoItemList items), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeInfoCardHooks 15 CellUniverseInfoCardContent_setIsExpanded_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .i32 (if b then 1 else 0))] .null {} jhInit) = some (.unit, endSt) ∧
      endSt.heap.lastExpanded = some b) ∧
    (∃ endSt, Jvm.runJvmRes sbeInfoCardHooks 15 CellUniverseInfoCardContent_getExpandedTargetState_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} jhInit) = some (.ext (.targetState ts), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sbeInfoCardHooks 5 CellUniverseInfoCardContent_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases b <;> (
      jvm_to_fast
      · dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
      · rfl)
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl]; jvm_auto_step

private theorem sbeUnpackRun {α β : Type} {x : Option (α × β)} {a : α}
    (h : ∃ b, x = some (a, b)) : x = some (a, h.choose) := h.choose_spec

private theorem sbeStepInfoAload {pc idx : Nat} {v : SbeInfoCardVal}
    {stk : List SbeInfoCardVal} {locs : Nat → SbeInfoCardVal}
    {jh : Jvm.JvmHeap SbeInfoCardExt} {hp : SbeInfoCardHeap}
    (h : locs idx = v) :
    Jvm.stepInstr sbeInfoCardHooks (.aload idx) ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  change Sum.inl (some (⟨pc + 1, locs idx :: stk, locs, jh, hp⟩ : Jvm.JvmState SbeInfoCardExt SbeInfoCardHeap)) = _
  rw [h]

private theorem sbeEditingLoop_aux
    (ts : SbeTargetStateModel) (jh : Jvm.JvmHeap SbeInfoCardExt)
    (locs : Nat → SbeInfoCardVal)
    (hLoc3 : locs 3 = .ext .infoItemIter)
    (hLoc7 : locs 7 = .ext (.targetState ts))
    (rem : List Bool) (hp : SbeInfoCardHeap) (hRem : hp.iterRem = rem) :
    ∃ endSt,
      Jvm.runJvmResFast sbeInfoCardHooks (14 * rem.length + 10)
        CellUniverseInfoCardContent_getEditingTargetState_prog 21
        (CellUniverseInfoCardContent_getEditingTargetState_prog.drop 21)
        ⟨21, [], locs, jh, hp⟩ =
        some (.ext (.targetState (sbeTargetStateOr ts (rem.all (!·)))), endSt) := by
  induction rem generalizing locs hp with
  | nil =>
    cases hp; dsimp only at hRem; subst hRem
    dsimp only [List.length_nil, List.all_nil, Nat.mul_zero, Nat.zero_add]
    have hdrop : CellUniverseInfoCardContent_getEditingTargetState_prog.drop 21 =
        .aload 3 :: CellUniverseInfoCardContent_getEditingTargetState_prog.drop 22 := rfl
    rw [hdrop, Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
    jvm_auto_step 4
    have hLoc7' : Jvm.setLocal locs 8 (.i32 1) 7 = .ext (.targetState ts) := by
      simp [Jvm.setLocal, hLoc7]
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc7') rfl]
    jvm_auto_step
  | cons b rest ih =>
    cases hp; dsimp only at hRem; subst hRem
    have hfuel : 14 * (b :: rest).length + 10 = (14 * rest.length + 10) + 14 := by
      simp [List.length_cons]; omega
    rw [hfuel]
    have hdrop : CellUniverseInfoCardContent_getEditingTargetState_prog.drop 21 =
        .aload 3 :: CellUniverseInfoCardContent_getEditingTargetState_prog.drop 22 := rfl
    cases b with
    | true =>
      dsimp only [List.all_cons, Bool.not_true, Bool.false_and]
      rw [hdrop, Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 2
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 13
      have hLoc7' : Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 4 (.ext (.infoItem true)))
          5 (.ext (.infoItem true))) 6 (.i32 0)) 8 (.i32 0) 7 = .ext (.targetState ts) := by
        simp [Jvm.setLocal, hLoc7]
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc7') rfl]
      jvm_auto_step
    | false =>
      dsimp only [List.all_cons, Bool.not_false, Bool.true_and]
      rw [hdrop, Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 2
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 10
      dsimp only
      apply sbeUnpackRun
      refine ih _ ?_ ?_ _ rfl
      · simp [Jvm.setLocal, hLoc3]
      · simp [Jvm.setLocal, hLoc7]

/-- Exact behavioral equivalence for `CellUniverseInfoCardContent.getEditingTargetState`
    over arbitrary-length item lists: `expandedTargetState or items.none { it.isChecked }`. -/
theorem cellUniverseInfoCardContent_getEditingTargetState_equiv
    (fnId : Nat) (ts : SbeTargetStateModel) (items : List Bool) :
    let jhInit : Jvm.JvmHeap SbeInfoCardExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1"
            [("$setIsExpanded", .ext (.setExpandedFn fnId)), ("$expandedTargetState", .ext (.targetState ts))],
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent"
            [("cellUniverseInfoCardState", .heapRef 0), ("cellUniverseInfoItemContents", .ext (.infoItemList items))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes sbeInfoCardHooks (14 * items.length + 29)
        CellUniverseInfoCardContent_getEditingTargetState_prog
        (Jvm.initJvmState [(0, .heapRef 1)] .null {} jhInit) =
        some (.ext (.targetState (sbeTargetStateOr ts (items.all (!·)))), endSt) := by
  dsimp only
  cases items with
  | nil =>
    jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, List.length_nil, List.all_nil]; jvm_auto_step
  | cons b rest =>
    jvm_to_fast
    have hfuel : 14 * (b :: rest).length + 29 = (14 * (b :: rest).length + 10) + 19 := by omega
    rw [hfuel]; clear hfuel
    dsimp only [Jvm.initJvmState, List.foldl]
    jvm_auto_step 19
    dsimp only
    refine sbeUnpackRun ?_
    refine sbeEditingLoop_aux ts _ _ ?_ ?_ (b :: rest) _ ?_
    · simp [Jvm.setLocal]
    · simp [Jvm.setLocal]
    · rfl

private theorem sbeShowColumnLoop_aux
    (ts : SbeTargetStateModel) (jh : Jvm.JvmHeap SbeInfoCardExt)
    (locs : Nat → SbeInfoCardVal)
    (hLoc3 : locs 3 = .ext .infoItemIter)
    (hLoc7 : locs 7 = .ext (.targetState ts))
    (rem : List Bool) (hp : SbeInfoCardHeap) (hRem : hp.iterRem = rem) :
    ∃ endSt,
      Jvm.runJvmResFast sbeInfoCardHooks (14 * rem.length + 10)
        CellUniverseInfoCardContent_getShowColumnTargetState_prog 21
        (CellUniverseInfoCardContent_getShowColumnTargetState_prog.drop 21)
        ⟨21, [], locs, jh, hp⟩ =
        some (.ext (.targetState (sbeTargetStateOr ts (rem.any id))), endSt) := by
  induction rem generalizing locs hp with
  | nil =>
    cases hp; dsimp only at hRem; subst hRem
    dsimp only [List.length_nil, List.any_nil, Nat.mul_zero, Nat.zero_add]
    have hdrop : CellUniverseInfoCardContent_getShowColumnTargetState_prog.drop 21 =
        .aload 3 :: CellUniverseInfoCardContent_getShowColumnTargetState_prog.drop 22 := rfl
    rw [hdrop, Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
    jvm_auto_step 4
    have hLoc7' : Jvm.setLocal locs 8 (.i32 0) 7 = .ext (.targetState ts) := by
      simp [Jvm.setLocal, hLoc7]
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc7') rfl]
    jvm_auto_step
  | cons b rest ih =>
    cases hp; dsimp only at hRem; subst hRem
    have hfuel : 14 * (b :: rest).length + 10 = (14 * rest.length + 10) + 14 := by
      simp [List.length_cons]; omega
    rw [hfuel]
    have hdrop : CellUniverseInfoCardContent_getShowColumnTargetState_prog.drop 21 =
        .aload 3 :: CellUniverseInfoCardContent_getShowColumnTargetState_prog.drop 22 := rfl
    cases b with
    | true =>
      dsimp only [List.any_cons, id_eq, Bool.true_or]
      rw [hdrop, Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 2
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 13
      have hLoc7' : Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 4 (.ext (.infoItem true)))
          5 (.ext (.infoItem true))) 6 (.i32 0)) 8 (.i32 1) 7 = .ext (.targetState ts) := by
        simp [Jvm.setLocal, hLoc7]
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc7') rfl]
      jvm_auto_step
    | false =>
      dsimp only [List.any_cons, id_eq, Bool.false_or]
      rw [hdrop, Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 2
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr sbeInfoCardHooks rfl (by simp) (sbeStepInfoAload hLoc3) rfl]
      jvm_auto_step 10
      dsimp only
      apply sbeUnpackRun
      refine ih _ ?_ ?_ _ rfl
      · simp [Jvm.setLocal, hLoc3]
      · simp [Jvm.setLocal, hLoc7]

/-- Exact behavioral equivalence for `CellUniverseInfoCardContent.getShowColumnTargetState`
    over arbitrary-length item lists: `expandedTargetState or items.any { it.isChecked }`. -/
theorem cellUniverseInfoCardContent_getShowColumnTargetState_equiv
    (fnId : Nat) (ts : SbeTargetStateModel) (items : List Bool) :
    let jhInit : Jvm.JvmHeap SbeInfoCardExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt$rememberCellUniverseInfoCardState$1"
            [("$setIsExpanded", .ext (.setExpandedFn fnId)), ("$expandedTargetState", .ext (.targetState ts))],
          .instance "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent"
            [("cellUniverseInfoCardState", .heapRef 0), ("cellUniverseInfoItemContents", .ext (.infoItemList items))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes sbeInfoCardHooks (14 * items.length + 29)
        CellUniverseInfoCardContent_getShowColumnTargetState_prog
        (Jvm.initJvmState [(0, .heapRef 1)] .null {} jhInit) =
        some (.ext (.targetState (sbeTargetStateOr ts (items.any id))), endSt) := by
  dsimp only
  cases items with
  | nil =>
    jvm_to_fast; dsimp only [Jvm.initJvmState, List.foldl, List.length_nil, List.any_nil]; jvm_auto_step
  | cons b rest =>
    jvm_to_fast
    have hfuel : 14 * (b :: rest).length + 29 = (14 * (b :: rest).length + 10) + 19 := by omega
    rw [hfuel]; clear hfuel
    dsimp only [Jvm.initJvmState, List.foldl]
    jvm_auto_step 19
    dsimp only
    refine sbeUnpackRun ?_
    refine sbeShowColumnLoop_aux ts _ _ ?_ ?_ (b :: rest) _ ?_
    · simp [Jvm.setLocal]
    · simp [Jvm.setLocal]
    · rfl

/-- Complementarity invariant: for every list of info items, either `editingTargetState` or
    `showColumnTargetState` receives `or true` (the card is never both collapsed-hidden and non-editing). -/
theorem cellUniverseInfoCardContent_editing_or_showColumn (items : List Bool) :
    items.all (!·) = true ∨ items.any id = true := by
  induction items with
  | nil => left; rfl
  | cons b rest ih =>
    cases b with
    | true => right; rfl
    | false =>
      rcases ih with h | h
      · left; simp [h]
      · right; simp [h]

end UiApp.KotlinJvmVerification
