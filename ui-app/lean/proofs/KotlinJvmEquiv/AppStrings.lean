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

set_option maxRecDepth 4000
set_option maxHeartbeats 400000

/-- Typed argument carried by `ParameterizedStringArgument` in `Strings_nonAndroidKt`. -/
inductive AstrParamArg where
  | float (v : Float32)
  | double (v : Float)
  deriving Repr, Inhabited

/-- Domain extension for `Strings_nonAndroidKt` JVM bytecode equivalence proofs. -/
inductive AstrExt where
  | stringsInstance
  | paramArg (arg : AstrParamArg)
  | paramStr (fmt : String) (args : List AstrParamArg)
  deriving Repr, Inhabited

private abbrev AstrVal := Jvm.JvmVal AstrExt
private abbrev AstrState := Jvm.JvmState AstrExt Unit

private def astrExtractParamArgs : List AstrVal → Option (List AstrParamArg)
  | [] => some []
  | .ext (.paramArg a) :: rest => (astrExtractParamArgs rest).map (a :: ·)
  | _ :: _ => none

private def astrExtInstanceOf (cls : String) (e : AstrExt) : Bool :=
  match cls, e with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/ui/app/resources/Strings", .stringsInstance => true
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument", .paramArg _ => true
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", .paramStr _ _ => true
  | _, _ => false

private def astrExtCheckCast (cls : String) (e : AstrExt) : Option AstrVal :=
  if astrExtInstanceOf cls e then some (.ext e) else none

private def astrStepInvokeStatic (st : AstrState) (cls method desc : String) :
    Option AstrState ⊕ Option AstrVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
    "ParameterizedStringArgument",
    "(D)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
    .f64 v :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.double v)) :: rest })
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
    "ParameterizedStringArgument",
    "(F)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
    .f32 v :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.float v)) :: rest })
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt",
    "ParameterizedString",
    "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
    .heapRef arrAddr :: .str fmt :: rest =>
    match st.jvmHeap.get? arrAddr with
    | some (.objArray "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument" elems) =>
      match astrExtractParamArgs elems.toList with
      | some args =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr fmt args) :: rest })
      | none => .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

/-- JVM hooks modeling `ParameterizedStringArgument` and `ParameterizedString` builders for
    `Strings_nonAndroidKt`. -/
def astrHooks : Jvm.JvmHooks AstrExt Unit where
  checkInstanceOf := Jvm.defaultCheckInstanceOf astrExtInstanceOf
  checkCast := Jvm.defaultCheckCast astrExtCheckCast
  stepInvokeStatic := astrStepInvokeStatic

local instance : Jvm.HasDefaultIsZero astrHooks := ⟨rfl⟩

/-! ### Shared generic builders for `Strings_nonAndroidKt` -/

private def astrFoldCharsAppend : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ astrFoldCharsAppend cs tail

private theorem astrFoldCharsAppend_eq (cs : List Char) (tail : String) :
    astrFoldCharsAppend cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [astrFoldCharsAppend]
  | cons c cs ih =>
    simp only [astrFoldCharsAppend, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [String.toList_append]

private theorem astr_const_prog_equiv (s : String) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10
        [.aload 0, .ldcStr "<this>",
         .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
           "(Ljava/lang/Object;Ljava/lang/String;)V",
         .ldcStr s, .iconst 0,
         .anewarray "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument",
         .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
           "ParameterizedString"
           "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
         .areturn]
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr s []), endSt) := by
  jvm_to_fast
  dsimp only [Jvm.initJvmState, List.foldl]
  jvm_auto_step

private theorem astr_double1_prog_equiv (fmt : String) (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 20
        [.aload 0, .ldcStr "<this>",
         .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
           "(Ljava/lang/Object;Ljava/lang/String;)V",
         .ldcStr fmt, .iconst 1,
         .anewarray "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument",
         .astore 3, .aload 3, .iconst 0, .dload 1,
         .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt"
           "ParameterizedStringArgument"
           "(D)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
         .aastore, .aload 3,
         .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
           "ParameterizedString"
           "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
         .areturn]
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f64 v)] .null ()) =
      some (.ext (.paramStr fmt [.double v]), endSt) := by
  jvm_to_fast
  dsimp only [Jvm.initJvmState, List.foldl]
  jvm_auto_step

private theorem astr_evalConcat_generationsPerStep (n : UInt32) :
    Jvm.evalMakeConcatWithConstants "Generations per step: \x01" "(I)Ljava/lang/String;"
      [.i32 n] (astrHooks.formatConcatArgExt {} ()) =
      some ("Generations per step: " ++ Jvm.i32ToDecimalString n, []) := by
  have hraw :
      Jvm.evalMakeConcatWithConstants "Generations per step: \x01" "(I)Ljava/lang/String;"
        [.i32 n] (astrHooks.formatConcatArgExt {} ()) =
      some (astrFoldCharsAppend "Generations per step: ".toList (Jvm.i32ToDecimalString n ++ ""), []) := rfl
  rw [hraw, astrFoldCharsAppend_eq]
  simp only [String.ofList_toList, String.append_empty]

/-! ### Parameterized string builders (8 methods) -/

theorem strings_nonAndroidKt_TargetStepsPerSecondLabelAndValue_equiv (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 20 Strings_nonAndroidKt_TargetStepsPerSecondLabelAndValue_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f64 v)] .null ()) =
      some (.ext (.paramStr "Target steps per second: %.2f" [.double v]), endSt) :=
  astr_double1_prog_equiv "Target steps per second: %.2f" v

theorem strings_nonAndroidKt_TargetStepsPerSecondValue_equiv (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 20 Strings_nonAndroidKt_TargetStepsPerSecondValue_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f64 v)] .null ()) =
      some (.ext (.paramStr "%.2f" [.double v]), endSt) :=
  astr_double1_prog_equiv "%.2f" v

theorem strings_nonAndroidKt_GenerationsPerStepLabelAndValue_equiv (generationsPerStep : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 15 Strings_nonAndroidKt_GenerationsPerStepLabelAndValue_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .i32 generationsPerStep)] .null ()) =
      some (.ext (.paramStr ("Generations per step: " ++ Jvm.i32ToDecimalString generationsPerStep) []), endSt) := by
  have hconcat :
      Jvm.stepInstr astrHooks
        (.invokedynamic "makeConcatWithConstants" "Generations per step: \x01" "(I)Ljava/lang/String;")
        ⟨4, [.i32 generationsPerStep],
          (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .i32 generationsPerStep)] .null ()).locals,
          {}, ()⟩ =
      .inl (some ⟨5, [.str ("Generations per step: " ++ Jvm.i32ToDecimalString generationsPerStep)],
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .i32 generationsPerStep)] .null ()).locals,
        {}, ()⟩) := by
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, astr_evalConcat_generationsPerStep]
  jvm_to_fast
  dsimp only [Strings_nonAndroidKt_GenerationsPerStepLabelAndValue_prog, Jvm.initJvmState, List.foldl]
  jvm_auto_step 4
  dsimp only [Jvm.initJvmState, List.foldl] at hconcat
  rw [Jvm.runJvmResFast_step_of_stepInstr astrHooks rfl (by simp) hconcat rfl]
  jvm_auto_step

theorem strings_nonAndroidKt_GenerationsPerStepValue_equiv (generationsPerStep : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 15 Strings_nonAndroidKt_GenerationsPerStepValue_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .i32 generationsPerStep)] .null ()) =
      some (.ext (.paramStr (Jvm.i32ToDecimalString generationsPerStep) []), endSt) := by
  jvm_to_fast
  dsimp only [Strings_nonAndroidKt_GenerationsPerStepValue_prog, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem strings_nonAndroidKt_OffsetInfoMessage_equiv (x y : Float32) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 25 Strings_nonAndroidKt_OffsetInfoMessage_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f32 x), (2, .f32 y)] .null ()) =
      some (.ext (.paramStr "Offset: x = %.1f, y = %.1f" [.float x, .float y]), endSt) := by
  jvm_to_fast
  dsimp only [Strings_nonAndroidKt_OffsetInfoMessage_prog, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem strings_nonAndroidKt_ScaleInfoMessage_equiv (scale : Float32) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 20 Strings_nonAndroidKt_ScaleInfoMessage_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f32 scale)] .null ()) =
      some (.ext (.paramStr "Scale: %.2f" [.float scale]), endSt) := by
  jvm_to_fast
  dsimp only [Strings_nonAndroidKt_ScaleInfoMessage_prog, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem strings_nonAndroidKt_GenerationsPerSecondShortMessage_equiv (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 20 Strings_nonAndroidKt_GenerationsPerSecondShortMessage_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f64 v)] .null ()) =
      some (.ext (.paramStr "GPS: %.2f" [.double v]), endSt) :=
  astr_double1_prog_equiv "GPS: %.2f" v

theorem strings_nonAndroidKt_GenerationsPerSecondLongMessage_equiv (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 20 Strings_nonAndroidKt_GenerationsPerSecondLongMessage_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance), (1, .f64 v)] .null ()) =
      some (.ext (.paramStr "Generations per second: %.2f" [.double v]), endSt) :=
  astr_double1_prog_equiv "Generations per second: %.2f" v

/-! ### Constant string getters (48 methods) -/

theorem strings_nonAndroidKt_getTargetStepsPerSecondLabel_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getTargetStepsPerSecondLabel_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Target steps per second" []), endSt) :=
  astr_const_prog_equiv "Target steps per second"

theorem strings_nonAndroidKt_getGenerationsPerStepLabel_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getGenerationsPerStepLabel_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Generations per step" []), endSt) :=
  astr_const_prog_equiv "Generations per step"

theorem strings_nonAndroidKt_getPausedMessage_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPausedMessage_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Paused" []), endSt) :=
  astr_const_prog_equiv "Paused"

theorem strings_nonAndroidKt_getCollapse_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getCollapse_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Collapse" []), endSt) :=
  astr_const_prog_equiv "Collapse"

theorem strings_nonAndroidKt_getExpand_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getExpand_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Expand" []), endSt) :=
  astr_const_prog_equiv "Expand"

theorem strings_nonAndroidKt_getPause_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPause_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Pause" []), endSt) :=
  astr_const_prog_equiv "Pause"

theorem strings_nonAndroidKt_getPlay_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPlay_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Play" []), endSt) :=
  astr_const_prog_equiv "Play"

theorem strings_nonAndroidKt_getStep_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getStep_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Step" []), endSt) :=
  astr_const_prog_equiv "Step"

theorem strings_nonAndroidKt_getClearSelection_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getClearSelection_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Clear selection" []), endSt) :=
  astr_const_prog_equiv "Clear selection"

theorem strings_nonAndroidKt_getCopy_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getCopy_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Copy" []), endSt) :=
  astr_const_prog_equiv "Copy"

theorem strings_nonAndroidKt_getCut_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getCut_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Cut" []), endSt) :=
  astr_const_prog_equiv "Cut"

theorem strings_nonAndroidKt_getPaste_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPaste_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Paste" []), endSt) :=
  astr_const_prog_equiv "Paste"

theorem strings_nonAndroidKt_getCancelPaste_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getCancelPaste_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Cancel paste" []), endSt) :=
  astr_const_prog_equiv "Cancel paste"

theorem strings_nonAndroidKt_getApplyPaste_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getApplyPaste_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Apply paste" []), endSt) :=
  astr_const_prog_equiv "Apply paste"

theorem strings_nonAndroidKt_getDisableAutofit_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getDisableAutofit_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Disable autofit" []), endSt) :=
  astr_const_prog_equiv "Disable autofit"

theorem strings_nonAndroidKt_getEnableAutofit_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getEnableAutofit_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Enable autofit" []), endSt) :=
  astr_const_prog_equiv "Enable autofit"

theorem strings_nonAndroidKt_getDisableImmersiveMode_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getDisableImmersiveMode_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Disable immersive mode" []), endSt) :=
  astr_const_prog_equiv "Disable immersive mode"

theorem strings_nonAndroidKt_getEnableImmersiveMode_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getEnableImmersiveMode_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Enable immersive mode" []), endSt) :=
  astr_const_prog_equiv "Enable immersive mode"

theorem strings_nonAndroidKt_getEnterHomeSpaceMode_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getEnterHomeSpaceMode_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Enter home space" []), endSt) :=
  astr_const_prog_equiv "Enter home space"

theorem strings_nonAndroidKt_getEnterFullSpaceMode_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getEnterFullSpaceMode_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Enter full space" []), endSt) :=
  astr_const_prog_equiv "Enter full space"

theorem strings_nonAndroidKt_getSpeed_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getSpeed_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Speed" []), endSt) :=
  astr_const_prog_equiv "Speed"

theorem strings_nonAndroidKt_getEdit_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getEdit_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Edit" []), endSt) :=
  astr_const_prog_equiv "Edit"

theorem strings_nonAndroidKt_getSettings_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getSettings_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Settings" []), endSt) :=
  astr_const_prog_equiv "Settings"

theorem strings_nonAndroidKt_getTouch_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getTouch_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Touch" []), endSt) :=
  astr_const_prog_equiv "Touch"

theorem strings_nonAndroidKt_getTouchTool_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getTouchTool_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Touch tool" []), endSt) :=
  astr_const_prog_equiv "Touch tool"

theorem strings_nonAndroidKt_getStylus_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getStylus_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Stylus" []), endSt) :=
  astr_const_prog_equiv "Stylus"

theorem strings_nonAndroidKt_getStylusTool_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getStylusTool_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Stylus tool" []), endSt) :=
  astr_const_prog_equiv "Stylus tool"

theorem strings_nonAndroidKt_getMouse_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getMouse_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Mouse" []), endSt) :=
  astr_const_prog_equiv "Mouse"

theorem strings_nonAndroidKt_getMouseTool_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getMouseTool_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Mouse tool" []), endSt) :=
  astr_const_prog_equiv "Mouse tool"

theorem strings_nonAndroidKt_getPan_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPan_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Pan" []), endSt) :=
  astr_const_prog_equiv "Pan"

theorem strings_nonAndroidKt_getDraw_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getDraw_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Draw" []), endSt) :=
  astr_const_prog_equiv "Draw"

theorem strings_nonAndroidKt_getErase_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getErase_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Erase" []), endSt) :=
  astr_const_prog_equiv "Erase"

theorem strings_nonAndroidKt_getSelect_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getSelect_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Select" []), endSt) :=
  astr_const_prog_equiv "Select"

theorem strings_nonAndroidKt_getNone_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getNone_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "None" []), endSt) :=
  astr_const_prog_equiv "None"

theorem strings_nonAndroidKt_getEmptyClipboard_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getEmptyClipboard_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Empty clipboard" []), endSt) :=
  astr_const_prog_equiv "Empty clipboard"

theorem strings_nonAndroidKt_getClipboard_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getClipboard_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Clipboard" []), endSt) :=
  astr_const_prog_equiv "Clipboard"

theorem strings_nonAndroidKt_getPinned_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPinned_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Pinned" []), endSt) :=
  astr_const_prog_equiv "Pinned"

theorem strings_nonAndroidKt_getPin_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getPin_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Pin" []), endSt) :=
  astr_const_prog_equiv "Pin"

theorem strings_nonAndroidKt_getUnpin_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getUnpin_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Unpin" []), endSt) :=
  astr_const_prog_equiv "Unpin"

theorem strings_nonAndroidKt_getBack_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getBack_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Back" []), endSt) :=
  astr_const_prog_equiv "Back"

theorem strings_nonAndroidKt_getClose_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getClose_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Close" []), endSt) :=
  astr_const_prog_equiv "Close"

theorem strings_nonAndroidKt_getClipboardWatchingOnboarding_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getClipboardWatchingOnboarding_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr
        "Allow watching the contents of the system clipboard to provide a preview of the cell state? This can be changed later in settings."
        []), endSt) :=
  astr_const_prog_equiv
    "Allow watching the contents of the system clipboard to provide a preview of the cell state? This can be changed later in settings."

theorem strings_nonAndroidKt_getAllow_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getAllow_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Allow" []), endSt) :=
  astr_const_prog_equiv "Allow"

theorem strings_nonAndroidKt_getDisallow_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getDisallow_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Don't allow" []), endSt) :=
  astr_const_prog_equiv "Don't allow"

theorem strings_nonAndroidKt_getDeserializationSucceeded_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getDeserializationSucceeded_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Deserialization Succeeded" []), endSt) :=
  astr_const_prog_equiv "Deserialization Succeeded"

theorem strings_nonAndroidKt_getDeserializationFailed_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getDeserializationFailed_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Deserialization Failed" []), endSt) :=
  astr_const_prog_equiv "Deserialization Failed"

theorem strings_nonAndroidKt_getWarnings_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getWarnings_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Warnings" []), endSt) :=
  astr_const_prog_equiv "Warnings"

theorem strings_nonAndroidKt_getErrors_equiv :
    ∃ endSt,
      Jvm.runJvmRes astrHooks 10 Strings_nonAndroidKt_getErrors_prog
        (Jvm.initJvmState [(0, .ext .stringsInstance)] .null ()) =
      some (.ext (.paramStr "Errors" []), endSt) :=
  astr_const_prog_equiv "Errors"

end UiApp.KotlinJvmVerification
