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

import ComposeJvmSemantics
import SelectionDropJvmSemantics
import theorems.ViewportMathModelTheorems
import models.InteractableCellUiModel

namespace UiCells.Model
open ComposeJvm
open UiCells.SelectionDropJvmSemantics
open UiCells.InteractableCellUiModel

/-- Mutant modeling the pre-fix bug (`require(!oldRange.isEmpty())` instead of `require(!newRange.isEmpty())`). -/
def mutantSetScaleRangeChecksOld (oldRange : FloatRangeModel) (curScale : Float32)
    (newRange : FloatRangeModel) : Option (FloatRangeModel × Float32) :=
  if oldRange.isEmpty then none
  else some (newRange, coerceInFloatRange curScale newRange)

theorem mutantSetScaleRangeChecksOld_violates_empty_rejection :
    let validOld : FloatRangeModel := { lo := (0.5 : Float32), hi := (2.0 : Float32) }
    let emptyNew : FloatRangeModel := { lo := (2.0 : Float32), hi := (0.5 : Float32) }
    emptyNew.isEmpty = true ∧ mutantSetScaleRangeChecksOld validOld (1.0 : Float32) emptyNew ≠ none := by
  decide

/-- ViewportMath mutation: IEEE-754 `Float.compare` distinguishes `-0.0` from `+0.0` (`-1`),
    whereas bit-blind `a == b` would falsely return `0`. -/
theorem mutation_float_compare_signed_zero_detectable :
    ieeeFloat32Compare (Float32.ofBits 0x80000000) (Float32.ofBits 0x00000000) = 0xffffffff ∧
    ieeeFloat32Compare (Float32.ofBits 0x7fc00000) (Float32.ofBits 0x7fc00001) = 0 ∧
    ieeeFloat32HashCode (Float32.ofBits 0x7fc00001) = 0x7fc00000 := by
  decide

/-- SelectionHandle mutation: swapping active/inactive size (`24.dp` vs `16.dp`) in `SelectionHandle`
    bytecode is detected by the JVM interpreter. -/
theorem mutation_selectionHandle_size_swap_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ args =>
          match cls, method, args with
          | "Surface", "emit", [.i32 dp] =>
            some (none, st.jvmHeap, emitNode st.heap (.custom "Surface" [("size", if dp == 24 then "24dp" else "16dp")] [] []))
          | _, _, _ => none)
    let goodProg : List Jvm.JvmInstr :=
      [.iload 0, .ifeq 4, .iconst 24, .goto 5, .iconst 16,
       .invokestatic "Surface" "emit" "(I)V", .vreturn]
    let buggyProg : List Jvm.JvmInstr :=
      [.iload 0, .ifeq 4, .iconst 16, .goto 5, .iconst 24,
       .invokestatic "Surface" "emit" "(I)V", .vreturn]
    let init := initComposeState [(0, .i32 1)]
    (Jvm.runJvmRes hooks 20 goodProg init).map (fun r => r.2.heap.rootNodes) ≠
      (Jvm.runJvmRes hooks 20 buggyProg init).map (fun r => r.2.heap.rootNodes) := by
  dsimp only
  intro h
  change some [UiNode.custom "Surface" [("size", "24dp")] [] []] =
    some [UiNode.custom "Surface" [("size", "16dp")] [] []] at h
  simp at h

/-- InteractableCell mutation: swapping `Dead` color from `Color.Unspecified` (`none`) to `aliveColor`
    violates the dead-cell no-draw invariant. -/
theorem mutation_interactableCell_dead_draws_detectable :
    CellDrawState.dead.drawnColor? 0xFF00FF00 0xFF88FF88 0xFF444444 ≠ some 0xFF00FF00 := by
  decide

/-- SelectingBox mutation: dropping `alpha = 0.2f` (`0x3e4ccccd`) or changing it to `1.0f` (`0x3f800000`)
    on `drawRect` is detected by the JVM interpreter. -/
theorem mutation_selectingBox_alpha_bytecode_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit (Option Float32)) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ args =>
          match cls, method, args with
          | "DrawScope", "drawRect", [.f32 a] =>
            some (none, st.jvmHeap, { st.heap with user := some a })
          | _, _, _ => none)
    let goodProg : List Jvm.JvmInstr :=
      [.fconst 1045220557, .invokestatic "DrawScope" "drawRect" "(F)V", .vreturn]
    let buggyProg : List Jvm.JvmInstr :=
      [.fconst 1065353216, .invokestatic "DrawScope" "drawRect" "(F)V", .vreturn]
    let init := initComposeState [] { user := (none : Option Float32) }
    (Jvm.runJvmRes hooks 10 goodProg init).map (fun r => r.2.heap.user) ≠
      (Jvm.runJvmRes hooks 10 buggyProg init).map (fun r => r.2.heap.user) := by
  decide

end UiCells.Model
