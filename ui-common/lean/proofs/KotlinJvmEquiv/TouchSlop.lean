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
import Jvm.Proofs
import GestureUtilJvmSemantics
import KotlinJvmBytecode
import models.GestureAndUtilModel
import theorems.GestureAndUtilModelTheorems

namespace UiCommon.KotlinJvmVerification

open UiCommon.GestureUtilJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.GestureAndUtilModel

set_option maxRecDepth 8000

/-- Encode `Option GestureOrientation` as its JVM reference value (`null` or `Orientation.{Horizontal,Vertical}`). -/
def orientVal : Option GestureOrientation → GVal
  | none => .null
  | some o => .ext (.orientation o)

/-- Build a heap containing a single `TouchSlopDetector` instance at address 0. -/
def mkTouchSlopHeap (orient : Option GestureOrientation) (total : UInt64) : Jvm.JvmHeap GestureExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector"
      [("orientation", orientVal orient), ("totalPositionChange", .i64 total)]] }

/-- Layer-0 hooks for `TouchSlopDetector` & `CustomDragGestureDetectorKt`: dispatches leaf intra-module
    calls (`TouchSlopDetector.<init>`, `mainAxis`, `crossAxis`, `pointerSlop`, `isPointerUp`) directly
    to their lifted bytecode programs. -/
def dragLeafHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { gestureBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "<init>",
          "(Landroidx/compose/foundation/gestures/Orientation;)V", orient :: recv :: rest =>
        match Jvm.runJvmResFast gestureBaseHooks 20 TouchSlopDetector_init_prog 0 TouchSlopDetector_init_prog
            (initGestureJvmState [(0, recv), (1, orient)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => gestureBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "mainAxis-k-4lQ0M", "(J)F",
          offVal :: recv :: rest =>
        match offVal.asI64? with
        | some o =>
          match Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_mainAxis_prog 0 TouchSlopDetector_mainAxis_prog
              (initGestureJvmState [(0, recv), (1, .i64 o)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "crossAxis-k-4lQ0M", "(J)F",
          offVal :: recv :: rest =>
        match offVal.asI64? with
        | some o =>
          match Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
              (initGestureJvmState [(0, recv), (1, .i64 o)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "reset", "()V", recv :: rest =>
        match Jvm.runJvmResFast gestureBaseHooks 10 TouchSlopDetector_reset_prog 0 TouchSlopDetector_reset_prog
            (initGestureJvmState [(0, recv)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => gestureBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "pointerSlop-E8SPZFQ",
          "(Landroidx/compose/ui/platform/ViewConfiguration;I)F", ptVal :: vc :: rest =>
        match ptVal.asI32? with
        | some pt =>
          match Jvm.runJvmResFast gestureBaseHooks 25 CustomDragGestureDetectorKt_pointerSlop_prog 0
              CustomDragGestureDetectorKt_pointerSlop_prog
              (initGestureJvmState [(0, vc), (1, .i32 pt)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "isPointerUp-DmW0f2w",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;J)Z", pidVal :: ev :: rest =>
        match pidVal.asI64? with
        | some pid =>
          match Jvm.runJvmResFast gestureBaseHooks 200 CustomDragGestureDetectorKt_isPointerUp_prog 0
              CustomDragGestureDetectorKt_isPointerUp_prog
              (initGestureJvmState [(0, ev), (1, .i64 pid)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "detectDragGestures",
          "(Landroidx/compose/ui/input/pointer/PointerInputScope;Ljava/util/Set;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: onDrag :: onCancel :: onEnd :: onStart :: excl :: scope :: rest =>
        match Jvm.runJvmResFast gestureBaseHooks 35 CustomDragGestureDetectorKt_detectDragGestures_prog 0
            CustomDragGestureDetectorKt_detectDragGestures_prog
            (initGestureJvmState
              [(0, scope), (1, excl), (2, onStart), (3, onEnd), (4, onCancel), (5, onDrag), (6, cont)]
              st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
          .inl (some st')
        | none => .inr none
      | _, _, _, _ => gestureBaseHooks.stepInvokeStatic st cls method desc }

/-- Layer-1 hooks adding `TouchSlopDetector.<init>(Orientation, Int, Marker)`, `calculatePostSlopOffset`,
    and `access$pointerSlop` dispatched directly to their lifted bytecode programs. -/
def dragMidHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { dragLeafHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "<init>",
          "(Landroidx/compose/foundation/gestures/Orientation;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
          marker :: mask :: orient :: recv :: rest =>
        match Jvm.runJvmResFast dragLeafHooks 20 TouchSlopDetector_init_1_prog 0 TouchSlopDetector_init_1_prog
            (initGestureJvmState [(0, recv), (1, orient), (2, mask), (3, marker)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "calculatePostSlopOffset-tuRUvjQ", "(F)J",
          slopVal :: recv :: rest =>
        match slopVal.asF32? with
        | some sl =>
          match Jvm.runJvmResFast dragLeafHooks 120 TouchSlopDetector_calculatePostSlopOffset_prog 0
              TouchSlopDetector_calculatePostSlopOffset_prog
              (initGestureJvmState [(0, recv), (1, .f32 sl)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => dragLeafHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "access$pointerSlop-E8SPZFQ",
          "(Landroidx/compose/ui/platform/ViewConfiguration;I)F", ptVal :: vc :: rest =>
        match ptVal.asI32? with
        | some pt =>
          match Jvm.runJvmResFast dragLeafHooks 15 CustomDragGestureDetectorKt_access_pointerSlop_prog 0
              CustomDragGestureDetectorKt_access_pointerSlop_prog
              (initGestureJvmState [(0, vc), (1, .i32 pt)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => dragLeafHooks.stepInvokeStatic st cls method desc }

/-- Full hooks for `awaitPointerSlopOrCancellation`, additionally dispatching `TouchSlopDetector.addPointerInputChange`. -/
def dragHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { dragMidHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "addPointerInputChange-GcwITfU",
          "(Landroidx/compose/ui/input/pointer/PointerInputChange;F)Landroidx/compose/ui/geometry/Offset;",
          slopVal :: chg :: recv :: rest =>
        match slopVal.asF32? with
        | some sl =>
          match Jvm.runJvmResFast dragMidHooks 80 TouchSlopDetector_addPointerInputChange_prog 0
              TouchSlopDetector_addPointerInputChange_prog
              (initGestureJvmState [(0, recv), (1, chg), (2, .f32 sl)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
            .inl (some st')
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => dragMidHooks.stepInvokeVirtual st cls method desc }

theorem dragLeaf_hiteZ (v : GVal) (t e : Option GVal) :
    dragLeafHooks.iteZero? v t e =
      match dragLeafHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [dragLeafHooks, gestureBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem dragLeaf_hiteNZ (v : GVal) (t e : Option GVal) :
    dragLeafHooks.iteNonZero? v t e =
      match dragLeafHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [dragLeafHooks, gestureBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem dragMid_hiteZ (v : GVal) (t e : Option GVal) :
    dragMidHooks.iteZero? v t e =
      match dragMidHooks.isZero? v with | some true => t | some false => e | none => none :=
  dragLeaf_hiteZ v t e

theorem dragMid_hiteNZ (v : GVal) (t e : Option GVal) :
    dragMidHooks.iteNonZero? v t e =
      match dragMidHooks.isZero? v with | some true => e | some false => t | none => none :=
  dragLeaf_hiteNZ v t e

theorem drag_hiteZ (v : GVal) (t e : Option GVal) :
    dragHooks.iteZero? v t e =
      match dragHooks.isZero? v with | some true => t | some false => e | none => none :=
  dragLeaf_hiteZ v t e

theorem drag_hiteNZ (v : GVal) (t e : Option GVal) :
    dragHooks.iteNonZero? v t e =
      match dragHooks.isZero? v with | some true => e | some false => t | none => none :=
  dragLeaf_hiteNZ v t e

/-! ### Bit-packing Helpers for Packed Compose `Offset` -/

private theorem lshr32_toUInt32_eq_ushr32 (o : UInt64) :
    (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32 = (o >>> 32).toUInt32 := by
  cases o with | ofBitVec ob =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have h1 : 32 + i < 64 := by omega
  have h2 : i < 64 := by omega
  simp [h1, h2, BitVec.getElem_sshiftRight, BitVec.getLsbD_eq_getElem]

private theorem i2l_packOffset (x y : Float32) :
    (UInt64.ofBitVec (x.toBits.toBitVec.signExtend 64) <<< 32 |||
      UInt64.ofBitVec (y.toBits.toBitVec.signExtend 64) &&& 4294967295) = packOffset x y := by
  unfold packOffset
  cases hx : x.toBits with | ofBitVec xb =>
  cases hy : y.toBits with | ofBitVec yb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  by_cases hlt : i < 32
  · have hmask : (4294967295#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    simp [hlt, hmask, BitVec.getElem_signExtend]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    have hsub : i - 32 < 32 := by omega
    simp [hlt, hmask, hsub, BitVec.getElem_signExtend]

private theorem fcmpl_iflt_eq_not_ge (a b : Float32) :
    (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.slt 0#32 =
      !(float32Ge a b) := by
  unfold float32Ge
  by_cases hlt : b < a
  · simp [hlt]
  · cases heq : (a == b) <;> simp [hlt]

/-! ### `TouchSlopDetector` (10 methods) -/

theorem touchSlop_init_and_getters_equiv (orient : Option GestureOrientation) (total : UInt64)
    (hp : GestureHeap) :
    let jhEmpty : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector" []] }
    (∃ endSt,
      Jvm.runJvmRes dragLeafHooks 20 TouchSlopDetector_init_prog
        (initGestureJvmState [(0, .heapRef 0), (1, orientVal orient)] hp jhEmpty) =
        some (.unit, endSt) ∧
      gGetField? endSt.jvmHeap 0 "orientation" = some (orientVal orient) ∧
      gGetField? endSt.jvmHeap 0 "totalPositionChange" = some (.i64 hp.ops.zero)) ∧
    Jvm.runJvm dragLeafHooks 10 TouchSlopDetector_getOrientation_prog
      (initGestureJvmState [(0, .heapRef 0)] hp (mkTouchSlopHeap orient total)) =
      some (orientVal orient) ∧
    (∃ endSt,
      Jvm.runJvmRes dragLeafHooks 10 TouchSlopDetector_clinit_prog (initGestureJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "$stable" =
        some (.i32 8)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem touchSlop_default_ctors_equiv (orient : Option GestureOrientation) (useDefault : Bool)
    (hp : GestureHeap) :
    let jhEmpty : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector" []] }
    let mask : UInt32 := if useDefault then 1 else 0
    let expectedOrient := if useDefault then none else orient
    (∃ endSt,
      Jvm.runJvmRes dragMidHooks 20 TouchSlopDetector_init_1_prog
        (initGestureJvmState [(0, .heapRef 0), (1, orientVal orient), (2, .i32 mask), (3, .null)] hp jhEmpty) =
        some (.unit, endSt) ∧
      gGetField? endSt.jvmHeap 0 "orientation" = some (orientVal expectedOrient) ∧
      gGetField? endSt.jvmHeap 0 "totalPositionChange" = some (.i64 hp.ops.zero)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragMidHooks 20 TouchSlopDetector_init_2_prog
        (initGestureJvmState [(0, .heapRef 0)] hp jhEmpty) =
        some (.unit, endSt) ∧
      gGetField? endSt.jvmHeap 0 "orientation" = some .null ∧
      gGetField? endSt.jvmHeap 0 "totalPositionChange" = some (.i64 hp.ops.zero)) := by
  refine ⟨?_, ⟨_, rfl, rfl, rfl⟩⟩
  cases useDefault <;> exact ⟨_, rfl, rfl, rfl⟩

theorem touchSlop_reset_equiv (orient : Option GestureOrientation) (total : UInt64) (hp : GestureHeap) :
    let s : TouchSlopState := { orientation := orient, totalPositionChange := total }
    ∃ endSt,
      Jvm.runJvmRes dragLeafHooks 15 TouchSlopDetector_reset_prog
        (initGestureJvmState [(0, .heapRef 0)] hp (mkTouchSlopHeap orient total)) =
        some (.unit, endSt) ∧
      gGetField? endSt.jvmHeap 0 "totalPositionChange" = some (.i64 (s.reset hp.ops.zero).totalPositionChange) ∧
      gGetField? endSt.jvmHeap 0 "orientation" = some (orientVal (s.reset hp.ops.zero).orientation) :=
  ⟨_, rfl, rfl, rfl⟩

private def mkTouchSlopHeapPut (orient : Option GestureOrientation) (total : UInt64) : Jvm.JvmHeap GestureExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector"
      [("totalPositionChange", .i64 total), ("orientation", orientVal orient)]] }

private def mkTSHeap (isPut : Bool) (orient : Option GestureOrientation) (total : UInt64) : Jvm.JvmHeap GestureExt :=
  if isPut then mkTouchSlopHeapPut orient total else mkTouchSlopHeap orient total

private theorem mainAxis_resFast_gen (isPut : Bool) (orient : Option GestureOrientation)
    (total o : UInt64) (hp : GestureHeap) :
    ∃ endSt,
      Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_mainAxis_prog 0 TouchSlopDetector_mainAxis_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap isPut orient total)) =
      some (.f32 (TouchSlopState.mainAxis orient o), endSt) ∧
      endSt.jvmHeap = mkTSHeap isPut orient total ∧ endSt.heap = hp := by
  cases isPut with
  | false =>
    cases orient with
    | none => exact ⟨_, rfl, rfl, rfl⟩
    | some dir =>
      cases dir with
      | vertical => exact ⟨_, rfl, rfl, rfl⟩
      | horizontal =>
        have h : ∃ endSt,
            Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_mainAxis_prog 0 TouchSlopDetector_mainAxis_prog
              (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap false (some .horizontal) total)) =
            some (.f32 (Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32), endSt) ∧
            endSt.jvmHeap = mkTSHeap false (some .horizontal) total ∧ endSt.heap = hp :=
          ⟨_, rfl, rfl, rfl⟩
        rw [lshr32_toUInt32_eq_ushr32] at h
        exact h
  | true =>
    cases orient with
    | none => exact ⟨_, rfl, rfl, rfl⟩
    | some dir =>
      cases dir with
      | vertical => exact ⟨_, rfl, rfl, rfl⟩
      | horizontal =>
        have h : ∃ endSt,
            Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_mainAxis_prog 0 TouchSlopDetector_mainAxis_prog
              (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap true (some .horizontal) total)) =
            some (.f32 (Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32), endSt) ∧
            endSt.jvmHeap = mkTSHeap true (some .horizontal) total ∧ endSt.heap = hp :=
          ⟨_, rfl, rfl, rfl⟩
        rw [lshr32_toUInt32_eq_ushr32] at h
        exact h

private theorem crossAxis_resFast_gen (isPut : Bool) (orient : Option GestureOrientation)
    (total o : UInt64) (hp : GestureHeap) :
    ∃ endSt,
      Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap isPut orient total)) =
      some (.f32 (TouchSlopState.crossAxis orient o), endSt) ∧
      endSt.jvmHeap = mkTSHeap isPut orient total ∧ endSt.heap = hp := by
  cases isPut with
  | false =>
    cases orient with
    | none =>
      have h : ∃ endSt,
          Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
            (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap false none total)) =
          some (.f32 (Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32), endSt) ∧
          endSt.jvmHeap = mkTSHeap false none total ∧ endSt.heap = hp :=
        ⟨_, rfl, rfl, rfl⟩
      rw [lshr32_toUInt32_eq_ushr32] at h
      exact h
    | some dir =>
      cases dir with
      | horizontal => exact ⟨_, rfl, rfl, rfl⟩
      | vertical =>
        have h : ∃ endSt,
            Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
              (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap false (some .vertical) total)) =
            some (.f32 (Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32), endSt) ∧
            endSt.jvmHeap = mkTSHeap false (some .vertical) total ∧ endSt.heap = hp :=
          ⟨_, rfl, rfl, rfl⟩
        rw [lshr32_toUInt32_eq_ushr32] at h
        exact h
  | true =>
    cases orient with
    | none =>
      have h : ∃ endSt,
          Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
            (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap true none total)) =
          some (.f32 (Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32), endSt) ∧
          endSt.jvmHeap = mkTSHeap true none total ∧ endSt.heap = hp :=
        ⟨_, rfl, rfl, rfl⟩
      rw [lshr32_toUInt32_eq_ushr32] at h
      exact h
    | some dir =>
      cases dir with
      | horizontal => exact ⟨_, rfl, rfl, rfl⟩
      | vertical =>
        have h : ∃ endSt,
            Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
              (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap true (some .vertical) total)) =
            some (.f32 (Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32), endSt) ∧
            endSt.jvmHeap = mkTSHeap true (some .vertical) total ∧ endSt.heap = hp :=
          ⟨_, rfl, rfl, rfl⟩
        rw [lshr32_toUInt32_eq_ushr32] at h
        exact h

theorem touchSlop_mainAxis_equiv (orient : Option GestureOrientation) (total o : UInt64) (hp : GestureHeap) :
    Jvm.runJvm gestureBaseHooks 60 TouchSlopDetector_mainAxis_prog
      (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTouchSlopHeap orient total)) =
      some (.f32 (TouchSlopState.mainAxis orient o)) := by
  obtain ⟨endSt, hrun, _, _⟩ := mainAxis_resFast_gen false orient total o hp
  have hres := Jvm.runJvmRes_of_runJvmResFast0 gestureBaseHooks _ _ _ _ rfl hrun
  simp only [mkTSHeap, Bool.false_eq_true, ↓reduceIte] at hres
  rw [Jvm.runJvm_eq_runJvmRes gestureBaseHooks dragLeaf_hiteZ dragLeaf_hiteNZ, hres]; rfl

theorem touchSlop_crossAxis_equiv (orient : Option GestureOrientation) (total o : UInt64) (hp : GestureHeap) :
    Jvm.runJvm gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog
      (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTouchSlopHeap orient total)) =
      some (.f32 (TouchSlopState.crossAxis orient o)) := by
  obtain ⟨endSt, hrun, _, _⟩ := crossAxis_resFast_gen false orient total o hp
  have hres := Jvm.runJvmRes_of_runJvmResFast0 gestureBaseHooks _ _ _ _ rfl hrun
  simp only [mkTSHeap, Bool.false_eq_true, ↓reduceIte] at hres
  rw [Jvm.runJvm_eq_runJvmRes gestureBaseHooks dragLeaf_hiteZ dragLeaf_hiteNZ, hres]; rfl

private theorem stepInstr_call_mainAxis (isPut : Bool) (orient : Option GestureOrientation)
    (total o : UInt64) (pc : Nat) (stk : List GVal) (locs : Nat → GVal) (hp : GestureHeap) :
    Jvm.stepInstr dragLeafHooks
      (.invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F")
      ⟨pc, .i64 o :: .heapRef 0 :: stk, locs, mkTSHeap isPut orient total, hp⟩ =
    .inl (some ⟨pc + 1, .f32 (TouchSlopState.mainAxis orient o) :: stk, locs, mkTSHeap isPut orient total, hp⟩) := by
  obtain ⟨endSt, hrun, hjh, hhp⟩ := mainAxis_resFast_gen isPut orient total o hp
  have hraw : Jvm.stepInstr dragLeafHooks
      (.invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F")
      ⟨pc, .i64 o :: .heapRef 0 :: stk, locs, mkTSHeap isPut orient total, hp⟩ =
    match Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_mainAxis_prog 0 TouchSlopDetector_mainAxis_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap isPut orient total)) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, eSt.jvmHeap, eSt.heap⟩)
    | none => .inr none := rfl
  rw [hraw, hrun]; dsimp only; rw [hjh, hhp]

private theorem stepInstr_call_crossAxis (isPut : Bool) (orient : Option GestureOrientation)
    (total o : UInt64) (pc : Nat) (stk : List GVal) (locs : Nat → GVal) (hp : GestureHeap) :
    Jvm.stepInstr dragLeafHooks
      (.invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "crossAxis-k-4lQ0M" "(J)F")
      ⟨pc, .i64 o :: .heapRef 0 :: stk, locs, mkTSHeap isPut orient total, hp⟩ =
    .inl (some ⟨pc + 1, .f32 (TouchSlopState.crossAxis orient o) :: stk, locs, mkTSHeap isPut orient total, hp⟩) := by
  obtain ⟨endSt, hrun, hjh, hhp⟩ := crossAxis_resFast_gen isPut orient total o hp
  have hraw : Jvm.stepInstr dragLeafHooks
      (.invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "crossAxis-k-4lQ0M" "(J)F")
      ⟨pc, .i64 o :: .heapRef 0 :: stk, locs, mkTSHeap isPut orient total, hp⟩ =
    match Jvm.runJvmResFast gestureBaseHooks 60 TouchSlopDetector_crossAxis_prog 0 TouchSlopDetector_crossAxis_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .i64 o)] hp (mkTSHeap isPut orient total)) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, eSt.jvmHeap, eSt.heap⟩)
    | none => .inr none := rfl
  rw [hraw, hrun]; dsimp only; rw [hjh, hhp]

private theorem drag_step_invokevirtual (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (cls method desc : String) (tail : List JvmInstr)
    (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (st' : GState)
    (hstep : Jvm.stepInstr hooks (.invokevirtual cls method desc) ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokevirtual cls method desc :: tail) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) tail st' := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  dsimp only
  simp only [hpc', ↓reduceIte]

private theorem drag_step_invokespecial (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (cls method desc : String) (tail : List JvmInstr)
    (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (st' : GState)
    (hstep : Jvm.stepInstr hooks (.invokespecial cls method desc) ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokespecial cls method desc :: tail) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) tail st' := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  dsimp only
  simp only [hpc', ↓reduceIte]

private theorem calcPost_step_0_to_20 (isPut : Bool) (dir : GestureOrientation) (total : UInt64)
    (touchSlop : Float32) (hp : GestureHeap) (f : Nat) :
    let jh := mkTSHeap isPut (some dir) total
    let st0 := initGestureJvmState [(0, .heapRef 0), (1, .f32 touchSlop)] hp jh
    Jvm.runJvmResFast dragLeafHooks (f + 6) TouchSlopDetector_calculatePostSlopOffset_prog 0
      TouchSlopDetector_calculatePostSlopOffset_prog st0 =
    Jvm.runJvmResFast dragLeafHooks f TouchSlopDetector_calculatePostSlopOffset_prog 20
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 20)
      ⟨20, [.i64 total, .heapRef 0], st0.locals, jh, hp⟩ := by
  cases isPut <;> cases dir <;> rfl

private theorem calcPost_step_21_to_24 (isPut : Bool) (dir : GestureOrientation) (total : UInt64)
    (m : Float32) (baseLocs : Nat → GVal) (h0 : baseLocs 0 = .heapRef 0) (hp : GestureHeap) (f : Nat) :
    let jh := mkTSHeap isPut (some dir) total
    Jvm.runJvmResFast dragLeafHooks (f + 3) TouchSlopDetector_calculatePostSlopOffset_prog 21
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 21)
      ⟨21, [.f32 m], baseLocs, jh, hp⟩ =
    Jvm.runJvmResFast dragLeafHooks f TouchSlopDetector_calculatePostSlopOffset_prog 24
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 24)
      ⟨24, [.i64 total, .heapRef 0, .f32 m], baseLocs, jh, hp⟩ := by
  dsimp only
  have hbase : baseLocs = setLocal baseLocs 0 (.heapRef 0) := by
    funext i; unfold setLocal; by_cases hi : i = 0
    · subst hi; exact h0
    · simp [hi]
  rw [hbase]
  cases isPut <;> cases dir <;> rfl

private theorem calcPost_step_34_to_96 (isPut : Bool) (dir : GestureOrientation) (total : UInt64)
    (fm c : Float32) (baseLocs : Nat → GVal) (h0 : baseLocs 0 = .heapRef 0) (hp : GestureHeap) :
    let jh := mkTSHeap isPut (some dir) total
    let locs33 := setLocal baseLocs 2 (.f32 fm)
    let rawPost : UInt64 := match dir with
      | .horizontal =>
        UInt64.ofBitVec (fm.toBits.toBitVec.signExtend 64) <<< 32 |||
        UInt64.ofBitVec (c.toBits.toBitVec.signExtend 64) &&& 4294967295
      | .vertical =>
        UInt64.ofBitVec (c.toBits.toBitVec.signExtend 64) <<< 32 |||
        UInt64.ofBitVec (fm.toBits.toBitVec.signExtend 64) &&& 4294967295
    ∃ endSt,
      Jvm.runJvmResFast dragLeafHooks 100 TouchSlopDetector_calculatePostSlopOffset_prog 34
        (TouchSlopDetector_calculatePostSlopOffset_prog.drop 34)
        ⟨34, [.f32 c], locs33, jh, hp⟩ =
      some (.i64 rawPost, endSt) ∧ endSt.jvmHeap = jh ∧ endSt.heap = hp := by
  dsimp only
  have hbase : baseLocs = setLocal baseLocs 0 (.heapRef 0) := by
    funext i; unfold setLocal; by_cases hi : i = 0
    · subst hi; exact h0
    · simp [hi]
  rw [hbase]
  cases isPut <;> cases dir <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem calcPost_step_25_to_33 (isPut : Bool) (dir : GestureOrientation) (total : UInt64)
    (m touchSlop : Float32) (baseLocs : Nat → GVal) (h0 : baseLocs 0 = .heapRef 0)
    (h1 : baseLocs 1 = .f32 touchSlop) (hp : GestureHeap) (f : Nat) :
    let jh := mkTSHeap isPut (some dir) total
    let fm := m - float32Signum m * touchSlop
    Jvm.runJvmResFast dragLeafHooks (f + 8) TouchSlopDetector_calculatePostSlopOffset_prog 25
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 25)
      ⟨25, [.f32 m, .f32 m], baseLocs, jh, hp⟩ =
    Jvm.runJvmResFast dragLeafHooks f TouchSlopDetector_calculatePostSlopOffset_prog 33
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 33)
      ⟨33, [.i64 total, .heapRef 0], setLocal baseLocs 2 (.f32 fm), jh, hp⟩ := by
  dsimp only
  have hbase : baseLocs = setLocal (setLocal baseLocs 0 (.heapRef 0)) 1 (.f32 touchSlop) := by
    funext i; unfold setLocal
    by_cases hi1 : i = 1
    · subst hi1; exact h1
    · by_cases hi0 : i = 0
      · subst hi0; simp [hi1, h0]
      · simp [hi1, hi0]
  rw [hbase]
  cases isPut <;> cases dir <;> rfl

private theorem calculatePostSlopOffset_resFast_gen (isPut : Bool) (orient : Option GestureOrientation)
    (total : UInt64) (touchSlop : Float32) (hp : GestureHeap) :
    let s : TouchSlopState := { orientation := orient, totalPositionChange := total }
    ∃ endSt,
      Jvm.runJvmResFast dragLeafHooks 120 TouchSlopDetector_calculatePostSlopOffset_prog 0
        TouchSlopDetector_calculatePostSlopOffset_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .f32 touchSlop)] hp (mkTSHeap isPut orient total)) =
      some (.i64 (s.calculatePostSlopOffset hp.ops touchSlop), endSt) ∧
      endSt.jvmHeap = mkTSHeap isPut orient total ∧ endSt.heap = hp := by
  cases orient with
  | none =>
    cases isPut <;> exact ⟨_, rfl, rfl, rfl⟩
  | some dir =>
    let jh := mkTSHeap isPut (some dir) total
    let st0 := initGestureJvmState [(0, .heapRef 0), (1, .f32 touchSlop)] hp jh
    let m := TouchSlopState.mainAxis (some dir) total
    let c := TouchSlopState.crossAxis (some dir) total
    let fm := m - float32Signum m * touchSlop
    have hpost : (match dir with
        | .horizontal =>
          UInt64.ofBitVec (fm.toBits.toBitVec.signExtend 64) <<< 32 |||
          UInt64.ofBitVec (c.toBits.toBitVec.signExtend 64) &&& 4294967295
        | .vertical =>
          UInt64.ofBitVec (c.toBits.toBitVec.signExtend 64) <<< 32 |||
          UInt64.ofBitVec (fm.toBits.toBitVec.signExtend 64) &&& 4294967295) =
        TouchSlopState.calculatePostSlopOffset hp.ops
          { orientation := some dir, totalPositionChange := total } touchSlop := by
      cases dir <;> (dsimp only [fm, m, c]; rw [i2l_packOffset]; rfl)
    have h0 := calcPost_step_0_to_20 isPut dir total touchSlop hp 114
    have hd20 : TouchSlopDetector_calculatePostSlopOffset_prog.drop 20 =
        .invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F" ::
        TouchSlopDetector_calculatePostSlopOffset_prog.drop 21 := rfl
    have hst20 := stepInstr_call_mainAxis isPut (some dir) total total 20 [] st0.locals hp
    have h20 := drag_step_invokevirtual dragLeafHooks 113 TouchSlopDetector_calculatePostSlopOffset_prog 20
      "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F"
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 21) [.i64 total, .heapRef 0] st0.locals jh hp _ hst20 rfl
    have h21 := calcPost_step_21_to_24 isPut dir total m st0.locals rfl hp 110
    have hd24 : TouchSlopDetector_calculatePostSlopOffset_prog.drop 24 =
        .invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F" ::
        TouchSlopDetector_calculatePostSlopOffset_prog.drop 25 := rfl
    have hst24 := stepInstr_call_mainAxis isPut (some dir) total total 24 [.f32 m] st0.locals hp
    have h24 := drag_step_invokevirtual dragLeafHooks 109 TouchSlopDetector_calculatePostSlopOffset_prog 24
      "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F"
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 25) [.i64 total, .heapRef 0, .f32 m] st0.locals jh hp _ hst24 rfl
    let locs33 := setLocal st0.locals 2 (.f32 fm)
    have h25 := calcPost_step_25_to_33 isPut dir total m touchSlop st0.locals rfl rfl hp 101
    have hd33 : TouchSlopDetector_calculatePostSlopOffset_prog.drop 33 =
        .invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "crossAxis-k-4lQ0M" "(J)F" ::
        TouchSlopDetector_calculatePostSlopOffset_prog.drop 34 := rfl
    have hst33 := stepInstr_call_crossAxis isPut (some dir) total total 33 [] locs33 hp
    have h33 := drag_step_invokevirtual dragLeafHooks 100 TouchSlopDetector_calculatePostSlopOffset_prog 33
      "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "crossAxis-k-4lQ0M" "(J)F"
      (TouchSlopDetector_calculatePostSlopOffset_prog.drop 34) [.i64 total, .heapRef 0] locs33 jh hp _ hst33 rfl
    obtain ⟨endSt, h34, hjh, hhp⟩ := calcPost_step_34_to_96 isPut dir total fm c st0.locals rfl hp
    refine ⟨endSt, ?_, hjh, hhp⟩
    rw [h0, hd20, h20, h21, hd24, h24, h25, hd33, h33, h34, hpost]

theorem touchSlop_calculatePostSlopOffset_equiv (orient : Option GestureOrientation)
    (total : UInt64) (touchSlop : Float32) (hp : GestureHeap) :
    let s : TouchSlopState := { orientation := orient, totalPositionChange := total }
    Jvm.runJvm dragLeafHooks 120 TouchSlopDetector_calculatePostSlopOffset_prog
      (initGestureJvmState [(0, .heapRef 0), (1, .f32 touchSlop)] hp (mkTouchSlopHeap orient total)) =
      some (.i64 (s.calculatePostSlopOffset hp.ops touchSlop)) := by
  obtain ⟨endSt, hrun, _, _⟩ := calculatePostSlopOffset_resFast_gen false orient total touchSlop hp
  have hres := Jvm.runJvmRes_of_runJvmResFast0 dragLeafHooks _ _ _ _ rfl hrun
  simp only [mkTSHeap, Bool.false_eq_true, ↓reduceIte] at hres
  rw [Jvm.runJvm_eq_runJvmRes dragLeafHooks dragLeaf_hiteZ dragLeaf_hiteNZ, hres]; rfl

private theorem calculatePostSlopOffset_resFast_put (orient : Option GestureOrientation)
    (total : UInt64) (touchSlop : Float32) (hp : GestureHeap) :
    let s : TouchSlopState := { orientation := orient, totalPositionChange := total }
    ∃ endSt,
      Jvm.runJvmResFast dragLeafHooks 120 TouchSlopDetector_calculatePostSlopOffset_prog 0
        TouchSlopDetector_calculatePostSlopOffset_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .f32 touchSlop)] hp (mkTouchSlopHeapPut orient total)) =
      some (.i64 (s.calculatePostSlopOffset hp.ops touchSlop), endSt) ∧
      endSt.jvmHeap = mkTouchSlopHeapPut orient total ∧ endSt.heap = hp :=
  calculatePostSlopOffset_resFast_gen true orient total touchSlop hp

private theorem drag_step_iflt (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (tail : List JvmInstr)
    (v : UInt32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.iflt target :: tail) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      if v.toBitVec.slt 0#32 then
        Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast hooks fuel prog (pc + 1) tail ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases v.toBitVec.slt 0#32 <;> rfl

private theorem step_addPIC_ge_false (f : Nat) (cmp : UInt32) (hslt : cmp.toBitVec.slt 0#32 = true)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    ∃ endSt,
      Jvm.runJvmResFast dragMidHooks (f + 10) TouchSlopDetector_addPointerInputChange_prog 35
        (TouchSlopDetector_addPointerInputChange_prog.drop 35)
        ⟨35, [.i32 cmp], locs, jh, hp⟩ = some (.null, endSt) ∧
      endSt.jvmHeap = jh := by
  have hd35 : TouchSlopDetector_addPointerInputChange_prog.drop 35 =
      .iflt 38 :: TouchSlopDetector_addPointerInputChange_prog.drop 36 := rfl
  have hstep := drag_step_iflt dragMidHooks (f + 9) TouchSlopDetector_addPointerInputChange_prog 35 38
    (TouchSlopDetector_addPointerInputChange_prog.drop 36) cmp [] locs jh hp
  rw [hslt] at hstep; simp only [↓reduceIte] at hstep
  have htail : Jvm.runJvmResFast dragMidHooks (f + 9) TouchSlopDetector_addPointerInputChange_prog 38
      (TouchSlopDetector_addPointerInputChange_prog.drop 38)
      ⟨38, [], locs, jh, hp⟩ =
    some (.null, ⟨48, [.null], setLocal locs 10 (.i32 0), jh, hp⟩) := rfl
  refine ⟨⟨48, [.null], setLocal locs 10 (.i32 0), jh, hp⟩, ?_, rfl⟩
  rw [hd35, hstep, htail]

private theorem addPIC_step_45_to_48 (f : Nat) (post : UInt64) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast dragMidHooks (f + 6) TouchSlopDetector_addPointerInputChange_prog 45
      (TouchSlopDetector_addPointerInputChange_prog.drop 45)
      ⟨45, [.i64 post], locs, jh, hp⟩ =
    some (.ext (.boxedOffset post), ⟨48, [.ext (.boxedOffset post)], locs, jh, hp⟩) := rfl

private theorem addPIC_step_36_to_44 (f : Nat) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast dragMidHooks (f + 7) TouchSlopDetector_addPointerInputChange_prog 36
      (TouchSlopDetector_addPointerInputChange_prog.drop 36)
      ⟨36, [], locs, jh, hp⟩ =
    Jvm.runJvmResFast dragMidHooks f TouchSlopDetector_addPointerInputChange_prog 44
      (TouchSlopDetector_addPointerInputChange_prog.drop 44)
      ⟨44, [locs 2, locs 0], setLocal locs 10 (.i32 1), jh, hp⟩ := rfl

private theorem dragMid_step_calcPost (pc : Nat) (sl : Float32) (recv : GVal) (rest : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr dragMidHooks
      (.invokespecial "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "calculatePostSlopOffset-tuRUvjQ" "(F)J")
      ⟨pc, .f32 sl :: recv :: rest, locs, jh, hp⟩ =
    match Jvm.runJvmResFast dragLeafHooks 120 TouchSlopDetector_calculatePostSlopOffset_prog 0
        TouchSlopDetector_calculatePostSlopOffset_prog (initGestureJvmState [(0, recv), (1, .f32 sl)] hp jh) with
    | some (retVal, endSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none := rfl

private theorem step_addPIC_ge_true (orient : Option GestureOrientation) (total : UInt64)
    (touchSlop : Float32) (f : Nat) (cmp : UInt32) (hslt : cmp.toBitVec.slt 0#32 = false)
    (locs : Nat → GVal) (hloc0 : locs 0 = .heapRef 0) (hloc2 : locs 2 = .f32 touchSlop)
    (hp : GestureHeap) :
    let post := TouchSlopState.calculatePostSlopOffset hp.ops
      { orientation := orient, totalPositionChange := total } touchSlop
    ∃ endSt,
      Jvm.runJvmResFast dragMidHooks (f + 15) TouchSlopDetector_addPointerInputChange_prog 35
        (TouchSlopDetector_addPointerInputChange_prog.drop 35)
        ⟨35, [.i32 cmp], locs, mkTouchSlopHeapPut orient total, hp⟩ =
      some (.ext (.boxedOffset post), endSt) ∧
      endSt.jvmHeap = mkTouchSlopHeapPut orient total := by
  dsimp only
  let jh := mkTouchSlopHeapPut orient total
  have hd35 : TouchSlopDetector_addPointerInputChange_prog.drop 35 =
      .iflt 38 :: TouchSlopDetector_addPointerInputChange_prog.drop 36 := rfl
  have h35 := drag_step_iflt dragMidHooks (f + 14) TouchSlopDetector_addPointerInputChange_prog 35 38
    (TouchSlopDetector_addPointerInputChange_prog.drop 36) cmp [] locs jh hp
  rw [hslt] at h35; simp only [Bool.false_eq_true, ↓reduceIte] at h35
  let locs44 := setLocal locs 10 (.i32 1)
  have h36 := addPIC_step_36_to_44 (f + 7) locs jh hp
  have hd44 : TouchSlopDetector_addPointerInputChange_prog.drop 44 =
      .invokespecial "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "calculatePostSlopOffset-tuRUvjQ" "(F)J" ::
      TouchSlopDetector_addPointerInputChange_prog.drop 45 := rfl
  obtain ⟨postEnd, hpostRun, hpostJh, hpostHp⟩ := calculatePostSlopOffset_resFast_put orient total touchSlop hp
  let post := TouchSlopState.calculatePostSlopOffset hp.ops
    { orientation := orient, totalPositionChange := total } touchSlop
  have hstep44 : Jvm.stepInstr dragMidHooks
      (.invokespecial "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "calculatePostSlopOffset-tuRUvjQ" "(F)J")
      ⟨44, [.f32 touchSlop, .heapRef 0], locs44, jh, hp⟩ =
    .inl (some ⟨45, [.i64 post], locs44, jh, hp⟩) := by
    rw [dragMid_step_calcPost, hpostRun]
    dsimp only
    rw [hpostJh, hpostHp]
  have h44 := drag_step_invokespecial dragMidHooks (f + 6) TouchSlopDetector_addPointerInputChange_prog 44
    "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "calculatePostSlopOffset-tuRUvjQ" "(F)J"
    (TouchSlopDetector_addPointerInputChange_prog.drop 45) [.f32 touchSlop, .heapRef 0] locs44 jh hp _ hstep44 rfl
  have h45 := addPIC_step_45_to_48 f post locs44 jh hp
  have h14eq : f + 14 = (f + 7) + 7 := by omega
  refine ⟨⟨48, [.ext (.boxedOffset post)], locs44, jh, hp⟩, ?_, rfl⟩
  rw [hd35, h35, h14eq, h36, hloc0, hloc2, hd44, h44, h45]

private theorem addPIC_step_0_to_35_none (total : UInt64) (chg : PointerChange) (touchSlop : Float32)
    (hp : GestureHeap) (f : Nat) :
    let newTotal := hp.ops.plus total (hp.ops.minus chg.position chg.previousPosition)
    let cmp : UInt32 := if touchSlop < hp.ops.distance newTotal then 1
      else if hp.ops.distance newTotal == touchSlop then 0 else 4294967295
    let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext (.pointerChange chg)), (2, .f32 touchSlop)]
      hp (mkTouchSlopHeap none total)
    let locs35 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.i64 chg.position))
      5 (.i64 chg.previousPosition)) 7 (.i64 (hp.ops.minus chg.position chg.previousPosition)))
      9 (.f32 (hp.ops.distance newTotal))
    Jvm.runJvmResFast dragMidHooks (f + 30) TouchSlopDetector_addPointerInputChange_prog 0
      TouchSlopDetector_addPointerInputChange_prog st0 =
    Jvm.runJvmResFast dragMidHooks f TouchSlopDetector_addPointerInputChange_prog 35
      (TouchSlopDetector_addPointerInputChange_prog.drop 35)
      ⟨35, [.i32 cmp], locs35, mkTouchSlopHeapPut none newTotal, hp⟩ := rfl

private theorem addPIC_step_0_to_29_some (dir : GestureOrientation) (total : UInt64) (chg : PointerChange)
    (touchSlop : Float32) (hp : GestureHeap) (f : Nat) :
    let newTotal := hp.ops.plus total (hp.ops.minus chg.position chg.previousPosition)
    let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext (.pointerChange chg)), (2, .f32 touchSlop)]
      hp (mkTouchSlopHeap (some dir) total)
    let locs29 := setLocal (setLocal (setLocal st0.locals 3 (.i64 chg.position))
      5 (.i64 chg.previousPosition)) 7 (.i64 (hp.ops.minus chg.position chg.previousPosition))
    Jvm.runJvmResFast dragMidHooks (f + 25) TouchSlopDetector_addPointerInputChange_prog 0
      TouchSlopDetector_addPointerInputChange_prog st0 =
    Jvm.runJvmResFast dragMidHooks f TouchSlopDetector_addPointerInputChange_prog 29
      (TouchSlopDetector_addPointerInputChange_prog.drop 29)
      ⟨29, [.i64 newTotal, .heapRef 0], locs29, mkTouchSlopHeapPut (some dir) newTotal, hp⟩ := by
  cases dir <;> rfl

private theorem addPIC_step_30_to_35 (mVal touchSlop : Float32) (l : Nat → GVal) (h2 : l 2 = .f32 touchSlop)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast dragMidHooks (f + 5) TouchSlopDetector_addPointerInputChange_prog 30
      (TouchSlopDetector_addPointerInputChange_prog.drop 30)
      ⟨30, [.f32 mVal], l, jh, hp⟩ =
    Jvm.runJvmResFast dragMidHooks f TouchSlopDetector_addPointerInputChange_prog 35
      (TouchSlopDetector_addPointerInputChange_prog.drop 35)
      ⟨35, [.i32 (if touchSlop < float32Abs mVal then 1 else if float32Abs mVal == touchSlop then 0 else 4294967295)],
        setLocal l 9 (.f32 (float32Abs mVal)), jh, hp⟩ := by
  have hl : l = setLocal l 2 (.f32 touchSlop) := by
    funext i; unfold setLocal; by_cases hi : i = 2
    · subst hi; exact h2
    · simp [hi]
  rw [hl]; rfl

theorem touchSlop_addPointerInputChange_equiv (orient : Option GestureOrientation)
    (total : UInt64) (chg : PointerChange) (touchSlop : Float32) (hp : GestureHeap) :
    let s : TouchSlopState := { orientation := orient, totalPositionChange := total }
    let res := s.addPointerInputChange hp.ops chg.position chg.previousPosition touchSlop
    let expectedVal : GVal := match res.2 with | some o => .ext (.boxedOffset o) | none => .null
    ∃ endSt,
      Jvm.runJvmRes dragMidHooks 80 TouchSlopDetector_addPointerInputChange_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .ext (.pointerChange chg)), (2, .f32 touchSlop)]
          hp (mkTouchSlopHeap orient total)) =
        some (expectedVal, endSt) ∧
      gGetField? endSt.jvmHeap 0 "totalPositionChange" = some (.i64 res.1.totalPositionChange) := by
  dsimp only
  let newTotal := hp.ops.plus total (hp.ops.minus chg.position chg.previousPosition)
  let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext (.pointerChange chg)), (2, .f32 touchSlop)]
    hp (mkTouchSlopHeap orient total)
  have hfast : ∃ endSt,
      Jvm.runJvmResFast dragMidHooks 80 TouchSlopDetector_addPointerInputChange_prog 0
        TouchSlopDetector_addPointerInputChange_prog st0 =
      some (match (TouchSlopState.addPointerInputChange hp.ops ⟨orient, total⟩
          chg.position chg.previousPosition touchSlop).2 with
        | some o => .ext (.boxedOffset o) | none => .null, endSt) ∧
      gGetField? endSt.jvmHeap 0 "totalPositionChange" = some (.i64 newTotal) := by
    cases orient with
    | none =>
      let cmp : UInt32 := if touchSlop < hp.ops.distance newTotal then 1
        else if hp.ops.distance newTotal == touchSlop then 0 else 4294967295
      let locs35 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.i64 chg.position))
        5 (.i64 chg.previousPosition)) 7 (.i64 (hp.ops.minus chg.position chg.previousPosition)))
        9 (.f32 (hp.ops.distance newTotal))
      have hpre := addPIC_step_0_to_35_none total chg touchSlop hp 50
      have hcmp : cmp.toBitVec.slt 0#32 = !(float32Ge (hp.ops.distance newTotal) touchSlop) :=
        fcmpl_iflt_eq_not_ge (hp.ops.distance newTotal) touchSlop
      unfold TouchSlopState.addPointerInputChange
      dsimp only
      cases hge : float32Ge (hp.ops.distance newTotal) touchSlop
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hslt : cmp.toBitVec.slt 0#32 = true := by rw [hcmp, hge]; rfl
        obtain ⟨endSt, hrun, hjh⟩ := step_addPIC_ge_false 40 cmp hslt locs35 (mkTouchSlopHeapPut none newTotal) hp
        refine ⟨endSt, ?_, by rw [hjh]; rfl⟩
        rw [hpre]; exact hrun
      · simp only [↓reduceIte]
        have hslt : cmp.toBitVec.slt 0#32 = false := by rw [hcmp, hge]; rfl
        obtain ⟨endSt, hrun, hjh⟩ :=
          step_addPIC_ge_true none newTotal touchSlop 35 cmp hslt locs35 rfl rfl hp
        refine ⟨endSt, ?_, by rw [hjh]; rfl⟩
        rw [hpre]; exact hrun
    | some dir =>
      let m := TouchSlopState.mainAxis (some dir) newTotal
      let absM := float32Abs m
      let cmp : UInt32 := if touchSlop < absM then 1 else if absM == touchSlop then 0 else 4294967295
      let locs29 := setLocal (setLocal (setLocal st0.locals 3 (.i64 chg.position))
        5 (.i64 chg.previousPosition)) 7 (.i64 (hp.ops.minus chg.position chg.previousPosition))
      let locs35 := setLocal locs29 9 (.f32 absM)
      have h0_29 := addPIC_step_0_to_29_some dir total chg touchSlop hp 55
      have hd29 : TouchSlopDetector_addPointerInputChange_prog.drop 29 =
          .invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F" ::
          TouchSlopDetector_addPointerInputChange_prog.drop 30 := rfl
      have hst29 : Jvm.stepInstr dragMidHooks
          (.invokevirtual "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F")
          ⟨29, [.i64 newTotal, .heapRef 0], locs29, mkTouchSlopHeapPut (some dir) newTotal, hp⟩ =
        .inl (some ⟨30, [.f32 m], locs29, mkTouchSlopHeapPut (some dir) newTotal, hp⟩) :=
        stepInstr_call_mainAxis true (some dir) newTotal newTotal 29 [] locs29 hp
      have h29 := drag_step_invokevirtual dragMidHooks 54 TouchSlopDetector_addPointerInputChange_prog 29
        "com/alexvanyo/composelife/ui/util/TouchSlopDetector" "mainAxis-k-4lQ0M" "(J)F"
        (TouchSlopDetector_addPointerInputChange_prog.drop 30) [.i64 newTotal, .heapRef 0]
        locs29 (mkTouchSlopHeapPut (some dir) newTotal) hp _ hst29 rfl
      have h30_35 := addPIC_step_30_to_35 m touchSlop locs29 rfl (mkTouchSlopHeapPut (some dir) newTotal) hp 49
      have hpre : Jvm.runJvmResFast dragMidHooks 80 TouchSlopDetector_addPointerInputChange_prog 0
          TouchSlopDetector_addPointerInputChange_prog st0 =
        Jvm.runJvmResFast dragMidHooks 49 TouchSlopDetector_addPointerInputChange_prog 35
          (TouchSlopDetector_addPointerInputChange_prog.drop 35)
          ⟨35, [.i32 cmp], locs35, mkTouchSlopHeapPut (some dir) newTotal, hp⟩ := by
        rw [h0_29, hd29, h29, h30_35]
      have hcmp : cmp.toBitVec.slt 0#32 = !(float32Ge absM touchSlop) := fcmpl_iflt_eq_not_ge absM touchSlop
      unfold TouchSlopState.addPointerInputChange
      dsimp only
      cases hge : float32Ge absM touchSlop
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hslt : cmp.toBitVec.slt 0#32 = true := by rw [hcmp, hge]; rfl
        obtain ⟨endSt, hrun, hjh⟩ :=
          step_addPIC_ge_false 39 cmp hslt locs35 (mkTouchSlopHeapPut (some dir) newTotal) hp
        refine ⟨endSt, ?_, by rw [hjh]; rfl⟩
        rw [hpre]; exact hrun
      · simp only [↓reduceIte]
        have hslt : cmp.toBitVec.slt 0#32 = false := by rw [hcmp, hge]; rfl
        obtain ⟨endSt, hrun, hjh⟩ :=
          step_addPIC_ge_true (some dir) newTotal touchSlop 34 cmp hslt locs35 rfl rfl hp
        refine ⟨endSt, ?_, by rw [hjh]; rfl⟩
        rw [hpre]; exact hrun
  obtain ⟨endSt, hrun, hf⟩ := hfast
  have hfst : (TouchSlopState.addPointerInputChange hp.ops { orientation := orient, totalPositionChange := total }
      chg.position chg.previousPosition touchSlop).1.totalPositionChange = newTotal := by
    unfold TouchSlopState.addPointerInputChange
    dsimp only
    split <;> split <;> rfl
  rw [hfst]
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hrun, hf⟩


end UiCommon.KotlinJvmVerification
