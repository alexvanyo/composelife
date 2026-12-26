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

/-- Extract pointer list length for fuel sizing on nested lifted-bytecode dispatches. -/
def eventChangesLen : GVal → Nat
  | .ext (.pointerEvent cs) => cs.length
  | _ => 0

/-- Layer-0 hooks for `CustomTransformGestureDetectorKt`: dispatches leaf methods
    (`angle`, `detectTransformGestures`, `calculateCentroid`) directly to lifted bytecode. -/
def transformLeafHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { gestureBaseHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "angle-k-4lQ0M",
          "(J)F", offVal :: rest =>
        match offVal.asI64? with
        | some o =>
          match Jvm.runJvmResFast gestureBaseHooks 140 CustomTransformGestureDetectorKt_angle_prog 0
              CustomTransformGestureDetectorKt_angle_prog
              (initGestureJvmState [(0, .i64 o)] st.heap {}) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "detectTransformGestures",
          "(Landroidx/compose/ui/input/pointer/PointerInputScope;ZLjava/util/Set;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: onGest :: onEnd :: onStart :: excl :: panLock :: scope :: rest =>
        match Jvm.runJvmResFast gestureBaseHooks 90 CustomTransformGestureDetectorKt_detectTransformGestures_prog 0
            CustomTransformGestureDetectorKt_detectTransformGestures_prog
            (initGestureJvmState
              [(0, scope), (1, panLock), (2, excl), (3, onStart), (4, onEnd), (5, onGest), (6, cont)]
              st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          let st' := { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }
          .inl (some st')
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateCentroid",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J",
          useCur :: excl :: ev :: rest =>
        let fuel := 65 * eventChangesLen ev + 80
        match Jvm.runJvmResFast gestureBaseHooks fuel CustomTransformGestureDetectorKt_calculateCentroid_prog 0
            CustomTransformGestureDetectorKt_calculateCentroid_prog
            (initGestureJvmState [(0, ev), (1, excl), (2, useCur)] st.heap {}) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => gestureBaseHooks.stepInvokeStatic st cls method desc }

/-- Layer-1 hooks adding `calculateCentroid$default`, `calculateCentroidSize`, `calculatePan`. -/
def transformMidHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { transformLeafHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateCentroid$default",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J",
          obj :: mask :: useCur :: excl :: ev :: rest =>
        match Jvm.runJvmResFast transformLeafHooks 30 CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
            CustomTransformGestureDetectorKt_calculateCentroid_default_prog
            (initGestureJvmState [(0, ev), (1, excl), (2, useCur), (3, mask), (4, obj)] st.heap {}) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateCentroidSize",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F",
          useCur :: excl :: ev :: rest =>
        let fuel := 65 * eventChangesLen ev + 90
        match Jvm.runJvmResFast transformLeafHooks fuel CustomTransformGestureDetectorKt_calculateCentroidSize_prog 0
            CustomTransformGestureDetectorKt_calculateCentroidSize_prog
            (initGestureJvmState [(0, ev), (1, excl), (2, useCur)] st.heap {}) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculatePan",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J",
          excl :: ev :: rest =>
        match Jvm.runJvmResFast transformLeafHooks 45 CustomTransformGestureDetectorKt_calculatePan_prog 0
            CustomTransformGestureDetectorKt_calculatePan_prog
            (initGestureJvmState [(0, ev), (1, excl)] st.heap {}) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => transformLeafHooks.stepInvokeStatic st cls method desc }

/-- Full hooks for `CustomTransformGestureDetectorKt`, adding `calculateZoom` and `calculateRotation`. -/
def transformHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { transformMidHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateZoom",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F",
          excl :: ev :: rest =>
        match Jvm.runJvmResFast transformMidHooks 60 CustomTransformGestureDetectorKt_calculateZoom_prog 0
            CustomTransformGestureDetectorKt_calculateZoom_prog
            (initGestureJvmState [(0, ev), (1, excl)] st.heap {}) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateRotation",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F",
          excl :: ev :: rest =>
        let fuel := 155 * eventChangesLen ev + 160
        match Jvm.runJvmResFast transformMidHooks fuel CustomTransformGestureDetectorKt_calculateRotation_prog 0
            CustomTransformGestureDetectorKt_calculateRotation_prog
            (initGestureJvmState [(0, ev), (1, excl)] st.heap {}) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => transformMidHooks.stepInvokeStatic st cls method desc }

private theorem gestBase_hiteZ (v : GVal) (t e : Option GVal) :
    gestureBaseHooks.iteZero? v t e =
      match gestureBaseHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [gestureBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem gestBase_hiteNZ (v : GVal) (t e : Option GVal) :
    gestureBaseHooks.iteNonZero? v t e =
      match gestureBaseHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [gestureBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem trLeaf_hiteZ (v : GVal) (t e : Option GVal) :
    transformLeafHooks.iteZero? v t e =
      match transformLeafHooks.isZero? v with | some true => t | some false => e | none => none :=
  gestBase_hiteZ v t e

theorem trLeaf_hiteNZ (v : GVal) (t e : Option GVal) :
    transformLeafHooks.iteNonZero? v t e =
      match transformLeafHooks.isZero? v with | some true => e | some false => t | none => none :=
  gestBase_hiteNZ v t e

theorem trMid_hiteZ (v : GVal) (t e : Option GVal) :
    transformMidHooks.iteZero? v t e =
      match transformMidHooks.isZero? v with | some true => t | some false => e | none => none :=
  gestBase_hiteZ v t e

theorem trMid_hiteNZ (v : GVal) (t e : Option GVal) :
    transformMidHooks.iteNonZero? v t e =
      match transformMidHooks.isZero? v with | some true => e | some false => t | none => none :=
  gestBase_hiteNZ v t e

theorem tr_hiteZ (v : GVal) (t e : Option GVal) :
    transformHooks.iteZero? v t e =
      match transformHooks.isZero? v with | some true => t | some false => e | none => none :=
  gestBase_hiteZ v t e

theorem tr_hiteNZ (v : GVal) (t e : Option GVal) :
    transformHooks.iteNonZero? v t e =
      match transformHooks.isZero? v with | some true => e | some false => t | none => none :=
  gestBase_hiteNZ v t e

/-! ### Float & Bit Helpers -/

private theorem tr_lshr32_eq_ushr32 (o : UInt64) :
    (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32 = (o >>> 32).toUInt32 := by
  cases o with | ofBitVec ob =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have h1 : 32 + i < 64 := by omega
  have h2 : i < 64 := by omega
  simp [h1, h2, BitVec.getElem_sshiftRight, BitVec.getLsbD_eq_getElem]

theorem fcmpg_eq_zero_iff (a : Float32) :
    ((if a < Float32.ofBits 0 then (4294967295 : UInt32)
      else if a == Float32.ofBits 0 then 0 else 1) == 0) = (a == Float32.ofBits 0) := by
  by_cases hlt : a < Float32.ofBits 0
  · simp only [hlt, ↓reduceIte]
    have h1 : a.toModel.unpack.compare (Float32.ofBits 0).toModel.unpack = some .lt := by
      have h2 : a.toModel.lt (Float32.ofBits 0).toModel = true := of_decide_eq_true hlt
      unfold Float32.Model.lt Float.Model.UnpackedFloat.lt at h2
      exact beq_iff_eq.mp h2
    have hneq : (a == Float32.ofBits 0) = false := by
      change a.toModel.beq (Float32.ofBits 0).toModel = false
      unfold Float32.Model.beq Float.Model.UnpackedFloat.beq
      rw [h1]; rfl
    rw [hneq]; decide
  · simp only [hlt, ↓reduceIte]
    cases heq : (a == Float32.ofBits 0) <;> decide

theorem step_ifne_resFast (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (hisZ : hooks.isZero? = gestureBaseHooks.isZero?)
    (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (tail : List JvmInstr)
    (v : UInt32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifne target :: tail) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      if v == 0 then Jvm.runJvmResFast hooks fuel prog (pc + 1) tail ⟨pc + 1, stk, locs, jh, hp⟩
      else Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
  rw [hisZ]
  dsimp only [gestureBaseHooks, Jvm.JvmVal.asI32?, Option.map]
  cases (v == 0) <;> rfl

theorem step_if_icmpge_resFast (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (tail : List JvmInstr)
    (v1 v2 : UInt32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.if_icmpge target :: tail)
        ⟨pc, .i32 v2 :: .i32 v1 :: stk, locs, jh, hp⟩ =
      if v2.toBitVec.sle v1.toBitVec then
        Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast hooks fuel prog (pc + 1) tail ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases v2.toBitVec.sle v1.toBitVec <;> rfl

theorem step_ifle_resFast (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (tail : List JvmInstr)
    (v : UInt32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifle target :: tail) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      if v.toBitVec.sle 0#32 then
        Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast hooks fuel prog (pc + 1) tail ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases v.toBitVec.sle 0#32 <;> rfl

theorem step_ifge_resFast (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (tail : List JvmInstr)
    (v : UInt32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifge target :: tail) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      if (0#32).sle v.toBitVec then
        Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast hooks fuel prog (pc + 1) tail ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases (0#32).sle v.toBitVec <;> rfl

theorem tr_step_invokestatic (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (cls method desc : String) (tail : List JvmInstr)
    (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (st' : GState)
    (hstep : Jvm.stepInstr hooks (.invokestatic cls method desc) ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokestatic cls method desc :: tail) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) tail st' := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]; dsimp only; simp only [hpc', ↓reduceIte]

theorem tr_step_invokeinterface (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (cls method desc : String) (tail : List JvmInstr)
    (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (st' : GState)
    (hstep : Jvm.stepInstr hooks (.invokeinterface cls method desc) ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokeinterface cls method desc :: tail) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) tail st' := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]; dsimp only; simp only [hpc', ↓reduceIte]

theorem step_lreturn_resFast (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (tail : List JvmInstr)
    (v : UInt64) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.lreturn :: tail) ⟨pc, .i64 v :: stk, locs, jh, hp⟩ =
      some (.i64 v, ⟨pc, .i64 v :: stk, locs, jh, hp⟩) := rfl

theorem step_freturn_resFast (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (tail : List JvmInstr)
    (v : Float32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.freturn :: tail) ⟨pc, .f32 v :: stk, locs, jh, hp⟩ =
      some (.f32 v, ⟨pc, .f32 v :: stk, locs, jh, hp⟩) := rfl

theorem filterPointerChanges_cons (excluded : List UInt32) (c : PointerChange) (rest : List PointerChange) :
    filterPointerChanges excluded (c :: rest) =
      if excluded.contains c.pointerType then filterPointerChanges excluded rest
      else c :: filterPointerChanges excluded rest := by
  unfold filterPointerChanges
  rw [List.filter_cons]
  cases h : excluded.contains c.pointerType <;> simp

theorem runJvm_of_resFast_exists (hooks : Jvm.JvmHooks GestureExt GestureHeap)
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none)
    (fuel : Nat) (prog : List JvmInstr) (st : GState) (v : GVal)
    (hpc : st.pc = 0)
    (h : ∃ endSt, Jvm.runJvmResFast hooks fuel prog 0 prog st = some (v, endSt)) :
    Jvm.runJvm hooks fuel prog st = some v := by
  obtain ⟨endSt, hfast⟩ := h
  rw [Jvm.runJvm_eq_runJvmRes hooks hiteZ hiteNZ,
    Jvm.runJvmRes_of_runJvmResFast0 hooks fuel prog st (v, endSt) hpc hfast]
  rfl

/-! ### `detectTransformGestures` & Lambdas (4 methods) -/

theorem customTransform_detect_and_lambdas_equiv (panZoomLock suspend useDefaults : Bool) :
    let hp : GestureHeap := { suspendAwait := suspend }
    let expected : GVal := if suspend then .ext .coroutineSuspended else .ext .unitObj
    let defMask : UInt32 := if useDefaults then 15 else 0
    Jvm.runJvm transformLeafHooks 5 CustomTransformGestureDetectorKt_detectTransformGestures_lambda_0_prog
      (initGestureJvmState [] hp {}) = some (.ext .unitObj) ∧
    Jvm.runJvm transformLeafHooks 5 CustomTransformGestureDetectorKt_detectTransformGestures_lambda_1_prog
      (initGestureJvmState [] hp {}) = some (.ext .unitObj) ∧
    Jvm.runJvm transformLeafHooks 90 CustomTransformGestureDetectorKt_detectTransformGestures_prog
      (initGestureJvmState
        [(0, .ext (.pointerInputScope 0)), (1, .bool panZoomLock), (2, .ext (.pointerTypeSet [])),
         (3, .ext (.lambda "s")), (4, .ext (.lambda "e")), (5, .ext (.lambda "g")),
         (6, .ext (.continuation 0))] hp {}) = some expected ∧
    Jvm.runJvm transformLeafHooks 50 CustomTransformGestureDetectorKt_detectTransformGestures_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerInputScope 0)), (1, .bool panZoomLock), (2, .ext (.pointerTypeSet [1])),
         (3, .ext (.lambda "s")), (4, .ext (.lambda "e")), (5, .ext (.lambda "g")),
         (6, .ext (.continuation 0)), (7, .i32 defMask), (8, .null)] hp {}) =
      some expected := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · cases panZoomLock <;> cases suspend <;>
      exact runJvm_of_resFast_exists transformLeafHooks gestBase_hiteZ gestBase_hiteNZ _ _ _ _ rfl ⟨_, rfl⟩
  · cases useDefaults <;> cases panZoomLock <;> cases suspend <;>
      exact runJvm_of_resFast_exists transformLeafHooks gestBase_hiteZ gestBase_hiteNZ _ _ _ _ rfl ⟨_, rfl⟩

/-! ### `Offset.angle()` (1 method) -/

private theorem angle_step_0_to_21 (o : UInt64) (hp : GestureHeap) (f : Nat) :
    let xRaw := Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32
    let st0 := initGestureJvmState [(0, .i64 o)] hp {}
    let cmpX : UInt32 := if xRaw < Float32.ofBits 0 then 4294967295 else if xRaw == Float32.ofBits 0 then 0 else 1
    let locs21 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      2 (.i64 o)) 4 (.i32 0)) 5 (.i64 o)) 7 (.i32 0))
      8 (.i32 (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32)) 9 (.i32 0)
    Jvm.runJvmResFast gestureBaseHooks (f + 21) CustomTransformGestureDetectorKt_angle_prog 0
      CustomTransformGestureDetectorKt_angle_prog st0 =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_angle_prog 21
      (CustomTransformGestureDetectorKt_angle_prog.drop 21) ⟨21, [.i32 cmpX], locs21, {}, hp⟩ := rfl

private theorem angle_step_22_to_44 (o : UInt64) (locs : Nat → GVal) (h0 : locs 0 = .i64 o)
    (hp : GestureHeap) (f : Nat) :
    let yRaw := Float32.ofBits (o &&& 4294967295).toUInt32
    let cmpY : UInt32 := if yRaw < Float32.ofBits 0 then 4294967295 else if yRaw == Float32.ofBits 0 then 0 else 1
    let locs44 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      2 (.i64 o)) 4 (.i32 0)) 5 (.i64 o)) 7 (.i32 0))
      8 (.i32 (o &&& 4294967295).toUInt32)) 9 (.i32 0)
    Jvm.runJvmResFast gestureBaseHooks (f + 22) CustomTransformGestureDetectorKt_angle_prog 22
      (CustomTransformGestureDetectorKt_angle_prog.drop 22) ⟨22, [], locs, {}, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_angle_prog 44
      (CustomTransformGestureDetectorKt_angle_prog.drop 44) ⟨44, [.i32 cmpY], locs44, {}, hp⟩ := by
  have hl : locs = setLocal locs 0 (.i64 o) := by
    funext i; unfold setLocal; by_cases hi : i = 0
    · subst hi; exact h0
    · simp [hi]
  rw [hl]; rfl

theorem angle_resFast_equiv (o : UInt64) (hp : GestureHeap) :
    ∃ endSt,
      Jvm.runJvmResFast gestureBaseHooks 140 CustomTransformGestureDetectorKt_angle_prog 0
        CustomTransformGestureDetectorKt_angle_prog (initGestureJvmState [(0, .i64 o)] hp {}) =
      some (.f32 (offsetAngle hp.atan2Fn o), endSt) ∧ endSt.heap = hp := by
  let xRaw := Float32.ofBits (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32
  let yRaw := Float32.ofBits (o &&& 4294967295).toUInt32
  have hxEq : xRaw = unpackOffsetX o := by
    unfold unpackOffsetX; dsimp only [xRaw]; rw [tr_lshr32_eq_ushr32]
  have hyEq : yRaw = unpackOffsetY o := rfl
  let st0 := initGestureJvmState [(0, .i64 o)] hp {}
  let cmpX : UInt32 := if xRaw < Float32.ofBits 0 then 4294967295 else if xRaw == Float32.ofBits 0 then 0 else 1
  let locs21 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    2 (.i64 o)) 4 (.i32 0)) 5 (.i64 o)) 7 (.i32 0))
    8 (.i32 (UInt64.ofBitVec (o.toBitVec.sshiftRight 32)).toUInt32)) 9 (.i32 0)
  have h1 := angle_step_0_to_21 o hp 119
  have hcmpX : (cmpX == 0) = (xRaw == Float32.ofBits 0) := fcmpg_eq_zero_iff xRaw
  have hd21 : CustomTransformGestureDetectorKt_angle_prog.drop 21 =
      .ifne 48 :: CustomTransformGestureDetectorKt_angle_prog.drop 22 := rfl
  have h21step := step_ifne_resFast gestureBaseHooks rfl 118 CustomTransformGestureDetectorKt_angle_prog 21 48
    (CustomTransformGestureDetectorKt_angle_prog.drop 22) cmpX [] locs21 {} hp
  unfold offsetAngle; dsimp only
  rw [← hxEq, ← hyEq]
  cases hx0 : (xRaw == Float32.ofBits 0)
  · have hcx : (cmpX == 0) = false := by rw [hcmpX, hx0]
    rw [hcx] at h21step; simp only [Bool.false_eq_true, ↓reduceIte] at h21step
    have h48 : ∃ endSt,
        Jvm.runJvmResFast gestureBaseHooks 118 CustomTransformGestureDetectorKt_angle_prog 48
          (CustomTransformGestureDetectorKt_angle_prog.drop 48) ⟨48, [], locs21, {}, hp⟩ =
        some (.f32 (-(hp.atan2Fn xRaw.toFloat yRaw.toFloat).toFloat32 * Float32.ofBits 1127481344 /
          Float32.ofBits 1078530011), endSt) ∧ endSt.heap = hp := ⟨_, rfl, rfl⟩
    obtain ⟨endSt, h48r, h48hp⟩ := h48
    refine ⟨endSt, ?_, h48hp⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [h1, hd21, h21step, h48r]
  · have hcx : (cmpX == 0) = true := by rw [hcmpX, hx0]
    rw [hcx] at h21step; simp only [↓reduceIte] at h21step
    let cmpY : UInt32 := if yRaw < Float32.ofBits 0 then 4294967295 else if yRaw == Float32.ofBits 0 then 0 else 1
    let locs44 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs21
      2 (.i64 o)) 4 (.i32 0)) 5 (.i64 o)) 7 (.i32 0))
      8 (.i32 (o &&& 4294967295).toUInt32)) 9 (.i32 0)
    have hstep2 := angle_step_22_to_44 o locs21 rfl hp 96
    have hcmpY : (cmpY == 0) = (yRaw == Float32.ofBits 0) := fcmpg_eq_zero_iff yRaw
    have hd44 : CustomTransformGestureDetectorKt_angle_prog.drop 44 =
        .ifne 48 :: CustomTransformGestureDetectorKt_angle_prog.drop 45 := rfl
    have h44step := step_ifne_resFast gestureBaseHooks rfl 95 CustomTransformGestureDetectorKt_angle_prog 44 48
      (CustomTransformGestureDetectorKt_angle_prog.drop 45) cmpY [] locs44 {} hp
    cases hy0 : (yRaw == Float32.ofBits 0)
    · have hcy : (cmpY == 0) = false := by rw [hcmpY, hy0]
      rw [hcy] at h44step; simp only [Bool.false_eq_true, ↓reduceIte] at h44step
      have h48 : ∃ endSt,
          Jvm.runJvmResFast gestureBaseHooks 95 CustomTransformGestureDetectorKt_angle_prog 48
            (CustomTransformGestureDetectorKt_angle_prog.drop 48) ⟨48, [], locs44, {}, hp⟩ =
          some (.f32 (-(hp.atan2Fn xRaw.toFloat yRaw.toFloat).toFloat32 * Float32.ofBits 1127481344 /
            Float32.ofBits 1078530011), endSt) ∧ endSt.heap = hp := ⟨_, rfl, rfl⟩
      obtain ⟨endSt, h48r, h48hp⟩ := h48
      refine ⟨endSt, ?_, h48hp⟩
      simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [h1, hd21, h21step, hstep2, hd44, h44step, h48r]
    · have hcy : (cmpY == 0) = true := by rw [hcmpY, hy0]
      rw [hcy] at h44step; simp only [↓reduceIte] at h44step
      have h45 : ∃ endSt,
          Jvm.runJvmResFast gestureBaseHooks 95 CustomTransformGestureDetectorKt_angle_prog 45
            (CustomTransformGestureDetectorKt_angle_prog.drop 45) ⟨45, [], locs44, {}, hp⟩ =
          some (.f32 (Float32.ofBits 0), endSt) ∧ endSt.heap = hp := ⟨_, rfl, rfl⟩
      obtain ⟨endSt, h45r, h45hp⟩ := h45
      refine ⟨endSt, ?_, h45hp⟩
      simp only [Bool.true_and, ↓reduceIte]
      rw [h1, hd21, h21step, hstep2, hd44, h44step, h45r]

theorem customTransform_angle_equiv (o : UInt64) (hp : GestureHeap) :
    Jvm.runJvm gestureBaseHooks 140 CustomTransformGestureDetectorKt_angle_prog
      (initGestureJvmState [(0, .i64 o)] hp {}) =
      some (.f32 (offsetAngle hp.atan2Fn o)) := by
  obtain ⟨endSt, hrun, _⟩ := angle_resFast_equiv o hp
  exact runJvm_of_resFast_exists gestureBaseHooks gestBase_hiteZ gestBase_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

/-! ### `calculateCentroid` & `$default` (2 methods, full loop induction) -/

def mkFilterHeap (acc rem : List PointerChange) : Jvm.JvmHeap GestureExt :=
  { objects := #[
      .instance "java/util/ArrayList" [("items", .ext (.changeList acc))],
      .instance "ChangeIter" [("rem", .ext (.changeList rem))]
    ] }

def mkBoolVal (boxed b : Bool) : GVal :=
  if boxed then .bool b else .i32 (if b then 1 else 0)

private def centroidFilterLocs (excluded : List UInt32) (useCurBoxed useCurrent : Bool) (accSum : UInt64)
    (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
    1 (.ext (.pointerTypeSet excluded))) 2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i32 0))
    7 (.heapRef 0)) 9 (.heapRef 1)) 13 (.i64 accSum)

private theorem centroid_filter_loop (excluded : List UInt32) (useCurBoxed useCurrent : Bool) (hp : GestureHeap) :
    ∀ (rem acc : List PointerChange) (extra : Nat → GVal) (fuel : Nat),
      25 * rem.length + 10 ≤ fuel →
      ∃ locs' f',
        fuel - (25 * rem.length + 10) ≤ f' ∧
        locs' 2 = mkBoolVal useCurBoxed useCurrent ∧ locs' 3 = .i32 0 ∧
        locs' 7 = .heapRef 0 ∧ locs' 13 = .i64 hp.ops.zero ∧
        Jvm.runJvmResFast gestureBaseHooks fuel CustomTransformGestureDetectorKt_calculateCentroid_prog 31
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 31)
          ⟨31, [], centroidFilterLocs excluded useCurBoxed useCurrent hp.ops.zero extra, mkFilterHeap acc rem, hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks f' CustomTransformGestureDetectorKt_calculateCentroid_prog 53
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 53)
          ⟨53, [], locs', mkFilterHeap (acc ++ filterPointerChanges excluded rem) [], hp⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro acc extra fuel hfuel
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    refine ⟨centroidFilterLocs excluded useCurBoxed useCurrent hp.ops.zero extra, m + 7, by omega,
      rfl, rfl, rfl, rfl, ?_⟩
    simp only [filterPointerChanges, List.filter_nil, List.append_nil, List.length_nil]
    have h1 : m + (25 * 0 + 10) = (m + 7) + 3 := by omega
    rw [h1]
    rfl
  | cons c rest ih =>
    intro acc extra fuel hfuel
    have hsplit : fuel = (fuel - 22) + 22 := by simp at hfuel; omega
    let locs := centroidFilterLocs excluded useCurBoxed useCurrent hp.ops.zero extra
    let locs47 := setLocal (setLocal (setLocal locs 10 (.ext (.pointerChange c)))
      11 (.ext (.pointerChange c))) 12 (.i32 0)
    have hpre : Jvm.runJvmResFast gestureBaseHooks ((fuel - 22) + 22)
        CustomTransformGestureDetectorKt_calculateCentroid_prog 31
        (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 31)
        ⟨31, [], locs, mkFilterHeap acc (c :: rest), hp⟩ =
      Jvm.runJvmResFast gestureBaseHooks ((fuel - 22) + 6)
        CustomTransformGestureDetectorKt_calculateCentroid_prog 47
        (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 47)
        ⟨47, [.bool (excluded.contains c.pointerType)], locs47, mkFilterHeap acc rest, hp⟩ := rfl
    have hlocs47Eq : locs47 = centroidFilterLocs excluded useCurBoxed useCurrent hp.ops.zero locs47 := by
      funext i; unfold centroidFilterLocs setLocal
      by_cases hi13 : i = 13
      · subst hi13; rfl
      · by_cases hi9 : i = 9
        · subst hi9; simp [hi13, locs47, locs, centroidFilterLocs, setLocal]
        · by_cases hi7 : i = 7
          · subst hi7; simp [hi13, hi9, locs47, locs, centroidFilterLocs, setLocal]
          · by_cases hi3 : i = 3
            · subst hi3; simp [hi13, hi9, hi7, locs47, locs, centroidFilterLocs, setLocal]
            · by_cases hi2 : i = 2
              · subst hi2; simp [hi13, hi9, hi7, hi3, locs47, locs, centroidFilterLocs, setLocal]
              · by_cases hi1 : i = 1
                · subst hi1; simp [hi13, hi9, hi7, hi3, hi2, locs47, locs, centroidFilterLocs, setLocal]
                · simp [hi13, hi9, hi7, hi3, hi2, hi1]
    rw [filterPointerChanges_cons]
    cases hcont : excluded.contains c.pointerType
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h47 : Jvm.runJvmResFast gestureBaseHooks ((fuel - 22) + 6)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 47
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 47)
          ⟨47, [.bool false], locs47, mkFilterHeap acc rest, hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks (fuel - 22)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 31
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 31)
          ⟨31, [], locs47, mkFilterHeap (acc ++ [c]) rest, hp⟩ := rfl
      obtain ⟨locs', f', hf', h2, h3, h7, h13, hrun⟩ :=
        ih (acc ++ [c]) locs47 (fuel - 22) (by simp at hfuel; omega)
      rw [← hlocs47Eq] at hrun
      refine ⟨locs', f', by simp at hfuel ⊢; omega, h2, h3, h7, h13, ?_⟩
      rw [hsplit, hpre, hcont, h47, hrun, List.append_assoc]; rfl
    · simp only [↓reduceIte]
      have h47 : Jvm.runJvmResFast gestureBaseHooks ((fuel - 22) + 6)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 47
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 47)
          ⟨47, [.bool true], locs47, mkFilterHeap acc rest, hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks ((fuel - 22) + 5)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 31
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 31)
          ⟨31, [], locs47, mkFilterHeap acc rest, hp⟩ := rfl
      obtain ⟨locs', f', hf', h2, h3, h7, h13, hrun⟩ :=
        ih acc locs47 ((fuel - 22) + 5) (by simp at hfuel; omega)
      rw [← hlocs47Eq] at hrun
      refine ⟨locs', f', by simp at hfuel ⊢; omega, h2, h3, h7, h13, ?_⟩
      rw [hsplit, hpre, hcont, h47, hrun]

private def centroidSumLocs (useCurBoxed useCurrent : Bool) (cnt : UInt32) (idx len : Nat) (accSum : UInt64)
    (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
    2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i32 cnt)) 4 (.heapRef 0))
    6 (.i32 (UInt32.ofNat idx))) 7 (.i32 (UInt32.ofNat len))) 13 (.i64 accSum)

theorem tr_ui32_sle_false {a b : Nat} (ha : a < b) (hb : b < 2 ^ 31) :
    (UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec = false := by
  rw [BitVec.sle_eq_decide]
  have hlt : (UInt32.ofNat a).toBitVec.slt (UInt32.ofNat b).toBitVec = true := by
    rw [BitVec.slt_eq_ult]
    have hm1 : (UInt32.ofNat a).toBitVec.msb = false := by
      rw [BitVec.msb_eq_toNat]; simp [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]; omega
    have hm2 : (UInt32.ofNat b).toBitVec.msb = false := by
      rw [BitVec.msb_eq_toNat]; simp [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]; omega
    simp [hm1, hm2, BitVec.ult, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), ha]
  rw [BitVec.slt_eq_decide] at hlt
  simp only [decide_eq_true_eq] at hlt
  simp only [decide_eq_false_iff_not]
  omega

private theorem centroid_sum_step_66_to_68 (useCurBoxed useCurrent : Bool) (cnt : UInt32)
    (idx len : Nat) (accSum : UInt64) (extra : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast gestureBaseHooks (f + 2) CustomTransformGestureDetectorKt_calculateCentroid_prog 66
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
      ⟨66, [], centroidSumLocs useCurBoxed useCurrent cnt idx len accSum extra, jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 68
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 68)
      ⟨68, [.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat idx)],
        centroidSumLocs useCurBoxed useCurrent cnt idx len accSum extra, jh, hp⟩ := rfl

private theorem centroid_sum_step_104_to_106 (cnt : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 3 (.i32 cnt)
    Jvm.runJvmResFast gestureBaseHooks (f + 2) CustomTransformGestureDetectorKt_calculateCentroid_prog 104
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 104)
      ⟨104, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 106
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 106)
      ⟨106, [.i32 cnt], locs', jh, hp⟩ := rfl

private theorem centroid_sum_step_107_to_end (filtered : List PointerChange) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast gestureBaseHooks (f + 4) CustomTransformGestureDetectorKt_calculateCentroid_prog 107
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 107)
      ⟨107, [], locs, mkFilterHeap filtered [], hp⟩ =
    some (.i64 hp.ops.unspecified, ⟨114, [.i64 hp.ops.unspecified], locs, mkFilterHeap filtered [], hp⟩) := rfl

private theorem centroid_sum_step_110_to_end (accSum : UInt64) (cnt : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 3 (.i32 cnt)) 13 (.i64 accSum)
    Jvm.runJvmResFast gestureBaseHooks (f + 5) CustomTransformGestureDetectorKt_calculateCentroid_prog 110
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 110)
      ⟨110, [], locs', jh, hp⟩ =
    some (.i64 (hp.ops.div accSum cnt.toInt32.toFloat.toFloat32),
      ⟨114, [.i64 (hp.ops.div accSum cnt.toInt32.toFloat.toFloat32)], locs', jh, hp⟩) := rfl

private theorem centroid_sum_step_69_to_71 (useCurBoxed useCurrent : Bool) (cnt : UInt32)
    (idx len : Nat) (accSum : UInt64) (extra : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast gestureBaseHooks (f + 2) CustomTransformGestureDetectorKt_calculateCentroid_prog 69
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 69)
      ⟨69, [], centroidSumLocs useCurBoxed useCurrent cnt idx len accSum extra, jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 71
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 71)
      ⟨71, [.i32 (UInt32.ofNat idx), .heapRef 0],
        centroidSumLocs useCurBoxed useCurrent cnt idx len accSum extra, jh, hp⟩ := rfl

private theorem centroid_sum_step_72_to_78 (c : PointerChange) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs78 := setLocal (setLocal (setLocal locs 8 (.ext (.pointerChange c)))
      9 (.ext (.pointerChange c))) 10 (.i32 0)
    Jvm.runJvmResFast gestureBaseHooks (f + 6) CustomTransformGestureDetectorKt_calculateCentroid_prog 72
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 72)
      ⟨72, [.ext (.pointerChange c)], locs, jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 78
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
      ⟨78, [], locs78, jh, hp⟩ := rfl

private theorem centroid_sum_step_78_notPressed (cid : UInt64) (cpt : UInt32) (cppr : Bool)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let c : PointerChange := ⟨cid, cpt, false, cppr, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal locs 6 (.i32 idx)) 9 (.ext (.pointerChange c))
    Jvm.runJvmResFast gestureBaseHooks (f + 7) CustomTransformGestureDetectorKt_calculateCentroid_prog 78
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
      ⟨78, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 66
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
      ⟨66, [], setLocal locs' 6 (.i32 (idx + 1)), jh, hp⟩ := rfl

private theorem centroid_sum_step_78_notPrevPressed (cid : UInt64) (cpt : UInt32)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let c : PointerChange := ⟨cid, cpt, true, false, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal locs 6 (.i32 idx)) 9 (.ext (.pointerChange c))
    Jvm.runJvmResFast gestureBaseHooks (f + 10) CustomTransformGestureDetectorKt_calculateCentroid_prog 78
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
      ⟨78, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 66
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
      ⟨66, [], setLocal locs' 6 (.i32 (idx + 1)), jh, hp⟩ := rfl

private theorem centroid_sum_step_78_bothPressed (useCurBoxed useCurrent : Bool) (cnt : UInt32)
    (accSum : UInt64) (cid : UInt64) (cpt : UInt32) (cpos cppos : UInt64) (ccons : Bool)
    (idx : UInt32) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let c : PointerChange := ⟨cid, cpt, true, true, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal (setLocal (setLocal (setLocal locs
      2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i32 cnt)) 6 (.i32 idx))
      9 (.ext (.pointerChange c))) 13 (.i64 accSum)
    let pos := if useCurrent then cpos else cppos
    let locsNext := setLocal (setLocal (setLocal (setLocal locs' 11 (.i64 pos))
      13 (.i64 (hp.ops.plus accSum pos))) 3 (.i32 (cnt + 1))) 6 (.i32 (idx + 1))
    Jvm.runJvmResFast gestureBaseHooks (f + (if useCurrent then 24 else 23))
      CustomTransformGestureDetectorKt_calculateCentroid_prog 78
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
      ⟨78, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 66
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
      ⟨66, [], locsNext, jh, hp⟩ := by
  cases useCurBoxed <;> cases useCurrent <;> rfl

private theorem centroid_sum_loop (filtered : List PointerChange) (useCurBoxed useCurrent : Bool)
    (hp : GestureHeap) (hlen : filtered.length < 2 ^ 31) :
    ∀ (rem : List PointerChange) (idx : Nat) (accSum : UInt64) (cnt : UInt32)
      (extra : Nat → GVal) (fuel : Nat),
      filtered.drop idx = rem →
      idx ≤ filtered.length →
      36 * rem.length + 15 ≤ fuel →
      ∃ endSt,
        Jvm.runJvmResFast gestureBaseHooks fuel CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], centroidSumLocs useCurBoxed useCurrent cnt idx filtered.length accSum extra,
            mkFilterHeap filtered [], hp⟩ =
        some (.i64 (let (s, c) := centroidAccum hp.ops useCurrent accSum cnt rem
          if c == 0 then hp.ops.unspecified else hp.ops.div s c.toInt32.toFloat.toFloat32), endSt) ∧
        endSt.heap = hp := by
  intro rem
  induction rem with
  | nil =>
    intro idx accSum cnt extra fuel hdrop hle hfuel
    have hidx : idx = filtered.length := by
      have := congrArg List.length hdrop; simp at this; omega
    subst hidx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    let locs := centroidSumLocs useCurBoxed useCurrent cnt filtered.length filtered.length accSum extra
    have hd68 : CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 68 =
        .if_icmpge 104 :: CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 69 := rfl
    have hsle : (UInt32.ofNat filtered.length).toBitVec.sle (UInt32.ofNat filtered.length).toBitVec = true := by
      simp [BitVec.sle_eq_decide]
    have h68 := step_if_icmpge_resFast gestureBaseHooks (m + 12)
      CustomTransformGestureDetectorKt_calculateCentroid_prog 68 104
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 69)
      (UInt32.ofNat filtered.length) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h68; simp only [↓reduceIte] at h68
    have hlocsWrap3 : locs = setLocal locs 3 (.i32 cnt) := by
      funext i; unfold setLocal; by_cases hi : i = 3
      · subst hi; simp [locs, centroidSumLocs, setLocal]
      · simp [hi]
    have hlocsWrap313 : locs = setLocal (setLocal locs 3 (.i32 cnt)) 13 (.i64 accSum) := by
      funext i; unfold setLocal
      by_cases hi13 : i = 13
      · subst hi13; simp [locs, centroidSumLocs, setLocal]
      · by_cases hi3 : i = 3
        · subst hi3; simp [hi13, locs, centroidSumLocs, setLocal]
        · simp [hi13, hi3]
    have hd106 : CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 106 =
        .ifne 110 :: CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 107 := rfl
    have h106step := step_ifne_resFast gestureBaseHooks rfl (m + 9)
      CustomTransformGestureDetectorKt_calculateCentroid_prog 106 110
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 107) cnt [] locs (mkFilterHeap filtered []) hp
    have hpre106 :
        Jvm.runJvmResFast gestureBaseHooks (m + 15) CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], locs, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks (m + 10) CustomTransformGestureDetectorKt_calculateCentroid_prog 106
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 106)
          ⟨106, [.i32 cnt], locs, mkFilterHeap filtered [], hp⟩ := by
      rw [show m + 15 = (m + 13) + 2 by omega]
      rw [centroid_sum_step_66_to_68 useCurBoxed useCurrent cnt filtered.length filtered.length accSum extra
        (mkFilterHeap filtered []) hp (m + 13)]
      rw [hd68, show m + 13 = (m + 12) + 1 by omega, h68]
      rw [hlocsWrap3, show m + 12 = (m + 10) + 2 by omega]
      exact centroid_sum_step_104_to_106 cnt locs (mkFilterHeap filtered []) hp (m + 10)
    dsimp only [centroidAccum]
    by_cases hc0 : (cnt == 0) = true
    · rw [hc0] at h106step; simp only [↓reduceIte] at h106step
      simp only [hc0, ↓reduceIte]
      refine ⟨⟨114, [.i64 hp.ops.unspecified], locs, mkFilterHeap filtered [], hp⟩, ?_, rfl⟩
      rw [hpre106, hd106, show m + 10 = (m + 9) + 1 by omega, h106step]
      rw [show m + 9 = (m + 5) + 4 by omega]
      exact centroid_sum_step_107_to_end filtered locs hp (m + 5)
    · have hc0F : (cnt == 0) = false := Bool.eq_false_iff.mpr hc0
      rw [hc0F] at h106step; simp only [Bool.false_eq_true, ↓reduceIte] at h106step
      simp only [hc0F, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨114, [.i64 (hp.ops.div accSum cnt.toInt32.toFloat.toFloat32)],
        locs, mkFilterHeap filtered [], hp⟩, ?_, rfl⟩
      rw [hpre106, hd106, show m + 10 = (m + 9) + 1 by omega, h106step]
      conv => lhs; rw [hlocsWrap313]
      rw [show m + 9 = (m + 4) + 5 by omega,
        centroid_sum_step_110_to_end accSum cnt locs (mkFilterHeap filtered []) hp (m + 4), ← hlocsWrap313]
  | cons c rest ih =>
    intro idx accSum cnt extra fuel hdrop hle hfuel
    have hlt : idx < filtered.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hget : filtered[idx]? = some c := by
      have h1 : (filtered.drop idx)[0]? = some c := by rw [hdrop]; rfl
      simpa using h1
    have hidxNat : (UInt32.ofNat idx).toNat = idx := by
      simp [Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
    have hdrop' : filtered.drop (idx + 1) = rest := by
      have h1 : filtered.drop (idx + 1) = (filtered.drop idx).tail := by rw [← List.drop_drop, List.drop_one]
      rw [h1, hdrop]; rfl
    have hsle := tr_ui32_sle_false hlt hlen
    have haddIdx : UInt32.ofNat idx + (1 : UInt32) = UInt32.ofNat (idx + 1) := by
      apply UInt32.toNat_inj.mp; simp [UInt32.toNat_add]
    let locs := centroidSumLocs useCurBoxed useCurrent cnt idx filtered.length accSum extra
    have hsplit : fuel = ((fuel - 36) + 34) + 2 := by simp at hfuel; omega
    have hd68 : CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 68 =
        .if_icmpge 104 :: CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 69 := rfl
    have h68 := step_if_icmpge_resFast gestureBaseHooks ((fuel - 36) + 33)
      CustomTransformGestureDetectorKt_calculateCentroid_prog 68 104
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 69)
      (UInt32.ofNat idx) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h68; simp only [Bool.false_eq_true, ↓reduceIte] at h68
    have hd71 : CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 71 =
        .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" ::
          CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 72 := rfl
    have hst71 : Jvm.stepInstr gestureBaseHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        ⟨71, [.i32 (UInt32.ofNat idx), .heapRef 0], locs, mkFilterHeap filtered [], hp⟩ =
        match filtered[(UInt32.ofNat idx).toNat]? with
        | some ch' => .inl (some ⟨72, [.ext (.pointerChange ch')], locs, mkFilterHeap filtered [], hp⟩)
        | none => .inr none := rfl
    rw [hidxNat, hget] at hst71
    have h71 := tr_step_invokeinterface gestureBaseHooks ((fuel - 36) + 30)
      CustomTransformGestureDetectorKt_calculateCentroid_prog 71 "java/util/List" "get" "(I)Ljava/lang/Object;"
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 72)
      [.i32 (UInt32.ofNat idx), .heapRef 0] locs (mkFilterHeap filtered []) hp
      ⟨72, [.ext (.pointerChange c)], locs, mkFilterHeap filtered [], hp⟩ hst71 rfl
    let locs78 := setLocal (setLocal (setLocal locs 8 (.ext (.pointerChange c)))
      9 (.ext (.pointerChange c))) 10 (.i32 0)
    have hpre78 :
        Jvm.runJvmResFast gestureBaseHooks fuel CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], locs, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 24)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 78
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
          ⟨78, [], locs78, mkFilterHeap filtered [], hp⟩ := by
      rw [hsplit]
      rw [centroid_sum_step_66_to_68 useCurBoxed useCurrent cnt idx filtered.length accSum extra
        (mkFilterHeap filtered []) hp ((fuel - 36) + 34)]
      rw [hd68, show (fuel - 36) + 34 = ((fuel - 36) + 33) + 1 by omega, h68]
      rw [show (fuel - 36) + 33 = ((fuel - 36) + 31) + 2 by omega]
      rw [centroid_sum_step_69_to_71 useCurBoxed useCurrent cnt idx filtered.length accSum extra
        (mkFilterHeap filtered []) hp ((fuel - 36) + 31)]
      rw [hd71, show (fuel - 36) + 31 = ((fuel - 36) + 30) + 1 by omega, h71]
      rw [show (fuel - 36) + 30 = ((fuel - 36) + 24) + 6 by omega]
      exact centroid_sum_step_72_to_78 c locs (mkFilterHeap filtered []) hp ((fuel - 36) + 24)
    have hlocsSkipEq : setLocal locs78 6 (.i32 (UInt32.ofNat (idx + 1))) =
        centroidSumLocs useCurBoxed useCurrent cnt (idx + 1) filtered.length accSum locs78 := by
      funext i; unfold centroidSumLocs setLocal
      by_cases hi13 : i = 13
      · subst hi13; rfl
      · by_cases hi7 : i = 7
        · subst hi7; simp [hi13, locs78, locs, centroidSumLocs, setLocal]
        · by_cases hi6 : i = 6
          · subst hi6; simp [hi13, hi7]
          · by_cases hi4 : i = 4
            · subst hi4; simp [hi13, hi7, hi6, locs78, locs, centroidSumLocs, setLocal]
            · by_cases hi3 : i = 3
              · subst hi3; simp [hi13, hi7, hi6, hi4, locs78, locs, centroidSumLocs, setLocal]
              · by_cases hi2 : i = 2
                · subst hi2; simp [hi13, hi7, hi6, hi4, hi3, locs78, locs, centroidSumLocs, setLocal]
                · simp [hi13, hi7, hi6, hi4, hi3, hi2]
    have hlocs78Wrap2 : locs78 = setLocal (setLocal locs78 6 (.i32 (UInt32.ofNat idx))) 9 (.ext (.pointerChange c)) := by
      funext i; unfold setLocal
      by_cases hi9 : i = 9
      · subst hi9; simp [locs78, setLocal]
      · by_cases hi6 : i = 6
        · subst hi6; simp [hi9, locs78, locs, centroidSumLocs, setLocal]
        · simp [hi9, hi6]
    rcases c with ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    dsimp only [centroidAccum]
    cases cpr <;> cases cppr
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h78 : Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 24)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 78
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
          ⟨78, [], locs78, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 17)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], setLocal locs78 6 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs78Wrap2, show (fuel - 36) + 24 = ((fuel - 36) + 17) + 7 by omega]
        exact centroid_sum_step_78_notPressed cid cpt false cpos cppos ccons (UInt32.ofNat idx) locs78
          (mkFilterHeap filtered []) hp ((fuel - 36) + 17)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) accSum cnt locs78 ((fuel - 36) + 17) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre78, h78, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h78 : Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 24)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 78
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
          ⟨78, [], locs78, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 17)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], setLocal locs78 6 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs78Wrap2, show (fuel - 36) + 24 = ((fuel - 36) + 17) + 7 by omega]
        exact centroid_sum_step_78_notPressed cid cpt true cpos cppos ccons (UInt32.ofNat idx) locs78
          (mkFilterHeap filtered []) hp ((fuel - 36) + 17)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) accSum cnt locs78 ((fuel - 36) + 17) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre78, h78, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h78 : Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 24)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 78
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
          ⟨78, [], locs78, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 14)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], setLocal locs78 6 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs78Wrap2, show (fuel - 36) + 24 = ((fuel - 36) + 14) + 10 by omega]
        exact centroid_sum_step_78_notPrevPressed cid cpt cpos cppos ccons (UInt32.ofNat idx) locs78
          (mkFilterHeap filtered []) hp ((fuel - 36) + 14)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) accSum cnt locs78 ((fuel - 36) + 14) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre78, h78, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.and_true, ↓reduceIte]
      let pos := if useCurrent then cpos else cppos
      have hlocs78Wrap5 : locs78 =
          setLocal (setLocal (setLocal (setLocal (setLocal locs78
            2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i32 cnt)) 6 (.i32 (UInt32.ofNat idx)))
            9 (.ext (.pointerChange ⟨cid, cpt, true, true, cpos, cppos, ccons⟩))) 13 (.i64 accSum) := by
        funext i; unfold setLocal
        by_cases hi13 : i = 13
        · subst hi13; simp [locs78, locs, centroidSumLocs, setLocal]
        · by_cases hi9 : i = 9
          · subst hi9; simp [hi13, locs78, setLocal]
          · by_cases hi6 : i = 6
            · subst hi6; simp [hi13, hi9, locs78, locs, centroidSumLocs, setLocal]
            · by_cases hi3 : i = 3
              · subst hi3; simp [hi13, hi9, hi6, locs78, locs, centroidSumLocs, setLocal]
              · by_cases hi2 : i = 2
                · subst hi2; simp [hi13, hi9, hi6, hi3, locs78, locs, centroidSumLocs, setLocal]
                · simp [hi13, hi9, hi6, hi3, hi2]
      have h78 : Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + 24)
          CustomTransformGestureDetectorKt_calculateCentroid_prog 78
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 78)
          ⟨78, [], locs78, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast gestureBaseHooks ((fuel - 36) + (if useCurrent then 0 else 1))
          CustomTransformGestureDetectorKt_calculateCentroid_prog 66
          (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
          ⟨66, [], setLocal (setLocal (setLocal (setLocal locs78 11 (.i64 pos))
            13 (.i64 (hp.ops.plus accSum pos))) 3 (.i32 (cnt + 1))) 6 (.i32 (UInt32.ofNat idx + 1)),
            mkFilterHeap filtered [], hp⟩ := by
        have hsp : (fuel - 36) + 24 = ((fuel - 36) + (if useCurrent then 0 else 1)) +
            (if useCurrent then 24 else 23) := by cases useCurrent <;> simp <;> omega
        rw [hsp, hlocs78Wrap5]
        exact centroid_sum_step_78_bothPressed useCurBoxed useCurrent cnt accSum cid cpt cpos cppos ccons
          (UInt32.ofNat idx) locs78 (mkFilterHeap filtered []) hp ((fuel - 36) + (if useCurrent then 0 else 1))
      have hlocsEq : setLocal (setLocal (setLocal (setLocal locs78 11 (.i64 pos))
          13 (.i64 (hp.ops.plus accSum pos))) 3 (.i32 (cnt + 1))) 6 (.i32 (UInt32.ofNat (idx + 1))) =
          centroidSumLocs useCurBoxed useCurrent (cnt + 1) (idx + 1) filtered.length (hp.ops.plus accSum pos)
            (setLocal locs78 11 (.i64 pos)) := by
        funext i; unfold centroidSumLocs setLocal
        by_cases hi13 : i = 13
        · subst hi13; rfl
        · by_cases hi7 : i = 7
          · subst hi7; simp [hi13, locs78, locs, centroidSumLocs, setLocal]
          · by_cases hi6 : i = 6
            · subst hi6; simp [hi13, hi7]
            · by_cases hi4 : i = 4
              · subst hi4; simp [hi13, hi7, hi6, locs78, locs, centroidSumLocs, setLocal]
              · by_cases hi3 : i = 3
                · subst hi3; simp [hi13, hi7, hi6, hi4]
                · by_cases hi2 : i = 2
                  · subst hi2; simp [hi13, hi7, hi6, hi4, hi3, locs78, locs, centroidSumLocs, setLocal]
                  · simp [hi13, hi7, hi6, hi4, hi3, hi2]
      have hfNext : 36 * rest.length + 15 ≤ (fuel - 36) + (if useCurrent then 0 else 1) := by
        cases useCurrent <;> simp at hfuel ⊢ <;> omega
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) (hp.ops.plus accSum pos) (cnt + 1) (setLocal locs78 11 (.i64 pos))
          ((fuel - 36) + (if useCurrent then 0 else 1)) hdrop' (by omega) hfNext
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre78, h78, haddIdx, hlocsEq]
      exact hrun

private theorem centroid_step_0_to_31 (changes : List PointerChange) (excluded : List UInt32)
    (useCurBoxed useCurrent : Bool) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, mkBoolVal useCurBoxed useCurrent)] hp {}
    let locs31Raw := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 13 (.i64 0)) 13 (.i64 hp.ops.zero)) 3 (.i32 0))
      4 (.ext (.changeList changes))) 5 (.i32 0)) 6 (.ext (.changeList changes)))
      7 (.heapRef 0)) 8 (.i32 0)) 9 (.heapRef 1)
    Jvm.runJvmResFast gestureBaseHooks (f + 31) CustomTransformGestureDetectorKt_calculateCentroid_prog 0
      CustomTransformGestureDetectorKt_calculateCentroid_prog st0 =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 31
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 31)
      ⟨31, [], locs31Raw, mkFilterHeap [] changes, hp⟩ := rfl

private theorem centroid_step_53_to_66 (filtered : List PointerChange) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    let locs53' := setLocal locs 7 (.heapRef 0)
    let locs66 := setLocal (setLocal (setLocal (setLocal locs53' 4 (.heapRef 0)) 5 (.i32 0)) 6 (.i32 0))
      7 (.i32 (UInt32.ofNat filtered.length))
    Jvm.runJvmResFast gestureBaseHooks (f + 13) CustomTransformGestureDetectorKt_calculateCentroid_prog 53
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 53)
      ⟨53, [], locs53', mkFilterHeap filtered [], hp⟩ =
    Jvm.runJvmResFast gestureBaseHooks f CustomTransformGestureDetectorKt_calculateCentroid_prog 66
      (CustomTransformGestureDetectorKt_calculateCentroid_prog.drop 66)
      ⟨66, [], locs66, mkFilterHeap filtered [], hp⟩ := rfl

private theorem calculateCentroid_resFast_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useCurBoxed useCurrent : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    ∃ endSt,
      Jvm.runJvmResFast gestureBaseHooks (65 * changes.length + 80)
        CustomTransformGestureDetectorKt_calculateCentroid_prog 0
        CustomTransformGestureDetectorKt_calculateCentroid_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
           (2, mkBoolVal useCurBoxed useCurrent)]
          hp {}) =
      some (.i64 (calculateCentroid hp.ops excluded useCurrent changes), endSt) ∧ endSt.heap = hp := by
  let st0 := initGestureJvmState
    [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
     (2, mkBoolVal useCurBoxed useCurrent)] hp {}
  let locs31Raw := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 13 (.i64 0)) 13 (.i64 hp.ops.zero)) 3 (.i32 0))
    4 (.ext (.changeList changes))) 5 (.i32 0)) 6 (.ext (.changeList changes)))
    7 (.heapRef 0)) 8 (.i32 0)) 9 (.heapRef 1)
  have hlocs31Eq : locs31Raw = centroidFilterLocs excluded useCurBoxed useCurrent hp.ops.zero locs31Raw := by
    funext i; unfold centroidFilterLocs setLocal
    by_cases hi13 : i = 13
    · subst hi13; rfl
    · by_cases hi9 : i = 9
      · subst hi9; simp [hi13, locs31Raw, setLocal]
      · by_cases hi7 : i = 7
        · subst hi7; simp [hi13, hi9, locs31Raw, setLocal]
        · by_cases hi3 : i = 3
          · subst hi3; simp [hi13, hi9, hi7, locs31Raw, setLocal]
          · by_cases hi2 : i = 2
            · subst hi2; simp [hi13, hi9, hi7, hi3, locs31Raw, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
            · by_cases hi1 : i = 1
              · subst hi1; simp [hi13, hi9, hi7, hi3, hi2, locs31Raw, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
              · simp [hi13, hi9, hi7, hi3, hi2, hi1]
  obtain ⟨locs53, f53, hf53, h2, h3, h7, h13, hrunF⟩ :=
    centroid_filter_loop excluded useCurBoxed useCurrent hp changes [] locs31Raw (65 * changes.length + 49) (by omega)
  let filtered := filterPointerChanges excluded changes
  have hflen : filtered.length ≤ changes.length := List.length_filter_le _ _
  have hf53_ge : 36 * filtered.length + 15 + 13 ≤ f53 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf53_ge
  have h53Wrap : locs53 = setLocal locs53 7 (.heapRef 0) := by
    funext i; unfold setLocal; by_cases hi7 : i = 7
    · subst hi7; exact h7
    · simp [hi7]
  let locs66 := setLocal (setLocal (setLocal (setLocal locs53 4 (.heapRef 0)) 5 (.i32 0)) 6 (.i32 0))
    7 (.i32 (UInt32.ofNat filtered.length))
  have h66Eq : locs66 = centroidSumLocs useCurBoxed useCurrent 0 0 filtered.length hp.ops.zero locs66 := by
    funext i; unfold centroidSumLocs setLocal
    by_cases hi13 : i = 13
    · subst hi13; simp [locs66, setLocal, h13]
    · by_cases hi7 : i = 7
      · subst hi7; rfl
      · by_cases hi6 : i = 6
        · subst hi6; simp [hi13, hi7, locs66, setLocal]
        · by_cases hi4 : i = 4
          · subst hi4; simp [hi13, hi7, hi6, locs66, setLocal]
          · by_cases hi3 : i = 3
            · subst hi3; simp [hi13, hi7, hi6, hi4, locs66, setLocal, h3]
            · by_cases hi2 : i = 2
              · subst hi2; simp [hi13, hi7, hi6, hi4, hi3, locs66, setLocal, h2]
              · simp [hi13, hi7, hi6, hi4, hi3, hi2]
  obtain ⟨endSt, hsum, hhp⟩ :=
    centroid_sum_loop filtered useCurBoxed useCurrent hp (by omega) filtered 0 hp.ops.zero 0 locs66
      (m + (36 * filtered.length + 15)) (by simp) (by omega) (by omega)
  refine ⟨endSt, ?_, hhp⟩
  rw [show 65 * changes.length + 80 = (65 * changes.length + 49) + 31 by omega]
  rw [centroid_step_0_to_31 changes excluded useCurBoxed useCurrent hp (65 * changes.length + 49)]
  change Jvm.runJvmResFast gestureBaseHooks (65 * changes.length + 49) _ 31 _
    ⟨31, [], locs31Raw, mkFilterHeap [] changes, hp⟩ = _
  rw [hlocs31Eq, hrunF]
  simp only [List.nil_append]
  rw [h53Wrap, show m + (36 * filtered.length + 15 + 13) = (m + (36 * filtered.length + 15)) + 13 by omega]
  rw [centroid_step_53_to_66 filtered locs53 hp (m + (36 * filtered.length + 15))]
  rw [← h53Wrap]
  change Jvm.runJvmResFast gestureBaseHooks (m + (36 * filtered.length + 15)) _ 66 _
    ⟨66, [], locs66, mkFilterHeap filtered [], hp⟩ = _
  rw [h66Eq]
  exact hsum

/-- Universal bytecode equivalence of `PointerEvent.calculateCentroid` over arbitrary pointer change lists. -/
theorem customTransform_calculateCentroid_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    Jvm.runJvm gestureBaseHooks (65 * changes.length + 80)
      CustomTransformGestureDetectorKt_calculateCentroid_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .bool useCurrent)]
        hp {}) =
      some (.i64 (calculateCentroid hp.ops excluded useCurrent changes)) := by
  obtain ⟨endSt, hrun, _⟩ := calculateCentroid_resFast_equiv changes excluded true useCurrent hp hlen
  exact runJvm_of_resFast_exists gestureBaseHooks gestBase_hiteZ gestBase_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

private theorem trLeaf_step_centroid_raw (pc : Nat) (ev excl useCur : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformLeafHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J")
      ⟨pc, useCur :: excl :: ev :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast gestureBaseHooks (65 * eventChangesLen ev + 80)
        CustomTransformGestureDetectorKt_calculateCentroid_prog 0
        CustomTransformGestureDetectorKt_calculateCentroid_prog
        (initGestureJvmState [(0, ev), (1, excl), (2, useCur)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

theorem stepInstr_call_centroid_gen (pc : Nat) (changes : List PointerChange)
    (excluded : List UInt32) (useCurBoxed useCurrent : Bool) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap)
    (hlen : changes.length < 2 ^ 31) :
    Jvm.stepInstr transformLeafHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J")
      ⟨pc, mkBoolVal useCurBoxed useCurrent :: .ext (.pointerTypeSet excluded) :: .ext (.pointerEvent changes) :: stk,
        locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .i64 (calculateCentroid hp.ops excluded useCurrent changes) :: stk, locs, jh, hp⟩) := by
  obtain ⟨endSt, hrun, hhp⟩ := calculateCentroid_resFast_equiv changes excluded useCurBoxed useCurrent hp hlen
  rw [trLeaf_step_centroid_raw]; dsimp only [eventChangesLen]; rw [hrun]; dsimp only; rw [hhp]

private theorem stepInstr_call_centroid_i32 (pc : Nat) (changes : List PointerChange)
    (excluded : List UInt32) (useCurrent : Bool) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap)
    (hlen : changes.length < 2 ^ 31) :
    Jvm.stepInstr transformLeafHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J")
      ⟨pc, .i32 (if useCurrent then 1 else 0) :: .ext (.pointerTypeSet excluded) :: .ext (.pointerEvent changes) :: stk,
        locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .i64 (calculateCentroid hp.ops excluded useCurrent changes) :: stk, locs, jh, hp⟩) :=
  stepInstr_call_centroid_gen pc changes excluded false useCurrent stk locs jh hp hlen

private theorem centroidDef_step_0_to_15_ff (ev excl useCur : GVal) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, ev), (1, excl), (2, useCur), (3, .i32 0), (4, .null)] hp {}
    Jvm.runJvmResFast transformLeafHooks (f + 11) CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog st0 =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 15)
      ⟨15, [useCur, excl, ev], st0.locals, {}, hp⟩ := rfl

private theorem centroidDef_step_0_to_15_ft (ev excl useCur : GVal) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, ev), (1, excl), (2, useCur), (3, .i32 2), (4, .null)] hp {}
    Jvm.runJvmResFast transformLeafHooks (f + 13) CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog st0 =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 15)
      ⟨15, [.i32 1, excl, ev], setLocal st0.locals 2 (.i32 1), {}, hp⟩ := rfl

private theorem centroidDef_step_0_to_15_tf (ev excl useCur : GVal) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, ev), (1, excl), (2, useCur), (3, .i32 1), (4, .null)] hp {}
    Jvm.runJvmResFast transformLeafHooks (f + 13) CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog st0 =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 15)
      ⟨15, [useCur, .ext (.pointerTypeSet []), ev], setLocal st0.locals 1 (.ext (.pointerTypeSet [])), {}, hp⟩ := rfl

private theorem centroidDef_step_0_to_15_tt (ev excl useCur : GVal) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, ev), (1, excl), (2, useCur), (3, .i32 3), (4, .null)] hp {}
    Jvm.runJvmResFast transformLeafHooks (f + 15) CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog st0 =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 15)
      ⟨15, [.i32 1, .ext (.pointerTypeSet []), ev],
        setLocal (setLocal st0.locals 1 (.ext (.pointerTypeSet []))) 2 (.i32 1), {}, hp⟩ := rfl

theorem calculateCentroid_default_resFast_equiv (changes : List PointerChange) (excluded : List UInt32)
    (exclVal : GVal) (useCurBoxed useCurrent useDefaultExcl useDefaultCur : Bool) (hp : GestureHeap)
    (hlen : changes.length < 2 ^ 31)
    (hexcl : useDefaultExcl = false → exclVal = .ext (.pointerTypeSet excluded)) :
    let mask : UInt32 := (if useDefaultExcl then 1 else 0) ||| (if useDefaultCur then 2 else 0)
    let effExcl := if useDefaultExcl then [] else excluded
    let effCur := if useDefaultCur then true else useCurrent
    ∃ endSt,
      Jvm.runJvmResFast transformLeafHooks 30 CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
        CustomTransformGestureDetectorKt_calculateCentroid_default_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, exclVal),
           (2, mkBoolVal useCurBoxed useCurrent), (3, .i32 mask), (4, .null)] hp {}) =
      some (.i64 (calculateCentroid hp.ops effExcl effCur changes), endSt) ∧ endSt.heap = hp := by
  have hd15 : CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 15 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J" ::
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 16 := rfl
  have hd16 : CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 16 = [.lreturn] := rfl
  cases useDefaultExcl <;> cases useDefaultCur
  · have hEx := hexcl rfl; subst hEx
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, mkBoolVal useCurBoxed useCurrent), (3, .i32 0), (4, .null)] hp {}
    have hpre := centroidDef_step_0_to_15_ff (.ext (.pointerEvent changes)) (.ext (.pointerTypeSet excluded))
      (mkBoolVal useCurBoxed useCurrent) hp 19
    have hst := stepInstr_call_centroid_gen 15 changes excluded useCurBoxed useCurrent [] st0.locals {} hp hlen
    have h15 := tr_step_invokestatic transformLeafHooks 18
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 16)
      [mkBoolVal useCurBoxed useCurrent, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)]
      st0.locals {} hp _ hst rfl
    have h16 := step_lreturn_resFast transformLeafHooks 17
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 16 []
      (calculateCentroid hp.ops excluded useCurrent changes) [] st0.locals {} hp
    refine ⟨⟨16, [.i64 (calculateCentroid hp.ops excluded useCurrent changes)], st0.locals, {}, hp⟩, ?_, rfl⟩
    change Jvm.runJvmResFast transformLeafHooks (19 + 11) _ 0 _ st0 = _
    rw [hpre, hd15, h15, hd16, h16]; rfl
  · have hEx := hexcl rfl; subst hEx
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, mkBoolVal useCurBoxed useCurrent), (3, .i32 2), (4, .null)] hp {}
    let locs15 := setLocal st0.locals 2 (.i32 1)
    have hpre := centroidDef_step_0_to_15_ft (.ext (.pointerEvent changes)) (.ext (.pointerTypeSet excluded))
      (mkBoolVal useCurBoxed useCurrent) hp 17
    have hst := stepInstr_call_centroid_i32 15 changes excluded true [] locs15 {} hp hlen
    have h15 := tr_step_invokestatic transformLeafHooks 16
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 16)
      [.i32 1, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)] locs15 {} hp _ hst rfl
    have h16 := step_lreturn_resFast transformLeafHooks 15
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 16 []
      (calculateCentroid hp.ops excluded true changes) [] locs15 {} hp
    refine ⟨⟨16, [.i64 (calculateCentroid hp.ops excluded true changes)], locs15, {}, hp⟩, ?_, rfl⟩
    change Jvm.runJvmResFast transformLeafHooks (17 + 13) _ 0 _ st0 = _
    rw [hpre, hd15, h15, hd16, h16]; rfl
  · let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, exclVal),
       (2, mkBoolVal useCurBoxed useCurrent), (3, .i32 1), (4, .null)] hp {}
    let locs15 := setLocal st0.locals 1 (.ext (.pointerTypeSet []))
    have hpre := centroidDef_step_0_to_15_tf (.ext (.pointerEvent changes)) exclVal
      (mkBoolVal useCurBoxed useCurrent) hp 17
    have hst := stepInstr_call_centroid_gen 15 changes [] useCurBoxed useCurrent [] locs15 {} hp hlen
    have h15 := tr_step_invokestatic transformLeafHooks 16
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 16)
      [mkBoolVal useCurBoxed useCurrent, .ext (.pointerTypeSet []), .ext (.pointerEvent changes)]
      locs15 {} hp _ hst rfl
    have h16 := step_lreturn_resFast transformLeafHooks 15
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 16 []
      (calculateCentroid hp.ops [] useCurrent changes) [] locs15 {} hp
    refine ⟨⟨16, [.i64 (calculateCentroid hp.ops [] useCurrent changes)], locs15, {}, hp⟩, ?_, rfl⟩
    change Jvm.runJvmResFast transformLeafHooks (17 + 13) _ 0 _ st0 = _
    rw [hpre, hd15, h15, hd16, h16]; rfl
  · let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, exclVal),
       (2, mkBoolVal useCurBoxed useCurrent), (3, .i32 3), (4, .null)] hp {}
    let locs15 := setLocal (setLocal st0.locals 1 (.ext (.pointerTypeSet []))) 2 (.i32 1)
    have hpre := centroidDef_step_0_to_15_tt (.ext (.pointerEvent changes)) exclVal
      (mkBoolVal useCurBoxed useCurrent) hp 15
    have hst := stepInstr_call_centroid_i32 15 changes [] true [] locs15 {} hp hlen
    have h15 := tr_step_invokestatic transformLeafHooks 14
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 15
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
      (CustomTransformGestureDetectorKt_calculateCentroid_default_prog.drop 16)
      [.i32 1, .ext (.pointerTypeSet []), .ext (.pointerEvent changes)] locs15 {} hp _ hst rfl
    have h16 := step_lreturn_resFast transformLeafHooks 13
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog 16 []
      (calculateCentroid hp.ops [] true changes) [] locs15 {} hp
    refine ⟨⟨16, [.i64 (calculateCentroid hp.ops [] true changes)], locs15, {}, hp⟩, ?_, rfl⟩
    change Jvm.runJvmResFast transformLeafHooks (15 + 15) _ 0 _ st0 = _
    rw [hpre, hd15, h15, hd16, h16]; rfl

theorem customTransform_calculateCentroid_default_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent useDefaultExcl useDefaultCur : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    let mask : UInt32 := (if useDefaultExcl then 1 else 0) ||| (if useDefaultCur then 2 else 0)
    let effExcl := if useDefaultExcl then [] else excluded
    let effCur := if useDefaultCur then true else useCurrent
    Jvm.runJvm transformLeafHooks 30 CustomTransformGestureDetectorKt_calculateCentroid_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .bool useCurrent), (3, .i32 mask), (4, .null)] hp {}) =
      some (.i64 (calculateCentroid hp.ops effExcl effCur changes)) := by
  obtain ⟨endSt, hrun, _⟩ :=
    calculateCentroid_default_resFast_equiv changes excluded (.ext (.pointerTypeSet excluded))
      true useCurrent useDefaultExcl useDefaultCur hp hlen (fun _ => rfl)
  exact runJvm_of_resFast_exists transformLeafHooks trLeaf_hiteZ trLeaf_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

/-! ### `calculatePan` & `$default` (2 methods, universal) -/

private theorem pan_step_0_to_9 (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}
    Jvm.runJvmResFast transformLeafHooks (f + 9) CustomTransformGestureDetectorKt_calculatePan_prog 0
      CustomTransformGestureDetectorKt_calculatePan_prog st0 =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculatePan_prog 9
      (CustomTransformGestureDetectorKt_calculatePan_prog.drop 9)
      ⟨9, [.i32 1, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ := rfl

private theorem pan_step_10_to_15 (curC : UInt64) (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 5) CustomTransformGestureDetectorKt_calculatePan_prog 10
      (CustomTransformGestureDetectorKt_calculatePan_prog.drop 10)
      ⟨10, [.i64 curC], locs, {}, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculatePan_prog 15
      (CustomTransformGestureDetectorKt_calculatePan_prog.drop 15)
      ⟨15, [.bool (curC == hp.ops.unspecified)], setLocal locs 2 (.i64 curC), {}, hp⟩ := rfl

private theorem pan_step_15_to_22 (ev excl : GVal) (locs : Nat → GVal) (h0 : locs 0 = ev) (h1 : locs 1 = excl)
    (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 4) CustomTransformGestureDetectorKt_calculatePan_prog 15
      (CustomTransformGestureDetectorKt_calculatePan_prog.drop 15)
      ⟨15, [.bool false], locs, {}, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculatePan_prog 22
      (CustomTransformGestureDetectorKt_calculatePan_prog.drop 22)
      ⟨22, [.i32 0, excl, ev], locs, {}, hp⟩ := by
  have hl : locs = setLocal (setLocal locs 0 ev) 1 excl := by
    funext i; unfold setLocal
    by_cases hi1 : i = 1
    · subst hi1; exact h1
    · by_cases hi0 : i = 0
      · subst hi0; simp [hi1, h0]
      · simp [hi1, hi0]
  rw [hl]; rfl

private theorem pan_step_23_to_27 (curC prevC : UInt64) (locs : Nat → GVal) (h2 : locs 2 = .i64 curC)
    (hp : GestureHeap) :
    ∃ endSt,
      Jvm.runJvmResFast transformLeafHooks 25 CustomTransformGestureDetectorKt_calculatePan_prog 23
        (CustomTransformGestureDetectorKt_calculatePan_prog.drop 23)
        ⟨23, [.i64 prevC], locs, {}, hp⟩ =
      some (.i64 (hp.ops.minus curC prevC), endSt) ∧ endSt.heap = hp := by
  have hl : locs = setLocal locs 2 (.i64 curC) := by
    funext i; unfold setLocal; by_cases hi : i = 2
    · subst hi; exact h2
    · simp [hi]
  rw [hl]; exact ⟨_, rfl, rfl⟩

private theorem calculatePan_resFast_equiv (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    ∃ endSt,
      Jvm.runJvmResFast transformLeafHooks 45 CustomTransformGestureDetectorKt_calculatePan_prog 0
        CustomTransformGestureDetectorKt_calculatePan_prog
        (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}) =
      some (.i64 (calculatePan hp.ops excluded changes), endSt) ∧ endSt.heap = hp := by
  let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}
  have h0 := pan_step_0_to_9 changes excluded hp 36
  have hd9 : CustomTransformGestureDetectorKt_calculatePan_prog.drop 9 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J" ::
      CustomTransformGestureDetectorKt_calculatePan_prog.drop 10 := rfl
  have hst9 := stepInstr_call_centroid_i32 9 changes excluded true [] st0.locals {} hp hlen
  have h9 := tr_step_invokestatic transformLeafHooks 35 CustomTransformGestureDetectorKt_calculatePan_prog 9
    "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
    "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
    (CustomTransformGestureDetectorKt_calculatePan_prog.drop 10)
    [.i32 1, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)] st0.locals {} hp _ hst9 rfl
  let curC := calculateCentroid hp.ops excluded true changes
  let locs15 := setLocal st0.locals 2 (.i64 curC)
  have h10 := pan_step_10_to_15 curC st0.locals hp 30
  unfold calculatePan; dsimp only
  cases heq : (curC == hp.ops.unspecified)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h15 := pan_step_15_to_22 (.ext (.pointerEvent changes)) (.ext (.pointerTypeSet excluded))
      locs15 rfl rfl hp 26
    have hd22 : CustomTransformGestureDetectorKt_calculatePan_prog.drop 22 =
        .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J" ::
        CustomTransformGestureDetectorKt_calculatePan_prog.drop 23 := rfl
    have hst22 := stepInstr_call_centroid_i32 22 changes excluded false [] locs15 {} hp hlen
    have h22 := tr_step_invokestatic transformLeafHooks 25 CustomTransformGestureDetectorKt_calculatePan_prog 22
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
      (CustomTransformGestureDetectorKt_calculatePan_prog.drop 23)
      [.i32 0, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)] locs15 {} hp _ hst22 rfl
    obtain ⟨endSt, h23, hhp⟩ := pan_step_23_to_27 curC (calculateCentroid hp.ops excluded false changes) locs15 rfl hp
    refine ⟨endSt, ?_, hhp⟩
    rw [h0, hd9, h9, h10, heq, h15, hd22, h22, h23]
  · simp only [↓reduceIte]
    have h15 : ∃ endSt,
        Jvm.runJvmResFast transformLeafHooks 30 CustomTransformGestureDetectorKt_calculatePan_prog 15
          (CustomTransformGestureDetectorKt_calculatePan_prog.drop 15)
          ⟨15, [.bool true], locs15, {}, hp⟩ =
        some (.i64 hp.ops.zero, endSt) ∧ endSt.heap = hp := ⟨_, rfl, rfl⟩
    obtain ⟨endSt, h15r, hhp⟩ := h15
    refine ⟨endSt, ?_, hhp⟩
    rw [h0, hd9, h9, h10, heq, h15r]

theorem customTransform_calculatePan_equiv (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    Jvm.runJvm transformLeafHooks 45 CustomTransformGestureDetectorKt_calculatePan_prog
      (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}) =
      some (.i64 (calculatePan hp.ops excluded changes)) := by
  obtain ⟨endSt, hrun, _⟩ := calculatePan_resFast_equiv changes excluded hp hlen
  exact runJvm_of_resFast_exists transformLeafHooks trLeaf_hiteZ trLeaf_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

private theorem trMid_step_pan_raw (pc : Nat) (ev excl : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculatePan"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J")
      ⟨pc, excl :: ev :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast transformLeafHooks 45 CustomTransformGestureDetectorKt_calculatePan_prog 0
        CustomTransformGestureDetectorKt_calculatePan_prog (initGestureJvmState [(0, ev), (1, excl)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

private theorem panDef_step_0_to_8_false (ev excl : GVal) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, ev), (1, excl), (2, .i32 0), (3, .null)] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculatePan_default_prog 0
      CustomTransformGestureDetectorKt_calculatePan_default_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculatePan_default_prog 8
      (CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 8)
      ⟨8, [excl, ev], st0.locals, {}, hp⟩ := rfl

private theorem panDef_step_0_to_8_true (ev excl : GVal) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, ev), (1, excl), (2, .i32 1), (3, .null)] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 8) CustomTransformGestureDetectorKt_calculatePan_default_prog 0
      CustomTransformGestureDetectorKt_calculatePan_default_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculatePan_default_prog 8
      (CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 8)
      ⟨8, [.ext (.pointerTypeSet []), ev], setLocal st0.locals 1 (.ext (.pointerTypeSet [])), {}, hp⟩ := rfl

theorem customTransform_calculatePan_default_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useDefault : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    let mask : UInt32 := if useDefault then 1 else 0
    let effExcl := if useDefault then [] else excluded
    Jvm.runJvm transformMidHooks 20 CustomTransformGestureDetectorKt_calculatePan_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .i32 mask), (3, .null)] hp {}) =
      some (.i64 (calculatePan hp.ops effExcl changes)) := by
  have hd8 : CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 8 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculatePan"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J" ::
      CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 9 := rfl
  have hd9 : CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 9 = [.lreturn] := rfl
  have hfast : ∃ endSt,
      Jvm.runJvmResFast transformMidHooks 20 CustomTransformGestureDetectorKt_calculatePan_default_prog 0
        CustomTransformGestureDetectorKt_calculatePan_default_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
           (2, .i32 (if useDefault then 1 else 0)), (3, .null)] hp {}) =
      some (.i64 (calculatePan hp.ops (if useDefault then [] else excluded) changes), endSt) := by
    cases useDefault
    · obtain ⟨endSt, hrun, _⟩ := calculatePan_resFast_equiv changes excluded hp hlen
      let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 0), (3, .null)] hp {}
      have hpre := panDef_step_0_to_8_false (.ext (.pointerEvent changes)) (.ext (.pointerTypeSet excluded)) hp 14
      have hst : Jvm.stepInstr transformMidHooks
          (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculatePan"
            "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J")
          ⟨8, [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ =
          .inl (some ⟨9, [.i64 (calculatePan hp.ops excluded changes)], st0.locals, {}, endSt.heap⟩) := by
        rw [trMid_step_pan_raw, hrun]
      have h8 := tr_step_invokestatic transformMidHooks 13 CustomTransformGestureDetectorKt_calculatePan_default_prog 8
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculatePan"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J"
        (CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 9)
        [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)] st0.locals {} hp _ hst rfl
      have h9 := step_lreturn_resFast transformMidHooks 12 CustomTransformGestureDetectorKt_calculatePan_default_prog 9
        [] (calculatePan hp.ops excluded changes) [] st0.locals {} endSt.heap
      exact ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpre, hd8, h8, hd9, h9]⟩
    · obtain ⟨endSt, hrun, _⟩ := calculatePan_resFast_equiv changes [] hp hlen
      let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 1), (3, .null)] hp {}
      let locs8 := setLocal st0.locals 1 (.ext (.pointerTypeSet []))
      have hpre := panDef_step_0_to_8_true (.ext (.pointerEvent changes)) (.ext (.pointerTypeSet excluded)) hp 12
      have hst : Jvm.stepInstr transformMidHooks
          (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculatePan"
            "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J")
          ⟨8, [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)], locs8, {}, hp⟩ =
          .inl (some ⟨9, [.i64 (calculatePan hp.ops [] changes)], locs8, {}, endSt.heap⟩) := by
        rw [trMid_step_pan_raw, hrun]
      have h8 := tr_step_invokestatic transformMidHooks 11 CustomTransformGestureDetectorKt_calculatePan_default_prog 8
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculatePan"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J"
        (CustomTransformGestureDetectorKt_calculatePan_default_prog.drop 9)
        [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)] locs8 {} hp _ hst rfl
      have h9 := step_lreturn_resFast transformMidHooks 10 CustomTransformGestureDetectorKt_calculatePan_default_prog 9
        [] (calculatePan hp.ops [] changes) [] locs8 {} endSt.heap
      exact ⟨_, by simp only [↓reduceIte]; rw [hpre, hd8, h8, hd9, h9]⟩
  exact runJvm_of_resFast_exists transformMidHooks trMid_hiteZ trMid_hiteNZ _ _ _ _ rfl hfast

end UiCommon.KotlinJvmVerification
