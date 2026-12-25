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

import Jvm.Proofs
import AnchorsSliderJvmSemantics
import KotlinJvmBytecode
import models.SliderAndAnchorsModel
import theorems.SliderAndAnchorsModelTheorems

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SliderAndAnchorsModel
open UiMobile.AnchorsSliderJvmSemantics

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Base hooks for leaf `ContinuousDraggableAnchors` methods (fail closed on unhooked cross-calls). -/
def anchorsBaseHooks : Jvm.JvmHooks AnchorsExt Unit :=
  mkAnchorsHooks {}

/-- Hooks for `ContinuousDraggableAnchors.copy` that execute the real lifted `<init>` bytecode. -/
def anchorsCopyHooks : Jvm.JvmHooks AnchorsExt Unit :=
  mkAnchorsHooks
    { runInit := fun addr minPos maxPos jh =>
        let st0 := Jvm.initJvmState [(0, .heapRef addr), (1, .f32 minPos), (2, .f32 maxPos)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 20 ContinuousDraggableAnchors_init_prog 0
            ContinuousDraggableAnchors_init_prog st0 with
        | some (_, endSt) => some endSt.jvmHeap
        | none => none }

/-- Hooks for `ContinuousDraggableAnchors` bridge methods and `copy$default`, executing the real lifted
    target method bytecode end-to-end. -/
def anchorsBridgeHooks : Jvm.JvmHooks AnchorsExt Unit :=
  mkAnchorsHooks
    { runInit := fun addr minPos maxPos jh =>
        let st0 := Jvm.initJvmState [(0, .heapRef addr), (1, .f32 minPos), (2, .f32 maxPos)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 20 ContinuousDraggableAnchors_init_prog 0
            ContinuousDraggableAnchors_init_prog st0 with
        | some (_, endSt) => some endSt.jvmHeap
        | none => none
      runCopy := fun recv minPos maxPos jh =>
        let st0 := Jvm.initJvmState [(0, recv), (1, .f32 minPos), (2, .f32 maxPos)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsCopyHooks 20 ContinuousDraggableAnchors_copy_prog 0
            ContinuousDraggableAnchors_copy_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap)
        | none => none
      runClosest1 := fun recv pos jh =>
        let st0 := Jvm.initJvmState [(0, recv), (1, .f32 pos)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
            ContinuousDraggableAnchors_closestAnchor_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap)
        | none => none
      runClosest2 := fun recv pos up jh =>
        let st0 := Jvm.initJvmState [(0, recv), (1, .f32 pos), (2, .i32 up)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 60 ContinuousDraggableAnchors_closestAnchor_1_prog 0
            ContinuousDraggableAnchors_closestAnchor_1_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap)
        | none => none
      runAnchorAt := fun recv idx jh =>
        let st0 := Jvm.initJvmState [(0, recv), (1, .i32 idx)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 10 ContinuousDraggableAnchors_anchorAt_prog 0
            ContinuousDraggableAnchors_anchorAt_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap)
        | none => none
      runPositionOf := fun recv anchor jh =>
        let st0 := Jvm.initJvmState [(0, recv), (1, .f32 anchor)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 20 ContinuousDraggableAnchors_positionOf_prog 0
            ContinuousDraggableAnchors_positionOf_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap)
        | none => none
      runHasPositionFor := fun recv anchor jh =>
        let st0 := Jvm.initJvmState [(0, recv), (1, .f32 anchor)] (.i32 0) () jh
        match Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_hasPositionFor_prog 0
            ContinuousDraggableAnchors_hasPositionFor_prog st0 with
        | some (ret, endSt) => some (ret, endSt.jvmHeap)
        | none => none }

/-- Helper encoding `Option Float32` as JVM `java/lang/Float` (`.ext (.boxedFloat v)` or `.null`). -/
def optBoxedFloat (o : Option Float32) : AnchorsVal :=
  match o with
  | some v => .ext (.boxedFloat v)
  | none => .null

/-! ### Fast Symbolic Stepping Helpers -/

private theorem defaultIteVal_true {Ext : Type} (t e : Option (Jvm.JvmVal Ext)) :
    Jvm.defaultIteVal true t e = t := by
  cases t with
  | none => cases e <;> rfl
  | some vt =>
    cases e with
    | none => cases vt <;> rfl
    | some ve => cases vt <;> cases ve <;> rfl

private theorem defaultIteVal_false {Ext : Type} (t e : Option (Jvm.JvmVal Ext)) :
    Jvm.defaultIteVal false t e = e := by
  cases t with
  | none => cases e <;> rfl
  | some vt =>
    cases e with
    | none => cases vt <;> rfl
    | some ve => cases vt <;> cases ve <;> rfl

private theorem mkAnchorsHooks_iteZero (disp : AnchorsDispatch) :
    ∀ (v : AnchorsVal) (t e : Option AnchorsVal),
      (mkAnchorsHooks disp).iteZero? v t e =
        match (mkAnchorsHooks disp).isZero? v with
        | some true => t
        | some false => e
        | none => none := by
  intro v t e
  cases v with
  | i32 x =>
    change Jvm.defaultIteVal (x == 0) t e = match some (x == 0) with | some true => t | some false => e | none => none
    cases x == 0
    · exact defaultIteVal_false t e
    · exact defaultIteVal_true t e
  | bool b =>
    cases b with
    | false => exact defaultIteVal_true t e
    | true => exact defaultIteVal_false t e
  | _ => rfl

private theorem mkAnchorsHooks_iteNonZero (disp : AnchorsDispatch) :
    ∀ (v : AnchorsVal) (t e : Option AnchorsVal),
      (mkAnchorsHooks disp).iteNonZero? v t e =
        match (mkAnchorsHooks disp).isZero? v with
        | some true => e
        | some false => t
        | none => none := by
  intro v t e
  cases v with
  | i32 x =>
    change Jvm.defaultIteVal (!(x == 0)) t e = match some (x == 0) with | some true => e | some false => t | none => none
    cases x == 0
    · exact defaultIteVal_true t e
    · exact defaultIteVal_false t e
  | bool b =>
    cases b with
    | false => exact defaultIteVal_false t e
    | true => exact defaultIteVal_true t e
  | _ => rfl

private theorem runJvm_of_resFast_fst
    (disp : AnchorsDispatch) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st : AnchorsState) (v : AnchorsVal) (hpc : st.pc = 0)
    (h : (Jvm.runJvmResFast (mkAnchorsHooks disp) fuel prog 0 prog st).map Prod.fst = some v) :
    Jvm.runJvm (mkAnchorsHooks disp) fuel prog st = some v := by
  rw [Jvm.runJvm_eq_runJvmRes (mkAnchorsHooks disp) (mkAnchorsHooks_iteZero disp) (mkAnchorsHooks_iteNonZero disp)]
  exact Jvm.runJvmRes_map_of_runJvmResFast0 (mkAnchorsHooks disp) Prod.fst fuel prog st v hpc h

private theorem runJvmResFast_coerceIn_step
    {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {v lo hi : Float32} {stk : List AnchorsVal} {locs : Nat → AnchorsVal}
    {jh : Jvm.JvmHeap AnchorsExt} (hRange : ¬(lo > hi)) :
    Jvm.runJvmResFast anchorsBaseHooks (f + 1) prog pc
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: rest)
      ⟨pc, .f32 hi :: .f32 lo :: .f32 v :: stk, locs, jh, ()⟩ =
    Jvm.runJvmResFast anchorsBaseHooks f prog (pc + 1) rest
      ⟨pc + 1, .f32 (coerceInFloat32 v lo hi) :: stk, locs, jh, ()⟩ := by
  let stNext : AnchorsState := ⟨pc + 1, .f32 (coerceInFloat32 v lo hi) :: stk, locs, jh, ()⟩
  have hs : Jvm.stepInstr anchorsBaseHooks
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F")
      ⟨pc, .f32 hi :: .f32 lo :: .f32 v :: stk, locs, jh, ()⟩ =
      Sum.inl (some stNext) := by
    change (if lo > hi then Sum.inr none else Sum.inl (some stNext)) = _
    simp only [hRange, ↓reduceIte]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := anchorsBaseHooks) rfl (fun h => by cases h.1) hs rfl

private theorem runJvmResFast_fcmpg_step
    (hooks : Jvm.JvmHooks AnchorsExt Unit)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : Float32} {stk : List AnchorsVal} {locs : Nat → AnchorsVal}
    {jh : Jvm.JvmHeap AnchorsExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.fcmpg :: rest)
      ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, ()⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 (if a < b then 4294967295 else if a == b then 0 else 1) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem runJvmResFast_fcmpl_step
    (hooks : Jvm.JvmHooks AnchorsExt Unit)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : Float32} {stk : List AnchorsVal} {locs : Nat → AnchorsVal}
    {jh : Jvm.JvmHeap AnchorsExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.fcmpl :: rest)
      ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, ()⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 (if b < a then 1 else if a == b then 0 else 4294967295) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem runJvmResFast_floatCompare_step
    {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : Float32} {stk : List AnchorsVal} {locs : Nat → AnchorsVal}
    {jh : Jvm.JvmHeap AnchorsExt} :
    Jvm.runJvmResFast anchorsBaseHooks (f + 1) prog pc
      (.invokestatic "java/lang/Float" "compare" "(FF)I" :: rest)
      ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, ()⟩ =
    Jvm.runJvmResFast anchorsBaseHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 (floatCompare a b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := anchorsBaseHooks) rfl (fun h => by cases h.1) rfl rfl

private theorem runJvmResFast_ifeq_step
    (hooks : Jvm.JvmHooks AnchorsExt Unit) (hZero : hooks.isZero? = fun v => v.asI32?.map (· == 0))
    {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {v : UInt32} {stk : List AnchorsVal} {locs : Nat → AnchorsVal}
    {jh : Jvm.JvmHeap AnchorsExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.ifeq target :: rest)
      ⟨pc, .i32 v :: stk, locs, jh, ()⟩ =
    if v == 0 then
      Jvm.runJvmResFast hooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩
    else
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  cases hv : (v == 0) <;> simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hZero, hv]

/-! ### Constructor, Accessors, `toString`, `hashCode`, and `clinit` -/

theorem continuousDraggableAnchors_init_equiv (minPos maxPos : Float32) :
    let (addr, jh0) := mkUninitAnchorsHeap
    ∃ endSt,
      Jvm.runJvmRes anchorsBaseHooks 20 ContinuousDraggableAnchors_init_prog
        (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 minPos), (2, .f32 maxPos)] (.i32 0) () jh0) =
        some (.unit, endSt) ∧
      readAnchorsFromHeap? endSt.jvmHeap addr = some (⟨minPos, maxPos⟩, 1) := by
  exact ⟨_, rfl, rfl⟩

theorem continuousDraggableAnchors_accessors_equiv
    (a : ContinuousDraggableAnchorsModel) (idx : UInt32) (anchor : Float32) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_clinit_prog
      (Jvm.initJvmState [] (.i32 0) () jh) = some .unit ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_getSize_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) = some (.i32 a.size) ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_minPosition_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) = some (.f32 a.minPosition) ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_maxPosition_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) = some (.f32 a.maxPosition) ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_component1_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) = some (.f32 a.component1) ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_component2_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) = some (.f32 a.component2) ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_anchorAt_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .i32 idx)] (.i32 0) () jh) =
      some (optBoxedFloat (a.anchorAt idx)) ∧
    Jvm.runJvm anchorsBaseHooks 10 ContinuousDraggableAnchors_positionAt_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .i32 idx)] (.i32 0) () jh) =
      some (.f32 (a.positionAt idx)) ∧
    Jvm.runJvm anchorsBaseHooks 20 ContinuousDraggableAnchors_positionOf_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 anchor)] (.i32 0) () jh) =
      some (.f32 (a.positionOf anchor)) ∧
    Jvm.runJvm anchorsBaseHooks 20 ContinuousDraggableAnchors_toString_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) =
      some (.str (a.toStringWith formatFloatBits)) ∧
    Jvm.runJvm anchorsBaseHooks 25 ContinuousDraggableAnchors_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef addr)] (.i32 0) () jh) =
      some (.i32 a.hashCode) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  apply runJvm_of_resFast_fst {} 20 ContinuousDraggableAnchors_toString_prog _ _ rfl
  change (Jvm.runJvmResFast anchorsBaseHooks 20 ContinuousDraggableAnchors_toString_prog 0
      ContinuousDraggableAnchors_toString_prog
      (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2)).map Prod.fst = _
  have h1 : (Jvm.runJvmResFast anchorsBaseHooks 20 ContinuousDraggableAnchors_toString_prog 0
      ContinuousDraggableAnchors_toString_prog
      (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2)).map Prod.fst =
      some (.str ("ContinuousDraggableAnchors(minAnchoredDraggablePosition=" ++
        (formatFloatBits a.minPos ++ (", maxAnchoredDraggablePosition=" ++ (formatFloatBits a.maxPos ++ ")"))))) := rfl
  rw [h1]
  have hstr :
      "ContinuousDraggableAnchors(minAnchoredDraggablePosition=" ++
        (formatFloatBits a.minPos ++ (", maxAnchoredDraggablePosition=" ++ (formatFloatBits a.maxPos ++ ")"))) =
      a.toStringWith formatFloatBits := by
    unfold ContinuousDraggableAnchorsModel.toStringWith
    simp only [toString, String.append_assoc]
    rfl
  rw [hstr]

/-! ### `closestAnchor` (1-arg and 2-arg) & `hasPositionFor` -/

private theorem closestAnchor_resFast (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hRange : ¬(a.minPos > a.maxPos)) :
    (Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
      ContinuousDraggableAnchors_closestAnchor_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos)] (.i32 0) ()
        (mkAnchorsHeap a.minPos a.maxPos).2)).map Prod.fst =
      some (.ext (.boxedFloat (a.closestAnchor pos))) := by
  let st0 := Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2
  have hs1 : stepFastUntil anchorsBaseHooks 5 30 ContinuousDraggableAnchors_closestAnchor_prog 0
      ContinuousDraggableAnchors_closestAnchor_prog st0 =
      some (25, ContinuousDraggableAnchors_closestAnchor_prog.drop 5,
        ⟨5, .f32 a.maxPos :: .f32 a.minPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
  rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 5 30 _ 0 _ _ _ _ _ hs1]
  change (Jvm.runJvmResFast anchorsBaseHooks (24 + 1) ContinuousDraggableAnchors_closestAnchor_prog 5
    (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: _) _).map Prod.fst = _
  rw [runJvmResFast_coerceIn_step hRange]
  rfl

theorem continuousDraggableAnchors_closestAnchor_equiv
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hRange : decide (a.minPos > a.maxPos) = false) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos)] (.i32 0) () jh) =
      some (.ext (.boxedFloat (a.closestAnchor pos))) :=
  runJvm_of_resFast_fst {} 30 ContinuousDraggableAnchors_closestAnchor_prog _ _ rfl
    (closestAnchor_resFast a pos (of_decide_eq_false hRange))

private theorem closestAnchorDirectional_resFast
    (a : ContinuousDraggableAnchorsModel) (pos : Float32) (searchUpwards : Bool)
    (hRange : ¬(a.minPos > a.maxPos)) :
    (Jvm.runJvmResFast anchorsBaseHooks 60 ContinuousDraggableAnchors_closestAnchor_1_prog 0
      ContinuousDraggableAnchors_closestAnchor_1_prog
      (Jvm.initJvmState
        [(0, .heapRef 0), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))] (.i32 0) ()
        (mkAnchorsHeap a.minPos a.maxPos).2)).map Prod.fst =
      some (optBoxedFloat (a.closestAnchorDirectional pos searchUpwards)) := by
  let st0 := Jvm.initJvmState
    [(0, .heapRef 0), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))] (.i32 0) ()
    (mkAnchorsHeap a.minPos a.maxPos).2
  cases searchUpwards with
  | true =>
    have hs1 : stepFastUntil anchorsBaseHooks 5 60 ContinuousDraggableAnchors_closestAnchor_1_prog 0
        ContinuousDraggableAnchors_closestAnchor_1_prog st0 =
        some (55, ContinuousDraggableAnchors_closestAnchor_1_prog.drop 5,
          ⟨5, .f32 a.maxPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
    rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 5 60 _ 0 _ _ _ _ _ hs1]
    change (Jvm.runJvmResFast anchorsBaseHooks (54 + 1) ContinuousDraggableAnchors_closestAnchor_1_prog 5
      (.fcmpg :: _) _).map Prod.fst = _
    rw [runJvmResFast_fcmpg_step]
    by_cases hlt : pos < a.maxPos
    · simp only [hlt, ↓reduceIte, ContinuousDraggableAnchorsModel.closestAnchorDirectional,
        fcmpgLe, decide_true, Bool.true_or, optBoxedFloat]
      have hs2 : stepFastUntil anchorsBaseHooks 12 54 ContinuousDraggableAnchors_closestAnchor_1_prog 6
          (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 6)
          ⟨6, .i32 4294967295 :: [], st0.locals, st0.jvmHeap, ()⟩ =
          some (48, ContinuousDraggableAnchors_closestAnchor_1_prog.drop 12,
            ⟨12, .f32 a.maxPos :: .f32 a.minPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
      change (Jvm.runJvmResFast anchorsBaseHooks 54 ContinuousDraggableAnchors_closestAnchor_1_prog 6
        (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 6) _).map Prod.fst = _
      rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 12 54 _ 6 _ _ _ _ _ hs2]
      change (Jvm.runJvmResFast anchorsBaseHooks (47 + 1) ContinuousDraggableAnchors_closestAnchor_1_prog 12
        (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: _) _).map Prod.fst = _
      rw [runJvmResFast_coerceIn_step hRange]
      rfl
    · by_cases heq : (pos == a.maxPos) = true
      · simp only [hlt, heq, ↓reduceIte, ContinuousDraggableAnchorsModel.closestAnchorDirectional,
          fcmpgLe, decide_false, Bool.false_or, optBoxedFloat]
        have hs2 : stepFastUntil anchorsBaseHooks 12 54 ContinuousDraggableAnchors_closestAnchor_1_prog 6
            (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 6)
            ⟨6, .i32 0 :: [], st0.locals, st0.jvmHeap, ()⟩ =
            some (48, ContinuousDraggableAnchors_closestAnchor_1_prog.drop 12,
              ⟨12, .f32 a.maxPos :: .f32 a.minPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
        change (Jvm.runJvmResFast anchorsBaseHooks 54 ContinuousDraggableAnchors_closestAnchor_1_prog 6
          (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 6) _).map Prod.fst = _
        rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 12 54 _ 6 _ _ _ _ _ hs2]
        change (Jvm.runJvmResFast anchorsBaseHooks (47 + 1) ContinuousDraggableAnchors_closestAnchor_1_prog 12
          (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: _) _).map Prod.fst = _
        rw [runJvmResFast_coerceIn_step hRange]
        rfl
      · have heqF : (pos == a.maxPos) = false := Bool.eq_false_iff.mpr heq
        simp only [hlt, heqF, Bool.false_eq_true, ↓reduceIte,
          ContinuousDraggableAnchorsModel.closestAnchorDirectional, fcmpgLe, decide_false, Bool.false_or, optBoxedFloat]
        rfl
  | false =>
    have hs1 : stepFastUntil anchorsBaseHooks 29 60 ContinuousDraggableAnchors_closestAnchor_1_prog 0
        ContinuousDraggableAnchors_closestAnchor_1_prog st0 =
        some (55, ContinuousDraggableAnchors_closestAnchor_1_prog.drop 29,
          ⟨29, .f32 a.minPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
    rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 29 60 _ 0 _ _ _ _ _ hs1]
    change (Jvm.runJvmResFast anchorsBaseHooks (54 + 1) ContinuousDraggableAnchors_closestAnchor_1_prog 29
      (.fcmpl :: _) _).map Prod.fst = _
    rw [runJvmResFast_fcmpl_step]
    by_cases hlt : a.minPos < pos
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte,
        ContinuousDraggableAnchorsModel.closestAnchorDirectional, fcmplGe, decide_true, Bool.true_or, optBoxedFloat]
      have hs2 : stepFastUntil anchorsBaseHooks 36 54 ContinuousDraggableAnchors_closestAnchor_1_prog 30
          (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 30)
          ⟨30, .i32 1 :: [], st0.locals, st0.jvmHeap, ()⟩ =
          some (48, ContinuousDraggableAnchors_closestAnchor_1_prog.drop 36,
            ⟨36, .f32 a.maxPos :: .f32 a.minPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
      change (Jvm.runJvmResFast anchorsBaseHooks 54 ContinuousDraggableAnchors_closestAnchor_1_prog 30
        (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 30) _).map Prod.fst = _
      rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 36 54 _ 30 _ _ _ _ _ hs2]
      change (Jvm.runJvmResFast anchorsBaseHooks (47 + 1) ContinuousDraggableAnchors_closestAnchor_1_prog 36
        (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: _) _).map Prod.fst = _
      rw [runJvmResFast_coerceIn_step hRange]
      rfl
    · by_cases heq : (pos == a.minPos) = true
      · simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte,
          ContinuousDraggableAnchorsModel.closestAnchorDirectional, fcmplGe, decide_false, Bool.false_or, optBoxedFloat]
        have hs2 : stepFastUntil anchorsBaseHooks 36 54 ContinuousDraggableAnchors_closestAnchor_1_prog 30
            (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 30)
            ⟨30, .i32 0 :: [], st0.locals, st0.jvmHeap, ()⟩ =
            some (48, ContinuousDraggableAnchors_closestAnchor_1_prog.drop 36,
              ⟨36, .f32 a.maxPos :: .f32 a.minPos :: .f32 pos :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
        change (Jvm.runJvmResFast anchorsBaseHooks 54 ContinuousDraggableAnchors_closestAnchor_1_prog 30
          (ContinuousDraggableAnchors_closestAnchor_1_prog.drop 30) _).map Prod.fst = _
        rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 36 54 _ 30 _ _ _ _ _ hs2]
        change (Jvm.runJvmResFast anchorsBaseHooks (47 + 1) ContinuousDraggableAnchors_closestAnchor_1_prog 36
          (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: _) _).map Prod.fst = _
        rw [runJvmResFast_coerceIn_step hRange]
        rfl
      · have heqF : (pos == a.minPos) = false := Bool.eq_false_iff.mpr heq
        simp only [hlt, heqF, Bool.false_eq_true, ↓reduceIte,
          ContinuousDraggableAnchorsModel.closestAnchorDirectional, fcmplGe, decide_false, Bool.false_or, optBoxedFloat]
        rfl

theorem continuousDraggableAnchors_closestAnchorDirectional_equiv
    (a : ContinuousDraggableAnchorsModel) (pos : Float32) (searchUpwards : Bool)
    (hRange : decide (a.minPos > a.maxPos) = false) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBaseHooks 60 ContinuousDraggableAnchors_closestAnchor_1_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
        (.i32 0) () jh) =
      some (optBoxedFloat (a.closestAnchorDirectional pos searchUpwards)) :=
  runJvm_of_resFast_fst {} 60 ContinuousDraggableAnchors_closestAnchor_1_prog _ _ rfl
    (closestAnchorDirectional_resFast a pos searchUpwards (of_decide_eq_false hRange))

private theorem hasPositionFor_resFast
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) :
    (Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_hasPositionFor_prog 0
      ContinuousDraggableAnchors_hasPositionFor_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 anchor)] (.i32 0) ()
        (mkAnchorsHeap a.minPos a.maxPos).2)).map Prod.fst =
      some (.i32 (if a.hasPositionFor anchor then 1 else 0)) := by
  let st0 := Jvm.initJvmState [(0, .heapRef 0), (1, .f32 anchor)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2
  let locs1 := Jvm.setLocal st0.locals 2 (.f32 a.minPos)
  have hs1 : stepFastUntil anchorsBaseHooks 6 30 ContinuousDraggableAnchors_hasPositionFor_prog 0
      ContinuousDraggableAnchors_hasPositionFor_prog st0 =
      some (24, ContinuousDraggableAnchors_hasPositionFor_prog.drop 6,
        ⟨6, .f32 a.maxPos :: .f32 anchor :: [], locs1, st0.jvmHeap, ()⟩) := rfl
  rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 6 30 _ 0 _ _ _ _ _ hs1]
  change (Jvm.runJvmResFast anchorsBaseHooks (23 + 1) ContinuousDraggableAnchors_hasPositionFor_prog 6
    (.fcmpg :: _) _).map Prod.fst = _
  rw [runJvmResFast_fcmpg_step]
  have stepSecond (c : UInt32) (hc : stepFastUntil anchorsBaseHooks 10 23
      ContinuousDraggableAnchors_hasPositionFor_prog 7 (ContinuousDraggableAnchors_hasPositionFor_prog.drop 7)
      ⟨7, .i32 c :: [], locs1, st0.jvmHeap, ()⟩ =
      some (20, ContinuousDraggableAnchors_hasPositionFor_prog.drop 10,
        ⟨10, .f32 anchor :: .f32 a.minPos :: [], locs1, st0.jvmHeap, ()⟩)) :
      (Jvm.runJvmResFast anchorsBaseHooks 23 ContinuousDraggableAnchors_hasPositionFor_prog 7
        (ContinuousDraggableAnchors_hasPositionFor_prog.drop 7)
        ⟨7, .i32 c :: [], locs1, st0.jvmHeap, ()⟩).map Prod.fst =
      some (.i32 (if fcmpgLe a.minPos anchor then 1 else 0)) := by
    rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 10 23 _ 7 _ _ _ _ _ hc]
    change (Jvm.runJvmResFast anchorsBaseHooks (19 + 1) ContinuousDraggableAnchors_hasPositionFor_prog 10
      (.fcmpg :: _) _).map Prod.fst = _
    rw [runJvmResFast_fcmpg_step]
    by_cases h3 : a.minPos < anchor
    · simp only [h3, fcmpgLe, decide_true, Bool.true_or, ↓reduceIte]; rfl
    · by_cases h4 : (a.minPos == anchor) = true
      · simp only [h3, h4, fcmpgLe, decide_false, Bool.false_or, ↓reduceIte]; rfl
      · have h4F : (a.minPos == anchor) = false := Bool.eq_false_iff.mpr h4
        simp only [h3, h4F, fcmpgLe, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
  by_cases h1 : anchor < a.maxPos
  · simp only [h1, ↓reduceIte, ContinuousDraggableAnchorsModel.hasPositionFor, fcmpgLe,
      decide_true, Bool.true_or, Bool.true_and]
    exact stepSecond 4294967295 rfl
  · by_cases h2 : (anchor == a.maxPos) = true
    · simp only [h1, h2, ↓reduceIte, ContinuousDraggableAnchorsModel.hasPositionFor, fcmpgLe,
        decide_false, Bool.false_or, Bool.true_and]
      exact stepSecond 0 rfl
    · have h2F : (anchor == a.maxPos) = false := Bool.eq_false_iff.mpr h2
      simp only [h1, h2F, Bool.false_eq_true, ↓reduceIte, ContinuousDraggableAnchorsModel.hasPositionFor,
        fcmpgLe, decide_false, Bool.false_or, Bool.false_and]
      rfl

theorem continuousDraggableAnchors_hasPositionFor_equiv
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBaseHooks 30 ContinuousDraggableAnchors_hasPositionFor_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 anchor)] (.i32 0) () jh) =
      some (.i32 (if a.hasPositionFor anchor then 1 else 0)) :=
  runJvm_of_resFast_fst {} 30 ContinuousDraggableAnchors_hasPositionFor_prog _ _ rfl
    (hasPositionFor_resFast a anchor)

/-! ### `copy`, `copy$default`, and `equals` -/

theorem continuousDraggableAnchors_copy_equiv
    (a : ContinuousDraggableAnchorsModel) (newMin newMax : Float32) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    ∃ newAddr endSt,
      Jvm.runJvmRes anchorsCopyHooks 20 ContinuousDraggableAnchors_copy_prog
        (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 newMin), (2, .f32 newMax)] (.i32 0) () jh) =
        some (.heapRef newAddr, endSt) ∧
      readAnchorsFromHeap? endSt.jvmHeap newAddr = some (a.copy newMin newMax, 1) := by
  exact ⟨_, _, rfl, rfl⟩

theorem continuousDraggableAnchors_copyDefault_equiv
    (a : ContinuousDraggableAnchorsModel) (newMin newMax : Float32) (mask : UInt32) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    ∃ newAddr endSt,
      Jvm.runJvmRes anchorsBridgeHooks 30 ContinuousDraggableAnchors_copy_default_prog
        (Jvm.initJvmState
          [(0, .heapRef addr), (1, .f32 newMin), (2, .f32 newMax), (3, .i32 mask), (4, .null)]
          (.i32 0) () jh) =
        some (.heapRef newAddr, endSt) ∧
      readAnchorsFromHeap? endSt.jvmHeap newAddr = some (a.copyDefault newMin newMax mask, 1) := by
  let st0 := Jvm.initJvmState
    [(0, .heapRef 0), (1, .f32 newMin), (2, .f32 newMax), (3, .i32 mask), (4, .null)]
    (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2
  have hs1 : stepFastUntil anchorsBridgeHooks 3 30 ContinuousDraggableAnchors_copy_default_prog 0
      ContinuousDraggableAnchors_copy_default_prog st0 =
      some (27, ContinuousDraggableAnchors_copy_default_prog.drop 3,
        ⟨3, .i32 (mask &&& 1) :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
  have hCheck :
      (Jvm.runJvmResFast anchorsBridgeHooks 30 ContinuousDraggableAnchors_copy_default_prog 0
          ContinuousDraggableAnchors_copy_default_prog st0).map
        (fun p => (p.1, readAnchorsFromHeap? p.2.jvmHeap 1)) =
      some (.heapRef 1, some (a.copyDefault newMin newMax mask, 1)) := by
    rw [runJvmResFast_of_stepFastUntil anchorsBridgeHooks 3 30 _ 0 _ _ _ _ _ hs1]
    change (Jvm.runJvmResFast anchorsBridgeHooks (26 + 1) ContinuousDraggableAnchors_copy_default_prog 3
        (.ifeq 7 :: _) _).map _ = _
    rw [runJvmResFast_ifeq_step anchorsBridgeHooks rfl]
    by_cases hm1 : ((mask &&& 1) == 0) = true
    · simp only [hm1, ↓reduceIte]
      have hs2 : stepFastUntil anchorsBridgeHooks 10 26 ContinuousDraggableAnchors_copy_default_prog 7
          (ContinuousDraggableAnchors_copy_default_prog.drop 7)
          ⟨7, [], st0.locals, st0.jvmHeap, ()⟩ =
          some (23, ContinuousDraggableAnchors_copy_default_prog.drop 10,
            ⟨10, .i32 (mask &&& 2) :: [], st0.locals, st0.jvmHeap, ()⟩) := rfl
      rw [runJvmResFast_of_stepFastUntil anchorsBridgeHooks 10 26 _ 7 _ _ _ _ _ hs2]
      change (Jvm.runJvmResFast anchorsBridgeHooks (22 + 1) ContinuousDraggableAnchors_copy_default_prog 10
          (.ifeq 14 :: _) _).map _ = _
      rw [runJvmResFast_ifeq_step anchorsBridgeHooks rfl]
      by_cases hm2 : ((mask &&& 2) == 0) = true
      · simp only [hm2, ↓reduceIte, ContinuousDraggableAnchorsModel.copyDefault, bne, hm1,
          Bool.not_true, Bool.false_eq_true]
        rfl
      · have hm2F : ((mask &&& 2) == 0) = false := Bool.eq_false_iff.mpr hm2
        simp only [hm2F, Bool.false_eq_true, ↓reduceIte, ContinuousDraggableAnchorsModel.copyDefault,
          bne, hm1, Bool.not_true, Bool.not_false]
        rfl
    · have hm1F : ((mask &&& 1) == 0) = false := Bool.eq_false_iff.mpr hm1
      simp only [hm1F, Bool.false_eq_true, ↓reduceIte]
      let locs1 := Jvm.setLocal st0.locals 1 (.f32 a.minPos)
      have hs2 : stepFastUntil anchorsBridgeHooks 10 26 ContinuousDraggableAnchors_copy_default_prog 4
          (ContinuousDraggableAnchors_copy_default_prog.drop 4)
          ⟨4, [], st0.locals, st0.jvmHeap, ()⟩ =
          some (20, ContinuousDraggableAnchors_copy_default_prog.drop 10,
            ⟨10, .i32 (mask &&& 2) :: [], locs1, st0.jvmHeap, ()⟩) := rfl
      change (Jvm.runJvmResFast anchorsBridgeHooks 26 ContinuousDraggableAnchors_copy_default_prog 4
          (ContinuousDraggableAnchors_copy_default_prog.drop 4) _).map _ = _
      rw [runJvmResFast_of_stepFastUntil anchorsBridgeHooks 10 26 _ 4 _ _ _ _ _ hs2]
      change (Jvm.runJvmResFast anchorsBridgeHooks (19 + 1) ContinuousDraggableAnchors_copy_default_prog 10
          (.ifeq 14 :: _) _).map _ = _
      rw [runJvmResFast_ifeq_step anchorsBridgeHooks rfl]
      by_cases hm2 : ((mask &&& 2) == 0) = true
      · simp only [hm2, ↓reduceIte, ContinuousDraggableAnchorsModel.copyDefault, bne, hm1F,
          Bool.not_true, Bool.not_false, Bool.false_eq_true]
        rfl
      · have hm2F : ((mask &&& 2) == 0) = false := Bool.eq_false_iff.mpr hm2
        simp only [hm2F, Bool.false_eq_true, ↓reduceIte, ContinuousDraggableAnchorsModel.copyDefault,
          bne, hm1F, Bool.not_false]
        rfl
  cases hr : Jvm.runJvmResFast anchorsBridgeHooks 30 ContinuousDraggableAnchors_copy_default_prog 0
      ContinuousDraggableAnchors_copy_default_prog st0 with
  | none => simp [hr] at hCheck
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hCheck
      rcases hCheck with ⟨rfl, hread⟩
      exact ⟨1, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hread⟩

theorem continuousDraggableAnchors_equals_equiv
    (a b : ContinuousDraggableAnchorsModel) :
    let (addrA, jh1) := mkAnchorsHeap a.minPos a.maxPos
    let (addrB, jh2) := jh1.alloc (.instance anchorsClassName
      [("minAnchoredDraggablePosition", .f32 b.minPos),
       ("maxAnchoredDraggablePosition", .f32 b.maxPos),
       ("size", .i32 1)])
    Jvm.runJvm anchorsBaseHooks 40 ContinuousDraggableAnchors_equals_prog
      (Jvm.initJvmState [(0, .heapRef addrA), (1, .heapRef addrA)] (.i32 0) () jh1) =
      some (.i32 1) ∧
    Jvm.runJvm anchorsBaseHooks 40 ContinuousDraggableAnchors_equals_prog
      (Jvm.initJvmState [(0, .heapRef addrA), (1, .null)] (.i32 0) () jh1) =
      some (.i32 0) ∧
    Jvm.runJvm anchorsBaseHooks 40 ContinuousDraggableAnchors_equals_prog
      (Jvm.initJvmState [(0, .heapRef addrA), (1, .heapRef addrB)] (.i32 0) () jh2) =
      some (.i32 (if a.equals b then 1 else 0)) := by
  refine ⟨rfl, rfl, ?_⟩
  apply runJvm_of_resFast_fst {} 40 ContinuousDraggableAnchors_equals_prog _ _ rfl
  let jh1 := (mkAnchorsHeap a.minPos a.maxPos).2
  let jh2 := (jh1.alloc (.instance anchorsClassName
      [("minAnchoredDraggablePosition", .f32 b.minPos),
       ("maxAnchoredDraggablePosition", .f32 b.maxPos),
       ("size", .i32 1)])).2
  let st0 := Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) () jh2
  let locs2 := Jvm.setLocal st0.locals 2 (.heapRef 1)
  change (Jvm.runJvmResFast anchorsBaseHooks 40 ContinuousDraggableAnchors_equals_prog 0
      ContinuousDraggableAnchors_equals_prog st0).map Prod.fst = _
  have hs1 : stepFastUntil anchorsBaseHooks 17 40 ContinuousDraggableAnchors_equals_prog 0
      ContinuousDraggableAnchors_equals_prog st0 =
      some (27, ContinuousDraggableAnchors_equals_prog.drop 17,
        ⟨17, .f32 b.minPos :: .f32 a.minPos :: [], locs2, jh2, ()⟩) := rfl
  rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 17 40 _ 0 _ _ _ _ _ hs1]
  change (Jvm.runJvmResFast anchorsBaseHooks (26 + 1) ContinuousDraggableAnchors_equals_prog 17
    (.invokestatic "java/lang/Float" "compare" "(FF)I" :: _) _).map Prod.fst = _
  rw [runJvmResFast_floatCompare_step]
  change (Jvm.runJvmResFast anchorsBaseHooks (25 + 1) ContinuousDraggableAnchors_equals_prog 18
    (.ifeq 21 :: _) _).map Prod.fst = _
  rw [runJvmResFast_ifeq_step anchorsBaseHooks rfl]
  by_cases hc1 : (floatCompare a.minPos b.minPos == 0) = true
  · simp only [hc1, ↓reduceIte]
    have hs2 : stepFastUntil anchorsBaseHooks 25 25 ContinuousDraggableAnchors_equals_prog 21
        (ContinuousDraggableAnchors_equals_prog.drop 21)
        ⟨21, [], locs2, jh2, ()⟩ =
        some (21, ContinuousDraggableAnchors_equals_prog.drop 25,
          ⟨25, .f32 b.maxPos :: .f32 a.maxPos :: [], locs2, jh2, ()⟩) := rfl
    rw [runJvmResFast_of_stepFastUntil anchorsBaseHooks 25 25 _ 21 _ _ _ _ _ hs2]
    change (Jvm.runJvmResFast anchorsBaseHooks (20 + 1) ContinuousDraggableAnchors_equals_prog 25
      (.invokestatic "java/lang/Float" "compare" "(FF)I" :: _) _).map Prod.fst = _
    rw [runJvmResFast_floatCompare_step]
    change (Jvm.runJvmResFast anchorsBaseHooks (19 + 1) ContinuousDraggableAnchors_equals_prog 26
      (.ifeq 29 :: _) _).map Prod.fst = _
    rw [runJvmResFast_ifeq_step anchorsBaseHooks rfl]
    by_cases hc2 : (floatCompare a.maxPos b.maxPos == 0) = true
    · simp only [hc2, ↓reduceIte, ContinuousDraggableAnchorsModel.equals, hc1, Bool.and_self]; rfl
    · have hc2F : (floatCompare a.maxPos b.maxPos == 0) = false := Bool.eq_false_iff.mpr hc2
      simp only [hc2F, Bool.false_eq_true, ↓reduceIte, ContinuousDraggableAnchorsModel.equals,
        hc1, Bool.and_false]
      rfl
  · have hc1F : (floatCompare a.minPos b.minPos == 0) = false := Bool.eq_false_iff.mpr hc1
    simp only [hc1F, Bool.false_eq_true, ↓reduceIte, ContinuousDraggableAnchorsModel.equals, Bool.false_and]
    rfl

/-! ### Generic Interface Bridge Methods (`closestAnchor_2`, `closestAnchor_3`, `anchorAt_1`, `positionOf_1`, `hasPositionFor_1`) -/

private theorem bridge_closestAnchor_2_equiv
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hRange : decide (a.minPos > a.maxPos) = false) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_closestAnchor_2_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos)] (.i32 0) () jh) =
      some (.ext (.boxedFloat (a.closestAnchor pos))) := by
  apply runJvm_of_resFast_fst _ 20 ContinuousDraggableAnchors_closestAnchor_2_prog _ _ rfl
  have hf := closestAnchor_resFast a pos (of_decide_eq_false hRange)
  let stC := Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2
  change (Jvm.runJvmResFast anchorsBridgeHooks 20 ContinuousDraggableAnchors_closestAnchor_2_prog 0
      ContinuousDraggableAnchors_closestAnchor_2_prog stC).map Prod.fst = _
  have hs1 : stepFastUntil anchorsBridgeHooks 2 20 ContinuousDraggableAnchors_closestAnchor_2_prog 0
      ContinuousDraggableAnchors_closestAnchor_2_prog stC =
      some (18, ContinuousDraggableAnchors_closestAnchor_2_prog.drop 2,
        ⟨2, .f32 pos :: .heapRef 0 :: [], stC.locals, stC.jvmHeap, ()⟩) := rfl
  rw [runJvmResFast_of_stepFastUntil anchorsBridgeHooks 2 20 _ 0 _ _ _ _ _ hs1]
  cases hr : Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
      ContinuousDraggableAnchors_closestAnchor_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2) with
  | none => rw [hr] at hf; simp at hf
  | some p =>
    cases p with
    | mk r s =>
      rw [hr] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have hstep : Jvm.stepInstr anchorsBridgeHooks
          (.invokevirtual anchorsClassName "closestAnchor" "(F)Ljava/lang/Float;")
          ⟨2, .f32 pos :: .heapRef 0 :: [], stC.locals, stC.jvmHeap, ()⟩ =
          Sum.inl (some (⟨3, r :: [], stC.locals, s.jvmHeap, ()⟩ : AnchorsState)) := by
        change (match (match Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
            ContinuousDraggableAnchors_closestAnchor_prog
            (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2) with
          | some (ret, endSt) => some (ret, endSt.jvmHeap)
          | none => none) with
          | some (ret, jh') => Sum.inl (some (⟨3, ret :: [], stC.locals, jh', ()⟩ : AnchorsState))
          | none => Sum.inr none) = _
        rw [hr]
      change (Jvm.runJvmResFast anchorsBridgeHooks (17 + 1) ContinuousDraggableAnchors_closestAnchor_2_prog 2
        (.invokevirtual anchorsClassName "closestAnchor" "(F)Ljava/lang/Float;" :: _) _).map Prod.fst = _
      rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := anchorsBridgeHooks) rfl (fun h => by cases h.1) hstep rfl, hf]
      rfl

private theorem bridge_closestAnchor_3_equiv
    (a : ContinuousDraggableAnchorsModel) (pos : Float32) (searchUpwards : Bool)
    (hRange : decide (a.minPos > a.maxPos) = false) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_closestAnchor_3_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
        (.i32 0) () jh) =
      some (optBoxedFloat (a.closestAnchorDirectional pos searchUpwards)) := by
  apply runJvm_of_resFast_fst _ 20 ContinuousDraggableAnchors_closestAnchor_3_prog _ _ rfl
  have hf := closestAnchorDirectional_resFast a pos searchUpwards (of_decide_eq_false hRange)
  let stC := Jvm.initJvmState
    [(0, .heapRef 0), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
    (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2
  change (Jvm.runJvmResFast anchorsBridgeHooks 20 ContinuousDraggableAnchors_closestAnchor_3_prog 0
      ContinuousDraggableAnchors_closestAnchor_3_prog stC).map Prod.fst = _
  have hs1 : stepFastUntil anchorsBridgeHooks 3 20 ContinuousDraggableAnchors_closestAnchor_3_prog 0
      ContinuousDraggableAnchors_closestAnchor_3_prog stC =
      some (17, ContinuousDraggableAnchors_closestAnchor_3_prog.drop 3,
        ⟨3, .i32 (if searchUpwards then 1 else 0) :: .f32 pos :: .heapRef 0 :: [], stC.locals, stC.jvmHeap, ()⟩) := rfl
  rw [runJvmResFast_of_stepFastUntil anchorsBridgeHooks 3 20 _ 0 _ _ _ _ _ hs1]
  cases hr : Jvm.runJvmResFast anchorsBaseHooks 60 ContinuousDraggableAnchors_closestAnchor_1_prog 0
      ContinuousDraggableAnchors_closestAnchor_1_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
        (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2) with
  | none => rw [hr] at hf; simp at hf
  | some p =>
    cases p with
    | mk r s =>
      rw [hr] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have hstep : Jvm.stepInstr anchorsBridgeHooks
          (.invokevirtual anchorsClassName "closestAnchor" "(FZ)Ljava/lang/Float;")
          ⟨3, .i32 (if searchUpwards then 1 else 0) :: .f32 pos :: .heapRef 0 :: [], stC.locals, stC.jvmHeap, ()⟩ =
          Sum.inl (some (⟨4, r :: [], stC.locals, s.jvmHeap, ()⟩ : AnchorsState)) := by
        change (match (match Jvm.runJvmResFast anchorsBaseHooks 60 ContinuousDraggableAnchors_closestAnchor_1_prog 0
            ContinuousDraggableAnchors_closestAnchor_1_prog
            (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
              (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2) with
          | some (ret, endSt) => some (ret, endSt.jvmHeap)
          | none => none) with
          | some (ret, jh') => Sum.inl (some (⟨4, ret :: [], stC.locals, jh', ()⟩ : AnchorsState))
          | none => Sum.inr none) = _
        rw [hr]
      change (Jvm.runJvmResFast anchorsBridgeHooks (16 + 1) ContinuousDraggableAnchors_closestAnchor_3_prog 3
        (.invokevirtual anchorsClassName "closestAnchor" "(FZ)Ljava/lang/Float;" :: _) _).map Prod.fst = _
      rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := anchorsBridgeHooks) rfl (fun h => by cases h.1) hstep rfl, hf]
      rfl

private theorem bridge_hasPositionFor_1_equiv
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_hasPositionFor_1_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .ext (.boxedFloat anchor))] (.i32 0) () jh) =
      some (.i32 (if a.hasPositionFor anchor then 1 else 0)) := by
  apply runJvm_of_resFast_fst _ 20 ContinuousDraggableAnchors_hasPositionFor_1_prog _ _ rfl
  have hf := hasPositionFor_resFast a anchor
  let stB := Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.boxedFloat anchor))] (.i32 0) ()
    (mkAnchorsHeap a.minPos a.maxPos).2
  change (Jvm.runJvmResFast anchorsBridgeHooks 20 ContinuousDraggableAnchors_hasPositionFor_1_prog 0
      ContinuousDraggableAnchors_hasPositionFor_1_prog stB).map Prod.fst = _
  have hs1 : stepFastUntil anchorsBridgeHooks 4 20 ContinuousDraggableAnchors_hasPositionFor_1_prog 0
      ContinuousDraggableAnchors_hasPositionFor_1_prog stB =
      some (16, ContinuousDraggableAnchors_hasPositionFor_1_prog.drop 4,
        ⟨4, .f32 anchor :: .heapRef 0 :: [], stB.locals, stB.jvmHeap, ()⟩) := rfl
  rw [runJvmResFast_of_stepFastUntil anchorsBridgeHooks 4 20 _ 0 _ _ _ _ _ hs1]
  cases hr : Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_hasPositionFor_prog 0
      ContinuousDraggableAnchors_hasPositionFor_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 anchor)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2) with
  | none => rw [hr] at hf; simp at hf
  | some p =>
    cases p with
    | mk r s =>
      rw [hr] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have hstep : Jvm.stepInstr anchorsBridgeHooks
          (.invokevirtual anchorsClassName "hasPositionFor" "(F)Z")
          ⟨4, .f32 anchor :: .heapRef 0 :: [], stB.locals, stB.jvmHeap, ()⟩ =
          Sum.inl (some (⟨5, r :: [], stB.locals, s.jvmHeap, ()⟩ : AnchorsState)) := by
        change (match (match Jvm.runJvmResFast anchorsBaseHooks 30 ContinuousDraggableAnchors_hasPositionFor_prog 0
            ContinuousDraggableAnchors_hasPositionFor_prog
            (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 anchor)] (.i32 0) () (mkAnchorsHeap a.minPos a.maxPos).2) with
          | some (ret, endSt) => some (ret, endSt.jvmHeap)
          | none => none) with
          | some (ret, jh') => Sum.inl (some (⟨5, ret :: [], stB.locals, jh', ()⟩ : AnchorsState))
          | none => Sum.inr none) = _
        rw [hr]
      change (Jvm.runJvmResFast anchorsBridgeHooks (15 + 1) ContinuousDraggableAnchors_hasPositionFor_1_prog 4
        (.invokevirtual anchorsClassName "hasPositionFor" "(F)Z" :: _) _).map Prod.fst = _
      rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := anchorsBridgeHooks) rfl (fun h => by cases h.1) hstep rfl, hf]
      rfl

theorem continuousDraggableAnchors_bridges_equiv
    (a : ContinuousDraggableAnchorsModel) (pos anchor : Float32)
    (searchUpwards : Bool) (idx : UInt32)
    (hRange : decide (a.minPos > a.maxPos) = false) :
    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_closestAnchor_2_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos)] (.i32 0) () jh) =
      some (.ext (.boxedFloat (a.closestAnchor pos))) ∧
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_closestAnchor_3_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
        (.i32 0) () jh) =
      some (optBoxedFloat (a.closestAnchorDirectional pos searchUpwards)) ∧
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_anchorAt_1_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .i32 idx)] (.i32 0) () jh) =
      some (optBoxedFloat (a.anchorAt idx)) ∧
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_positionOf_1_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .ext (.boxedFloat anchor))] (.i32 0) () jh) =
      some (.f32 (a.positionOf anchor)) ∧
    Jvm.runJvm anchorsBridgeHooks 20 ContinuousDraggableAnchors_hasPositionFor_1_prog
      (Jvm.initJvmState [(0, .heapRef addr), (1, .ext (.boxedFloat anchor))] (.i32 0) () jh) =
      some (.i32 (if a.hasPositionFor anchor then 1 else 0)) :=
  ⟨bridge_closestAnchor_2_equiv a pos hRange,
   bridge_closestAnchor_3_equiv a pos searchUpwards hRange,
   runJvm_of_resFast_fst _ 20 ContinuousDraggableAnchors_anchorAt_1_prog _ _ rfl rfl,
   runJvm_of_resFast_fst _ 20 ContinuousDraggableAnchors_positionOf_1_prog _ _ rfl rfl,
   bridge_hasPositionFor_1_equiv a anchor⟩

end UiMobile.KotlinJvmVerification
