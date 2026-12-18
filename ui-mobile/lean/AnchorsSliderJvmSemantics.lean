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
import ComposeJvmSemantics
import models.SliderAndAnchorsModel

namespace UiMobile.AnchorsSliderJvmSemantics
open ComposeJvm
open UiMobile.SliderAndAnchorsModel

/-! ### Generic Bounded Prefix Stepper for Fast Symbolic `runJvmResFast` Proofs -/

/-- Execute `Jvm.runJvmResFast` instructions from `pc` until `pc == stopPc`, returning the remaining fuel,
    instruction suffix, and state without unfolding past `stopPc`. -/
def stepFastUntil {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    Nat → List Jvm.JvmInstr → Nat → List Jvm.JvmInstr → Jvm.JvmState Ext Heap →
    Option (Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, instrs, st =>
    if pc == stopPc then some (fuel + 1, instrs, st)
    else match instrs with
    | [] => none
    | .goto target :: _ =>
      stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target }
    | .ifeq target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | some false => stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .ifne target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | .iflt target :: rest =>
      match st.stack with
      | v :: srest =>
        match v.asI32? with
        | some vi =>
          if vi.toBitVec.slt 0#32 then
            stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .ifgt target :: rest =>
      match st.stack with
      | v :: srest =>
        match v.asI32? with
        | some vi =>
          if (0#32).slt vi.toBitVec then
            stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .ifle target :: rest =>
      match st.stack with
      | v :: srest =>
        match v.asI32? with
        | some vi =>
          if vi.toBitVec.sle 0#32 then
            stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .if_icmpeq target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va == vb then stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_icmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va != vb then stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .ifnull target :: rest =>
      match st.stack with
      | v :: srest =>
        if v.isNull then stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
      | _ => none
    | .if_acmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | instr :: rest =>
      if Jvm.isBranchInstr instr then none
      else match instr with
      | .i2l => none
      | _ =>
        match Jvm.stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc == pc + 1 then stepFastUntil hooks stopPc fuel prog (pc + 1) rest st'
          else none
        | _ => none

theorem runJvmResFast_of_stepFastUntil {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    ∀ (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
      (st : Jvm.JvmState Ext Heap)
      (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : Jvm.JvmState Ext Heap),
      stepFastUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc instrs' st'
  | 0, _, _, _, _, _, _, _, h => by simp [stepFastUntil] at h
  | fuel + 1, prog, pc, instrs, st, rem, instrs', st', h => by
    unfold stepFastUntil at h
    split at h
    · rename_i heq
      have hpc : pc = stopPc := by simpa using heq
      injection h with h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      subst hpc
      rfl
    · split at h
      · simp at h
      · rename_i target _
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target)
          { st with pc := target } rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hv : v.asI32? with
          | none => simp [hv] at h
          | some vi =>
            simp only [hv] at h ⊢
            split at h
            · rename_i hc; simp only [hc, ↓reduceIte]
              exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            · rename_i hc; simp only [hc]
              exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hv : v.asI32? with
          | none => simp [hv] at h
          | some vi =>
            simp only [hv] at h ⊢
            split at h
            · rename_i hc; simp only [hc, ↓reduceIte]
              exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            · rename_i hc; simp only [hc]
              exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hv : v.asI32? with
          | none => simp [hv] at h
          | some vi =>
            simp only [hv] at h ⊢
            split at h
            · rename_i hc; simp only [hc, ↓reduceIte]
              exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            · rename_i hc; simp only [hc]
              exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i heq; simp only [heq, ↓reduceIte]
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
                · rename_i hne; simp only [hne]
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                by_cases hcmp : (va == vb) = true
                · simp only [bne, hcmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
                · have hcmpF : (va == vb) = false := Bool.eq_false_iff.mpr hcmp
                  simp only [bne, hcmpF, Bool.not_false, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          split at h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases hr : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
            | none => simp [hr] at h
            | some eq =>
              simp only [hr] at h ⊢
              cases eq with
              | true => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
              | false => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i instr rest _ _ _ _ _ _ _ _ _ _
        split at h
        · simp at h
        · rename_i hnb
          have hbr : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hnb
          split at h
          · simp at h
          · rename_i hni2l
            cases hs : Jvm.stepInstr hooks instr { st with pc := pc } with
            | inr _ => simp [hs] at h
            | inl o =>
              cases o with
              | none => simp [hs] at h
              | some st1 =>
                simp only [hs] at h
                split at h
                · rename_i hpc1
                  have hpc1' : st1.pc = pc + 1 := by simpa using hpc1
                  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) hbr (fun h2 => hni2l h2.1) hs hpc1']
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest st1 rem instrs' st' h
                · simp at h

/-! ### `ContinuousDraggableAnchors` JVM Hooks -/

def anchorsClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors"

/-- Minimal extension type for `ContinuousDraggableAnchors` JVM execution (boxed `java.lang.Float`). -/
inductive AnchorsExt where
  | boxedFloat (v : Float32)
  deriving DecidableEq, Repr, Inhabited

abbrev AnchorsVal := Jvm.JvmVal AnchorsExt
abbrev AnchorsState := Jvm.JvmState AnchorsExt Unit

/-- Allocate a fully initialized `ContinuousDraggableAnchors` instance on an empty JVM heap. -/
def mkAnchorsHeap (minPos maxPos : Float32) : Nat × Jvm.JvmHeap AnchorsExt :=
  let h0 : Jvm.JvmHeap AnchorsExt := {}
  h0.alloc (.instance anchorsClassName
    [("minAnchoredDraggablePosition", .f32 minPos),
     ("maxAnchoredDraggablePosition", .f32 maxPos),
     ("size", .i32 1)])

/-- Allocate an uninitialized `ContinuousDraggableAnchors` instance (zeroed fields before `<init>`). -/
def mkUninitAnchorsHeap : Nat × Jvm.JvmHeap AnchorsExt :=
  let h0 : Jvm.JvmHeap AnchorsExt := {}
  h0.alloc (.instance anchorsClassName
    [("minAnchoredDraggablePosition", .f32 (Float32.ofBits 0)),
     ("maxAnchoredDraggablePosition", .f32 (Float32.ofBits 0)),
     ("size", .i32 0)])

/-- Extract a `ContinuousDraggableAnchorsModel` from a heap instance at `addr`, checking `size == 1`. -/
def readAnchorsFromHeap? (jh : Jvm.JvmHeap AnchorsExt) (addr : Nat) :
    Option (ContinuousDraggableAnchorsModel × UInt32) :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == anchorsClassName then
      match (fields.find? (fun p => p.1 == "minAnchoredDraggablePosition")).map Prod.snd,
            (fields.find? (fun p => p.1 == "maxAnchoredDraggablePosition")).map Prod.snd,
            (fields.find? (fun p => p.1 == "size")).map Prod.snd with
      | some (.f32 mn), some (.f32 mx), some (.i32 sz) => some (⟨mn, mx⟩, sz)
      | _, _, _ => none
    else none
  | _ => none

/-- Callbacks for cross-method dispatch within `ContinuousDraggableAnchors` (delegating to lifted `*_prog`s). -/
structure AnchorsDispatch where
  runInit : Nat → Float32 → Float32 → Jvm.JvmHeap AnchorsExt → Option (Jvm.JvmHeap AnchorsExt) :=
    fun _ _ _ _ => none
  runCopy : AnchorsVal → Float32 → Float32 → Jvm.JvmHeap AnchorsExt →
    Option (AnchorsVal × Jvm.JvmHeap AnchorsExt) := fun _ _ _ _ => none
  runClosest1 : AnchorsVal → Float32 → Jvm.JvmHeap AnchorsExt →
    Option (AnchorsVal × Jvm.JvmHeap AnchorsExt) := fun _ _ _ => none
  runClosest2 : AnchorsVal → Float32 → UInt32 → Jvm.JvmHeap AnchorsExt →
    Option (AnchorsVal × Jvm.JvmHeap AnchorsExt) := fun _ _ _ _ => none
  runAnchorAt : AnchorsVal → UInt32 → Jvm.JvmHeap AnchorsExt →
    Option (AnchorsVal × Jvm.JvmHeap AnchorsExt) := fun _ _ _ => none
  runPositionOf : AnchorsVal → Float32 → Jvm.JvmHeap AnchorsExt →
    Option (AnchorsVal × Jvm.JvmHeap AnchorsExt) := fun _ _ _ => none
  runHasPositionFor : AnchorsVal → Float32 → Jvm.JvmHeap AnchorsExt →
    Option (AnchorsVal × Jvm.JvmHeap AnchorsExt) := fun _ _ _ => none

/-- Fail-closed `JvmHooks` for `ContinuousDraggableAnchors`. -/
def mkAnchorsHooks (disp : AnchorsDispatch := {}) : Jvm.JvmHooks AnchorsExt Unit :=
  { checkInstanceOf := fun cls v =>
      match v with
      | .ext (.boxedFloat _) =>
        cls == "java/lang/Float" || cls == "java/lang/Number" ||
        cls == "java/lang/Comparable" || cls == "java/lang/Object"
      | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
    checkCast := fun cls v =>
      match v with
      | .null => some .null
      | .ext (.boxedFloat x) =>
        if cls == "java/lang/Float" || cls == "java/lang/Number" ||
           cls == "java/lang/Comparable" || cls == "java/lang/Object" then
          some (.ext (.boxedFloat x))
        else none
      | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
    formatConcatArgExt := fun _ _ v =>
      match v with
      | .f32 x => some (formatFloatBits x)
      | _ => none
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "<init>", "()V", recv :: rest =>
        if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | c, "<init>", "(FF)V", .f32 maxPos :: .f32 minPos :: .allocRef c1 :: .allocRef c2 :: rest =>
        if c == anchorsClassName && c1 == anchorsClassName && c2 == anchorsClassName then
          let (addr, h1) := st.jvmHeap.alloc (.instance anchorsClassName
            [("minAnchoredDraggablePosition", .f32 (Float32.ofBits 0)),
             ("maxAnchoredDraggablePosition", .f32 (Float32.ofBits 0)),
             ("size", .i32 0)])
          match disp.runInit addr minPos maxPos h1 with
          | some h2 => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h2 })
          | none => .inr none
        else .inr none
      | _, _, _, _ => .inr none
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/ranges/RangesKt", "coerceIn", "(FFF)F", .f32 hi :: .f32 lo :: .f32 v :: rest =>
        if lo > hi then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := .f32 (coerceInFloat32 v lo hi) :: rest })
      | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", .f32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat v) :: rest })
      | "java/lang/Float", "hashCode", "(F)I", .f32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (floatHashCode v) :: rest })
      | "java/lang/Float", "compare", "(FF)I", .f32 b :: .f32 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (floatCompare a b) :: rest })
      | _, _, _, _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Number", "floatValue", "()F", .ext (.boxedFloat v) :: rest
      | "java/lang/Float", "floatValue", "()F", .ext (.boxedFloat v) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
      | c, "copy",
          "(FF)Lcom/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors;",
          .f32 maxPos :: .f32 minPos :: recv :: rest =>
        if c == anchorsClassName then
          match disp.runCopy recv minPos maxPos st.jvmHeap with
          | some (ret, jh') => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | c, "closestAnchor", "(F)Ljava/lang/Float;", .f32 pos :: recv :: rest =>
        if c == anchorsClassName then
          match disp.runClosest1 recv pos st.jvmHeap with
          | some (ret, jh') => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | c, "closestAnchor", "(FZ)Ljava/lang/Float;", .i32 up :: .f32 pos :: recv :: rest =>
        if c == anchorsClassName then
          match disp.runClosest2 recv pos up st.jvmHeap with
          | some (ret, jh') => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | c, "anchorAt", "(I)Ljava/lang/Float;", .i32 idx :: recv :: rest =>
        if c == anchorsClassName then
          match disp.runAnchorAt recv idx st.jvmHeap with
          | some (ret, jh') => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | c, "positionOf", "(F)F", .f32 anchor :: recv :: rest =>
        if c == anchorsClassName then
          match disp.runPositionOf recv anchor st.jvmHeap with
          | some (ret, jh') => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | c, "hasPositionFor", "(F)Z", .f32 anchor :: recv :: rest =>
        if c == anchorsClassName then
          match disp.runHasPositionFor recv anchor st.jvmHeap with
          | some (ret, jh') => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | _, _, _, _ => .inr none }

/-! ### `LabeledSlider` JVM Hooks -/

/-- Domain extension for `LabeledSliderKt`, `IdentitySliderBijection$1`, and `ComposableSingletons$LabeledSliderKt`. -/
inductive LabeledSliderUserExt where
  | boxedFloat (v : Float32)
  | closedFloatRange (rStart rEnd : Float32)
  | sliderColors (tag : String)
  | sliderDefaultsSingleton
  | floatCompanion
  | identityBijection
  | composableSingletonsInstance
  | semanticsReceiver
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking `setProgress` semantics registration and `onValueChange` callbacks. -/
structure LabeledSliderUserHeap where
  setProgressLabel : Option String := none
  setProgressAction : Option String := none
  setProgressActionCapId : Option Nat := none
  onValueChangeCalls : List Float32 := []
  deriving DecidableEq, Repr, Inhabited

abbrev LabeledSliderExt := ComposeExt LabeledSliderUserExt
abbrev LabeledSliderHeap := ComposeHeap LabeledSliderUserExt LabeledSliderUserHeap
abbrev LabeledSliderVal := Jvm.JvmVal LabeledSliderExt

/-- Callbacks for cross-method dispatch within `LabeledSliderKt` and its companion classes. -/
structure LabeledSliderDispatch where
  runGetIdentityBijection : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runToSliderVal : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runToValueVal : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runToSliderRange : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runStepsToTickFractions : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runGenericLabeledSlider : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun args jh hp => some (none, jh, recordRecompose hp args)
  runIdValueToSlider : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runIdSliderToValue : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runIdValueToSliderBridge : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runIdSliderToValueBridge : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runGetLambda425 : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  runGetLambda199 : List LabeledSliderVal → Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Option LabeledSliderVal × Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun _ _ _ => none
  invokeComposable : String → List LabeledSliderVal → List LabeledSliderVal →
    Jvm.JvmHeap LabeledSliderExt → LabeledSliderHeap →
    Option (Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
    fun target _ _ jh hp =>
      if target.isEmpty then none
      else some (jh, emitNode hp (.text target []))

/-- Allocate a `java/util/List` backed by an `objArray` of boxed `Float32` values on `jh`. -/
def allocBoxedFloatList (jh : Jvm.JvmHeap LabeledSliderExt) (xs : List Float32) :
    Nat × Jvm.JvmHeap LabeledSliderExt :=
  let elems : Array LabeledSliderVal := (xs.map fun f => .ext (.user (.boxedFloat f))).toArray
  let (arrAddr, h1) := jh.alloc (.objArray "java/lang/Object" elems)
  h1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])

/-- Read a `java/util/List` or `java/util/ArrayList` of boxed `Float32` values from `jh`. -/
def readBoxedFloatList? (jh : Jvm.JvmHeap LabeledSliderExt) (addr : Nat) : Option (List Float32) :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == "java/util/List" || cls == "java/util/ArrayList" then
      match (fields.find? (fun p => p.1 == "arr")).map Prod.snd with
      | some (.heapRef arrAddr) =>
        match jh.get? arrAddr with
        | some (.objArray _ elems) =>
          elems.toList.mapM fun
            | .ext (.user (.boxedFloat f)) => some f
            | _ => none
        | _ => none
      | _ => none
    else none
  | _ => none

def genericLabeledSliderDesc : String :=
  "(Ljava/lang/String;Ljava/lang/Comparable;Lkotlin/jvm/functions/Function1;Lkotlin/ranges/ClosedRange;" ++
  "Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Landroidx/compose/ui/Modifier;ZI" ++
  "Lkotlin/jvm/functions/Function0;Landroidx/compose/foundation/interaction/MutableInteractionSource;" ++
  "Landroidx/compose/material3/SliderColors;Lkotlin/jvm/functions/Function2;" ++
  "Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V"

/-- Fail-closed Compose JVM hooks for `LabeledSliderKt`, `IdentitySliderBijection$1`, and
    `ComposableSingletons$LabeledSliderKt`. -/
def mkLabeledSliderHooks
    (descArity : String → String → String → Option Nat)
    (disp : LabeledSliderDispatch := {}) :
    Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  let base : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap := mkComposeHooks
    (descArity := descArity)
    (userEqualsModeled := fun
      | .boxedFloat v => !v.isNaN && v.toBits != 0x80000000
      | .closedFloatRange s e =>
        !s.isNaN && !e.isNaN && s.toBits != 0x80000000 && e.toBits != 0x80000000 && s ≤ e
      | .sliderColors _ | .identityBijection | .composableSingletonsInstance => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .sliderDefaultsSingleton, .sliderDefaultsSingleton
      | .floatCompanion, .floatCompanion
      | .composableSingletonsInstance, .composableSingletonsInstance
      | .identityBijection, .identityBijection => some true
      | _, _ => none)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .boxedFloat _, "java/lang/Float"
      | .boxedFloat _, "java/lang/Number"
      | .boxedFloat _, "java/lang/Comparable"
      | .closedFloatRange _ _, "kotlin/ranges/ClosedFloatingPointRange"
      | .closedFloatRange _ _, "kotlin/ranges/ClosedRange"
      | .identityBijection, "com/alexvanyo/composelife/ui/mobile/component/SliderBijection"
      | .identityBijection, "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt$IdentitySliderBijection$1"
      | .sliderColors _, "androidx/compose/material3/SliderColors"
      | .composableSingletonsInstance, "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt"
      | .semanticsReceiver, "androidx/compose/ui/semantics/SemanticsPropertyReceiver" =>
        some (.ext (.user u))
      | _, _ => none)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "androidx/compose/material3/SliderDefaults", "INSTANCE" =>
        some (.ext (.user .sliderDefaultsSingleton))
      | "kotlin/jvm/internal/FloatCompanionObject", "INSTANCE" =>
        some (.ext (.user .floatCompanion))
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt", "INSTANCE" =>
        some (.ext (.user .composableSingletonsInstance))
      | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt", "<init>",
          [.allocRef "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt"] =>
        some (some (.ext (.user .composableSingletonsInstance)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt$IdentitySliderBijection$1", "<init>",
          [.allocRef "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt$IdentitySliderBijection$1"] =>
        some (some (.ext (.user .identityBijection)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "androidx/compose/foundation/layout/Arrangement", "getTop", _, [.ext (.arrangement "INSTANCE")] =>
        some (some (.ext (.arrangement "Top")), st.jvmHeap, st.heap)
      | "androidx/compose/ui/Alignment$Companion", "getStart", _, [.ext (.alignment "Companion")] =>
        some (some (.ext (.alignment "Start")), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SliderDefaults", "colors", _,
          [.ext (.user .sliderDefaultsSingleton), .ext .composer, _] =>
        some (some (.ext (.user (.sliderColors "default"))), st.jvmHeap, st.heap)
      | "java/lang/Number", "floatValue", "()F", [.ext (.user (.boxedFloat v))]
      | "java/lang/Float", "floatValue", "()F", [.ext (.user (.boxedFloat v))] =>
        some (some (.f32 v), st.jvmHeap, st.heap)
      | "java/util/ArrayList", "add", "(Ljava/lang/Object;)Z", [.heapRef listAddr, elem] =>
        match st.jvmHeap.get? listAddr with
        | some (.instance "java/util/ArrayList" fields) =>
          match (fields.find? (fun p => p.1 == "arr")).map Prod.snd with
          | some (.heapRef arrAddr) =>
            match st.jvmHeap.get? arrAddr with
            | some (.objArray arrCls elems) =>
              if arrCls == "java/lang/Object" && elem.isRef then
                let jh' := st.jvmHeap.set arrAddr (.objArray arrCls (elems.push elem))
                some (some (.i32 1), jh', st.heap)
              else none
            | _ => none
          | _ => none
        | _ => none
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt$IdentitySliderBijection$1",
          "valueToSlider", "(F)F", _ =>
        disp.runIdValueToSlider args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt$IdentitySliderBijection$1",
          "sliderToValue", "(F)Ljava/lang/Float;", _ =>
        disp.runIdSliderToValue args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt",
          "getLambda$-425768715$ComposeLife_ui_mobile", _, _ =>
        disp.runGetLambda425 args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt",
          "getLambda$1992538633$ComposeLife_ui_mobile", _, _ =>
        disp.runGetLambda199 args st.jvmHeap st.heap
      | _, _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/ranges/ClosedRange", "getStart", [.ext (.user (.closedFloatRange s _))]
      | "kotlin/ranges/ClosedFloatingPointRange", "getStart", [.ext (.user (.closedFloatRange s _))] =>
        some (some (.ext (.user (.boxedFloat s))), st.jvmHeap, st.heap)
      | "kotlin/ranges/ClosedRange", "getEndInclusive", [.ext (.user (.closedFloatRange _ e))]
      | "kotlin/ranges/ClosedFloatingPointRange", "getEndInclusive", [.ext (.user (.closedFloatRange _ e))] =>
        some (some (.ext (.user (.boxedFloat e))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/SliderBijection", "valueToSlider", _ =>
        disp.runIdValueToSliderBridge args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/SliderBijection", "sliderToValue", _ =>
        disp.runIdSliderToValueBridge args st.jvmHeap st.heap
      | "kotlin/jvm/functions/Function1", "invoke",
          [.ext (.lambda "onValueChange" _ 1), .ext (.user (.boxedFloat v))] =>
        let hp' := { st.heap with user := { st.heap.user with onValueChangeCalls := st.heap.user.onValueChangeCalls ++ [v] } }
        some (some (.ext .unitObj), st.jvmHeap, hp')
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method desc args =>
      match cls, method, desc, args with
      | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", [.f32 v] =>
        some (some (.ext (.user (.boxedFloat v))), st.jvmHeap, st.heap)
      | "java/lang/Float", "compare", "(FF)I", [.f32 a, .f32 b] =>
        some (some (.i32 (floatCompare a b)), st.jvmHeap, st.heap)
      | "java/lang/Math", "abs", "(F)F", [.f32 x] =>
        some (some (.f32 (absFloat32 x)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/util/MathHelpersKt", "lerp", "(FFF)F", [.f32 s, .f32 e, .f32 f] =>
        some (some (.f32 (lerpFloat32 s e f)), st.jvmHeap, st.heap)
      | "kotlin/ranges/RangesKt", "coerceIn", "(FFF)F", [.f32 v, .f32 lo, .f32 hi] =>
        if lo > hi then none
        else some (some (.f32 (coerceInFloat32 v lo hi)), st.jvmHeap, st.heap)
      | "kotlin/ranges/RangesKt", "rangeTo", "(FF)Lkotlin/ranges/ClosedFloatingPointRange;", [.f32 lo, .f32 hi] =>
        some (some (.ext (.user (.closedFloatRange lo hi))), st.jvmHeap, st.heap)
      | "kotlin/ranges/RangesKt", "rangeTo", "(Ljava/lang/Comparable;Ljava/lang/Comparable;)Lkotlin/ranges/ClosedRange;",
          [.ext (.user (.boxedFloat lo)), .ext (.user (.boxedFloat hi))] =>
        some (some (.ext (.user (.closedFloatRange lo hi))), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "emptyList", "()Ljava/util/List;", [] =>
        let (addr, jh') := allocBoxedFloatList st.jvmHeap []
        some (some (.heapRef addr), jh', st.heap)
      | "androidx/compose/foundation/layout/ColumnKt", "columnMeasurePolicy", _,
          [.ext (.arrangement "Top"), .ext (.alignment "Start"), .ext .composer, _] =>
        some (some (.ext (.measurePolicy "Column")), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/layout/SizeKt", "height-3ABfNKs", _, [modVal, .f32 dp] =>
        (extractMods? modVal).map fun ms =>
          (some (.ext (.modifier (ms ++ [.custom "heightDp" [Nat.repr dp.toBits.toNat]]))), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/ProgressSemanticsKt", "progressSemantics", _,
          [modVal, .f32 v, .ext (.user (.closedFloatRange rStart rEnd)), .i32 steps] =>
        (extractMods? modVal).map fun ms =>
          let attr := ModAttr.custom "progressSemantics"
            [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, Nat.repr steps.toNat]
          (some (.ext (.modifier (ms ++ [attr]))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setProgress", _,
          [.ext (.user .semanticsReceiver), .str lbl, .ext (.lambda target capId 1)] =>
        let u' := { st.heap.user with
          setProgressLabel := some lbl
          setProgressAction := some target
          setProgressActionCapId := some capId }
        some (none, st.jvmHeap, { st.heap with user := u' })
      | "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt", "PlatformSlider", _,
          [.f32 val, cbVal, .ext (.user (.closedFloatRange rStart rEnd)), .i32 steps, onFin,
           .ext (.interactionSource _), .ext (.user (.sliderColors colorsTag)), _, enVal,
           .ext .composer, .i32 _, .i32 dfltMask] =>
        -- Bit 7 (128) is `modifier`, which `LabeledSlider` intentionally defaults; bits 0..6 and 8 (383) must be provided.
        if (dfltMask &&& 383) != 0 then none
        else match extractStr? cbVal, extractBool? enVal with
        | some cbStr, some en =>
          let finStr := match onFin with | .null => "false" | _ => "true"
          let props :=
            [ ("valueBits", Nat.repr val.toBits.toNat),
              ("onValueChange", cbStr),
              ("valueRange", formatSliderFloatRange rStart rEnd),
              ("steps", Nat.repr steps.toNat),
              ("hasOnFinished", finStr),
              ("interactionSource", "provided"),
              ("colors", colorsTag),
              ("enabled", if en then "true" else "false") ]
          some (none, st.jvmHeap, emitNode st.heap (.custom "PlatformSlider" props [] []))
        | _, _ => none
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "getIdentitySliderBijection", _, _ =>
        disp.runGetIdentityBijection args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "toSlider",
          "(Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Ljava/lang/Comparable;)F", _ =>
        disp.runToSliderVal args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "toValue",
          "(Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;F)Ljava/lang/Comparable;", _ =>
        disp.runToValueVal args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "toSlider",
          "(Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlin/ranges/ClosedRange;)Lkotlin/ranges/ClosedFloatingPointRange;", _ =>
        disp.runToSliderRange args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "stepsToTickFractions", "(I)Ljava/util/List;", _ =>
        disp.runStepsToTickFractions args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "LabeledSlider", descStr, _ =>
        if descStr.utf8ByteSize == genericLabeledSliderDesc.utf8ByteSize && descStr == genericLabeledSliderDesc then
          disp.runGenericLabeledSlider args st.jvmHeap st.heap
        else
          some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _, _ => none)
    (invokeComposableLambda := disp.invokeComposable)
  { base with
    stepInvokeVirtual := fun st cls method desc =>
      if cls == "java/util/ArrayList" && method == "add" && desc == "(Ljava/lang/Object;)Z" then
        match st.stack with
        | elem :: .heapRef listAddr :: rest =>
          match st.jvmHeap.get? listAddr with
          | some (.instance "java/util/ArrayList" fields) =>
            match (fields.find? (fun p => p.1 == "arr")).map Prod.snd with
            | some (.heapRef arrAddr) =>
              match st.jvmHeap.get? arrAddr with
              | some (.objArray arrCls elems) =>
                if arrCls == "java/lang/Object" && elem.isRef then
                  let jh' := st.jvmHeap.set arrAddr (.objArray arrCls (elems.push elem))
                  .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
                else .inr none
              | _ => .inr none
            | _ => .inr none
          | _ => .inr none
        | _ => .inr none
      else base.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "kotlin/ranges/RangesKt" && method == "coerceIn" && desc == "(FFF)F" then
        match st.stack with
        | .f32 hi :: .f32 lo :: .f32 v :: rest =>
          if lo > hi then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .f32 (coerceInFloat32 v lo hi) :: rest })
        | _ => .inr none
      else if cls == "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" &&
          method == "LabeledSlider" && desc.utf8ByteSize == genericLabeledSliderDesc.utf8ByteSize &&
          desc == genericLabeledSliderDesc then
        match popArgs 17 st.stack with
        | none => .inr none
        | some (args, rest) =>
          match disp.runGenericLabeledSlider args st.jvmHeap st.heap with
          | some (ret?, jh', hp') =>
            .inl (some { st with
              pc := st.pc + 1
              stack := match ret? with | some v => v :: rest | none => rest
              jvmHeap := jh'
              heap := hp' })
          | none => .inr none
      else base.stepInvokeStatic st cls method desc }

theorem mkLabeledSliderHooks_stepInvokeVirtual_arrayListAdd
    (descArity : String → String → String → Option Nat) (disp : LabeledSliderDispatch)
    {pc listAddr arrAddr : Nat} {elem : LabeledSliderVal} {elems : Array LabeledSliderVal}
    {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap}
    (hLst : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hArr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hRef : elem.isRef = true) :
    Jvm.stepInvokeVirtualGeneric (mkLabeledSliderHooks descArity disp)
      ⟨pc, elem :: .heapRef listAddr :: stk, locs, jh, hp⟩
      "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" =
    Sum.inl (some ⟨pc + 1, .i32 1 :: stk, locs,
      jh.set arrAddr (.objArray "java/lang/Object" (elems.push elem)), hp⟩) := by
  change (match jh.get? listAddr with
    | some (.instance "java/util/ArrayList" fields) =>
      match (fields.find? (fun p : String × LabeledSliderVal => p.1 == "arr")).map Prod.snd with
      | some (.heapRef aAddr) =>
        match jh.get? aAddr with
        | some (.objArray arrCls es) =>
          if arrCls == "java/lang/Object" && elem.isRef then
            let jh' := jh.set aAddr (.objArray arrCls (es.push elem))
            Sum.inl (some (⟨pc + 1, .i32 1 :: stk, locs, jh', hp⟩ :
              Jvm.JvmState LabeledSliderExt LabeledSliderHeap))
          else Sum.inr none
        | _ => Sum.inr none
      | _ => Sum.inr none
    | _ => Sum.inr none) = _
  simp only [hLst, hArr, List.find?, beq_self_eq_true, Option.map_some, hRef, Bool.and_self, ↓reduceIte]

theorem mkLabeledSliderHooks_stepInvokeStatic_coerceIn
    (descArity : String → String → String → Option Nat) (disp : LabeledSliderDispatch)
    {pc : Nat} {v lo hi : Float32} {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap} (hRange : ¬(lo > hi)) :
    Jvm.stepInvokeStaticGeneric (mkLabeledSliderHooks descArity disp)
      ⟨pc, .f32 hi :: .f32 lo :: .f32 v :: stk, locs, jh, hp⟩
      "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" =
    Sum.inl (some ⟨pc + 1, .f32 (coerceInFloat32 v lo hi) :: stk, locs, jh, hp⟩) := by
  change (if lo > hi then Sum.inr none
    else Sum.inl (some (⟨pc + 1, .f32 (coerceInFloat32 v lo hi) :: stk, locs, jh, hp⟩ :
      Jvm.JvmState LabeledSliderExt LabeledSliderHeap))) = _
  simp only [hRange, ↓reduceIte]

set_option maxRecDepth 2000 in
theorem mkLabeledSliderHooks_stepInvokeStatic_genericLabeledSlider
    (descArity : String → String → String → Option Nat) (disp : LabeledSliderDispatch)
    {pc : Nat} {args stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh jh' : Jvm.JvmHeap LabeledSliderExt} {hp hp' : LabeledSliderHeap}
    (hPop : popArgs 17 (args.reverse ++ stk) = some (args, stk))
    (hRun : disp.runGenericLabeledSlider args jh hp = some (none, jh', hp')) :
    Jvm.stepInvokeStaticGeneric (mkLabeledSliderHooks descArity disp)
      ⟨pc, args.reverse ++ stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" "LabeledSlider" genericLabeledSliderDesc =
    Sum.inl (some ⟨pc + 1, stk, locs, jh', hp'⟩) := by
  change (match popArgs 17 (args.reverse ++ stk) with
    | none => Sum.inr none
    | some (as, rest) =>
      match disp.runGenericLabeledSlider as jh hp with
      | some (ret?, jh1, hp1) =>
        Sum.inl (some (⟨pc + 1, match ret? with | some v => v :: rest | none => rest, locs, jh1, hp1⟩ :
          Jvm.JvmState LabeledSliderExt LabeledSliderHeap))
      | none => Sum.inr none) = _
  rw [hPop]
  dsimp only
  rw [hRun]

end UiMobile.AnchorsSliderJvmSemantics
