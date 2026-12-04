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

import proofs.KotlinJvmEquiv.HashLifeBridge

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 20000

/-- Recursive `MacroCell.CellNode` branch of `MacroCell.containsAll`: verifies quadrant partitioning,
exact `(-half, 0)` / `(0, -half)` / `(-half, -half)` coordinate shifts, exact child-tag routing
(`nw = 10`, `ne = 20`, `sw = 30`, `se = 40`), and all 16 truth-table combinations of the 4-way
short-circuit `&&` across recursive `containsAll` calls. -/
theorem macroCell_containsAll_cellNode_equiv (bNw bNe bSw bSe : Bool) :
    let cell := HLBridgeExt.cellNode 5 4 10 20 30 40
    let tNw := packIntOffset 3 5
    let tNe := packIntOffset 19 2
    let tSw := packIntOffset 4 22
    let tSe := packIntOffset 25 27
    let cFn : Nat → List UInt64 → Bool := fun t xs =>
      (t == 10 && xs == [tNw] && bNw) ||
      (t == 20 && xs == [packIntOffset 3 2] && bNe) ||
      (t == 30 && xs == [packIntOffset 4 6] && bSw) ||
      (t == 40 && xs == [packIntOffset 9 11] && bSe)
    Jvm.runJvm hlBridgeHooks 1600 MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext cell), (1, .ext (.offsetList [tNw, tNe, tSw, tSe]))]
        { containsAllFn := cFn }) =
      some (.i32 (if bNw && bNe && bSw && bSe then 1 else 0)) := by
  cases bNw <;> cases bNe <;> cases bSw <;> cases bSe <;>
    exact Jvm.runJvm_of_runJvmValFast0 hlBridgeHooks hl_iteZero hl_iteNonZero _ _ _ _ rfl rfl


/-! ### Universally quantified `withCell` and `toHashLifeCellState` (non-empty) proofs -/

/-- Whether signed 32-bit `v` lies in `[0, dim)` as checked by `HashLifeCellState.withCell`. -/
def hlInDim (v dim : UInt32) : Bool :=
  !v.toBitVec.slt 0#32 && v.toBitVec.slt dim.toBitVec

/-- Iterate `expandCentered` `n` times on `(off, lv, tag)`. -/
def hlExpandIter (expandTag : Nat → Nat) : Nat → UInt64 × UInt32 × Nat → UInt64 × UInt32 × Nat
  | 0, st => st
  | n + 1, (off, lv, tag) =>
    hlExpandIter expandTag n (hashLifeExpandOffset off lv, lv + 2, expandTag tag)

private theorem hl_fast_step {f pc : Nat} {prog : List Jvm.JvmInstr} {instr : Jvm.JvmInstr}
    {rest : List Jvm.JvmInstr} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap} {st' : HLState}
    (hnbr : Jvm.isBranchInstr instr = false)
    (hnoi : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hst : Jvm.stepInstr hlBridgeHooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog (pc + 1) rest st' :=
  Jvm.runJvmResFast_step_of_stepInstr hlBridgeHooks hnbr hnoi hst hpc

private theorem hl_fast_if_icmpgt_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {srest : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : b.toBitVec.slt a.toBitVec = true) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem hl_fast_if_icmpgt_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {srest : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : b.toBitVec.slt a.toBitVec = false) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem hl_fast_if_icmpge_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {srest : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem hl_fast_if_icmpge_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {srest : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem hl_fast_ifnull_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {v : HLVal} {srest : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : v.isNull = false) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.ifnull target :: rest)
        ⟨pc, v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem hl_checkcast_hlState {pc addr : Nat} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap} {fs : List (String × HLVal)}
    (hget : jh.get? addr = some (.instance hlStateCls fs)) :
    Jvm.stepInstr hlBridgeHooks (.checkcast "com/alexvanyo/composelife/model/HashLifeCellState")
        ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  rfl

private theorem hl_getfield_hlState {pc addr : Nat} {field desc : String} {v : HLVal}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    {fs : List (String × HLVal)}
    (hget : jh.get? addr = some (.instance hlStateCls fs))
    (hfield : (fs.find? (fun p => p.1 == field)).map Prod.snd = some v) :
    Jvm.stepInstr hlBridgeHooks (.getfield "com/alexvanyo/composelife/model/HashLifeCellState" field desc)
        ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  dsimp only [hlStateCls]
  rw [hfield]
  rfl

private theorem hl_expandCentered_step {pc addr : Nat} {off : UInt64} {lv : UInt32} {sz : UInt64} {tag : Nat}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hget : jh.get? addr = some (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])) :
    let newOff := hashLifeExpandOffset off lv
    let newMc := HLBridgeExt.macroCell (lv + 2) sz (hp.expandTag tag)
    let res := jh.alloc (.instance hlStateCls [("offset", .i64 newOff), ("macroCell", .ext newMc)])
    Jvm.stepInstr hlBridgeHooks
      (.invokestatic "com/alexvanyo/composelife/model/HashLifeCellStateKt" "expandCentered"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;")
      ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef res.1 :: stk, locs, res.2, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric hlBridgeHooks
  exact mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef addr]) (rest := stk) rfl
    (by (conv => lhs; whnf); dsimp only [hlGetInstanceField?]; rw [hget]; rfl)

private theorem mkSimpleHooks_stepInvokeSpecial_void {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hcall : invokeSpecial st cls method desc args = some (none, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic
      formatConcatArgExt).stepInvokeSpecial st cls method desc =
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]; dsimp only; rw [hcall]

set_option maxHeartbeats 600000 in
private theorem hl_withCell_pc6_to_57
    (curAddr : Nat) (off target : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat)
    (hp : HLBridgeHeap) (jh : Jvm.JvmHeap HLBridgeExt) (locs : Nat → HLVal) (f : Nat)
    (h0obj : ∃ fs, jh.get? 0 = some (.instance hlStateCls fs))
    (hcur : jh.get? curAddr = some (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))]))
    (h0 : locs 0 = .heapRef 0)
    (h1 : locs 1 = .i64 target)
    (h4 : locs 4 = .heapRef curAddr) :
    let rel := subIntOffset target off
    let rx := unpackIntOffsetX rel
    let ry := unpackIntOffsetY rel
    let dim : UInt32 := (1 : UInt32) <<< lv
    let inside : Bool := hlInDim rx dim && hlInDim ry dim
    ∃ remF locs',
      f ≤ remF ∧
      locs' 0 = .heapRef 0 ∧ locs' 1 = .i64 target ∧ locs' 3 = locs 3 ∧
      locs' 4 = .heapRef curAddr ∧ locs' 10 = .i64 rel ∧
      Jvm.runJvmResFast hlBridgeHooks (f + 50) HashLifeCellState_withCell_prog 6
        (HashLifeCellState_withCell_prog.drop 6) ⟨6, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks remF HashLifeCellState_withCell_prog 57
        (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 (if inside then 0 else 1)], locs', jh, hp⟩ := by
  dsimp only
  obtain ⟨fs0, hfs0⟩ := h0obj
  let rel := subIntOffset target off
  let rx := unpackIntOffsetX rel
  let ry := unpackIntOffsetY rel
  let dim : UInt32 := (1 : UInt32) <<< lv
  have hdim : (1 : UInt32) <<< (lv &&& 31) = dim := u32_shl_and31 1 lv
  let l10 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 6 (.heapRef 0)) 7 (.i32 0)) 10 (.i64 rel)
  let l29 := Jvm.setLocal (Jvm.setLocal l10 8 (.i32 dim)) 9 (.i32 rx)
  have h6_29 :
      Jvm.runJvmResFast hlBridgeHooks (f + 50) HashLifeCellState_withCell_prog 6
        (HashLifeCellState_withCell_prog.drop 6) ⟨6, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellState_withCell_prog 29
        (HashLifeCellState_withCell_prog.drop 29) ⟨29, [.i32 rx, .i32 0], l29, jh, hp⟩ := by
    let l7 := Jvm.setLocal (Jvm.setLocal locs 6 (.heapRef 0)) 7 (.i32 0)
    have h6_11 :
        Jvm.runJvmResFast hlBridgeHooks (f + 50) HashLifeCellState_withCell_prog 6
          (HashLifeCellState_withCell_prog.drop 6) ⟨6, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks (f + 45) HashLifeCellState_withCell_prog 11
          (HashLifeCellState_withCell_prog.drop 11) ⟨11, [], l7, jh, hp⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 50 = (f + 49) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h0) rfl]
      rw [show f + 49 = (f + 48) + 1 by omega, hl_fast_step rfl (by simp) (hl_checkcast_hlState hfs0) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 3) HashLifeCellState_withCell_prog 8
            (HashLifeCellState_withCell_prog.drop 8) ⟨8, [.heapRef 0], locs, jh, hp⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 11
            (HashLifeCellState_withCell_prog.drop 11) ⟨11, [], l7, jh, hp⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks ((f + 45) + 3) HashLifeCellState_withCell_prog 8
        (HashLifeCellState_withCell_prog.drop 8) _ = _
      exact ht (f + 45)
    have h11_18 :
        Jvm.runJvmResFast hlBridgeHooks (f + 45) HashLifeCellState_withCell_prog 11
          (HashLifeCellState_withCell_prog.drop 11) ⟨11, [], l7, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks (f + 38) HashLifeCellState_withCell_prog 18
          (HashLifeCellState_withCell_prog.drop 18) ⟨18, [.i32 1], l10, jh, hp⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 45 = (f + 44) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_lload (by simp [l7, Jvm.setLocal, h1]; rfl)) rfl]
      rw [show f + 44 = (f + 43) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (by simp [l7, Jvm.setLocal, h4]; rfl)) rfl]
      rw [show f + 43 = (f + 42) + 1 by omega, hl_fast_step rfl (by simp) (hl_checkcast_hlState hcur) rfl]
      rw [show f + 42 = (f + 41) + 1 by omega, hl_fast_step rfl (by simp) (hl_getfield_hlState hcur rfl) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 3) HashLifeCellState_withCell_prog 15
            (HashLifeCellState_withCell_prog.drop 15) ⟨15, [.i64 off, .i64 target], l7, jh, hp⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 18
            (HashLifeCellState_withCell_prog.drop 18) ⟨18, [.i32 1], l10, jh, hp⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks ((f + 38) + 3) HashLifeCellState_withCell_prog 15
        (HashLifeCellState_withCell_prog.drop 15) _ = _
      exact ht (f + 38)
    have h18_29 :
        Jvm.runJvmResFast hlBridgeHooks (f + 38) HashLifeCellState_withCell_prog 18
          (HashLifeCellState_withCell_prog.drop 18) ⟨18, [.i32 1], l10, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellState_withCell_prog 29
          (HashLifeCellState_withCell_prog.drop 29) ⟨29, [.i32 rx, .i32 0], l29, jh, hp⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 38 = (f + 37) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (by simp [l10, Jvm.setLocal, h4]; rfl)) rfl]
      rw [show f + 37 = (f + 36) + 1 by omega, hl_fast_step rfl (by simp) (hl_checkcast_hlState hcur) rfl]
      rw [show f + 36 = (f + 35) + 1 by omega, hl_fast_step rfl (by simp) (hl_getfield_hlState hcur rfl) rfl]
      have htail (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 8) HashLifeCellState_withCell_prog 21
            (HashLifeCellState_withCell_prog.drop 21) ⟨21, [.ext (.macroCell lv sz tag), .i32 1], l10, jh, hp⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 29
            (HashLifeCellState_withCell_prog.drop 29)
            ⟨29, [.i32 rx, .i32 0],
              Jvm.setLocal (Jvm.setLocal l10 8 (.i32 ((1 : UInt32) <<< (lv &&& 31)))) 9 (.i32 rx),
              jh, hp⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (f + 35) HashLifeCellState_withCell_prog 21
        (HashLifeCellState_withCell_prog.drop 21) _ = _
      rw [show f + 35 = (f + 27) + 8 by omega, htail (f + 27), hdim]
    exact (h6_11.trans h11_18).trans h18_29
  have hsge_of_slt_false : ∀ a b : UInt32, a.toBitVec.slt b.toBitVec = false → b.toBitVec.sle a.toBitVec = true := by
    intro a b h; rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at h; simp at h ⊢; omega
  have hsge_of_slt_true : ∀ a b : UInt32, a.toBitVec.slt b.toBitVec = true → b.toBitVec.sle a.toBitVec = false := by
    intro a b h; rw [BitVec.sle_eq_decide]; rw [BitVec.slt_eq_decide] at h; simp at h ⊢; omega
  have hl29_0 : l29 0 = .heapRef 0 := by simp [l29, l10, Jvm.setLocal, h0]
  have hl29_1 : l29 1 = .i64 target := by simp [l29, l10, Jvm.setLocal, h1]
  have hl29_3 : l29 3 = locs 3 := by simp [l29, l10, Jvm.setLocal]
  have hl29_4 : l29 4 = .heapRef curAddr := by simp [l29, l10, Jvm.setLocal, h4]
  have hl29_10 : l29 10 = .i64 rel := by simp [l29, l10, Jvm.setLocal]
  cases hrx0 : rx.toBitVec.slt (0 : UInt32).toBitVec
  · -- 0 <= rx: PC 29 if_icmpgt 37 falls through
    cases hrxD : rx.toBitVec.slt dim.toBitVec
    · -- rx >= dim: PC 32 if_icmpge 35 branches -> 0 -> ifeq 54 -> 1
      refine ⟨f + 18, l29, by omega, hl29_0, hl29_1, hl29_3, hl29_4, hl29_10, ?_⟩
      have hinF : (hlInDim rx dim && hlInDim ry dim) = false := by
        simp [hlInDim, hrxD]
      change _ = Jvm.runJvmResFast hlBridgeHooks (f + 18) HashLifeCellState_withCell_prog 57
        (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 (if hlInDim rx dim && hlInDim ry dim then 0 else 1)], l29, jh, hp⟩
      rw [hinF]
      rw [h6_29]; conv => lhs; arg 5; whnf
      rw [show f + 27 = (f + 26) + 1 by omega, hl_fast_if_icmpgt_fallthrough hrx0]
      rw [show f + 26 = (f + 25) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l29, Jvm.setLocal]; rfl)) rfl]
      rw [show f + 25 = (f + 24) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l29, Jvm.setLocal]; rfl)) rfl]
      rw [show f + 24 = (f + 23) + 1 by omega, hl_fast_if_icmpge_branch (hsge_of_slt_false rx dim hrxD)]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 5) HashLifeCellState_withCell_prog 35
            (HashLifeCellState_withCell_prog.drop 35) ⟨35, [], l29, jh, hp⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 57
            (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 1], l29, jh, hp⟩ := rfl
      rw [show f + 23 = (f + 18) + 5 by omega]
      exact ht (f + 18)
    · -- 0 <= rx < dim: check Y
      let l44 := Jvm.setLocal l29 9 (.i32 ry)
      have hl44_0 : l44 0 = .heapRef 0 := by simp [l44, hl29_0, Jvm.setLocal]
      have hl44_1 : l44 1 = .i64 target := by simp [l44, hl29_1, Jvm.setLocal]
      have hl44_3 : l44 3 = locs 3 := by simp [l44, hl29_3, Jvm.setLocal]
      have hl44_4 : l44 4 = .heapRef curAddr := by simp [l44, hl29_4, Jvm.setLocal]
      have hl44_10 : l44 10 = .i64 rel := by simp [l44, hl29_10, Jvm.setLocal]
      have h29_44 :
          Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellState_withCell_prog 29
            (HashLifeCellState_withCell_prog.drop 29) ⟨29, [.i32 rx, .i32 0], l29, jh, hp⟩ =
          Jvm.runJvmResFast hlBridgeHooks (f + 15) HashLifeCellState_withCell_prog 44
            (HashLifeCellState_withCell_prog.drop 44) ⟨44, [.i32 ry, .i32 0], l44, jh, hp⟩ := by
        conv => lhs; arg 5; whnf
        rw [show f + 27 = (f + 26) + 1 by omega, hl_fast_if_icmpgt_fallthrough hrx0]
        rw [show f + 26 = (f + 25) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l29, Jvm.setLocal]; rfl)) rfl]
        rw [show f + 25 = (f + 24) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l29, Jvm.setLocal]; rfl)) rfl]
        rw [show f + 24 = (f + 23) + 1 by omega, hl_fast_if_icmpge_fallthrough (hsge_of_slt_true rx dim hrxD)]
        have ht (k : Nat) :
            Jvm.runJvmResFast hlBridgeHooks (k + 8) HashLifeCellState_withCell_prog 33
              (HashLifeCellState_withCell_prog.drop 33) ⟨33, [], l29, jh, hp⟩ =
            Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 44
              (HashLifeCellState_withCell_prog.drop 44) ⟨44, [.i32 ry, .i32 0], l44, jh, hp⟩ := rfl
        change Jvm.runJvmResFast hlBridgeHooks (f + 23) HashLifeCellState_withCell_prog 33
          (HashLifeCellState_withCell_prog.drop 33) _ = _
        rw [show f + 23 = (f + 15) + 8 by omega]
        exact ht (f + 15)
      cases hry0 : ry.toBitVec.slt (0 : UInt32).toBitVec
      · cases hryD : ry.toBitVec.slt dim.toBitVec
        · -- ry >= dim
          refine ⟨f + 6, l44, by omega, hl44_0, hl44_1, hl44_3, hl44_4, hl44_10, ?_⟩
          have hinF : (hlInDim rx dim && hlInDim ry dim) = false := by
            simp [hlInDim, hryD]
          change _ = Jvm.runJvmResFast hlBridgeHooks (f + 6) HashLifeCellState_withCell_prog 57
            (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 (if hlInDim rx dim && hlInDim ry dim then 0 else 1)], l44, jh, hp⟩
          rw [hinF]
          rw [h6_29, h29_44]; conv => lhs; arg 5; whnf
          rw [show f + 15 = (f + 14) + 1 by omega, hl_fast_if_icmpgt_fallthrough hry0]
          rw [show f + 14 = (f + 13) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l44, Jvm.setLocal]; rfl)) rfl]
          rw [show f + 13 = (f + 12) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l44, l29, Jvm.setLocal]; rfl)) rfl]
          rw [show f + 12 = (f + 11) + 1 by omega, hl_fast_if_icmpge_branch (hsge_of_slt_false ry dim hryD)]
          have ht (k : Nat) :
              Jvm.runJvmResFast hlBridgeHooks (k + 5) HashLifeCellState_withCell_prog 50
                (HashLifeCellState_withCell_prog.drop 50) ⟨50, [], l44, jh, hp⟩ =
              Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 57
                (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 1], l44, jh, hp⟩ := rfl
          rw [show f + 11 = (f + 6) + 5 by omega]
          exact ht (f + 6)
        · -- 0 <= ry < dim: IN BOUNDS!
          refine ⟨f + 7, l44, by omega, hl44_0, hl44_1, hl44_3, hl44_4, hl44_10, ?_⟩
          have hinT : (hlInDim rx dim && hlInDim ry dim) = true := by
            have hrx0' : rx.toBitVec.slt 0#32 = false := hrx0
            have hry0' : ry.toBitVec.slt 0#32 = false := hry0
            simp [hlInDim, hrx0', hrxD, hry0', hryD]
          change _ = Jvm.runJvmResFast hlBridgeHooks (f + 7) HashLifeCellState_withCell_prog 57
            (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 (if hlInDim rx dim && hlInDim ry dim then 0 else 1)], l44, jh, hp⟩
          rw [hinT]
          rw [h6_29, h29_44]; conv => lhs; arg 5; whnf
          rw [show f + 15 = (f + 14) + 1 by omega, hl_fast_if_icmpgt_fallthrough hry0]
          rw [show f + 14 = (f + 13) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l44, Jvm.setLocal]; rfl)) rfl]
          rw [show f + 13 = (f + 12) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [l44, l29, Jvm.setLocal]; rfl)) rfl]
          rw [show f + 12 = (f + 11) + 1 by omega, hl_fast_if_icmpge_fallthrough (hsge_of_slt_true ry dim hryD)]
          have ht (k : Nat) :
              Jvm.runJvmResFast hlBridgeHooks (k + 4) HashLifeCellState_withCell_prog 48
                (HashLifeCellState_withCell_prog.drop 48) ⟨48, [], l44, jh, hp⟩ =
              Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 57
                (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 0], l44, jh, hp⟩ := rfl
          change Jvm.runJvmResFast hlBridgeHooks (f + 11) HashLifeCellState_withCell_prog 48
            (HashLifeCellState_withCell_prog.drop 48) _ = _
          rw [show f + 11 = (f + 7) + 4 by omega]
          exact ht (f + 7)
      · -- ry < 0: PC 44 if_icmpgt 52 branches -> 0 -> ifne 56 falls through -> 1 -> goto 57
        refine ⟨f + 10, l44, by omega, hl44_0, hl44_1, hl44_3, hl44_4, hl44_10, ?_⟩
        have hinF : (hlInDim rx dim && hlInDim ry dim) = false := by
          have hry0' : ry.toBitVec.slt 0#32 = true := hry0
          simp [hlInDim, hry0']
        change _ = Jvm.runJvmResFast hlBridgeHooks (f + 10) HashLifeCellState_withCell_prog 57
          (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 (if hlInDim rx dim && hlInDim ry dim then 0 else 1)], l44, jh, hp⟩
        rw [hinF]
        rw [h6_29, h29_44]; conv => lhs; arg 5; whnf
        rw [show f + 15 = (f + 14) + 1 by omega, hl_fast_if_icmpgt_branch hry0]
        have ht (k : Nat) :
            Jvm.runJvmResFast hlBridgeHooks (k + 4) HashLifeCellState_withCell_prog 52
              (HashLifeCellState_withCell_prog.drop 52) ⟨52, [], l44, jh, hp⟩ =
            Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 57
              (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 1], l44, jh, hp⟩ := rfl
        rw [show f + 14 = (f + 10) + 4 by omega]
        exact ht (f + 10)
  · -- rx < 0: PC 29 if_icmpgt 37 branches -> 0 -> ifeq 54 branches -> 1 -> goto 57
    refine ⟨f + 22, l29, by omega, hl29_0, hl29_1, hl29_3, hl29_4, hl29_10, ?_⟩
    have hinF : (hlInDim rx dim && hlInDim ry dim) = false := by
      have hrx0' : rx.toBitVec.slt 0#32 = true := hrx0
      simp [hlInDim, hrx0']
    change _ = Jvm.runJvmResFast hlBridgeHooks (f + 22) HashLifeCellState_withCell_prog 57
      (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 (if hlInDim rx dim && hlInDim ry dim then 0 else 1)], l29, jh, hp⟩
    rw [hinF]
    rw [h6_29]; conv => lhs; arg 5; whnf
    rw [show f + 27 = (f + 26) + 1 by omega, hl_fast_if_icmpgt_branch hrx0]
    have ht (k : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (k + 4) HashLifeCellState_withCell_prog 37
          (HashLifeCellState_withCell_prog.drop 37) ⟨37, [], l29, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 57
          (HashLifeCellState_withCell_prog.drop 57) ⟨57, [.i32 1], l29, jh, hp⟩ := rfl
    rw [show f + 26 = (f + 22) + 4 by omega]
    exact ht (f + 22)

private theorem hl_withCell_pc63_to_end
    (curAddr : Nat) (off target : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) (isAlive : Bool)
    (hp : HLBridgeHeap) (jh : Jvm.JvmHeap HLBridgeExt) (locs : Nat → HLVal) (f : Nat)
    (hcur : jh.get? curAddr = some (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))]))
    (h3 : locs 3 = .i32 (if isAlive then 1 else 0))
    (h4 : locs 4 = .heapRef curAddr)
    (h10 : locs 10 = .i64 (subIntOffset target off)) :
    let rel := subIntOffset target off
    let rx := unpackIntOffsetX rel
    let ry := unpackIntOffsetY rel
    ∃ newAddr endSt,
      Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellState_withCell_prog 63
        (HashLifeCellState_withCell_prog.drop 63) ⟨63, [], locs, jh, hp⟩ =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell lv sz (hp.withCellTag tag rx ry isAlive))) := by
  dsimp only
  let rel := subIntOffset target off
  let rx := unpackIntOffsetX rel
  let ry := unpackIntOffsetY rel
  let newAddr := jh.objects.size
  let jh1 := (jh.alloc (.instance hlStateCls [])).2
  have hnewAddr : (jh.alloc (.instance hlStateCls [])).1 = newAddr := rfl
  have hget_new : jh1.get? newAddr = some (.instance hlStateCls []) := by
    cases jh with | mk objs statics => simp [jh1, newAddr, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
  have hcur_lt : curAddr < jh.objects.size := by
    cases jh with | mk objs statics =>
    simp only [Jvm.JvmHeap.get?] at hcur; exact (Array.getElem?_eq_some_iff.mp hcur).1
  have hcur1 : jh1.get? curAddr = some (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))]) := by
    cases jh with | mk objs statics =>
    simp only [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
    rw [Array.getElem?_push_lt hcur_lt]
    simpa [Jvm.JvmHeap.get?, hcur_lt] using hcur
  let mc' := HLBridgeExt.macroCell lv sz (hp.withCellTag tag rx ry isAlive)
  let jh2 := jh1.set newAddr (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext mc')])
  have hget2 : jh2.get? newAddr = some (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext mc')]) := by
    cases jh with | mk objs statics =>
    simp [jh2, jh1, newAddr, Jvm.JvmHeap.alloc, Jvm.JvmHeap.set, Jvm.JvmHeap.get?]
  have hinitStep : ∀ (stk : List HLVal) (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks
        (.invokespecial "com/alexvanyo/composelife/model/HashLifeCellState" "<init>" "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨86, .null :: .ext mc' :: .i64 off :: .heapRef newAddr :: stk, ls, jh1, hp⟩ =
      .inl (some ⟨87, stk, ls, jh2, hp⟩) := fun stk ls => by
    unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric hlBridgeHooks
    have hcond : (hlHasClass jh1 newAddr hlStateCls && isMacroCellExt mc') = true := by
      simp [hlHasClass, hget_new, isMacroCellExt, mc']
    have hite : (if (hlHasClass jh1 newAddr hlStateCls && isMacroCellExt mc') = true then
        some ((none : Option HLVal), jh2, hp) else none) = some ((none : Option HLVal), jh2, hp) := by
      simp [hcond]
    exact mkSimpleHooks_stepInvokeSpecial_void
      (args := [.heapRef newAddr, .i64 off, .ext mc', .null]) (rest := stk) rfl hite
  have hcastEnd : ∀ (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks (.checkcast "com/alexvanyo/composelife/model/CellState")
        ⟨87, [.heapRef newAddr], ls, jh2, hp⟩ =
      .inl (some ⟨88, [.heapRef newAddr], ls, jh2, hp⟩) := fun ls => by
    unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only
    rw [hget2]; rfl
  have hwithCellStep : ∀ (stk : List HLVal) (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks
        (.invokestatic "com/alexvanyo/composelife/model/MacroCellKt" "withCell"
          "(Lcom/alexvanyo/composelife/model/MacroCell;IIZ)Lcom/alexvanyo/composelife/model/MacroCell;")
        ⟨84, .i32 (if isAlive then 1 else 0) :: .i32 ry :: .i32 rx :: .ext (.macroCell lv sz tag) :: stk, ls, jh1, hp⟩ =
      .inl (some ⟨85, .ext mc' :: stk, ls, jh1, hp⟩) := fun stk ls => by
    cases isAlive <;> rfl
  let ls88 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
    5 (.ext (.macroCell lv sz tag))) 6 (.i64 rel)) 8 (.i32 (if isAlive then 1 else 0))) 9 (.i32 0)
  have hrun :
      Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellState_withCell_prog 63
        (HashLifeCellState_withCell_prog.drop 63) ⟨63, [], locs, jh, hp⟩ =
        some (.heapRef newAddr, ⟨88, [.heapRef newAddr], ls88, jh2, hp⟩) := by
    have h63_75 :
        Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellState_withCell_prog 63
          (HashLifeCellState_withCell_prog.drop 63) ⟨63, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks (f + 15) HashLifeCellState_withCell_prog 75
          (HashLifeCellState_withCell_prog.drop 75)
          ⟨75, [.i32 (if isAlive then 1 else 0), .i64 off, .heapRef newAddr, .heapRef newAddr],
            Jvm.setLocal (Jvm.setLocal locs 5 (.ext (.macroCell lv sz tag))) 6 (.i64 rel), jh1, hp⟩ := by
      have h63_65 (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 2) HashLifeCellState_withCell_prog 63
            (HashLifeCellState_withCell_prog.drop 63) ⟨63, [], locs, jh, hp⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 65
            (HashLifeCellState_withCell_prog.drop 65)
            ⟨65, [.heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ := rfl
      rw [show f + 27 = (f + 25) + 2 by omega, h63_65 (f + 25)]
      conv => lhs; arg 5; whnf
      rw [show f + 25 = (f + 24) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h4) rfl]
      rw [show f + 24 = (f + 23) + 1 by omega, hl_fast_step rfl (by simp) (hl_checkcast_hlState hcur1) rfl]
      rw [show f + 23 = (f + 22) + 1 by omega, hl_fast_step rfl (by simp) (hl_getfield_hlState hcur1 rfl) rfl]
      rw [show f + 22 = (f + 21) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h4) rfl]
      rw [show f + 21 = (f + 20) + 1 by omega, hl_fast_step rfl (by simp) (hl_checkcast_hlState hcur1) rfl]
      rw [show f + 20 = (f + 19) + 1 by omega, hl_fast_step rfl (by simp) (hl_getfield_hlState hcur1 rfl) rfl]
      rw [show f + 19 = (f + 18) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show f + 18 = (f + 17) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_lload (by simp [Jvm.setLocal, h10]; rfl)) rfl]
      rw [show f + 17 = (f + 16) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show f + 16 = (f + 15) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iload (by simp [Jvm.setLocal, h3]; rfl)) rfl]
      rfl
    have h75_84 (k : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (k + 9) HashLifeCellState_withCell_prog 75
          (HashLifeCellState_withCell_prog.drop 75)
          ⟨75, [.i32 (if isAlive then 1 else 0), .i64 off, .heapRef newAddr, .heapRef newAddr],
            Jvm.setLocal (Jvm.setLocal locs 5 (.ext (.macroCell lv sz tag))) 6 (.i64 rel), jh1, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 84
          (HashLifeCellState_withCell_prog.drop 84)
          ⟨84, [.i32 (if isAlive then 1 else 0), .i32 ry, .i32 rx, .ext (.macroCell lv sz tag),
                .i64 off, .heapRef newAddr, .heapRef newAddr], ls88, jh1, hp⟩ := rfl
    rw [h63_75, show f + 15 = (f + 6) + 9 by omega, h75_84 (f + 6)]
    conv => lhs; arg 5; whnf
    rw [show f + 6 = (f + 5) + 1 by omega, hl_fast_step rfl (by simp) (hwithCellStep _ _) rfl]
    rw [show f + 5 = (f + 4) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show f + 4 = (f + 3) + 1 by omega, hl_fast_step rfl (by simp) (hinitStep _ _) rfl]
    rw [show f + 3 = (f + 2) + 1 by omega, hl_fast_step rfl (by simp) (hcastEnd _) rfl]
    rfl
  exact ⟨newAddr, _, hrun, by simp [hlGetField?, hget2], by simp [hlGetField?, hget2, mc']; rfl⟩

private theorem hl_withCell_loop (n : Nat) :
    ∀ (curAddr : Nat) (off target : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) (isAlive : Bool)
      (hp : HLBridgeHeap) (jh : Jvm.JvmHeap HLBridgeExt) (locs : Nat → HLVal) (extra : Nat),
      (∃ fs, jh.get? 0 = some (.instance hlStateCls fs)) →
      jh.get? curAddr = some (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))]) →
      locs 0 = .heapRef 0 →
      locs 1 = .i64 target →
      locs 3 = .i32 (if isAlive then 1 else 0) →
      locs 4 = .heapRef curAddr →
      (∀ k < n,
        let st := hlExpandIter hp.expandTag k (off, lv, tag)
        let rel := subIntOffset target st.1
        (hlInDim (unpackIntOffsetX rel) ((1 : UInt32) <<< st.2.1) &&
          hlInDim (unpackIntOffsetY rel) ((1 : UInt32) <<< st.2.1)) = false) →
      (let st := hlExpandIter hp.expandTag n (off, lv, tag)
       let rel := subIntOffset target st.1
       (hlInDim (unpackIntOffsetX rel) ((1 : UInt32) <<< st.2.1) &&
         hlInDim (unpackIntOffsetY rel) ((1 : UInt32) <<< st.2.1)) = true) →
      let final := hlExpandIter hp.expandTag n (off, lv, tag)
      let finalRel := subIntOffset target final.1
      ∃ newAddr endSt,
        Jvm.runJvmResFast hlBridgeHooks (56 * (n + 1) + 28 + extra) HashLifeCellState_withCell_prog 6
          (HashLifeCellState_withCell_prog.drop 6) ⟨6, [], locs, jh, hp⟩ =
          some (.heapRef newAddr, endSt) ∧
        hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 final.1) ∧
        hlGetField? endSt.jvmHeap newAddr "macroCell" =
          some (.ext (.macroCell final.2.1 sz
            (hp.withCellTag final.2.2 (unpackIntOffsetX finalRel) (unpackIntOffsetY finalRel) isAlive))) := by
  induction n with
  | zero =>
    intro curAddr off target lv sz tag isAlive hp jh locs extra h0obj hcur h0 h1 h3 h4 _ hin
    dsimp only [hlExpandIter] at hin ⊢
    obtain ⟨remF, locs', hremF, _, _, h3', h4', h10', h57⟩ :=
      hl_withCell_pc6_to_57 curAddr off target lv sz tag hp jh locs (34 + extra) h0obj hcur h0 h1 h4
    rw [hin] at h57
    simp only [↓reduceIte] at h57
    obtain ⟨newAddr, endSt, hend, hoff, hmc⟩ :=
      hl_withCell_pc63_to_end curAddr off target lv sz tag isAlive hp jh locs' (remF - 28)
        hcur (h3'.trans h3) h4' h10'
    refine ⟨newAddr, endSt, ?_, hoff, hmc⟩
    rw [show 56 * (0 + 1) + 28 + extra = (34 + extra) + 50 by omega, h57]
    conv => lhs; arg 5; whnf
    rw [show remF = (remF - 28 + 27) + 1 by omega, Jvm.runJvmResFast_ifeq_branch hlBridgeHooks rfl]
    exact hend
  | succ k ih =>
    intro curAddr off target lv sz tag isAlive hp jh locs extra h0obj hcur h0 h1 h3 h4 hout hin
    have hout0 := hout 0 (Nat.zero_lt_succ k)
    dsimp only [hlExpandIter] at hout0
    obtain ⟨remF, locs', hremF, h0', h1', h3', h4', _, h57⟩ :=
      hl_withCell_pc6_to_57 curAddr off target lv sz tag hp jh locs (56 * (k + 1) + 34 + extra) h0obj hcur h0 h1 h4
    rw [hout0] at h57
    simp only [Bool.false_eq_true, ↓reduceIte] at h57
    let nextOff := hashLifeExpandOffset off lv
    let nextLv := lv + 2
    let nextTag := hp.expandTag tag
    let nextMc := HLBridgeExt.macroCell nextLv sz nextTag
    let allocRes := jh.alloc (.instance hlStateCls [("offset", .i64 nextOff), ("macroCell", .ext nextMc)])
    have h0_next : ∃ fs, allocRes.2.get? 0 = some (.instance hlStateCls fs) := by
      obtain ⟨fs0, hfs0⟩ := h0obj
      refine ⟨fs0, ?_⟩
      cases jh with | mk objs statics =>
      simp only [Jvm.JvmHeap.get?] at hfs0; have hlt0 : 0 < objs.size := (Array.getElem?_eq_some_iff.mp hfs0).1
      simp only [allocRes, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
      rw [Array.getElem?_push_lt hlt0]
      simpa [Jvm.JvmHeap.get?, hlt0] using hfs0
    have hcur_next : allocRes.2.get? allocRes.1 =
        some (.instance hlStateCls [("offset", .i64 nextOff), ("macroCell", .ext nextMc)]) := by
      cases jh with | mk objs statics =>
      simp [allocRes, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
    have hremF_ge : 56 * (k + 1) + 28 + extra + 6 ≤ remF := by omega
    obtain ⟨newAddr, endSt, hrec, hoff, hmc⟩ :=
      ih allocRes.1 nextOff target nextLv sz nextTag isAlive hp allocRes.2
        (Jvm.setLocal locs' 4 (.heapRef allocRes.1)) (remF - (56 * (k + 1) + 28) - 6)
        h0_next hcur_next
        (by simp [Jvm.setLocal, h0']) (by simp [Jvm.setLocal, h1'])
        (by simp [Jvm.setLocal, h3', h3]) (by simp [Jvm.setLocal])
        (fun j hj => hout (j + 1) (Nat.succ_lt_succ hj))
        (by simpa [hlExpandIter] using hin)
    refine ⟨newAddr, endSt, ?_, hoff, hmc⟩
    rw [show 56 * (k + 1 + 1) + 28 + extra = (56 * (k + 1) + 34 + extra) + 50 by omega, h57]
    conv => lhs; arg 5; whnf
    rw [show remF = (remF - 1) + 1 by omega, Jvm.runJvmResFast_ifeq_fallthrough hlBridgeHooks (by decide)]
    rw [show remF - 1 = (remF - 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h4') rfl]
    rw [show remF - 2 = (remF - 3) + 1 by omega, hl_fast_step rfl (by simp) (hl_checkcast_hlState hcur) rfl]
    rw [show remF - 3 = (remF - 4) + 1 by omega, hl_fast_step rfl (by simp) (hl_expandCentered_step hcur) rfl]
    rw [show remF - 4 = (remF - 5) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show remF - 5 = (remF - 6) + 1 by omega, Jvm.runJvmResFast_goto hlBridgeHooks]
    have hfuel : remF - 6 = 56 * (k + 1) + 28 + (remF - (56 * (k + 1) + 28) - 6) := by omega
    rw [hfuel]
    exact hrec

/-- Universally quantified `HashLifeCellState.withCell` over arbitrary initial `(off, target, lv, sz, tag, isAlive)`
and arbitrary `n : Nat` centered-expansion iterations before `target` falls within `[0, 2^lv) × [0, 2^lv)`. -/
theorem hashLifeCellState_withCell_expand_forall_equiv (n : Nat)
    (off target : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) (isAlive : Bool) (hp : HLBridgeHeap)
    (hout : ∀ k < n,
      let st := hlExpandIter hp.expandTag k (off, lv, tag)
      let rel := subIntOffset target st.1
      (hlInDim (unpackIntOffsetX rel) ((1 : UInt32) <<< st.2.1) &&
        hlInDim (unpackIntOffsetY rel) ((1 : UInt32) <<< st.2.1)) = false)
    (hin : let st := hlExpandIter hp.expandTag n (off, lv, tag)
      let rel := subIntOffset target st.1
      (hlInDim (unpackIntOffsetX rel) ((1 : UInt32) <<< st.2.1) &&
        hlInDim (unpackIntOffsetY rel) ((1 : UInt32) <<< st.2.1)) = true) :
    let final := hlExpandIter hp.expandTag n (off, lv, tag)
    let finalRel := subIntOffset target final.1
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks (56 * (n + 1) + 34) HashLifeCellState_withCell_prog
        (initHLState [(0, .heapRef addr), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 final.1) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell final.2.1 sz
          (hp.withCellTag final.2.2 (unpackIntOffsetX finalRel) (unpackIntOffsetY finalRel) isAlive))) := by
  dsimp only
  let jh0 : Jvm.JvmHeap HLBridgeExt :=
    { objects := #[.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))]] }
  let st0 := initHLState [(0, .heapRef 0), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh0
  let locs6 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 4 .null) 4 (.heapRef 0)) 10 (.i64 0)
  obtain ⟨newAddr, endSt, hloop, hoff, hmc⟩ :=
    hl_withCell_loop n 0 off target lv sz tag isAlive hp jh0 locs6 0
      ⟨_, rfl⟩ rfl rfl rfl rfl rfl hout hin
  refine ⟨newAddr, endSt, ?_, hoff, hmc⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl
  rw [show 56 * (n + 1) + 34 = (56 * (n + 1) + 28 + 0) + 6 by omega]
  have h0_6 (k : Nat) :
      Jvm.runJvmResFast hlBridgeHooks (k + 6) HashLifeCellState_withCell_prog 0
        HashLifeCellState_withCell_prog st0 =
      Jvm.runJvmResFast hlBridgeHooks k HashLifeCellState_withCell_prog 6
        (HashLifeCellState_withCell_prog.drop 6) ⟨6, [], locs6, jh0, hp⟩ := rfl
  change Jvm.runJvmResFast hlBridgeHooks ((56 * (n + 1) + 28 + 0) + 6) HashLifeCellState_withCell_prog 0
    HashLifeCellState_withCell_prog st0 = _
  rw [h0_6 (56 * (n + 1) + 28 + 0)]
  exact hloop

theorem hashLifeCellState_withCell_inBounds_forall_equiv
    (off target : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) (isAlive : Bool) (hp : HLBridgeHeap)
    (hinX : hlInDim (unpackIntOffsetX (subIntOffset target off)) ((1 : UInt32) <<< lv) = true)
    (hinY : hlInDim (unpackIntOffsetY (subIntOffset target off)) ((1 : UInt32) <<< lv) = true) :
    let rel := subIntOffset target off
    let rx := unpackIntOffsetX rel
    let ry := unpackIntOffsetY rel
    let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
      (.instance hlStateCls [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
    ∃ newAddr endSt,
      Jvm.runJvmRes hlBridgeHooks 90 HashLifeCellState_withCell_prog
        (initHLState [(0, .heapRef addr), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      hlGetField? endSt.jvmHeap newAddr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap newAddr "macroCell" =
        some (.ext (.macroCell lv sz (hp.withCellTag tag rx ry isAlive))) :=
  hashLifeCellState_withCell_expand_forall_equiv 0 off target lv sz tag isAlive hp
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simp [hlExpandIter, hinX, hinY])

/-! ### Universally quantified `toHashLifeCellState` over arbitrary non-empty `List UInt64` -/

/-- Exact signed-32-bit minimum fold over a non-empty list of `UInt32` values. -/
def hlMinU32 (acc : UInt32) : List UInt32 → UInt32
  | [] => acc
  | v :: rest => hlMinU32 (if v.toBitVec.slt acc.toBitVec then v else acc) rest

/-- Exact signed-32-bit maximum fold over a non-empty list of `UInt32` values. -/
def hlMaxU32 (acc : UInt32) : List UInt32 → UInt32
  | [] => acc
  | v :: rest => hlMaxU32 (if acc.toBitVec.slt v.toBitVec then v else acc) rest

private theorem hlFoldBoxedIntMinAux_map (acc : UInt32) (xs : List UInt32) :
    hlFoldBoxedIntMinAux acc (xs.map Jvm.JvmVal.boxedInt) = some (hlMinU32 acc xs) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => exact ih _

private theorem hlFoldBoxedIntMaxAux_map (acc : UInt32) (xs : List UInt32) :
    hlFoldBoxedIntMaxAux acc (xs.map Jvm.JvmVal.boxedInt) = some (hlMaxU32 acc xs) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => exact ih _

set_option maxHeartbeats 600000 in
private theorem hl_toHashLife_xLoop_ind (rem : List UInt64) :
    ∀ (acc : Array HLVal) (locs : Nat → HLVal) (hp : HLBridgeHeap) (extra : Nat),
      locs 5 = .heapRef 0 →
      locs 7 = .ext (.iterRef 0) →
      ∃ locs',
        locs' 0 = locs 0 ∧ locs' 5 = .heapRef 0 ∧
        Jvm.runJvmResFast hlBridgeHooks (22 * rem.length + 3 + extra)
          HashLifeCellStateKt_toHashLifeCellState_prog 30
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 30)
          ⟨30, [], locs,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" acc] },
            { hp with iters := [(0, rem.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }⟩ =
        Jvm.runJvmResFast hlBridgeHooks extra
          HashLifeCellStateKt_toHashLifeCellState_prog 52
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 52)
          ⟨52, [], locs',
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object"
                             (acc ++ (rem.map (fun p => Jvm.JvmVal.boxedInt (unpackIntOffsetX p))).toArray)] },
            { hp with iters := [(0, [])], nextIterId := 1 }⟩ := by
  induction rem with
  | nil =>
    intro acc locs hp extra h5 h7
    refine ⟨locs, rfl, h5, ?_⟩
    rw [show 22 * ([] : List UInt64).length + 3 + extra = extra + 3 by simp; omega]
    conv => lhs; arg 5; whnf
    rw [show extra + 3 = (extra + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h7) rfl]
    rw [show extra + 2 = (extra + 1) + 1 by omega,
      hl_fast_step rfl (by simp) (st' := ⟨32, [.i32 0], locs,
        { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)], .objArray "java/lang/Object" acc] },
        { hp with iters := [(0, [])], nextIterId := 1 }⟩) rfl rfl]
    rw [Jvm.runJvmResFast_ifeq_branch hlBridgeHooks rfl]
    simp
  | cons p tl ih =>
    intro acc locs hp extra h5 h7
    let locs1 := toHashLifeIterX locs p
    obtain ⟨locs', h0', h5', hrec⟩ := ih (acc.push (.boxedInt (unpackIntOffsetX p))) locs1 hp extra
      (by simp [locs1, toHashLifeIterX, Jvm.setLocal, h5])
      (by simp [locs1, toHashLifeIterX, Jvm.setLocal, h7])
    refine ⟨locs', h0'.trans (by simp [locs1, toHashLifeIterX, Jvm.setLocal]), h5', ?_⟩
    rw [show 22 * (p :: tl).length + 3 + extra = (22 * tl.length + 3 + extra) + 22 by simp; omega]
    have hstep :
        Jvm.runJvmResFast hlBridgeHooks ((22 * tl.length + 3 + extra) + 22)
          HashLifeCellStateKt_toHashLifeCellState_prog 30
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 30)
          ⟨30, [], locs,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" acc] },
            { hp with iters := [(0, (p :: tl).map (fun q => .ext (.boxedOffset q)))], nextIterId := 1 }⟩ =
        Jvm.runJvmResFast hlBridgeHooks (22 * tl.length + 3 + extra)
          HashLifeCellStateKt_toHashLifeCellState_prog 30
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 30)
          ⟨30, [], locs1,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" (acc.push (.boxedInt (unpackIntOffsetX p)))] },
            { hp with iters := [(0, tl.map (fun q => .ext (.boxedOffset q)))], nextIterId := 1 }⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (22 * tl.length + 3 + extra) + 22 = ((22 * tl.length + 3 + extra) + 21) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload h7) rfl]
      rw [show (22 * tl.length + 3 + extra) + 21 = ((22 * tl.length + 3 + extra) + 20) + 1 by omega,
        hl_fast_step rfl (by simp) (st' := ⟨32, [.i32 1], locs,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)], .objArray "java/lang/Object" acc] },
          { hp with iters := [(0, (p :: tl).map (fun q => .ext (.boxedOffset q)))], nextIterId := 1 }⟩) rfl rfl]
      rw [show (22 * tl.length + 3 + extra) + 20 = ((22 * tl.length + 3 + extra) + 19) + 1 by omega,
        Jvm.runJvmResFast_ifeq_fallthrough hlBridgeHooks (by decide)]
      rw [show (22 * tl.length + 3 + extra) + 19 = ((22 * tl.length + 3 + extra) + 18) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload h7) rfl]
      rw [show (22 * tl.length + 3 + extra) + 18 = ((22 * tl.length + 3 + extra) + 17) + 1 by omega,
        hl_fast_step rfl (by simp) (st' := ⟨35, [.ext (.boxedOffset p)], locs,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)], .objArray "java/lang/Object" acc] },
          { hp with iters := [(0, tl.map (fun q => .ext (.boxedOffset q)))], nextIterId := 1 }⟩) rfl rfl]
      rw [show (22 * tl.length + 3 + extra) + 17 = ((22 * tl.length + 3 + extra) + 16) + 1 by omega,
        hl_fast_step rfl (by simp) rfl rfl]
      rw [show (22 * tl.length + 3 + extra) + 16 = ((22 * tl.length + 3 + extra) + 15) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal, h5]; rfl)) rfl]
      rfl
    rw [hstep]
    have harr : acc.push (.boxedInt (unpackIntOffsetX p)) ++
        (tl.map (fun q => Jvm.JvmVal.boxedInt (unpackIntOffsetX q))).toArray =
        acc ++ ((p :: tl).map (fun q => Jvm.JvmVal.boxedInt (unpackIntOffsetX q))).toArray := by
      apply Array.ext'; simp
    rw [harr] at hrec
    exact hrec

set_option maxHeartbeats 600000 in
private theorem hl_toHashLife_yLoop_ind (rem : List UInt64) :
    ∀ (xArr acc : Array HLVal) (locs : Nat → HLVal) (hp : HLBridgeHeap) (extra : Nat),
      locs 0 = locs 0 →
      locs 1 = .heapRef 0 →
      locs 6 = .heapRef 2 →
      locs 8 = .ext (.iterRef 1) →
      ∃ locs',
        locs' 0 = locs 0 ∧ locs' 1 = .heapRef 0 ∧ locs' 6 = .heapRef 2 ∧
        Jvm.runJvmResFast hlBridgeHooks (22 * rem.length + 3 + extra)
          HashLifeCellStateKt_toHashLifeCellState_prog 77
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 77)
          ⟨77, [], locs,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object" acc] },
            { hp with iters := [(1, rem.map (fun p => .ext (.boxedOffset p))), (0, [])], nextIterId := 2 }⟩ =
        Jvm.runJvmResFast hlBridgeHooks extra
          HashLifeCellStateKt_toHashLifeCellState_prog 99
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 99)
          ⟨99, [], locs',
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object"
                             (acc ++ (rem.map (fun p => Jvm.JvmVal.boxedInt (unpackIntOffsetY p))).toArray)] },
            { hp with iters := [(1, []), (0, [])], nextIterId := 2 }⟩ := by
  induction rem with
  | nil =>
    intro xArr acc locs hp extra _ h1 h6 h8
    refine ⟨locs, rfl, h1, h6, ?_⟩
    rw [show 22 * ([] : List UInt64).length + 3 + extra = extra + 3 by simp; omega]
    conv => lhs; arg 5; whnf
    rw [show extra + 3 = (extra + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h8) rfl]
    rw [show extra + 2 = (extra + 1) + 1 by omega,
      hl_fast_step rfl (by simp) (st' := ⟨79, [.i32 0], locs,
        { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)], .objArray "java/lang/Object" xArr,
                       .instance "java/util/ArrayList" [("arr", .heapRef 3)], .objArray "java/lang/Object" acc] },
        { hp with iters := [(1, []), (0, [])], nextIterId := 2 }⟩) rfl rfl]
    rw [Jvm.runJvmResFast_ifeq_branch hlBridgeHooks rfl]
    simp
  | cons p tl ih =>
    intro xArr acc locs hp extra _ h1 h6 h8
    let locs1 := toHashLifeIterY locs p
    obtain ⟨locs', h0', h1', h6', hrec⟩ := ih xArr (acc.push (.boxedInt (unpackIntOffsetY p))) locs1 hp extra rfl
      (by simp [locs1, toHashLifeIterY, Jvm.setLocal, h1])
      (by simp [locs1, toHashLifeIterY, Jvm.setLocal, h6])
      (by simp [locs1, toHashLifeIterY, Jvm.setLocal, h8])
    refine ⟨locs', h0'.trans (by simp [locs1, toHashLifeIterY, Jvm.setLocal]), h1', h6', ?_⟩
    rw [show 22 * (p :: tl).length + 3 + extra = (22 * tl.length + 3 + extra) + 22 by simp; omega]
    have hstep :
        Jvm.runJvmResFast hlBridgeHooks ((22 * tl.length + 3 + extra) + 22)
          HashLifeCellStateKt_toHashLifeCellState_prog 77
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 77)
          ⟨77, [], locs,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object" acc] },
            { hp with iters := [(1, (p :: tl).map (fun q => .ext (.boxedOffset q))), (0, [])], nextIterId := 2 }⟩ =
        Jvm.runJvmResFast hlBridgeHooks (22 * tl.length + 3 + extra)
          HashLifeCellStateKt_toHashLifeCellState_prog 77
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 77)
          ⟨77, [], locs1,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object" (acc.push (.boxedInt (unpackIntOffsetY p)))] },
            { hp with iters := [(1, tl.map (fun q => .ext (.boxedOffset q))), (0, [])], nextIterId := 2 }⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (22 * tl.length + 3 + extra) + 22 = ((22 * tl.length + 3 + extra) + 21) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload h8) rfl]
      rw [show (22 * tl.length + 3 + extra) + 21 = ((22 * tl.length + 3 + extra) + 20) + 1 by omega,
        hl_fast_step rfl (by simp) (st' := ⟨79, [.i32 1], locs,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)], .objArray "java/lang/Object" xArr,
                         .instance "java/util/ArrayList" [("arr", .heapRef 3)], .objArray "java/lang/Object" acc] },
          { hp with iters := [(1, (p :: tl).map (fun q => .ext (.boxedOffset q))), (0, [])], nextIterId := 2 }⟩) rfl rfl]
      rw [show (22 * tl.length + 3 + extra) + 20 = ((22 * tl.length + 3 + extra) + 19) + 1 by omega,
        Jvm.runJvmResFast_ifeq_fallthrough hlBridgeHooks (by decide)]
      rw [show (22 * tl.length + 3 + extra) + 19 = ((22 * tl.length + 3 + extra) + 18) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload h8) rfl]
      rw [show (22 * tl.length + 3 + extra) + 18 = ((22 * tl.length + 3 + extra) + 17) + 1 by omega,
        hl_fast_step rfl (by simp) (st' := ⟨82, [.ext (.boxedOffset p)], locs,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)], .objArray "java/lang/Object" xArr,
                         .instance "java/util/ArrayList" [("arr", .heapRef 3)], .objArray "java/lang/Object" acc] },
          { hp with iters := [(1, tl.map (fun q => .ext (.boxedOffset q))), (0, [])], nextIterId := 2 }⟩) rfl rfl]
      rw [show (22 * tl.length + 3 + extra) + 17 = ((22 * tl.length + 3 + extra) + 16) + 1 by omega,
        hl_fast_step rfl (by simp) rfl rfl]
      rw [show (22 * tl.length + 3 + extra) + 16 = ((22 * tl.length + 3 + extra) + 15) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal, h6]; rfl)) rfl]
      rfl
    rw [hstep]
    have harr : acc.push (.boxedInt (unpackIntOffsetY p)) ++
        (tl.map (fun q => Jvm.JvmVal.boxedInt (unpackIntOffsetY q))).toArray =
        acc ++ ((p :: tl).map (fun q => Jvm.JvmVal.boxedInt (unpackIntOffsetY q))).toArray := by
      apply Array.ext'; simp
    rw [harr] at hrec
    exact hrec

/-- Universally quantified `HashLifeCellStateKt.toHashLifeCellState` over arbitrary non-empty
cell lists `c0 :: cs` (with `(c0 :: cs).length < 2^31`): computes exact signed-32-bit bounding
box `(minX, maxX, minY, maxY)`, `span = max(maxX + 1 - minX, maxY + 1 - minY)`, `level = minLevelFn span`,
`offset = packIntOffset minX minY`, and passes `c0 :: cs`, `offset`, `level` to `createMacroCell`. -/
theorem hashLifeCellState_toHashLife_nonEmpty_forall_equiv
    (c0 : UInt64) (cs : List UInt64)
    (hlen : (c0 :: cs).length < 2 ^ 31)
    (minLevelFn : UInt32 → UInt32)
    (sizeFn : List UInt64 → UInt64 → UInt32 → UInt64)
    (tagFn : List UInt64 → UInt64 → UInt32 → Nat) :
    let cells := c0 :: cs
    let minX := hlMinU32 (unpackIntOffsetX c0) (cs.map unpackIntOffsetX)
    let maxX := hlMaxU32 (unpackIntOffsetX c0) (cs.map unpackIntOffsetX)
    let minY := hlMinU32 (unpackIntOffsetY c0) (cs.map unpackIntOffsetY)
    let maxY := hlMaxU32 (unpackIntOffsetY c0) (cs.map unpackIntOffsetY)
    let spanX := maxX + 1 - minX
    let spanY := maxY + 1 - minY
    let span := if spanX.toBitVec.slt spanY.toBitVec then spanY else spanX
    let lv := minLevelFn span
    let off := packIntOffset minX minY
    let hp : HLBridgeHeap := { minMacroLevel := minLevelFn, createNodeSize := sizeFn, createNodeTag := tagFn }
    ∃ addr endSt,
      Jvm.runJvmRes hlBridgeHooks (44 * cells.length + 160) HashLifeCellStateKt_toHashLifeCellState_prog
        (initHLState [(0, .ext (.cellState cells))] hp {}) =
        some (.heapRef addr, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 off) ∧
      hlGetField? endSt.jvmHeap addr "macroCell" =
        some (.ext (.macroCell lv (sizeFn cells off lv) (tagFn cells off lv))) := by
  dsimp only
  let cells := c0 :: cs
  let xArr : Array HLVal := (cells.map (fun p => Jvm.JvmVal.boxedInt (unpackIntOffsetX p))).toArray
  let yArr : Array HLVal := (cells.map (fun p => Jvm.JvmVal.boxedInt (unpackIntOffsetY p))).toArray
  let minX := hlMinU32 (unpackIntOffsetX c0) (cs.map unpackIntOffsetX)
  let maxX := hlMaxU32 (unpackIntOffsetX c0) (cs.map unpackIntOffsetX)
  let minY := hlMinU32 (unpackIntOffsetY c0) (cs.map unpackIntOffsetY)
  let maxY := hlMaxU32 (unpackIntOffsetY c0) (cs.map unpackIntOffsetY)
  let spanX := maxX + 1 - minX
  let spanY := maxY + 1 - minY
  let span := if spanX.toBitVec.slt spanY.toBitVec then spanY else spanX
  let lv := minLevelFn span
  let off := packIntOffset minX minY
  let hp : HLBridgeHeap := { minMacroLevel := minLevelFn, createNodeSize := sizeFn, createNodeTag := tagFn }
  have hlenSlt : (UInt32.ofNat cells.length).toBitVec.slt 0#32 = false := by
    rw [BitVec.slt_eq_decide]
    have hlt : cells.length < 2 ^ 31 := hlen
    have hmod : (UInt32.ofNat cells.length).toBitVec.toInt = (cells.length : Int) := by
      change (BitVec.ofNat 32 cells.length).toInt = _
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have h1 : cells.length % 2 ^ 32 = cells.length := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : 2 * cells.length < 2 ^ 32 := by omega
      simp [h2]
    simp [hmod]
  let st0 := initHLState [(0, .ext (.cellState cells))] hp {}
  let locs30 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    2 (.ext (.offsetSet cells))) 3 (.i32 0)) 4 (.ext (.offsetSet cells))) 5 (.heapRef 0)) 6 (.i32 0)) 7 (.ext (.iterRef 0))
  have h0_30 : ∀ f,
      Jvm.runJvmResFast hlBridgeHooks (f + 27) HashLifeCellStateKt_toHashLifeCellState_prog 0
        HashLifeCellStateKt_toHashLifeCellState_prog st0 =
      Jvm.runJvmResFast hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog 30
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 30)
        ⟨30, [], locs30,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" #[]] },
          { hp with iters := [(0, cells.map (fun p => .ext (.boxedOffset p)))], nextIterId := 1 }⟩ := by
    intro f
    have h0_22 (k : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (k + 19) HashLifeCellStateKt_toHashLifeCellState_prog 0
          HashLifeCellStateKt_toHashLifeCellState_prog st0 =
        Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 22
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 22)
          ⟨22, [.i32 (UInt32.ofNat cells.length), .heapRef 0, .heapRef 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells))) 3 (.i32 0))
              4 (.ext (.offsetSet cells)),
            { objects := #[.instance "java/util/ArrayList" []] }, hp⟩ := rfl
    rw [show f + 27 = (f + 8) + 19 by omega, h0_22 (f + 8)]
    have hstep22 :
        Jvm.stepInstr hlBridgeHooks (.invokespecial "java/util/ArrayList" "<init>" "(I)V")
          ⟨22, [.i32 (UInt32.ofNat cells.length), .heapRef 0, .heapRef 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells))) 3 (.i32 0))
              4 (.ext (.offsetSet cells)),
            { objects := #[.instance "java/util/ArrayList" []] }, hp⟩ =
        .inl (some ⟨23, [.heapRef 0],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.offsetSet cells))) 3 (.i32 0))
            4 (.ext (.offsetSet cells)),
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" #[]] }, hp⟩) := by
      unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric hlBridgeHooks
      exact mkSimpleHooks_stepInvokeSpecial_void
        (args := [.heapRef 0, .i32 (UInt32.ofNat cells.length)]) (rest := [.heapRef 0]) rfl
        (by (conv => lhs; whnf); rw [hlenSlt]; rfl)
    conv => lhs; arg 5; whnf
    rw [show f + 8 = (f + 7) + 1 by omega, hl_fast_step rfl (by simp) hstep22 rfl]
    rfl
  obtain ⟨locs52, hl52_0, hl52_5, hloopX⟩ := hl_toHashLife_xLoop_ind cells #[] locs30 hp
    (22 * cells.length + 130) rfl rfl
  have hl52_0' : locs52 0 = .ext (.cellState cells) := hl52_0
  let locs77 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal locs52 1 (.heapRef 0)) 3 (.ext (.offsetSet cells))) 4 (.i32 0))
    5 (.ext (.offsetSet cells))) 6 (.heapRef 2)) 7 (.i32 0)) 8 (.ext (.iterRef 1))
  have h52_77 : ∀ f,
      Jvm.runJvmResFast hlBridgeHooks (f + 25) HashLifeCellStateKt_toHashLifeCellState_prog 52
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 52)
        ⟨52, [], locs52,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" xArr] },
          { hp with iters := [(0, [])], nextIterId := 1 }⟩ =
      Jvm.runJvmResFast hlBridgeHooks f HashLifeCellStateKt_toHashLifeCellState_prog 77
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 77)
        ⟨77, [], locs77,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" xArr,
                         .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                         .objArray "java/lang/Object" #[]] },
          { hp with iters := [(1, cells.map (fun p => .ext (.boxedOffset p))), (0, [])], nextIterId := 2 }⟩ := by
    intro f
    conv => lhs; arg 5; whnf
    rw [show f + 25 = (f + 24) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl52_5) rfl]
    rw [show f + 24 = (f + 23) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show f + 23 = (f + 22) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show f + 22 = (f + 21) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show f + 21 = (f + 20) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal, hl52_0']; rfl)) rfl]
    have h57_69 (k : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (k + 12) HashLifeCellStateKt_toHashLifeCellState_prog 57
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 57)
          ⟨57, [.ext (.cellState cells)], Jvm.setLocal locs52 1 (.heapRef 0),
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr] },
            { hp with iters := [(0, [])], nextIterId := 1 }⟩ =
        Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 69
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 69)
          ⟨69, [.i32 (UInt32.ofNat cells.length), .heapRef 2, .heapRef 2],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs52 1 (.heapRef 0))
              3 (.ext (.offsetSet cells))) 4 (.i32 0)) 5 (.ext (.offsetSet cells)),
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" []] },
            { hp with iters := [(0, [])], nextIterId := 1 }⟩ := rfl
    change Jvm.runJvmResFast hlBridgeHooks (f + 20) HashLifeCellStateKt_toHashLifeCellState_prog 57
      (HashLifeCellStateKt_toHashLifeCellState_prog.drop 57) _ = _
    rw [show f + 20 = (f + 8) + 12 by omega, h57_69 (f + 8)]
    have hstep69 :
        Jvm.stepInstr hlBridgeHooks (.invokespecial "java/util/ArrayList" "<init>" "(I)V")
          ⟨69, [.i32 (UInt32.ofNat cells.length), .heapRef 2, .heapRef 2],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs52 1 (.heapRef 0))
              3 (.ext (.offsetSet cells))) 4 (.i32 0)) 5 (.ext (.offsetSet cells)),
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" []] },
            { hp with iters := [(0, [])], nextIterId := 1 }⟩ =
        .inl (some ⟨70, [.heapRef 2],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs52 1 (.heapRef 0))
            3 (.ext (.offsetSet cells))) 4 (.i32 0)) 5 (.ext (.offsetSet cells)),
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" xArr,
                         .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                         .objArray "java/lang/Object" #[]] },
          { hp with iters := [(0, [])], nextIterId := 1 }⟩) := by
      unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric hlBridgeHooks
      exact mkSimpleHooks_stepInvokeSpecial_void
        (args := [.heapRef 2, .i32 (UInt32.ofNat cells.length)]) (rest := [.heapRef 2]) rfl
        (by (conv => lhs; whnf); rw [hlenSlt]; rfl)
    conv => lhs; arg 5; whnf
    rw [show f + 8 = (f + 7) + 1 by omega, hl_fast_step rfl (by simp) hstep69 rfl]
    rfl
  obtain ⟨locs99, hl99_0, hl99_1, hl99_6, hloopY⟩ := hl_toHashLife_yLoop_ind cells xArr #[] locs77 hp 102 rfl rfl rfl rfl
  let jh99 : Jvm.JvmHeap HLBridgeExt :=
    { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                   .objArray "java/lang/Object" xArr,
                   .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                   .objArray "java/lang/Object" yArr] }
  let hp99 : HLBridgeHeap := { hp with iters := [(1, []), (0, [])], nextIterId := 2 }
  have hminX : hlMinOrNull xArr.toList = some (.boxedInt minX) := by
    change hlMinOrNull ((c0 :: cs).map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetX p) : HLVal))) = _
    simp only [List.map_cons, hlMinOrNull]
    have hmap : cs.map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetX p) : HLVal)) =
        (cs.map unpackIntOffsetX).map (Jvm.JvmVal.boxedInt : UInt32 → HLVal) := by
      simp [List.map_map]
    rw [hmap, hlFoldBoxedIntMinAux_map]; rfl
  have hmaxX : hlMaxOrNull xArr.toList = some (.boxedInt maxX) := by
    change hlMaxOrNull ((c0 :: cs).map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetX p) : HLVal))) = _
    simp only [List.map_cons, hlMaxOrNull]
    have hmap : cs.map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetX p) : HLVal)) =
        (cs.map unpackIntOffsetX).map (Jvm.JvmVal.boxedInt : UInt32 → HLVal) := by
      simp [List.map_map]
    rw [hmap, hlFoldBoxedIntMaxAux_map]; rfl
  have hminY : hlMinOrNull yArr.toList = some (.boxedInt minY) := by
    change hlMinOrNull ((c0 :: cs).map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetY p) : HLVal))) = _
    simp only [List.map_cons, hlMinOrNull]
    have hmap : cs.map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetY p) : HLVal)) =
        (cs.map unpackIntOffsetY).map (Jvm.JvmVal.boxedInt : UInt32 → HLVal) := by
      simp [List.map_map]
    rw [hmap, hlFoldBoxedIntMinAux_map]; rfl
  have hmaxY : hlMaxOrNull yArr.toList = some (.boxedInt maxY) := by
    change hlMaxOrNull ((c0 :: cs).map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetY p) : HLVal))) = _
    simp only [List.map_cons, hlMaxOrNull]
    have hmap : cs.map (fun p => (Jvm.JvmVal.boxedInt (unpackIntOffsetY p) : HLVal)) =
        (cs.map unpackIntOffsetY).map (Jvm.JvmVal.boxedInt : UInt32 → HLVal) := by
      simp [List.map_map]
    rw [hmap, hlFoldBoxedIntMaxAux_map]; rfl
  have hminXStep : ∀ (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks (.invokestatic "kotlin/collections/CollectionsKt" "minOrNull" "(Ljava/lang/Iterable;)Ljava/lang/Comparable;")
        ⟨105, [.heapRef 0], ls, jh99, hp99⟩ = .inl (some ⟨106, [.boxedInt minX], ls, jh99, hp99⟩) := fun ls => by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric hlBridgeHooks
    exact mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 0]) (rest := []) rfl
      (by conv => lhs; whnf; rw [hminX])
  have hmaxXStep : ∀ (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks (.invokestatic "kotlin/collections/CollectionsKt" "maxOrNull" "(Ljava/lang/Iterable;)Ljava/lang/Comparable;")
        ⟨116, [.heapRef 0], ls, jh99, hp99⟩ = .inl (some ⟨117, [.boxedInt maxX], ls, jh99, hp99⟩) := fun ls => by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric hlBridgeHooks
    exact mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 0]) (rest := []) rfl
      (by conv => lhs; whnf; rw [hmaxX])
  have hminYStep : ∀ (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks (.invokestatic "kotlin/collections/CollectionsKt" "minOrNull" "(Ljava/lang/Iterable;)Ljava/lang/Comparable;")
        ⟨127, [.heapRef 2], ls, jh99, hp99⟩ = .inl (some ⟨128, [.boxedInt minY], ls, jh99, hp99⟩) := fun ls => by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric hlBridgeHooks
    exact mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 2]) (rest := []) rfl
      (by conv => lhs; whnf; rw [hminY])
  have hmaxYStep : ∀ (ls : Nat → HLVal),
      Jvm.stepInstr hlBridgeHooks (.invokestatic "kotlin/collections/CollectionsKt" "maxOrNull" "(Ljava/lang/Iterable;)Ljava/lang/Comparable;")
        ⟨138, [.heapRef 2], ls, jh99, hp99⟩ = .inl (some ⟨139, [.boxedInt maxY], ls, jh99, hp99⟩) := fun ls => by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric hlBridgeHooks
    exact mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 2]) (rest := []) rfl
      (by conv => lhs; whnf; rw [hmaxY])
  have hrawOff :
      UInt64.ofBitVec (minX.toBitVec.signExtend 64) <<< 32 ||| minY.toUInt64 = off := by
    unfold off packIntOffset
    rw [i2l_shl32, u32_toUInt64_and_low32]
  have h99_fin :
      ∃ endSt,
        Jvm.runJvmResFast hlBridgeHooks 102 HashLifeCellStateKt_toHashLifeCellState_prog 99
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 99) ⟨99, [], locs99, jh99, hp99⟩ =
          some (.heapRef 4, endSt) ∧
        hlGetField? endSt.jvmHeap 4 "offset" = some (.i64 off) ∧
        hlGetField? endSt.jvmHeap 4 "macroCell" =
          some (.ext (.macroCell lv (sizeFn cells off lv) (tagFn cells off lv))) := by
    let l105 := Jvm.setLocal locs99 2 (.heapRef 2)
    let l116 := Jvm.setLocal l105 3 (.i32 minX)
    let l127 := Jvm.setLocal l116 4 (.i32 maxX)
    let l138 := Jvm.setLocal l127 5 (.i32 minY)
    let l147 := Jvm.setLocal l138 6 (.i32 maxY)
    have h99_105 :
        Jvm.runJvmResFast hlBridgeHooks 102 HashLifeCellStateKt_toHashLifeCellState_prog 99
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 99) ⟨99, [], locs99, jh99, hp99⟩ =
        Jvm.runJvmResFast hlBridgeHooks 96 HashLifeCellStateKt_toHashLifeCellState_prog 105
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 105) ⟨105, [.heapRef 0], l105, jh99, hp99⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (102 : Nat) = 101 + 1 from rfl, hl_fast_step rfl (by simp) (hl_step_aload hl99_6) rfl]
      rw [show (101 : Nat) = 100 + 1 from rfl, hl_fast_step rfl (by simp) rfl rfl]
      rw [show (100 : Nat) = 99 + 1 from rfl, hl_fast_step rfl (by simp) rfl rfl]
      rw [show (99 : Nat) = 98 + 1 from rfl, hl_fast_step rfl (by simp) rfl rfl]
      rw [show (98 : Nat) = 97 + 1 from rfl, hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal, hl99_1]; rfl)) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 1) HashLifeCellStateKt_toHashLifeCellState_prog 104
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 104) ⟨104, [.heapRef 0], l105, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 105
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 105) ⟨105, [.heapRef 0], l105, jh99, hp99⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (96 + 1) HashLifeCellStateKt_toHashLifeCellState_prog 104
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 104) _ = _
      exact ht 96
    have h105_116 :
        Jvm.runJvmResFast hlBridgeHooks 96 HashLifeCellStateKt_toHashLifeCellState_prog 105
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 105) ⟨105, [.heapRef 0], l105, jh99, hp99⟩ =
        Jvm.runJvmResFast hlBridgeHooks 87 HashLifeCellStateKt_toHashLifeCellState_prog 116
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 116) ⟨116, [.heapRef 0], l116, jh99, hp99⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (96 : Nat) = 95 + 1 from rfl, hl_fast_step rfl (by simp) (hminXStep l105) rfl]
      have hmid (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 6) HashLifeCellStateKt_toHashLifeCellState_prog 106
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 106) ⟨106, [.boxedInt minX], l105, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 114
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 114) ⟨114, [], l116, jh99, hp99⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (89 + 6) HashLifeCellStateKt_toHashLifeCellState_prog 106
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 106) _ = _
      rw [hmid 89]; conv => lhs; arg 5; whnf
      rw [show (89 : Nat) = 88 + 1 from rfl, hl_fast_step rfl (by simp) (hl_step_aload (by simp [l116, l105, Jvm.setLocal, hl99_1]; rfl)) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 1) HashLifeCellStateKt_toHashLifeCellState_prog 115
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 115) ⟨115, [.heapRef 0], l116, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 116
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 116) ⟨116, [.heapRef 0], l116, jh99, hp99⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (87 + 1) HashLifeCellStateKt_toHashLifeCellState_prog 115
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 115) _ = _
      exact ht 87
    have h116_127 :
        Jvm.runJvmResFast hlBridgeHooks 87 HashLifeCellStateKt_toHashLifeCellState_prog 116
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 116) ⟨116, [.heapRef 0], l116, jh99, hp99⟩ =
        Jvm.runJvmResFast hlBridgeHooks 78 HashLifeCellStateKt_toHashLifeCellState_prog 127
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 127) ⟨127, [.heapRef 2], l127, jh99, hp99⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (87 : Nat) = 86 + 1 from rfl, hl_fast_step rfl (by simp) (hmaxXStep l116) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 8) HashLifeCellStateKt_toHashLifeCellState_prog 117
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 117) ⟨117, [.boxedInt maxX], l116, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 127
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 127) ⟨127, [.heapRef 2], l127, jh99, hp99⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (78 + 8) HashLifeCellStateKt_toHashLifeCellState_prog 117
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 117) _ = _
      exact ht 78
    have h127_138 :
        Jvm.runJvmResFast hlBridgeHooks 78 HashLifeCellStateKt_toHashLifeCellState_prog 127
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 127) ⟨127, [.heapRef 2], l127, jh99, hp99⟩ =
        Jvm.runJvmResFast hlBridgeHooks 69 HashLifeCellStateKt_toHashLifeCellState_prog 138
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 138) ⟨138, [.heapRef 2], l138, jh99, hp99⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (78 : Nat) = 77 + 1 from rfl, hl_fast_step rfl (by simp) (hminYStep l127) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 8) HashLifeCellStateKt_toHashLifeCellState_prog 128
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 128) ⟨128, [.boxedInt minY], l127, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 138
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 138) ⟨138, [.heapRef 2], l138, jh99, hp99⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (69 + 8) HashLifeCellStateKt_toHashLifeCellState_prog 128
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 128) _ = _
      exact ht 69
    have h138_147 :
        Jvm.runJvmResFast hlBridgeHooks 69 HashLifeCellStateKt_toHashLifeCellState_prog 138
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 138) ⟨138, [.heapRef 2], l138, jh99, hp99⟩ =
        Jvm.runJvmResFast hlBridgeHooks 62 HashLifeCellStateKt_toHashLifeCellState_prog 147
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 147) ⟨147, [], l147, jh99, hp99⟩ := by
      conv => lhs; arg 5; whnf
      rw [show (69 : Nat) = 68 + 1 from rfl, hl_fast_step rfl (by simp) (hmaxYStep l138) rfl]
      have ht (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 6) HashLifeCellStateKt_toHashLifeCellState_prog 139
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 139) ⟨139, [.boxedInt maxY], l138, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 147
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 147) ⟨147, [], l147, jh99, hp99⟩ := rfl
      change Jvm.runJvmResFast hlBridgeHooks (62 + 6) HashLifeCellStateKt_toHashLifeCellState_prog 139
        (HashLifeCellStateKt_toHashLifeCellState_prog.drop 139) _ = _
      exact ht 62
    have h99_147 := ((h99_105.trans h105_116).trans h116_127).trans (h127_138.trans h138_147)
    have hl147_0 : l147 0 = .ext (.cellState cells) := by
      simp [l147, l138, l127, l116, l105, Jvm.setLocal, hl99_0, locs77, hl52_0, locs30, st0, initHLState, Jvm.initJvmState]
    let l186 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l147
        7 (.i32 span)) 8 (.i32 lv)) 11 (.i32 minX)) 12 (.i32 minY)) 13 (.i32 0))
        14 (.i32 minX)) 15 (.i32 minY)) 16 (.i32 0)) 9 (.i64 off)
    have h147_186 :
        Jvm.runJvmResFast hlBridgeHooks 62 HashLifeCellStateKt_toHashLifeCellState_prog 147
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 147) ⟨147, [], l147, jh99, hp99⟩ =
        Jvm.runJvmResFast hlBridgeHooks 23 HashLifeCellStateKt_toHashLifeCellState_prog 186
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 186) ⟨186, [], l186, jh99, hp99⟩ := by
      have hraw (k : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (k + 39) HashLifeCellStateKt_toHashLifeCellState_prog 147
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 147) ⟨147, [], l147, jh99, hp99⟩ =
          Jvm.runJvmResFast hlBridgeHooks k HashLifeCellStateKt_toHashLifeCellState_prog 186
            (HashLifeCellStateKt_toHashLifeCellState_prog.drop 186)
            ⟨186, [],
              Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l147
                  7 (.i32 span)) 8 (.i32 lv)) 11 (.i32 minX)) 12 (.i32 minY)) 13 (.i32 0))
                  14 (.i32 minX)) 15 (.i32 minY)) 16 (.i32 0))
                9 (.i64 (UInt64.ofBitVec (minX.toBitVec.signExtend 64) <<< 32 ||| minY.toUInt64)),
              jh99, hp99⟩ := rfl
      rw [show (62 : Nat) = 23 + 39 from rfl, hraw 23, hrawOff]
    have h186_end :
        Jvm.runJvmResFast hlBridgeHooks 23 HashLifeCellStateKt_toHashLifeCellState_prog 186
          (HashLifeCellStateKt_toHashLifeCellState_prog.drop 186) ⟨186, [], l186, jh99, hp99⟩ =
        some (.heapRef 4,
          ⟨197, [.heapRef 4], Jvm.setLocal l186 11 (.ext (.macroCell lv (sizeFn cells off lv) (tagFn cells off lv))),
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" xArr,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object" yArr,
                           .instance hlStateCls [("offset", .i64 off),
                             ("macroCell", .ext (.macroCell lv (sizeFn cells off lv) (tagFn cells off lv)))]] },
            hp99⟩) := by
      conv => lhs; arg 5; whnf
      rw [show (23 : Nat) = 22 + 1 from rfl,
        hl_fast_step rfl (by simp) (hl_step_aload (by simp [l186, Jvm.setLocal, hl147_0]; rfl)) rfl]
      rfl
    exact ⟨_, (h99_147.trans h147_186).trans h186_end, rfl, rfl⟩
  obtain ⟨endSt, hfin, hoff, hmc⟩ := h99_fin
  refine ⟨4, endSt, ?_, hoff, hmc⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl
  rw [show 44 * cells.length + 160 = ((22 * cells.length + 3 + (22 * cells.length + 130)) + 27) by omega]
  rw [h0_30]
  rw [show ((#[] : Array HLVal) ++ (cells.map (fun p => Jvm.JvmVal.boxedInt (unpackIntOffsetX p))).toArray) = xArr by
    simp [xArr]] at hloopX
  rw [hloopX]
  rw [show 22 * cells.length + 130 = (22 * cells.length + 3 + 102) + 25 by omega]
  rw [h52_77]
  rw [show ((#[] : Array HLVal) ++ (cells.map (fun p => Jvm.JvmVal.boxedInt (unpackIntOffsetY p))).toArray) = yArr by
    simp [yArr]] at hloopY
  rw [hloopY]
  exact hfin

end Algorithm.KotlinJvmVerification
