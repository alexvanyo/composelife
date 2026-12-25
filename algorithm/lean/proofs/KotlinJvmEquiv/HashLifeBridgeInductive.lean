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

/-! ### Universally quantified `MacroCell.CellNode.containsAll` proof -/

/-- Pure specification of `MacroCell.jb.kt`'s `CellNode.containsAll(targets)` quadrant
partitioning, coordinate shifts `(-half, 0)` / `(0, -half)` / `(-half, -half)`, child-tag
routing `(nw, ne, sw, se)`, and 4-way short-circuit conjunction. -/
def cellNodeContainsAllSpec (lv : UInt32) (nw ne sw se : Nat)
    (cFn : Nat → List UInt64 → Bool) (xs : List UInt64) : Bool :=
  let half := (1 : UInt32) <<< (lv - 1)
  let negHalf := -half
  let north := xs.filter (fun p => (unpackIntOffsetY p).toBitVec.slt half.toBitVec)
  let south := xs.filter (fun p => !((unpackIntOffsetY p).toBitVec.slt half.toBitVec))
  let nwList := north.filter (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec)
  let neList := north.filter (fun p => !((unpackIntOffsetX p).toBitVec.slt half.toBitVec))
  let swList := south.filter (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec)
  let seList := south.filter (fun p => !((unpackIntOffsetX p).toBitVec.slt half.toBitVec))
  cFn nw nwList &&
    cFn ne (neList.map (fun p => addIntOffset p (packIntOffset negHalf 0))) &&
    cFn sw (swList.map (fun p => addIntOffset p (packIntOffset 0 negHalf))) &&
    cFn se (seList.map (fun p => addIntOffset p (packIntOffset negHalf negHalf)))

private theorem hl_packIntOffset_i2l (x y : UInt32) :
    UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< ((32 : UInt32).toUInt64 &&& 63) |||
      y.toUInt64 = packIntOffset x y := by
  unfold packIntOffset
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  have hsh : ((32 : UInt32).toUInt64 &&& 63) = 32 := rfl
  rw [hsh]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and,
    UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  have hlow : ∀ (j : Nat), j < 32 → (4294967295 : UInt64).toBitVec.getLsbD j = true := by
    have hall : ∀ (j : Fin 32), (4294967295 : UInt64).toBitVec.getLsbD j.val = true := by decide
    intro j hj; exact hall ⟨j, hj⟩
  have hhigh : ∀ (j : Nat), 32 ≤ j → j < 64 → (4294967295 : UInt64).toBitVec.getLsbD j = false := by
    have hall : ∀ (j : Fin 32), (4294967295 : UInt64).toBitVec.getLsbD (32 + j.val) = false := by decide
    intro j hj1 hj2
    have := hall ⟨j - 32, by omega⟩
    rwa [show 32 + (j - 32) = j by omega] at this
  by_cases hi : i < 32
  · have hlo : (4294967295#64 : BitVec 64)[i]'hi64 = true := by
      rw [← BitVec.getLsbD_eq_getElem]; exact hlow i hi
    simp [hi, hi64, hlo]
  · have hlt : i - 32 < 32 := by omega
    have hhi : (4294967295#64 : BitVec 64)[i]'hi64 = false := by
      rw [← BitVec.getLsbD_eq_getElem]; exact hhigh i (by omega) hi64
    have hgt : y.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge y.toBitVec i (by omega)
    simp [hi, hi64, hlt, hhi, hgt, BitVec.getElem_signExtend]

private theorem hl_mapM_unbox_boxedOffset (xs : List UInt64) :
    (xs.map (fun p => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset p))).mapM
      (fun | .ext (.boxedOffset p) => some p | _ => none) = some xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih => simp [ih]

private theorem hl_filter_partition_len {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem hl_list_drop_succ_eq {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih i' (by simp at hi; omega)

private theorem hl_u32_slt_iff_not_sle (a b : UInt32) :
    b.toBitVec.sle a.toBitVec = !a.toBitVec.slt b.toBitVec := by
  rw [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
  by_cases h : a.toBitVec.toInt < b.toBitVec.toInt
  · simp [decide_eq_true h, decide_eq_false (by omega : ¬(b.toBitVec.toInt ≤ a.toBitVec.toInt))]
  · simp [decide_eq_false h, decide_eq_true (by omega : b.toBitVec.toInt ≤ a.toBitVec.toInt)]

private theorem hl_fast_ifeq_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {v : UInt32} {srest : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : (v == 0) = true) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  have hiz : hlBridgeHooks.isZero? (.i32 v) = some (v == 0) := rfl
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, hiz, h]

private theorem hl_fast_ifeq_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {v : UInt32} {srest : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (h : (v == 0) = false) :
    Jvm.runJvmResFast hlBridgeHooks (f + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  have hiz : hlBridgeHooks.isZero? (.i32 v) = some (v == 0) := rfl
  rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
  simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, hiz, h,
    Bool.false_eq_true]

private theorem hl_containsAll_inBounds_loop
    (lv : UInt32) (cFn : Nat → List UInt64 → Bool) :
    ∀ (rem : List UInt64) (locs : Nat → HLVal) (f : Nat),
      locs 2 = .i32 lv →
      locs 5 = .ext (.iterRef 0) →
      (∀ p ∈ rem, hlInDim (unpackIntOffsetX p) ((1 : UInt32) <<< lv) = true ∧
                  hlInDim (unpackIntOffsetY p) ((1 : UInt32) <<< lv) = true) →
      ∃ locs',
        (∀ i, i ≤ 4 → locs' i = locs i) ∧
        Jvm.runJvmResFast hlBridgeHooks (f + 46 * rem.length + 5) MacroCell_jbKt_containsAll_1_prog 58
          (MacroCell_jbKt_containsAll_1_prog.drop 58)
          ⟨58, [], locs, {},
            { iters := [(0, rem.map (fun p => .ext (.boxedOffset p)))],
              nextIterId := 1, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog 118
          (MacroCell_jbKt_containsAll_1_prog.drop 118)
          ⟨118, [], locs', {}, { iters := [(0, [])], nextIterId := 1, containsAllFn := cFn }⟩
  | [], locs, f, _, h5, _ => by
    refine ⟨locs, fun _ _ => rfl, ?_⟩
    have hlocs : locs = Jvm.setLocal locs 5 (.ext (.iterRef 0)) := by
      funext i; unfold Jvm.setLocal; split
      · rename_i heq; subst heq; exact h5
      · rfl
    rw [hlocs]; rfl
  | p :: rest, locs, f, h2, h5, hIn => by
    have hpIn := hIn p List.mem_cons_self
    simp only [hlInDim, Bool.and_eq_true, Bool.not_eq_true'] at hpIn
    obtain ⟨⟨hx0, hxD⟩, ⟨hy0, hyD⟩⟩ := hpIn
    have hxDsle : (((1 : UInt32) <<< lv).toBitVec.sle (unpackIntOffsetX p).toBitVec) = false := by
      rw [hl_u32_slt_iff_not_sle, hxD]; rfl
    have hyDsle : (((1 : UInt32) <<< lv).toBitVec.sle (unpackIntOffsetY p).toBitVec) = false := by
      rw [hl_u32_slt_iff_not_sle, hyD]; rfl
    have hshl : (1 : UInt32) <<< (lv &&& 31) = (1 : UInt32) <<< lv := u32_shl_and31 1 lv
    let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      6 (.ext (.boxedOffset p))) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 ((1 : UInt32) <<< lv)))
      11 (.i32 (unpackIntOffsetX p))
    let locs2 := Jvm.setLocal (Jvm.setLocal locs1
      10 (.i32 ((1 : UInt32) <<< lv))) 11 (.i32 (unpackIntOffsetY p))
    have hlocs : locs = Jvm.setLocal (Jvm.setLocal locs 2 (.i32 lv)) 5 (.ext (.iterRef 0)) := by
      funext i; unfold Jvm.setLocal
      rcases i with _ | _ | _ | _ | _ | _ | n <;> simp_all
    have hstep1 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 21) MacroCell_jbKt_containsAll_1_prog 58
          (MacroCell_jbKt_containsAll_1_prog.drop 58)
          ⟨58, [], Jvm.setLocal (Jvm.setLocal locs 2 (.i32 lv)) 5 (.ext (.iterRef 0)), {},
            { iters := [(0, .ext (.boxedOffset p) :: rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 79
          (MacroCell_jbKt_containsAll_1_prog.drop 79)
          ⟨79, [.i32 (unpackIntOffsetX p), .i32 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal locs 2 (.i32 lv)) 5 (.ext (.iterRef 0)))
              6 (.ext (.boxedOffset p))) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 ((1 : UInt32) <<< (lv &&& 31))))
              11 (.i32 (unpackIntOffsetX p)),
            {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ := rfl
    have hstep2 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 2) MacroCell_jbKt_containsAll_1_prog 80
          (MacroCell_jbKt_containsAll_1_prog.drop 80)
          ⟨80, [], locs1, {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 82
          (MacroCell_jbKt_containsAll_1_prog.drop 82)
          ⟨82, [.i32 ((1 : UInt32) <<< lv), .i32 (unpackIntOffsetX p)], locs1, {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ := rfl
    have hstep3 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 12) MacroCell_jbKt_containsAll_1_prog 83
          (MacroCell_jbKt_containsAll_1_prog.drop 83)
          ⟨83, [], Jvm.setLocal locs1 2 (.i32 lv), {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 98
          (MacroCell_jbKt_containsAll_1_prog.drop 98)
          ⟨98, [.i32 (unpackIntOffsetY p), .i32 0],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 2 (.i32 lv))
              10 (.i32 ((1 : UInt32) <<< (lv &&& 31)))) 11 (.i32 (unpackIntOffsetY p)),
            {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ := rfl
    have hstep4 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 2) MacroCell_jbKt_containsAll_1_prog 99
          (MacroCell_jbKt_containsAll_1_prog.drop 99)
          ⟨99, [], locs2, {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 101
          (MacroCell_jbKt_containsAll_1_prog.drop 101)
          ⟨101, [.i32 ((1 : UInt32) <<< lv), .i32 (unpackIntOffsetY p)], locs2, {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ := rfl
    have hstep5 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 5) MacroCell_jbKt_containsAll_1_prog 102
          (MacroCell_jbKt_containsAll_1_prog.drop 102)
          ⟨102, [], locs2, {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 58
          (MacroCell_jbKt_containsAll_1_prog.drop 58)
          ⟨58, [], locs2, {},
            { iters := [(0, rest.map (fun q => .ext (.boxedOffset q)))],
              nextIterId := 1, containsAllFn := cFn }⟩ := rfl
    have hlocs1_eq :
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal locs 2 (.i32 lv)) 5 (.ext (.iterRef 0)))
          6 (.ext (.boxedOffset p))) 7 (.i64 p)) 9 (.i32 0)) 10 (.i32 ((1 : UInt32) <<< (lv &&& 31))))
          11 (.i32 (unpackIntOffsetX p)) = locs1 := by
      rw [hshl, ← hlocs]
    have hlocs1_2 : locs1 = Jvm.setLocal locs1 2 (.i32 lv) := by
      funext i; unfold Jvm.setLocal
      by_cases hi : i = 2
      · subst hi; simp [locs1, Jvm.setLocal, h2]
      · simp [hi]
    have hlocs2_eq :
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 2 (.i32 lv))
          10 (.i32 ((1 : UInt32) <<< (lv &&& 31)))) 11 (.i32 (unpackIntOffsetY p)) = locs2 := by
      rw [hshl, ← hlocs1_2]
    have hx0' : (unpackIntOffsetX p).toBitVec.slt (0 : UInt32).toBitVec = false := hx0
    have hy0' : (unpackIntOffsetY p).toBitVec.slt (0 : UInt32).toBitVec = false := hy0
    obtain ⟨locs', hpres, hrec⟩ := hl_containsAll_inBounds_loop lv cFn rest locs2 f
      (by simp [locs2, locs1, Jvm.setLocal, h2])
      (by simp [locs2, locs1, Jvm.setLocal, h5])
      (fun q hq => hIn q (List.mem_cons_of_mem p hq))
    refine ⟨locs', fun i hi => ?_, ?_⟩
    · have : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by omega
      rw [hpres i hi]; simp [locs2, locs1, Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
    · simp only [List.length_cons, List.map_cons]
      rw [show f + 46 * (rest.length + 1) + 5 = (f + 46 * rest.length + 5 + 25) + 21 by omega]
      conv => lhs; rw [hlocs]
      rw [hstep1, hlocs1_eq]
      rw [show MacroCell_jbKt_containsAll_1_prog.drop 79 =
          .if_icmpgt 87 :: MacroCell_jbKt_containsAll_1_prog.drop 80 from rfl]
      rw [show f + 46 * rest.length + 5 + 25 = (f + 46 * rest.length + 5 + 24) + 1 by omega]
      rw [hl_fast_if_icmpgt_fallthrough hx0']
      rw [show f + 46 * rest.length + 5 + 24 = (f + 46 * rest.length + 5 + 22) + 2 by omega, hstep2]
      rw [show MacroCell_jbKt_containsAll_1_prog.drop 82 =
          .if_icmpge 85 :: MacroCell_jbKt_containsAll_1_prog.drop 83 from rfl]
      rw [show f + 46 * rest.length + 5 + 22 = (f + 46 * rest.length + 5 + 21) + 1 by omega]
      rw [hl_fast_if_icmpge_fallthrough hxDsle]
      rw [show f + 46 * rest.length + 5 + 21 = (f + 46 * rest.length + 5 + 9) + 12 by omega]
      conv => lhs; rw [hlocs1_2]
      rw [hstep3, hlocs2_eq]
      rw [show MacroCell_jbKt_containsAll_1_prog.drop 98 =
          .if_icmpgt 106 :: MacroCell_jbKt_containsAll_1_prog.drop 99 from rfl]
      rw [show f + 46 * rest.length + 5 + 9 = (f + 46 * rest.length + 5 + 8) + 1 by omega]
      rw [hl_fast_if_icmpgt_fallthrough hy0']
      rw [show f + 46 * rest.length + 5 + 8 = (f + 46 * rest.length + 5 + 6) + 2 by omega, hstep4]
      rw [show MacroCell_jbKt_containsAll_1_prog.drop 101 =
          .if_icmpge 104 :: MacroCell_jbKt_containsAll_1_prog.drop 102 from rfl]
      rw [show f + 46 * rest.length + 5 + 6 = (f + 46 * rest.length + 5 + 5) + 1 by omega]
      rw [hl_fast_if_icmpge_fallthrough hyDsle]
      rw [show f + 46 * rest.length + 5 + 5 = (f + 46 * rest.length + 5) + 5 by omega, hstep5]
      exact hrec

private theorem hl_containsAll_partNS_loop
    (half : UInt32) (cFn : Nat → List UInt64 → Bool) :
    ∀ (rem accN accS : List UInt64) (locs : Nat → HLVal) (f extra : Nat),
      locs 3 = .i32 half →
      locs 7 = .heapRef 0 →
      locs 8 = .heapRef 2 →
      locs 9 = .ext (.iterRef 1) →
      ∃ locs' extra',
        (∀ i, i ≤ 8 → locs' i = locs i) ∧
        Jvm.runJvmResFast hlBridgeHooks (f + 25 * rem.length + 3 + extra) MacroCell_jbKt_containsAll_1_prog 140
          (MacroCell_jbKt_containsAll_1_prog.drop 140)
          ⟨140, [], locs,
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object" (accN.map (fun p => .ext (.boxedOffset p))).toArray,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object" (accS.map (fun p => .ext (.boxedOffset p))).toArray] },
            { iters := [(1, rem.map (fun p => .ext (.boxedOffset p))), (0, [])],
              nextIterId := 2, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks (f + extra') MacroCell_jbKt_containsAll_1_prog 169
          (MacroCell_jbKt_containsAll_1_prog.drop 169)
          ⟨169, [], locs',
            { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                           .objArray "java/lang/Object"
                             ((accN ++ rem.filter (fun p => (unpackIntOffsetY p).toBitVec.slt half.toBitVec)).map
                               (fun p => .ext (.boxedOffset p))).toArray,
                           .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                           .objArray "java/lang/Object"
                             ((accS ++ rem.filter (fun p => !((unpackIntOffsetY p).toBitVec.slt half.toBitVec))).map
                               (fun p => .ext (.boxedOffset p))).toArray] },
            { iters := [(1, []), (0, [])], nextIterId := 2, containsAllFn := cFn }⟩
  | [], accN, accS, locs, f, extra, _, _, _, h9 => by
    refine ⟨locs, extra, fun _ _ => rfl, ?_⟩
    have hlocs : locs = Jvm.setLocal locs 9 (.ext (.iterRef 1)) := by
      funext i; unfold Jvm.setLocal; split
      · rename_i heq; subst heq; exact h9
      · rfl
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.filter_nil, List.append_nil]
    rw [show f + 3 + extra = (f + extra) + 3 by omega, hlocs]
    rfl
  | p :: rest, accN, accS, locs, f, extra, h3, h7, h8, h9 => by
    have hlocs : locs = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
        3 (.i32 half)) 7 (.heapRef 0)) 8 (.heapRef 2)) 9 (.ext (.iterRef 1)) := by
      funext i; unfold Jvm.setLocal
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp_all
    let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      10 (.ext (.boxedOffset p))) 11 (.i64 p)) 13 (.i32 0)
    have hlocs1_eq :
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
            3 (.i32 half)) 7 (.heapRef 0)) 8 (.heapRef 2)) 9 (.ext (.iterRef 1)))
          10 (.ext (.boxedOffset p))) 11 (.i64 p)) 13 (.i32 0) = locs1 := by
      rw [← hlocs]
    let jh0 : Jvm.JvmHeap HLBridgeExt :=
      { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                     .objArray "java/lang/Object" (accN.map (fun q => .ext (.boxedOffset q))).toArray,
                     .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                     .objArray "java/lang/Object" (accS.map (fun q => .ext (.boxedOffset q))).toArray] }
    have hpre (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 15) MacroCell_jbKt_containsAll_1_prog 140
          (MacroCell_jbKt_containsAll_1_prog.drop 140)
          ⟨140, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
              3 (.i32 half)) 7 (.heapRef 0)) 8 (.heapRef 2)) 9 (.ext (.iterRef 1)),
            jh0,
            { iters := [(1, .ext (.boxedOffset p) :: rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
              nextIterId := 2, containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 155
          (MacroCell_jbKt_containsAll_1_prog.drop 155)
          ⟨155, [.i32 half, .i32 (unpackIntOffsetY p)], locs1, jh0,
            { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
              nextIterId := 2, containsAllFn := cFn }⟩ := by
      rw [← hlocs1_eq]; rfl
    have hlocs1_78 : locs1 = Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2) := by
      funext i
      by_cases hi8 : i = 8
      · subst hi8; simp [locs1, Jvm.setLocal, h8]
      · by_cases hi7 : i = 7
        · subst hi7; simp [locs1, Jvm.setLocal, h7]
        · simp [Jvm.setLocal, hi8, hi7]
    cases hy : (unpackIntOffsetY p).toBitVec.slt half.toBitVec
    · have hsle : half.toBitVec.sle (unpackIntOffsetY p).toBitVec = true := by
        rw [hl_u32_slt_iff_not_sle, hy]; rfl
      have hpostS (g : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog 158
            (MacroCell_jbKt_containsAll_1_prog.drop 158)
            ⟨158, [], Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2), jh0,
              { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
                nextIterId := 2, containsAllFn := cFn }⟩ =
          Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 140
            (MacroCell_jbKt_containsAll_1_prog.drop 140)
            ⟨140, [], locs1,
              { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                             .objArray "java/lang/Object" (accN.map (fun q => .ext (.boxedOffset q))).toArray,
                             .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                             .objArray "java/lang/Object"
                               ((accS ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray] },
              { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
                nextIterId := 2, containsAllFn := cFn }⟩ := by
        have hp10 : Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2) 10 =
            .ext (.boxedOffset p) := by simp [locs1, Jvm.setLocal]
        have h10w : Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2) =
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2))
              10 (.ext (.boxedOffset p)) := by
          funext i
          by_cases hi10 : i = 10
          · subst hi10; simp only [Jvm.setLocal, ↓reduceIte]; exact hp10
          · simp only [Jvm.setLocal, hi10, ↓reduceIte]
        have hpush : ((accS.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset p))) =
            ((accS ++ [p]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by
          simp [List.map_append]
        conv => lhs; rw [h10w]
        change Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 140
            (MacroCell_jbKt_containsAll_1_prog.drop 140)
            ⟨140, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2))
              10 (.ext (.boxedOffset p)),
              { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                             .objArray "java/lang/Object" (accN.map (fun q => .ext (.boxedOffset q))).toArray,
                             .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                             .objArray "java/lang/Object"
                               ((accS.map (fun q => .ext (.boxedOffset q))).toArray.push (.ext (.boxedOffset p)))] },
              { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
                nextIterId := 2, containsAllFn := cFn }⟩ = _
        rw [← h10w, ← hlocs1_78, hpush]
      obtain ⟨locs', extra', hpres, hrec⟩ := hl_containsAll_partNS_loop half cFn rest accN (accS ++ [p]) locs1
        f (extra + 2)
        (by simp [locs1, Jvm.setLocal, h3]) (by simp [locs1, Jvm.setLocal, h7])
        (by simp [locs1, Jvm.setLocal, h8]) (by simp [locs1, Jvm.setLocal, h9])
      refine ⟨locs', extra', fun i hi => ?_, ?_⟩
      · have h10 : i ≠ 10 := by omega
        have h11 : i ≠ 11 := by omega
        have h13 : i ≠ 13 := by omega
        rw [hpres i hi]; simp [locs1, Jvm.setLocal, h10, h11, h13]
      · simp only [List.length_cons, List.map_cons, List.filter_cons, hy, Bool.false_eq_true,
          Bool.not_false, ↓reduceIte, List.append_assoc, List.singleton_append] at hrec ⊢
        rw [show f + 25 * (rest.length + 1) + 3 + extra =
            (f + 25 * rest.length + 3 + (extra + 2) + 8) + 15 by omega]
        conv => lhs; rw [hlocs]
        rw [hpre]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 155 =
            .if_icmpge 158 :: MacroCell_jbKt_containsAll_1_prog.drop 156 from rfl]
        rw [show f + 25 * rest.length + 3 + (extra + 2) + 8 =
            (f + 25 * rest.length + 3 + (extra + 2) + 7) + 1 by omega]
        rw [hl_fast_if_icmpge_branch hsle]
        conv => lhs; rw [hlocs1_78]
        rw [hpostS]
        exact hrec
    · have hsle : half.toBitVec.sle (unpackIntOffsetY p).toBitVec = false := by
        rw [hl_u32_slt_iff_not_sle, hy]; rfl
      have hpostN (g : Nat) :
          Jvm.runJvmResFast hlBridgeHooks (g + 9) MacroCell_jbKt_containsAll_1_prog 156
            (MacroCell_jbKt_containsAll_1_prog.drop 156)
            ⟨156, [], Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2), jh0,
              { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
                nextIterId := 2, containsAllFn := cFn }⟩ =
          Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 140
            (MacroCell_jbKt_containsAll_1_prog.drop 140)
            ⟨140, [], locs1,
              { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                             .objArray "java/lang/Object"
                               ((accN ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray,
                             .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                             .objArray "java/lang/Object" (accS.map (fun q => .ext (.boxedOffset q))).toArray] },
              { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
                nextIterId := 2, containsAllFn := cFn }⟩ := by
        have hp10 : Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2) 10 =
            .ext (.boxedOffset p) := by simp [locs1, Jvm.setLocal]
        have h10w : Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2) =
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2))
              10 (.ext (.boxedOffset p)) := by
          funext i
          by_cases hi10 : i = 10
          · subst hi10; simp only [Jvm.setLocal, ↓reduceIte]; exact hp10
          · simp only [Jvm.setLocal, hi10, ↓reduceIte]
        have hpush : ((accN.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset p))) =
            ((accN ++ [p]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by
          simp [List.map_append]
        conv => lhs; rw [h10w]
        change Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 140
            (MacroCell_jbKt_containsAll_1_prog.drop 140)
            ⟨140, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 7 (.heapRef 0)) 8 (.heapRef 2))
              10 (.ext (.boxedOffset p)),
              { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                             .objArray "java/lang/Object"
                               ((accN.map (fun q => .ext (.boxedOffset q))).toArray.push (.ext (.boxedOffset p))),
                             .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                             .objArray "java/lang/Object" (accS.map (fun q => .ext (.boxedOffset q))).toArray] },
              { iters := [(1, rest.map (fun q => .ext (.boxedOffset q))), (0, [])],
                nextIterId := 2, containsAllFn := cFn }⟩ = _
        rw [← h10w, ← hlocs1_78, hpush]
      obtain ⟨locs', extra', hpres, hrec⟩ := hl_containsAll_partNS_loop half cFn rest (accN ++ [p]) accS locs1
        f extra
        (by simp [locs1, Jvm.setLocal, h3]) (by simp [locs1, Jvm.setLocal, h7])
        (by simp [locs1, Jvm.setLocal, h8]) (by simp [locs1, Jvm.setLocal, h9])
      refine ⟨locs', extra', fun i hi => ?_, ?_⟩
      · have h10 : i ≠ 10 := by omega
        have h11 : i ≠ 11 := by omega
        have h13 : i ≠ 13 := by omega
        rw [hpres i hi]; simp [locs1, Jvm.setLocal, h10, h11, h13]
      · simp only [List.length_cons, List.map_cons, List.filter_cons, hy, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append] at hrec ⊢
        rw [show f + 25 * (rest.length + 1) + 3 + extra =
            (f + 25 * rest.length + 3 + extra + 10) + 15 by omega]
        conv => lhs; rw [hlocs]
        rw [hpre]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 155 =
            .if_icmpge 158 :: MacroCell_jbKt_containsAll_1_prog.drop 156 from rfl]
        rw [show f + 25 * rest.length + 3 + extra + 10 =
            (f + 25 * rest.length + 3 + extra + 9) + 1 by omega]
        rw [hl_fast_if_icmpge_fallthrough hsle]
        conv => lhs; rw [hlocs1_78]
        rw [hpostN]
        exact hrec

private theorem hl_containsAll_partArr_loop
    (startPc brPc falsePc exitPc : Nat)
    (itSlot elemSlot unboxSlot tmpSlot lSlot rSlot : Nat)
    (srcArrAddr itAddr lArrAddr rArrAddr : Nat)
    (half : UInt32) (src : List UInt64) (hsrcLen : src.length < 2 ^ 31)
    (hp : HLBridgeHeap)
    (hstepExit : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (idx : UInt32),
      locs itSlot = .heapRef itAddr →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      idx.toNat = src.length →
      Jvm.runJvmResFast hlBridgeHooks (g + 3) MacroCell_jbKt_containsAll_1_prog startPc
        (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog exitPc
        (MacroCell_jbKt_containsAll_1_prog.drop exitPc) ⟨exitPc, [], locs, jh, hp⟩)
    (hstepBody : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (idx : UInt32) (hlt : idx.toNat < src.length),
      locs 3 = .i32 half →
      locs itSlot = .heapRef itAddr →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      let p := src[idx.toNat]'hlt
      let jh1 := jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])
      let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
        elemSlot (.ext (.boxedOffset p))) unboxSlot (.i64 p)) tmpSlot (.i32 0)
      Jvm.runJvmResFast hlBridgeHooks (g + 15) MacroCell_jbKt_containsAll_1_prog startPc
        (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog brPc
        (.if_icmpge falsePc :: MacroCell_jbKt_containsAll_1_prog.drop (brPc + 1))
        ⟨brPc, [.i32 half, .i32 (unpackIntOffsetX p)], locs1, jh1, hp⟩)
    (hstepTrue : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (p : UInt64) (accL : List UInt64),
      locs elemSlot = .ext (.boxedOffset p) →
      jh.get? lArrAddr = some (.objArray "java/lang/Object" (accL.map (fun q => .ext (.boxedOffset q))).toArray) →
      (∃ lListAddr, locs lSlot = .heapRef lListAddr ∧
        jh.get? lListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef lArrAddr)])) →
      Jvm.runJvmResFast hlBridgeHooks (g + 9) MacroCell_jbKt_containsAll_1_prog (brPc + 1)
        (MacroCell_jbKt_containsAll_1_prog.drop (brPc + 1)) ⟨brPc + 1, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog startPc
        (MacroCell_jbKt_containsAll_1_prog.drop startPc)
        ⟨startPc, [], locs,
          jh.set lArrAddr (.objArray "java/lang/Object" ((accL ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray),
          hp⟩)
    (hstepFalse : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (p : UInt64) (accR : List UInt64),
      locs elemSlot = .ext (.boxedOffset p) →
      jh.get? rArrAddr = some (.objArray "java/lang/Object" (accR.map (fun q => .ext (.boxedOffset q))).toArray) →
      (∃ rListAddr, locs rSlot = .heapRef rListAddr ∧
        jh.get? rListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef rArrAddr)])) →
      Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog falsePc
        (MacroCell_jbKt_containsAll_1_prog.drop falsePc) ⟨falsePc, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog startPc
        (MacroCell_jbKt_containsAll_1_prog.drop startPc)
        ⟨startPc, [], locs,
          jh.set rArrAddr (.objArray "java/lang/Object" ((accR ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray),
          hp⟩)
    (hdisjSlot : ∀ s, s ∈ [elemSlot, unboxSlot, tmpSlot] → s ≠ 3 ∧ s ≠ itSlot ∧ s ≠ lSlot ∧ s ≠ rSlot)
    (hdisjEU : elemSlot ≠ unboxSlot ∧ elemSlot ≠ tmpSlot)
    (haddrNe : itAddr ≠ srcArrAddr ∧ itAddr ≠ lArrAddr ∧ itAddr ≠ rArrAddr ∧
      srcArrAddr ≠ lArrAddr ∧ srcArrAddr ≠ rArrAddr ∧ lArrAddr ≠ rArrAddr) :
    ∀ (k : Nat) (idx : UInt32) (accL accR : List UInt64) (locs : Nat → HLVal)
      (jh : Jvm.JvmHeap HLBridgeExt) (f extra : Nat)
      (lListAddr rListAddr : Nat),
      idx.toNat + k = src.length →
      locs 3 = .i32 half →
      locs itSlot = .heapRef itAddr →
      locs lSlot = .heapRef lListAddr →
      locs rSlot = .heapRef rListAddr →
      lListAddr ≠ itAddr ∧ lListAddr ≠ lArrAddr ∧ lListAddr ≠ rArrAddr →
      rListAddr ≠ itAddr ∧ rListAddr ≠ lArrAddr ∧ rListAddr ≠ rArrAddr →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      jh.get? lListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef lArrAddr)]) →
      jh.get? rListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef rArrAddr)]) →
      jh.get? lArrAddr = some (.objArray "java/lang/Object" (accL.map (fun q => .ext (.boxedOffset q))).toArray) →
      jh.get? rArrAddr = some (.objArray "java/lang/Object" (accR.map (fun q => .ext (.boxedOffset q))).toArray) →
      itAddr < jh.objects.size ∧ lArrAddr < jh.objects.size ∧ rArrAddr < jh.objects.size →
      ∃ locs' jh' extra',
        (∀ i, i ≠ elemSlot → i ≠ unboxSlot → i ≠ tmpSlot → locs' i = locs i) ∧
        jh'.objects.size = jh.objects.size ∧
        (∀ a, a ≠ itAddr → a ≠ lArrAddr → a ≠ rArrAddr → jh'.get? a = jh.get? a) ∧
        jh'.get? lArrAddr = some (.objArray "java/lang/Object"
          ((accL ++ (src.drop idx.toNat).filter (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec)).map
            (fun q => .ext (.boxedOffset q))).toArray) ∧
        jh'.get? rArrAddr = some (.objArray "java/lang/Object"
          ((accR ++ (src.drop idx.toNat).filter (fun p => !((unpackIntOffsetX p).toBitVec.slt half.toBitVec))).map
            (fun q => .ext (.boxedOffset q))).toArray) ∧
        Jvm.runJvmResFast hlBridgeHooks (f + 25 * k + 3 + extra) MacroCell_jbKt_containsAll_1_prog startPc
          (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks (f + extra') MacroCell_jbKt_containsAll_1_prog exitPc
          (MacroCell_jbKt_containsAll_1_prog.drop exitPc) ⟨exitPc, [], locs', jh', hp⟩ := by
  intro k
  induction k with
  | zero =>
    intro idx accL accR locs jh f extra lListAddr rListAddr hk _ hit _ _ _ _ hjit hjsrc _ _ hjl hjr _
    have hidxEq : idx.toNat = src.length := by omega
    have hdrop : src.drop idx.toNat = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨locs, jh, extra, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl,
      by simp [hdrop, hjl], by simp [hdrop, hjr], ?_⟩
    rw [show f + 25 * 0 + 3 + extra = (f + extra) + 3 by omega]
    exact hstepExit (f + extra) locs jh idx hit hjit hjsrc hidxEq
  | succ k ih =>
    intro idx accL accR locs jh f extra lListAddr rListAddr hk h3 hit hl hr hll hrr hjit hjsrc hjlL hjrL hjl hjr hsz
    have hlt : idx.toNat < src.length := by omega
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
    let p := src[idx.toNat]'hlt
    have hdrop : src.drop idx.toNat = p :: src.drop (idx + 1).toNat := by
      rw [hidx1]; exact hl_list_drop_succ_eq src idx.toNat hlt
    let jh1 := jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])
    let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      elemSlot (.ext (.boxedOffset p))) unboxSlot (.i64 p)) tmpSlot (.i32 0)
    have hgetSet : ∀ (h : Jvm.JvmHeap HLBridgeExt) (a b : Nat) (o : Jvm.HeapObj HLBridgeExt),
        a < h.objects.size → (h.set a o).get? b = if a = b then some o else h.get? b := by
      intro h a b o ha
      unfold Jvm.JvmHeap.set Jvm.JvmHeap.get?
      simp only [ha, ↓reduceDIte]
      by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [hab]
    have hjh1Sz : jh1.objects.size = jh.objects.size := by
      dsimp only [jh1]; unfold Jvm.JvmHeap.set; split <;> simp
    have hjh1Get : ∀ b, jh1.get? b =
        if itAddr = b then some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])
        else jh.get? b := fun b => hgetSet jh itAddr b _ hsz.1
    have hdisjE := hdisjSlot elemSlot (by simp)
    have hdisjU := hdisjSlot unboxSlot (by simp)
    have hdisjT := hdisjSlot tmpSlot (by simp)
    have hl1_3 : locs1 3 = .i32 half := by
      simp [locs1, Jvm.setLocal, hdisjE.1.symm, hdisjU.1.symm, hdisjT.1.symm, h3]
    have hl1_it : locs1 itSlot = .heapRef itAddr := by
      simp [locs1, Jvm.setLocal, hdisjE.2.1.symm, hdisjU.2.1.symm, hdisjT.2.1.symm, hit]
    have hl1_l : locs1 lSlot = .heapRef lListAddr := by
      simp [locs1, Jvm.setLocal, hdisjE.2.2.1.symm, hdisjU.2.2.1.symm, hdisjT.2.2.1.symm, hl]
    have hl1_r : locs1 rSlot = .heapRef rListAddr := by
      simp [locs1, Jvm.setLocal, hdisjE.2.2.2.symm, hdisjU.2.2.2.symm, hdisjT.2.2.2.symm, hr]
    have hl1_e : locs1 elemSlot = .ext (.boxedOffset p) := by
      simp [locs1, Jvm.setLocal, hdisjEU.1, hdisjEU.2]
    cases hx : (unpackIntOffsetX p).toBitVec.slt half.toBitVec
    · have hsle : half.toBitVec.sle (unpackIntOffsetX p).toBitVec = true := by
        rw [hl_u32_slt_iff_not_sle, hx]; rfl
      let jh2 := jh1.set rArrAddr
        (.objArray "java/lang/Object" ((accR ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray)
      have hjh2Sz : jh2.objects.size = jh.objects.size := by
        dsimp only [jh2]; unfold Jvm.JvmHeap.set; split <;> simp [hjh1Sz]
      have hjh2Get : ∀ b, jh2.get? b =
          if rArrAddr = b then
            some (.objArray "java/lang/Object" ((accR ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray)
          else jh1.get? b := fun b => hgetSet jh1 rArrAddr b _ (by rw [hjh1Sz]; exact hsz.2.2)
      obtain ⟨locs', jh', extra', hpresL, hsz', hpresH, hjl', hjr', hrec⟩ :=
        ih (idx + 1) accL (accR ++ [p]) locs1 jh2 f (extra + 2) lListAddr rListAddr
          (by omega) hl1_3 hl1_it hl1_l hl1_r hll hrr
          (by rw [hjh2Get, ite_eq_right haddrNe.2.2.1.symm, hjh1Get, ite_eq_left rfl])
          (by rw [hjh2Get, ite_eq_right haddrNe.2.2.2.2.1.symm, hjh1Get, ite_eq_right haddrNe.1, hjsrc])
          (by rw [hjh2Get, ite_eq_right hll.2.2.symm, hjh1Get, ite_eq_right hll.1.symm, hjlL])
          (by rw [hjh2Get, ite_eq_right hrr.2.2.symm, hjh1Get, ite_eq_right hrr.1.symm, hjrL])
          (by rw [hjh2Get, ite_eq_right haddrNe.2.2.2.2.2.symm, hjh1Get, ite_eq_right haddrNe.2.1, hjl])
          (by rw [hjh2Get, ite_eq_left rfl])
          (by rw [hjh2Sz]; exact hsz)
      refine ⟨locs', jh', extra', ?_, by rw [hsz', hjh2Sz], ?_, ?_, ?_, ?_⟩
      · intro i hi1 hi2 hi3; rw [hpresL i hi1 hi2 hi3]; simp [locs1, Jvm.setLocal, hi1, hi2, hi3]
      · intro a ha1 ha2 ha3; rw [hpresH a ha1 ha2 ha3, hjh2Get, ite_eq_right ha3.symm, hjh1Get, ite_eq_right ha1.symm]
      · simp only [hdrop, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]; exact hjl'
      · simp only [hdrop, List.filter_cons, hx, Bool.not_false, ↓reduceIte] at hjr' ⊢
        simpa [List.append_assoc] using hjr'
      · rw [show f + 25 * (k + 1) + 3 + extra = (f + 25 * k + 3 + (extra + 2) + 8) + 15 by omega]
        rw [hstepBody _ locs jh idx hlt h3 hit hjit hjsrc]
        rw [show f + 25 * k + 3 + (extra + 2) + 8 = (f + 25 * k + 3 + (extra + 2) + 7) + 1 by omega]
        rw [hl_fast_if_icmpge_branch hsle]
        rw [hstepFalse _ locs1 jh1 p accR hl1_e
          (by rw [hjh1Get, ite_eq_right haddrNe.2.2.1, hjr])
          ⟨rListAddr, hl1_r, by rw [hjh1Get, ite_eq_right hrr.1.symm, hjrL]⟩]
        exact hrec
    · have hsle : half.toBitVec.sle (unpackIntOffsetX p).toBitVec = false := by
        rw [hl_u32_slt_iff_not_sle, hx]; rfl
      let jh2 := jh1.set lArrAddr
        (.objArray "java/lang/Object" ((accL ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray)
      have hjh2Sz : jh2.objects.size = jh.objects.size := by
        dsimp only [jh2]; unfold Jvm.JvmHeap.set; split <;> simp [hjh1Sz]
      have hjh2Get : ∀ b, jh2.get? b =
          if lArrAddr = b then
            some (.objArray "java/lang/Object" ((accL ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray)
          else jh1.get? b := fun b => hgetSet jh1 lArrAddr b _ (by rw [hjh1Sz]; exact hsz.2.1)
      obtain ⟨locs', jh', extra', hpresL, hsz', hpresH, hjl', hjr', hrec⟩ :=
        ih (idx + 1) (accL ++ [p]) accR locs1 jh2 f extra lListAddr rListAddr
          (by omega) hl1_3 hl1_it hl1_l hl1_r hll hrr
          (by rw [hjh2Get, ite_eq_right haddrNe.2.1.symm, hjh1Get, ite_eq_left rfl])
          (by rw [hjh2Get, ite_eq_right haddrNe.2.2.2.1.symm, hjh1Get, ite_eq_right haddrNe.1, hjsrc])
          (by rw [hjh2Get, ite_eq_right hll.2.1.symm, hjh1Get, ite_eq_right hll.1.symm, hjlL])
          (by rw [hjh2Get, ite_eq_right hrr.2.1.symm, hjh1Get, ite_eq_right hrr.1.symm, hjrL])
          (by rw [hjh2Get, ite_eq_left rfl])
          (by rw [hjh2Get, ite_eq_right haddrNe.2.2.2.2.2, hjh1Get, ite_eq_right haddrNe.2.2.1, hjr])
          (by rw [hjh2Sz]; exact hsz)
      refine ⟨locs', jh', extra', ?_, by rw [hsz', hjh2Sz], ?_, ?_, ?_, ?_⟩
      · intro i hi1 hi2 hi3; rw [hpresL i hi1 hi2 hi3]; simp [locs1, Jvm.setLocal, hi1, hi2, hi3]
      · intro a ha1 ha2 ha3; rw [hpresH a ha1 ha2 ha3, hjh2Get, ite_eq_right ha2.symm, hjh1Get, ite_eq_right ha1.symm]
      · simp only [hdrop, List.filter_cons, hx, ↓reduceIte] at hjl' ⊢
        simpa [List.append_assoc] using hjl'
      · simp only [hdrop, List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hjr'
      · rw [show f + 25 * (k + 1) + 3 + extra = (f + 25 * k + 3 + extra + 10) + 15 by omega]
        rw [hstepBody _ locs jh idx hlt h3 hit hjit hjsrc]
        rw [show f + 25 * k + 3 + extra + 10 = (f + 25 * k + 3 + extra + 9) + 1 by omega]
        rw [hl_fast_if_icmpge_fallthrough hsle]
        rw [hstepTrue _ locs1 jh1 p accL hl1_e
          (by rw [hjh1Get, ite_eq_right haddrNe.2.1, hjl])
          ⟨lListAddr, hl1_l, by rw [hjh1Get, ite_eq_right hll.1.symm, hjlL]⟩]
        exact hrec

private theorem hl_containsAll_shiftMap_loop
    (startPc exitPc iterFuel : Nat)
    (srcArrAddr itAddr dstListAddr dstArrAddr : Nat)
    (half dx dy : UInt32) (src : List UInt64) (hsrcLen : src.length < 2 ^ 31)
    (hp : HLBridgeHeap)
    (hstepExit : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (idx : UInt32),
      locs 19 = .heapRef itAddr →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      idx.toNat = src.length →
      Jvm.runJvmResFast hlBridgeHooks (g + 3) MacroCell_jbKt_containsAll_1_prog startPc
        (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog exitPc
        (MacroCell_jbKt_containsAll_1_prog.drop exitPc) ⟨exitPc, [], locs, jh, hp⟩)
    (hstepIter : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (idx : UInt32) (hlt : idx.toNat < src.length) (acc : List UInt64),
      locs 3 = .i32 half →
      locs 17 = .heapRef dstListAddr →
      locs 19 = .heapRef itAddr →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      jh.get? dstListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef dstArrAddr)]) →
      jh.get? dstArrAddr = some (.objArray "java/lang/Object" (acc.map (fun q => .ext (.boxedOffset q))).toArray) →
      itAddr < jh.objects.size →
      let p := src[idx.toNat]'hlt
      let shifted := addIntOffset p (packIntOffset dx dy)
      let jh' := (jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])).set
        dstArrAddr (.objArray "java/lang/Object" ((acc ++ [shifted]).map (fun q => .ext (.boxedOffset q))).toArray)
      ∃ locs',
        (∀ i, i ≤ 19 ∨ i = 32 → locs' i = locs i) ∧
        Jvm.runJvmResFast hlBridgeHooks (g + iterFuel) MacroCell_jbKt_containsAll_1_prog startPc
          (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog startPc
          (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs', jh', hp⟩)
    (haddrNe : itAddr ≠ srcArrAddr ∧ itAddr ≠ dstArrAddr ∧ srcArrAddr ≠ dstArrAddr ∧
      dstListAddr ≠ itAddr ∧ dstListAddr ≠ dstArrAddr) :
    ∀ (k : Nat) (idx : UInt32) (acc : List UInt64) (locs : Nat → HLVal)
      (jh : Jvm.JvmHeap HLBridgeExt) (f : Nat),
      idx.toNat + k = src.length →
      locs 3 = .i32 half →
      locs 17 = .heapRef dstListAddr →
      locs 19 = .heapRef itAddr →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      jh.get? dstListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef dstArrAddr)]) →
      jh.get? dstArrAddr = some (.objArray "java/lang/Object" (acc.map (fun q => .ext (.boxedOffset q))).toArray) →
      itAddr < jh.objects.size ∧ dstArrAddr < jh.objects.size →
      ∃ locs' jh',
        (∀ i, i ≤ 19 ∨ i = 32 → locs' i = locs i) ∧
        jh'.objects.size = jh.objects.size ∧
        (∀ a, a ≠ itAddr → a ≠ dstArrAddr → jh'.get? a = jh.get? a) ∧
        jh'.get? dstArrAddr = some (.objArray "java/lang/Object"
          ((acc ++ (src.drop idx.toNat).map (fun p => addIntOffset p (packIntOffset dx dy))).map
            (fun q => .ext (.boxedOffset q))).toArray) ∧
        Jvm.runJvmResFast hlBridgeHooks (f + iterFuel * k + 3) MacroCell_jbKt_containsAll_1_prog startPc
          (MacroCell_jbKt_containsAll_1_prog.drop startPc) ⟨startPc, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog exitPc
          (MacroCell_jbKt_containsAll_1_prog.drop exitPc) ⟨exitPc, [], locs', jh', hp⟩ := by
  intro k
  induction k with
  | zero =>
    intro idx acc locs jh f hk _ _ h19 hjit hjsrc _ hjdst _
    have hidxEq : idx.toNat = src.length := by omega
    have hdrop : src.drop idx.toNat = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨locs, jh, fun _ _ => rfl, rfl, fun _ _ _ => rfl, by simp [hdrop, hjdst], ?_⟩
    rw [show f + iterFuel * 0 + 3 = f + 3 by omega]
    exact hstepExit f locs jh idx h19 hjit hjsrc hidxEq
  | succ k ih =>
    intro idx acc locs jh f hk h3 h17 h19 hjit hjsrc hjdstL hjdst hsz
    have hlt : idx.toNat < src.length := by omega
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
    let p := src[idx.toNat]'hlt
    let shifted := addIntOffset p (packIntOffset dx dy)
    have hdrop : src.drop idx.toNat = p :: src.drop (idx + 1).toNat := by
      rw [hidx1]; exact hl_list_drop_succ_eq src idx.toNat hlt
    have hgetSet : ∀ (h : Jvm.JvmHeap HLBridgeExt) (a b : Nat) (o : Jvm.HeapObj HLBridgeExt),
        a < h.objects.size → (h.set a o).get? b = if a = b then some o else h.get? b := by
      intro h a b o ha
      unfold Jvm.JvmHeap.set Jvm.JvmHeap.get?
      simp only [ha, ↓reduceDIte]
      by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [hab]
    let jh1 := jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])
    let jh2 := jh1.set dstArrAddr (.objArray "java/lang/Object" ((acc ++ [shifted]).map (fun q => .ext (.boxedOffset q))).toArray)
    have hjh1Sz : jh1.objects.size = jh.objects.size := by
      dsimp only [jh1]; unfold Jvm.JvmHeap.set; split <;> simp
    have hjh2Sz : jh2.objects.size = jh.objects.size := by
      dsimp only [jh2]; unfold Jvm.JvmHeap.set; split <;> simp [hjh1Sz]
    have hjh1Get : ∀ b, jh1.get? b =
        if itAddr = b then some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])
        else jh.get? b := fun b => hgetSet jh itAddr b _ hsz.1
    have hjh2Get : ∀ b, jh2.get? b =
        if dstArrAddr = b then
          some (.objArray "java/lang/Object" ((acc ++ [shifted]).map (fun q => .ext (.boxedOffset q))).toArray)
        else jh1.get? b := fun b => hgetSet jh1 dstArrAddr b _ (by rw [hjh1Sz]; exact hsz.2)
    obtain ⟨locs1, hpres1, hstep1⟩ := hstepIter (f + iterFuel * k + 3) locs jh idx hlt acc h3 h17 h19 hjit hjsrc hjdstL hjdst hsz.1
    obtain ⟨locs', jh', hpres', hsz', hpresH', hjdst', hrec⟩ :=
      ih (idx + 1) (acc ++ [shifted]) locs1 jh2 f (by omega)
        (by rw [hpres1 3 (Or.inl (by omega))]; exact h3)
        (by rw [hpres1 17 (Or.inl (by omega))]; exact h17)
        (by rw [hpres1 19 (Or.inl (by omega))]; exact h19)
        (by rw [hjh2Get, ite_eq_right haddrNe.2.1.symm, hjh1Get, ite_eq_left rfl])
        (by rw [hjh2Get, ite_eq_right haddrNe.2.2.1.symm, hjh1Get, ite_eq_right haddrNe.1, hjsrc])
        (by rw [hjh2Get, ite_eq_right haddrNe.2.2.2.2.symm, hjh1Get, ite_eq_right haddrNe.2.2.2.1.symm, hjdstL])
        (by rw [hjh2Get, ite_eq_left rfl])
        (by rw [hjh2Sz]; exact hsz)
    refine ⟨locs', jh', fun i hi => by rw [hpres' i hi, hpres1 i hi], by rw [hsz', hjh2Sz], ?_, ?_, ?_⟩
    · intro a ha1 ha2; rw [hpresH' a ha1 ha2, hjh2Get, ite_eq_right ha2.symm, hjh1Get, ite_eq_right ha1.symm]
    · simp only [hdrop, List.map_cons] at hjdst' ⊢
      simpa [List.append_assoc, shifted] using hjdst'
    · rw [show f + iterFuel * (k + 1) + 3 = (f + iterFuel * k + 3) + iterFuel by rw [Nat.mul_add, Nat.mul_one]; omega]
      exact hstep1.trans hrec

private theorem hl_step_iter_hasNext {pc itAddr arrAddr : Nat} {idx : UInt32} {elems : Array HLVal}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hit : jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
      ⟨pc, .heapRef itAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if idx.toNat < elems.size then 1 else 0) :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  (conv => lhs; whnf); rw [hit]; (conv => lhs; whnf); rw [harr]

private theorem hl_step_iter_next {pc itAddr arrAddr : Nat} {idx : UInt32} {elems : Array HLVal}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hit : jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hlt : idx.toNat < elems.size) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
      ⟨pc, .heapRef itAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, elems[idx.toNat]'hlt :: stk, locs,
        jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))]), hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  (conv => lhs; whnf); rw [hit]; (conv => lhs; whnf); rw [harr]
  simp only [hlt, ↓reduceDIte]

private theorem hl_step_arrayList_add {pc listAddr arrAddr : Nat} {elems : Array HLVal} {p : UInt64}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hl : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr hlBridgeHooks (.invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z")
      ⟨pc, .ext (.boxedOffset p) :: .heapRef listAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: stk, locs,
        jh.set arrAddr (.objArray "java/lang/Object" (elems.push (.ext (.boxedOffset p)))), hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeVirtualGeneric hlBridgeHooks
  exact mkSimpleHooks_stepInvokeVirtual_some
    (args := [.heapRef listAddr, .ext (.boxedOffset p)]) (rest := stk) rfl
    (by (conv => lhs; whnf); dsimp only [hlGetInstanceField?]; rw [hl]; (conv => lhs; whnf); rw [harr])

private theorem hl_step_collection_add {pc listAddr arrAddr : Nat} {elems : Array HLVal} {p : UInt64}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hl : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z")
      ⟨pc, .ext (.boxedOffset p) :: .heapRef listAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: stk, locs,
        jh.set arrAddr (.objArray "java/lang/Object" (elems.push (.ext (.boxedOffset p)))), hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  (conv => lhs; whnf); rw [hl]; (conv => lhs; whnf); rw [harr]; rfl

private theorem hl_step_iterable_iter_arr {pc listAddr arrAddr : Nat} {elems : Array HLVal}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hl : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    let res := jh.alloc (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)])
    Jvm.stepInstr hlBridgeHooks (.invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;")
      ⟨pc, .heapRef listAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef res.1 :: stk, locs, res.2, hp⟩) := by
  dsimp only
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric Jvm.extractListArray?
  (conv => lhs; whnf)
  simp only [hl, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, List.find?, Option.map, harr]

private theorem hl_step_collectionSizeOrDefault_arr {pc listAddr arrAddr : Nat} {elems : Array HLVal} {d : UInt32}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hl : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr hlBridgeHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "collectionSizeOrDefault" "(Ljava/lang/Iterable;I)I")
      ⟨pc, .i32 d :: .heapRef listAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofNat elems.size) :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric Jvm.extractListArray?
  (conv => lhs; whnf)
  simp only [hl, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, List.find?, Option.map, harr]

private theorem hl_step_arrayList_checkcast {pc listAddr arrAddr : Nat} {cls : String}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hl : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hsub : hlIsSubtype "java/util/ArrayList" cls = true) :
    Jvm.stepInstr hlBridgeHooks (.checkcast cls) ⟨pc, .heapRef listAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef listAddr :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only; rw [hl]; unfold Jvm.HeapObj.matchesType
  have hm : (hlBridgeHooks.isSubtypeOf "java/util/ArrayList" cls) = true := hsub
  simp [hm]

private theorem hl_step_pair_comp1 {pc pairAddr : Nat} {v1 v2 : HLVal}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hp0 : jh.get? pairAddr = some (.instance "kotlin/Pair" [("first", v1), ("second", v2)])) :
    Jvm.stepInstr hlBridgeHooks (.invokevirtual "kotlin/Pair" "component1" "()Ljava/lang/Object;")
      ⟨pc, .heapRef pairAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v1 :: stk, locs, jh, hp⟩) := by
  change hlBridgeHooks.stepInvokeVirtual ⟨pc, .heapRef pairAddr :: stk, locs, jh, hp⟩
    "kotlin/Pair" "component1" "()Ljava/lang/Object;" = _
  unfold hlBridgeHooks
  exact mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef pairAddr]) (rest := stk) rfl
    (by
      change (match hlGetInstanceField? jh pairAddr "kotlin/Pair" "first" with
        | some v => some (some v, jh, hp) | none => none) = _
      unfold hlGetInstanceField?; rw [hp0]; rfl)

private theorem hl_step_pair_comp2 {pc pairAddr : Nat} {v1 v2 : HLVal}
    {stk : List HLVal} {locs : Nat → HLVal} {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hp0 : jh.get? pairAddr = some (.instance "kotlin/Pair" [("first", v1), ("second", v2)])) :
    Jvm.stepInstr hlBridgeHooks (.invokevirtual "kotlin/Pair" "component2" "()Ljava/lang/Object;")
      ⟨pc, .heapRef pairAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v2 :: stk, locs, jh, hp⟩) := by
  change hlBridgeHooks.stepInvokeVirtual ⟨pc, .heapRef pairAddr :: stk, locs, jh, hp⟩
    "kotlin/Pair" "component2" "()Ljava/lang/Object;" = _
  unfold hlBridgeHooks
  exact mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef pairAddr]) (rest := stk) rfl
    (by
      change (match hlGetInstanceField? jh pairAddr "kotlin/Pair" "second" with
        | some v => some (some v, jh, hp) | none => none) = _
      unfold hlGetInstanceField?; rw [hp0]; rfl)

private theorem hl_step_containsAll_arr {pc listAddr arrAddr tag : Nat} {lv : UInt32} {sz : UInt64}
    {xs : List UInt64} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hl : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" (xs.map (fun q => .ext (.boxedOffset q))).toArray)) :
    Jvm.stepInstr hlBridgeHooks
      (.invokestatic "com/alexvanyo/composelife/model/MacroCell_jbKt" "containsAll"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z")
      ⟨pc, .heapRef listAddr :: .ext (.macroCell lv sz tag) :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if hp.containsAllFn tag xs then 1 else 0) :: stk, locs, jh, hp⟩) := by
  change hlBridgeHooks.stepInvokeStatic ⟨pc, .heapRef listAddr :: .ext (.macroCell lv sz tag) :: stk, locs, jh, hp⟩
    "com/alexvanyo/composelife/model/MacroCell_jbKt" "containsAll"
    "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z" = _
  unfold hlBridgeHooks
  exact mkSimpleHooks_stepInvokeStatic_some
    (args := [.ext (.macroCell lv sz tag), .heapRef listAddr]) (rest := stk) rfl
    (by
      change (match hlGetArrayListElems? jh listAddr with
        | some elems =>
          match elems.toList.mapM (fun | Jvm.JvmVal.ext (HLBridgeExt.boxedOffset p) => some p | _ => none) with
          | some ys => some (some (Jvm.JvmVal.i32 (if hp.containsAllFn tag ys then 1 else 0)), jh, hp)
          | none => none
        | none => none) = _
      have hel : hlGetArrayListElems? jh listAddr =
          some (xs.map (fun q => .ext (.boxedOffset q))).toArray := by
        unfold hlGetArrayListElems? hlGetInstanceField?
        simp only [hl, beq_self_eq_true, ↓reduceIte, List.find?, Option.map, harr]
      rw [hel]
      change (match (xs.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).mapM
        (fun | Jvm.JvmVal.ext (HLBridgeExt.boxedOffset p) => some p | _ => none) with
        | some ys => some (some (Jvm.JvmVal.i32 (if hp.containsAllFn tag ys then 1 else 0)), jh, hp)
        | none => none) = _
      rw [hl_mapM_unbox_boxedOffset])

private theorem hl_step_newArrayList_init0 {pc : Nat} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap} :
    let listAddr := jh.objects.size
    let arrAddr := listAddr + 1
    let jh1 := (jh.alloc (.instance "java/util/ArrayList" [])).2
    let jh2 := (jh1.alloc (.objArray "java/lang/Object" #[])).2.set listAddr
      (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
    Jvm.runJvmResFast hlBridgeHooks (f + 3) MacroCell_jbKt_containsAll_1_prog pc
      (.newClass "java/util/ArrayList" :: .dup :: .invokespecial "java/util/ArrayList" "<init>" "()V" :: rest)
      ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog (pc + 3) rest
      ⟨pc + 3, .heapRef listAddr :: stk, locs, jh2, hp⟩ := by
  have h1 : Jvm.stepInstr hlBridgeHooks (.newClass "java/util/ArrayList") ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance "java/util/ArrayList" [])).2, hp⟩) := rfl
  have h2 : Jvm.stepInstr hlBridgeHooks .dup
      ⟨pc + 1, .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance "java/util/ArrayList" [])).2, hp⟩ =
      .inl (some ⟨pc + 2, .heapRef jh.objects.size :: .heapRef jh.objects.size :: stk, locs,
        (jh.alloc (.instance "java/util/ArrayList" [])).2, hp⟩) := rfl
  have hget1 : (jh.alloc (.instance "java/util/ArrayList" [])).2.get? jh.objects.size =
      some (.instance "java/util/ArrayList" []) := by
    simp [Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?]
  have h3 : Jvm.stepInstr hlBridgeHooks (.invokespecial "java/util/ArrayList" "<init>" "()V")
      ⟨pc + 2, .heapRef jh.objects.size :: .heapRef jh.objects.size :: stk, locs,
        (jh.alloc (.instance "java/util/ArrayList" [])).2, hp⟩ =
      .inl (some ⟨pc + 3, .heapRef jh.objects.size :: stk, locs,
        (((jh.alloc (.instance "java/util/ArrayList" [])).2.alloc (.objArray "java/lang/Object" #[])).2.set
          jh.objects.size (.instance "java/util/ArrayList" [("arr", .heapRef (jh.objects.size + 1))])), hp⟩) := by
    change hlBridgeHooks.stepInvokeSpecial
      ⟨pc + 2, .heapRef jh.objects.size :: .heapRef jh.objects.size :: stk, locs,
        (jh.alloc (.instance "java/util/ArrayList" [])).2, hp⟩ "java/util/ArrayList" "<init>" "()V" = _
    unfold hlBridgeHooks
    exact mkSimpleHooks_stepInvokeSpecial_void (args := [.heapRef jh.objects.size])
      (rest := .heapRef jh.objects.size :: stk) rfl
      (by
        change (if hlHasClass (jh.alloc (.instance "java/util/ArrayList" [])).2 jh.objects.size "java/util/ArrayList" then
          let (arrAddr, jh1) := (jh.alloc (.instance "java/util/ArrayList" [])).2.alloc (.objArray "java/lang/Object" #[])
          let jh2 := jh1.set jh.objects.size (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
          some (none, jh2, hp)
        else none) = _
        have hcls : hlHasClass (jh.alloc (.instance "java/util/ArrayList" [])).2 jh.objects.size "java/util/ArrayList" = true := by
          unfold hlHasClass; rw [hget1]; rfl
        rw [hcls]
        simp [Jvm.JvmHeap.alloc])
  rw [hl_fast_step rfl (by simp) h1 rfl]
  rw [hl_fast_step rfl (by simp) h2 rfl]
  rw [hl_fast_step rfl (by simp) h3 rfl]

private theorem hl_step_newArrayList_init1 {pc listAddr : Nat} {cap : UInt32} {stk : List HLVal} {locs : Nat → HLVal}
    {jh : Jvm.JvmHeap HLBridgeExt} {hp : HLBridgeHeap}
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" []))
    (hcap : cap.toBitVec.slt 0#32 = false) :
    let arrAddr := jh.objects.size
    let jh2 := (jh.alloc (.objArray "java/lang/Object" #[])).2.set listAddr
      (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
    Jvm.stepInstr hlBridgeHooks (.invokespecial "java/util/ArrayList" "<init>" "(I)V")
      ⟨pc, .i32 cap :: .heapRef listAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stk, locs, jh2, hp⟩) := by
  change hlBridgeHooks.stepInvokeSpecial ⟨pc, .i32 cap :: .heapRef listAddr :: stk, locs, jh, hp⟩
    "java/util/ArrayList" "<init>" "(I)V" = _
  unfold hlBridgeHooks
  exact mkSimpleHooks_stepInvokeSpecial_void (args := [.heapRef listAddr, .i32 cap]) (rest := stk) rfl
    (by dsimp only; unfold hlHasClass; simp only [hlist, hcap, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]; rfl)

private theorem hl_runJvm_eq_runJvmRes (fuel : Nat) (prog : List Jvm.JvmInstr) (st : HLState) :
    Jvm.runJvm hlBridgeHooks fuel prog st = (Jvm.runJvmRes hlBridgeHooks fuel prog st).map Prod.fst :=
  Jvm.runJvm_eq_runJvmRes hlBridgeHooks hl_iteZero
    (fun v t e => by
      dsimp only [hlBridgeHooks, mkSimpleHooks]
      cases v.asI32? with
      | none => rfl
      | some x => cases h0 : (x == 0) <;> simp [Jvm.defaultIteVal, h0] <;> split <;> rfl)
    fuel prog st

private theorem hl_partArr_mid_L3 (g : Nat) (half : UInt32) (p : UInt64)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap)
    (h3 : locs 3 = .i32 half) :
    Jvm.runJvmResFast hlBridgeHooks (g + 10) MacroCell_jbKt_containsAll_1_prog 204
      (MacroCell_jbKt_containsAll_1_prog.drop 204)
      ⟨204, [.ext (.boxedOffset p)], locs, jh, hp⟩ =
    Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 214
      (.if_icmpge 217 :: MacroCell_jbKt_containsAll_1_prog.drop 215)
      ⟨214, [.i32 half, .i32 (unpackIntOffsetX p)],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 13 (.ext (.boxedOffset p))) 14 (.i64 p)) 16 (.i32 0),
        jh, hp⟩ := by
  have hwrap : locs = Jvm.setLocal locs 3 (.i32 half) := by
    funext i; by_cases hi : i = 3
    · subst hi; simp [Jvm.setLocal, h3]
    · simp [Jvm.setLocal, hi]
  conv => lhs; rw [hwrap]
  change Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 214
      (.if_icmpge 217 :: MacroCell_jbKt_containsAll_1_prog.drop 215)
      ⟨214, [.i32 half, .i32 (unpackIntOffsetX p)],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 3 (.i32 half))
          13 (.ext (.boxedOffset p))) 14 (.i64 p)) 16 (.i32 0), jh, hp⟩ = _
  rw [← hwrap]

private theorem hl_partArr_mid_L4 (g : Nat) (half : UInt32) (p : UInt64)
    (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap)
    (h3 : locs 3 = .i32 half) :
    Jvm.runJvmResFast hlBridgeHooks (g + 10) MacroCell_jbKt_containsAll_1_prog 263
      (MacroCell_jbKt_containsAll_1_prog.drop 263)
      ⟨263, [.ext (.boxedOffset p)], locs, jh, hp⟩ =
    Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 273
      (.if_icmpge 276 :: MacroCell_jbKt_containsAll_1_prog.drop 274)
      ⟨273, [.i32 half, .i32 (unpackIntOffsetX p)],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 16 (.ext (.boxedOffset p))) 17 (.i64 p)) 19 (.i32 0),
        jh, hp⟩ := by
  have hwrap : locs = Jvm.setLocal locs 3 (.i32 half) := by
    funext i; by_cases hi : i = 3
    · subst hi; simp [Jvm.setLocal, h3]
    · simp [Jvm.setLocal, hi]
  conv => lhs; rw [hwrap]
  change Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 273
      (.if_icmpge 276 :: MacroCell_jbKt_containsAll_1_prog.drop 274)
      ⟨273, [.i32 half, .i32 (unpackIntOffsetX p)],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 3 (.i32 half))
          16 (.ext (.boxedOffset p))) 17 (.i64 p)) 19 (.i32 0), jh, hp⟩ = _
  rw [← hwrap]

private theorem hl_shiftMid_NE (half : UInt32) (p : UInt64)
    (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (k dstL : Nat)
    (hl3 : l 3 = .i32 half) (hl21 : l 21 = .i64 p) (hl33 : l 33 = .heapRef dstL) :
    ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
      Jvm.runJvmResFast hlBridgeHooks (k + 28) MacroCell_jbKt_containsAll_1_prog 915
        (MacroCell_jbKt_containsAll_1_prog.drop 915) ⟨915, [], l, h, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 943
        (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
          .pop :: .goto 901 :: MacroCell_jbKt_containsAll_1_prog.drop 946)
        ⟨943, [.ext (.boxedOffset (addIntOffset p (packIntOffset (-half) 0))), .heapRef dstL], l', h, hp⟩ := by
  have hwrap : l = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l 3 (.i32 half)) 21 (.i64 p)) 33 (.heapRef dstL) := by
    funext i; by_cases h33 : i = 33
    · subst h33; simp [Jvm.setLocal, hl33]
    · by_cases h21 : i = 21
      · subst h21; simp [Jvm.setLocal, hl21]
      · by_cases h3 : i = 3
        · subst h3; simp [Jvm.setLocal, hl3]
        · simp [Jvm.setLocal, h33, h21, h3]
  let l' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l
    24 (.i32 (-half))) 25 (.i32 0)) 26 (.i32 0)) 27 (.i32 (-half))) 28 (.i32 0)) 29 (.i32 0)
  refine ⟨l', fun i hi => by
    have : i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 26 ∧ i ≠ 27 ∧ i ≠ 28 ∧ i ≠ 29 := by omega
    simp [l', Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2], ?_⟩
  conv => lhs; rw [hwrap]
  change Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 943
      (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
        .pop :: .goto 901 :: MacroCell_jbKt_containsAll_1_prog.drop 946)
      ⟨943, [.ext (.boxedOffset (addIntOffset p
        (UInt64.ofBitVec ((-half).toBitVec.signExtend 64) <<< ((32 : UInt32).toUInt64 &&& 63) |||
          (0 : UInt32).toUInt64))),
        .heapRef dstL],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l 3 (.i32 half)) 21 (.i64 p)) 33 (.heapRef dstL))
          24 (.i32 (-half))) 25 (.i32 0)) 26 (.i32 0)) 27 (.i32 (-half))) 28 (.i32 0)) 29 (.i32 0), h, hp⟩ = _
  rw [hl_packIntOffset_i2l, ← hwrap]

private theorem hl_shiftMid_SW (half : UInt32) (p : UInt64)
    (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (k dstL : Nat)
    (hl3 : l 3 = .i32 half) (hl21 : l 21 = .i64 p) (hl33 : l 33 = .heapRef dstL) :
    ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
      Jvm.runJvmResFast hlBridgeHooks (k + 28) MacroCell_jbKt_containsAll_1_prog 992
        (MacroCell_jbKt_containsAll_1_prog.drop 992) ⟨992, [], l, h, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 1020
        (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
          .pop :: .goto 978 :: MacroCell_jbKt_containsAll_1_prog.drop 1023)
        ⟨1020, [.ext (.boxedOffset (addIntOffset p (packIntOffset 0 (-half)))), .heapRef dstL], l', h, hp⟩ := by
  have hwrap : l = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l 3 (.i32 half)) 21 (.i64 p)) 33 (.heapRef dstL) := by
    funext i; by_cases h33 : i = 33
    · subst h33; simp [Jvm.setLocal, hl33]
    · by_cases h21 : i = 21
      · subst h21; simp [Jvm.setLocal, hl21]
      · by_cases h3 : i = 3
        · subst h3; simp [Jvm.setLocal, hl3]
        · simp [Jvm.setLocal, h33, h21, h3]
  let l' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l
    24 (.i32 0)) 25 (.i32 (-half))) 26 (.i32 0)) 27 (.i32 0)) 28 (.i32 (-half))) 29 (.i32 0)
  refine ⟨l', fun i hi => by
    have : i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 26 ∧ i ≠ 27 ∧ i ≠ 28 ∧ i ≠ 29 := by omega
    simp [l', Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2], ?_⟩
  conv => lhs; rw [hwrap]
  rw [show MacroCell_jbKt_containsAll_1_prog.drop 992 =
      .lload 21 :: .iconst 0 :: .istore 24 :: .iload 3 :: .ineg :: .istore 25 ::
      .iconst 0 :: .istore 26 :: .iload 24 :: .istore 27 :: .iload 25 :: .istore 28 ::
      .iconst 0 :: .istore 29 :: .iload 27 :: .i2l :: .iconst 32 :: .lshl ::
      .iload 28 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "plus-qkQi6aY" "(JJ)J" ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "box-impl" "(J)Landroidx/compose/ui/unit/IntOffset;" ::
      .aload 33 :: .swap ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
      .pop :: .goto 978 :: MacroCell_jbKt_containsAll_1_prog.drop 1023 from rfl]
  change Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 1020
      (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
        .pop :: .goto 978 :: MacroCell_jbKt_containsAll_1_prog.drop 1023)
      ⟨1020, [.ext (.boxedOffset (addIntOffset p
        (UInt64.ofBitVec ((0 : UInt32).toBitVec.signExtend 64) <<< ((32 : UInt32).toUInt64 &&& 63) |||
          (-half).toUInt64))),
        .heapRef dstL],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l 3 (.i32 half)) 21 (.i64 p)) 33 (.heapRef dstL))
          24 (.i32 0)) 25 (.i32 (-half))) 26 (.i32 0)) 27 (.i32 0)) 28 (.i32 (-half))) 29 (.i32 0), h, hp⟩ = _
  rw [hl_packIntOffset_i2l, ← hwrap]

private theorem hl_shiftMid_SE (half : UInt32) (p : UInt64)
    (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (hp : HLBridgeHeap) (k dstL : Nat)
    (hl3 : l 3 = .i32 half) (hl21 : l 21 = .i64 p) (hl33 : l 33 = .heapRef dstL) :
    ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
      Jvm.runJvmResFast hlBridgeHooks (k + 29) MacroCell_jbKt_containsAll_1_prog 1069
        (MacroCell_jbKt_containsAll_1_prog.drop 1069) ⟨1069, [], l, h, hp⟩ =
      Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 1098
        (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
          .pop :: .goto 1055 :: MacroCell_jbKt_containsAll_1_prog.drop 1101)
        ⟨1098, [.ext (.boxedOffset (addIntOffset p (packIntOffset (-half) (-half)))), .heapRef dstL], l', h, hp⟩ := by
  have hwrap : l = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l 3 (.i32 half)) 21 (.i64 p)) 33 (.heapRef dstL) := by
    funext i; by_cases h33 : i = 33
    · subst h33; simp [Jvm.setLocal, hl33]
    · by_cases h21 : i = 21
      · subst h21; simp [Jvm.setLocal, hl21]
      · by_cases h3 : i = 3
        · subst h3; simp [Jvm.setLocal, hl3]
        · simp [Jvm.setLocal, h33, h21, h3]
  let l' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l
    24 (.i32 (-half))) 25 (.i32 (-half))) 26 (.i32 0)) 27 (.i32 (-half))) 28 (.i32 (-half))) 29 (.i32 0)
  refine ⟨l', fun i hi => by
    have : i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 26 ∧ i ≠ 27 ∧ i ≠ 28 ∧ i ≠ 29 := by omega
    simp [l', Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2], ?_⟩
  conv => lhs; rw [hwrap]
  rw [show MacroCell_jbKt_containsAll_1_prog.drop 1069 =
      .lload 21 :: .iload 3 :: .ineg :: .istore 24 :: .iload 3 :: .ineg :: .istore 25 ::
      .iconst 0 :: .istore 26 :: .iload 24 :: .istore 27 :: .iload 25 :: .istore 28 ::
      .iconst 0 :: .istore 29 :: .iload 27 :: .i2l :: .iconst 32 :: .lshl ::
      .iload 28 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "plus-qkQi6aY" "(JJ)J" ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "box-impl" "(J)Landroidx/compose/ui/unit/IntOffset;" ::
      .aload 33 :: .swap ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
      .pop :: .goto 1055 :: MacroCell_jbKt_containsAll_1_prog.drop 1101 from rfl]
  change Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 1098
      (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
        .pop :: .goto 1055 :: MacroCell_jbKt_containsAll_1_prog.drop 1101)
      ⟨1098, [.ext (.boxedOffset (addIntOffset p
        (UInt64.ofBitVec ((-half).toBitVec.signExtend 64) <<< ((32 : UInt32).toUInt64 &&& 63) |||
          (-half).toUInt64))),
        .heapRef dstL],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l 3 (.i32 half)) 21 (.i64 p)) 33 (.heapRef dstL))
          24 (.i32 (-half))) 25 (.i32 (-half))) 26 (.i32 0)) 27 (.i32 (-half))) 28 (.i32 (-half))) 29 (.i32 0), h, hp⟩ = _
  rw [hl_packIntOffset_i2l, ← hwrap]

set_option maxHeartbeats 1200000 in
/-- Recursive `MacroCell.CellNode` branch of `MacroCell.containsAll`, universally quantified over
symbolic level `lv`, population `sz`, child tags `(nw, ne, sw, se)`, arbitrary
non-empty in-bounds target list `xs`, and arbitrary recursive `containsAll` oracle `cFn`: verifies
quadrant partitioning, exact `(-half, 0)` / `(0, -half)` / `(-half, -half)` coordinate shifts,
child-tag routing, and 4-way short-circuit `&&`. -/
theorem macroCell_containsAll_cellNode_equiv
    (lv : UInt32)
    (sz : UInt64) (nw ne sw se : Nat)
    (xs : List UInt64) (hxsNe : xs ≠ []) (hxsLen : xs.length < 2 ^ 31)
    (hsz : xs.length ≤ sz.toNat)
    (hIn : ∀ p ∈ xs, hlInDim (unpackIntOffsetX p) ((1 : UInt32) <<< lv) = true ∧
                     hlInDim (unpackIntOffsetY p) ((1 : UInt32) <<< lv) = true)
    (cFn : Nat → List UInt64 → Bool) :
    Jvm.runJvm hlBridgeHooks (150 * xs.length + 300) MacroCell_jbKt_containsAll_1_prog
      (initHLState [(0, .ext (.cellNode lv sz nw ne sw se)), (1, .ext (.offsetList xs))]
        { containsAllFn := cFn }) =
      some (.i32 (if cellNodeContainsAllSpec lv nw ne sw se cFn xs then 1 else 0)) := by
  have hxsEmp : xs.isEmpty = false := by cases xs with | nil => exact absurd rfl hxsNe | cons _ _ => rfl
  have hszPos : 0 < sz.toNat := by cases xs with | nil => exact absurd rfl hxsNe | cons _ _ => simp at hsz; omega
  have hxsLenU32 : (UInt32.ofNat xs.length).toUInt64.toNat = xs.length := by
    rw [UInt32.toNat_toUInt64]; change xs.length % 4294967296 = xs.length; omega
  have hcmpSize : ((0#32 : BitVec 32).sle (if sz == (UInt32.ofNat xs.length).toUInt64 then (0 : UInt32)
      else if sz < (UInt32.ofNat xs.length).toUInt64 then 4294967295 else 1).toBitVec) = true := by
    have hnotLt : ¬(sz < (UInt32.ofNat xs.length).toUInt64) := by
      intro hlt; have : sz.toNat < (UInt32.ofNat xs.length).toUInt64.toNat := hlt; omega
    by_cases heq : sz == (UInt32.ofNat xs.length).toUInt64
    · simp [heq]
    · simp [heq, hnotLt]
  have hcmpPos : ((if sz == (0 : UInt64) then (0 : UInt32)
      else if sz < (0 : UInt64) then 4294967295 else 1).toBitVec.sle 0#32) = false := by
    have hne0 : (sz == 0) = false := by
      apply beq_false_of_ne; intro h; subst h; simp at hszPos
    have hnotLt0 : ¬(sz < 0) := by intro hlt; have : sz.toNat < 0 := hlt; omega
    simp [hne0, hnotLt0]
  have hshlHalf : (1 : UInt32) <<< ((lv - 1) &&& 31) = (1 : UInt32) <<< (lv - 1) := u32_shl_and31 1 (lv - 1)
  let half : UInt32 := (1 : UInt32) <<< (lv - 1)
  let negHalf : UInt32 := -half
  let north := xs.filter (fun p => (unpackIntOffsetY p).toBitVec.slt half.toBitVec)
  let south := xs.filter (fun p => !((unpackIntOffsetY p).toBitVec.slt half.toBitVec))
  let nwList := north.filter (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec)
  let neList := north.filter (fun p => !((unpackIntOffsetX p).toBitVec.slt half.toBitVec))
  let swList := south.filter (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec)
  let seList := south.filter (fun p => !((unpackIntOffsetX p).toBitVec.slt half.toBitVec))
  let neShifted := neList.map (fun p => addIntOffset p (packIntOffset negHalf 0))
  let swShifted := swList.map (fun p => addIntOffset p (packIntOffset 0 negHalf))
  let seShifted := seList.map (fun p => addIntOffset p (packIntOffset negHalf negHalf))
  have hnsLen : north.length + south.length = xs.length :=
    hl_filter_partition_len (fun p => (unpackIntOffsetY p).toBitVec.slt half.toBitVec) xs
  have hnwneLen : nwList.length + neList.length = north.length :=
    hl_filter_partition_len (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec) north
  have hswseLen : swList.length + seList.length = south.length :=
    hl_filter_partition_len (fun p => (unpackIntOffsetX p).toBitVec.slt half.toBitVec) south
  suffices hres : ∃ endSt,
      Jvm.runJvmResFast hlBridgeHooks (150 * xs.length + 300) MacroCell_jbKt_containsAll_1_prog 0
        MacroCell_jbKt_containsAll_1_prog
        (initHLState [(0, .ext (.cellNode lv sz nw ne sw se)), (1, .ext (.offsetList xs))]
          { containsAllFn := cFn }) =
        some (.i32 (if cellNodeContainsAllSpec lv nw ne sw se cFn xs then 1 else 0), endSt) by
    obtain ⟨endSt, hfast⟩ := hres
    have hrun := Jvm.runJvmRes_of_runJvmResFast0 hlBridgeHooks _ _ _ _ rfl hfast
    rw [hl_runJvm_eq_runJvmRes, hrun]; rfl
  let cell := HLBridgeExt.cellNode lv sz nw ne sw se
  let st0 := initHLState [(0, .ext cell), (1, .ext (.offsetList xs))] { containsAllFn := cFn }
  let locs58 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
    2 (.i32 lv)) 3 (.ext (.offsetList xs))) 4 (.i32 0)) 5 (.ext (.iterRef 0))
  -- Step 1: PC 0 -> PC 58
  have h0_58 (f : Nat) :
      Jvm.runJvmResFast hlBridgeHooks (f + 46) MacroCell_jbKt_containsAll_1_prog 0
        MacroCell_jbKt_containsAll_1_prog st0 =
      Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog 58
        (MacroCell_jbKt_containsAll_1_prog.drop 58)
        ⟨58, [], locs58, {},
          { iters := [(0, xs.map (fun p => .ext (.boxedOffset p)))],
            nextIterId := 1, containsAllFn := cFn }⟩ := by
    have h0_8 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 8) MacroCell_jbKt_containsAll_1_prog 0
          MacroCell_jbKt_containsAll_1_prog st0 =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 8
          (MacroCell_jbKt_containsAll_1_prog.drop 8)
          ⟨8, [.i32 (if xs.isEmpty then 1 else 0)], st0.locals, {}, { containsAllFn := cFn }⟩ := rfl
    have h11_21 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 10) MacroCell_jbKt_containsAll_1_prog 11
          (MacroCell_jbKt_containsAll_1_prog.drop 11)
          ⟨11, [], st0.locals, {}, { containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 21
          (MacroCell_jbKt_containsAll_1_prog.drop 21)
          ⟨21, [.i32 (if sz == (UInt32.ofNat xs.length).toUInt64 then 0
                      else if sz < (UInt32.ofNat xs.length).toUInt64 then 4294967295 else 1)],
            st0.locals, {}, { containsAllFn := cFn }⟩ := rfl
    have h24_31 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog 24
          (MacroCell_jbKt_containsAll_1_prog.drop 24)
          ⟨24, [], st0.locals, {}, { containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 31
          (MacroCell_jbKt_containsAll_1_prog.drop 31)
          ⟨31, [.i32 (if sz == 0 then 0 else if sz < 0 then 4294967295 else 1)],
            st0.locals, {}, { containsAllFn := cFn }⟩ := rfl
    have h32_52 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 14) MacroCell_jbKt_containsAll_1_prog 32
          (MacroCell_jbKt_containsAll_1_prog.drop 32)
          ⟨32, [], st0.locals, {}, { containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 52
          (MacroCell_jbKt_containsAll_1_prog.drop 52)
          ⟨52, [.i32 (if xs.isEmpty then 1 else 0)],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.i32 lv)) 3 (.ext (.offsetList xs))) 4 (.i32 0),
            {}, { containsAllFn := cFn }⟩ := rfl
    have h55_58 (g : Nat) :
        Jvm.runJvmResFast hlBridgeHooks (g + 3) MacroCell_jbKt_containsAll_1_prog 55
          (MacroCell_jbKt_containsAll_1_prog.drop 55)
          ⟨55, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.i32 lv)) 3 (.ext (.offsetList xs))) 4 (.i32 0),
            {}, { containsAllFn := cFn }⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 58
          (MacroCell_jbKt_containsAll_1_prog.drop 58)
          ⟨58, [], locs58, {},
            { iters := [(0, xs.map (fun p => .ext (.boxedOffset p)))],
              nextIterId := 1, containsAllFn := cFn }⟩ := rfl
    rw [show f + 46 = (f + 38) + 8 by omega, h0_8, hxsEmp]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 8 = .ifeq 11 :: MacroCell_jbKt_containsAll_1_prog.drop 9 from rfl]
    rw [show f + 38 = (f + 37) + 1 by omega, hl_fast_ifeq_branch rfl]
    rw [show f + 37 = (f + 27) + 10 by omega, h11_21]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 21 = .ifge 24 :: MacroCell_jbKt_containsAll_1_prog.drop 22 from rfl]
    rw [show f + 27 = (f + 26) + 1 by omega, Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
    simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, hcmpSize,
      ↓reduceIte]
    rw [show f + 26 = (f + 19) + 7 by omega, h24_31]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 31 = .ifle 34 :: MacroCell_jbKt_containsAll_1_prog.drop 32 from rfl]
    rw [show f + 19 = (f + 18) + 1 by omega, Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
    simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, hcmpPos,
      Bool.false_eq_true, ↓reduceIte]
    rw [show f + 18 = (f + 4) + 14 by omega, h32_52, hxsEmp]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 52 = .ifeq 55 :: MacroCell_jbKt_containsAll_1_prog.drop 53 from rfl]
    rw [show f + 4 = (f + 3) + 1 by omega, hl_fast_ifeq_branch rfl]
    exact h55_58 f
  -- Step 2: Loop 1 (PC 58 -> PC 118)
  let fAfterL1 := 104 * xs.length + 249
  obtain ⟨locs118, hpres118, hL1⟩ := hl_containsAll_inBounds_loop lv cFn xs locs58 fAfterL1 rfl rfl hIn
  -- Step 3: PC 118 -> PC 140
  let locs140 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs118
    3 (.i32 half)) 5 (.ext (.offsetList xs))) 6 (.i32 0)) 7 (.heapRef 0)) 8 (.heapRef 2)) 9 (.ext (.iterRef 1))
  let hp2 : HLBridgeHeap := { iters := [(1, []), (0, [])], nextIterId := 2, containsAllFn := cFn }
  have h118_140 (f : Nat) :
      Jvm.runJvmResFast hlBridgeHooks (f + 22) MacroCell_jbKt_containsAll_1_prog 118
        (MacroCell_jbKt_containsAll_1_prog.drop 118)
        ⟨118, [], locs118, {}, { iters := [(0, [])], nextIterId := 1, containsAllFn := cFn }⟩ =
      Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog 140
        (MacroCell_jbKt_containsAll_1_prog.drop 140)
        ⟨140, [], locs140,
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" #[],
                         .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                         .objArray "java/lang/Object" #[]] },
          { iters := [(1, xs.map (fun p => .ext (.boxedOffset p))), (0, [])],
            nextIterId := 2, containsAllFn := cFn }⟩ := by
    have hl0 : locs118 1 = .ext (.offsetList xs) := by rw [hpres118 1 (by omega)]; rfl
    have hl2 : locs118 2 = .i32 lv := by rw [hpres118 2 (by omega)]; rfl
    have hwrap : locs118 = Jvm.setLocal (Jvm.setLocal locs118 1 (.ext (.offsetList xs))) 2 (.i32 lv) := by
      funext i; unfold Jvm.setLocal
      rcases i with _ | _ | _ | n <;> simp_all
    conv => lhs; rw [hwrap]
    change Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog 140
        (MacroCell_jbKt_containsAll_1_prog.drop 140)
        ⟨140, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal locs118 1 (.ext (.offsetList xs))) 2 (.i32 lv))
            3 (.i32 ((1 : UInt32) <<< ((lv - 1) &&& 31)))) 5 (.ext (.offsetList xs)))
            6 (.i32 0)) 7 (.heapRef 0)) 8 (.heapRef 2)) 9 (.ext (.iterRef 1)),
          { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                         .objArray "java/lang/Object" #[],
                         .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                         .objArray "java/lang/Object" #[]] },
          { iters := [(1, xs.map (fun p => .ext (.boxedOffset p))), (0, [])],
            nextIterId := 2, containsAllFn := cFn }⟩ = _
    rw [hshlHalf, ← hwrap]
  -- Step 4: Loop 2 (PC 140 -> PC 169)
  let fAfterL2 := 79 * xs.length + 224
  obtain ⟨locs169, extra2, hpres169, hL2⟩ := hl_containsAll_partNS_loop half cFn xs [] [] locs140 fAfterL2 0
    rfl rfl rfl rfl
  simp only [List.nil_append, List.map_nil] at hL2
  -- Step 5: PC 169 -> PC 199
  let jh169 : Jvm.JvmHeap HLBridgeExt :=
    { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                   .objArray "java/lang/Object" (north.map (fun q => .ext (.boxedOffset q))).toArray,
                   .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                   .objArray "java/lang/Object" (south.map (fun q => .ext (.boxedOffset q))).toArray] }
  let jh199 : Jvm.JvmHeap HLBridgeExt :=
    { objects := #[.instance "java/util/ArrayList" [("arr", .heapRef 1)],
                   .objArray "java/lang/Object" (north.map (fun q => .ext (.boxedOffset q))).toArray,
                   .instance "java/util/ArrayList" [("arr", .heapRef 3)],
                   .objArray "java/lang/Object" (south.map (fun q => .ext (.boxedOffset q))).toArray,
                   .instance "kotlin/Pair" [("first", .heapRef 0), ("second", .heapRef 2)],
                   .instance "java/util/ArrayList" [("arr", .heapRef 6)],
                   .objArray "java/lang/Object" #[],
                   .instance "java/util/ArrayList" [("arr", .heapRef 8)],
                   .objArray "java/lang/Object" #[],
                   .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 0)]] }
  let locs199 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs169
      4 (.heapRef 4)) 5 (.heapRef 0)) 6 (.heapRef 2)) 8 (.heapRef 0)) 9 (.i32 0))
      10 (.heapRef 5)) 11 (.heapRef 7)) 12 (.heapRef 9)
  have h169_199 (f : Nat) :
      Jvm.runJvmResFast hlBridgeHooks (f + 30) MacroCell_jbKt_containsAll_1_prog 169
        (MacroCell_jbKt_containsAll_1_prog.drop 169) ⟨169, [], locs169, jh169, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog 199
        (MacroCell_jbKt_containsAll_1_prog.drop 199) ⟨199, [], locs199, jh199, hp2⟩ := by
    have hl7 : locs169 7 = .heapRef 0 := by rw [hpres169 7 (by omega)]; rfl
    have hl8 : locs169 8 = .heapRef 2 := by rw [hpres169 8 (by omega)]; rfl
    have hwrap : locs169 = Jvm.setLocal (Jvm.setLocal locs169 7 (.heapRef 0)) 8 (.heapRef 2) := by
      funext i; unfold Jvm.setLocal
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp_all
    conv => lhs; rw [hwrap]
    change Jvm.runJvmResFast hlBridgeHooks f MacroCell_jbKt_containsAll_1_prog 199
        (MacroCell_jbKt_containsAll_1_prog.drop 199)
        ⟨199, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal locs169 7 (.heapRef 0)) 8 (.heapRef 2))
              4 (.heapRef 4)) 5 (.heapRef 0)) 6 (.heapRef 2)) 8 (.heapRef 0)) 9 (.i32 0))
              10 (.heapRef 5)) 11 (.heapRef 7)) 12 (.heapRef 9),
          jh199, hp2⟩ = _
    rw [← hwrap]
  -- Helper builders for Loop 3 & Loop 4 steps
  have hPartL3_exit : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (idx : UInt32),
      locs 12 = .heapRef 9 →
      jh.get? 9 = some (.instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 idx)]) →
      jh.get? 1 = some (.objArray "java/lang/Object" (north.map (fun q => .ext (.boxedOffset q))).toArray) →
      idx.toNat = north.length →
      Jvm.runJvmResFast hlBridgeHooks (g + 3) MacroCell_jbKt_containsAll_1_prog 199
        (MacroCell_jbKt_containsAll_1_prog.drop 199) ⟨199, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 228
        (MacroCell_jbKt_containsAll_1_prog.drop 228) ⟨228, [], locs, jh, hp2⟩ := by
    intro g locs jh idx h12 hjit hj1 hidx
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 199 =
        .aload 12 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq 228 :: MacroCell_jbKt_containsAll_1_prog.drop 202 from rfl]
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h12) rfl]
    rw [show g + 2 = (g + 1) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_hasNext hjit hj1) rfl]
    have hnotLt : ¬(idx.toNat < (north.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size) := by
      simp [hidx]
    simp only [hnotLt, ↓reduceIte]
    exact hl_fast_ifeq_branch rfl
  have hPartL3_body : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (idx : UInt32) (hlt : idx.toNat < north.length),
      locs 3 = .i32 half → locs 12 = .heapRef 9 →
      jh.get? 9 = some (.instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 idx)]) →
      jh.get? 1 = some (.objArray "java/lang/Object" (north.map (fun q => .ext (.boxedOffset q))).toArray) →
      let p := north[idx.toNat]'hlt
      let jh1 := jh.set 9 (.instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 (idx + 1))])
      let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 13 (.ext (.boxedOffset p))) 14 (.i64 p)) 16 (.i32 0)
      Jvm.runJvmResFast hlBridgeHooks (g + 15) MacroCell_jbKt_containsAll_1_prog 199
        (MacroCell_jbKt_containsAll_1_prog.drop 199) ⟨199, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 214
        (.if_icmpge 217 :: MacroCell_jbKt_containsAll_1_prog.drop 215)
        ⟨214, [.i32 half, .i32 (unpackIntOffsetX p)], locs1, jh1, hp2⟩ := by
    intro g locs jh idx hlt h3 h12 hjit hj1
    have hltArr : idx.toNat < (north.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size := by simp [hlt]
    have helem : (north.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray[idx.toNat]'hltArr =
        .ext (.boxedOffset (north[idx.toNat]'hlt)) := by simp
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 199 =
        .aload 12 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq 228 :: .aload 12 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
        MacroCell_jbKt_containsAll_1_prog.drop 204 from rfl]
    rw [show g + 15 = (g + 14) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h12) rfl]
    rw [show g + 14 = (g + 13) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_hasNext hjit hj1) rfl]
    simp only [hltArr, ↓reduceIte]
    rw [show g + 13 = (g + 12) + 1 by omega, hl_fast_ifeq_fallthrough rfl]
    rw [show g + 12 = (g + 11) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h12) rfl]
    rw [show g + 11 = (g + 10) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_next hjit hj1 hltArr) rfl]
    rw [helem]
    exact hl_partArr_mid_L3 g half (north[idx.toNat]'hlt) locs _ hp2 h3
  have hPartL3_true : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (p : UInt64) (accL : List UInt64),
      locs 13 = .ext (.boxedOffset p) →
      jh.get? 6 = some (.objArray "java/lang/Object" (accL.map (fun q => .ext (.boxedOffset q))).toArray) →
      (∃ lListAddr, locs 10 = .heapRef lListAddr ∧
        jh.get? lListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef 6)])) →
      Jvm.runJvmResFast hlBridgeHooks (g + 9) MacroCell_jbKt_containsAll_1_prog 215
        (MacroCell_jbKt_containsAll_1_prog.drop 215) ⟨215, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 199
        (MacroCell_jbKt_containsAll_1_prog.drop 199)
        ⟨199, [], locs,
          jh.set 6 (.objArray "java/lang/Object" ((accL ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray), hp2⟩ := by
    intro g locs jh p accL h13 hj6 ⟨lAddr, h10, hjl⟩
    have hpush : (accL.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset p)) =
        ((accL ++ [p]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by simp [List.map_append]
    have hpre : Jvm.runJvmResFast hlBridgeHooks (g + 9) MacroCell_jbKt_containsAll_1_prog 215
        (MacroCell_jbKt_containsAll_1_prog.drop 215) ⟨215, [], locs, jh, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks (g + 6) MacroCell_jbKt_containsAll_1_prog 219
        (MacroCell_jbKt_containsAll_1_prog.drop 219) ⟨219, [], locs, jh, hp2⟩ := rfl
    rw [hpre]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 219 =
        .aload 10 :: .aload 13 :: .invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" ::
        MacroCell_jbKt_containsAll_1_prog.drop 222 from rfl]
    rw [show g + 6 = (g + 5) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h10) rfl]
    rw [show g + 5 = (g + 4) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h13) rfl]
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_add hjl hj6) rfl]
    rw [hpush]; rfl
  have hPartL3_false : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (p : UInt64) (accR : List UInt64),
      locs 13 = .ext (.boxedOffset p) →
      jh.get? 8 = some (.objArray "java/lang/Object" (accR.map (fun q => .ext (.boxedOffset q))).toArray) →
      (∃ rListAddr, locs 11 = .heapRef rListAddr ∧
        jh.get? rListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef 8)])) →
      Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog 217
        (MacroCell_jbKt_containsAll_1_prog.drop 217) ⟨217, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 199
        (MacroCell_jbKt_containsAll_1_prog.drop 199)
        ⟨199, [], locs,
          jh.set 8 (.objArray "java/lang/Object" ((accR ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray), hp2⟩ := by
    intro g locs jh p accR h13 hj8 ⟨rAddr, h11, hjr⟩
    have hpush : (accR.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset p)) =
        ((accR ++ [p]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by simp [List.map_append]
    have hpre : Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog 217
        (MacroCell_jbKt_containsAll_1_prog.drop 217) ⟨217, [], locs, jh, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks (g + 5) MacroCell_jbKt_containsAll_1_prog 223
        (MacroCell_jbKt_containsAll_1_prog.drop 223) ⟨223, [], locs, jh, hp2⟩ := rfl
    rw [hpre]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 223 =
        .aload 11 :: .aload 13 :: .invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" ::
        MacroCell_jbKt_containsAll_1_prog.drop 226 from rfl]
    rw [show g + 5 = (g + 4) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h11) rfl]
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h13) rfl]
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_add hjr hj8) rfl]
    rw [hpush]; rfl
  -- Step 6: Loop 3 (PC 199 -> PC 228)
  let fAfterL3 := 54 * xs.length + 191 + 25 * south.length
  obtain ⟨locs228, jh228, extra3, hpres228, hsz228, hpresH228, hj6_228, hj8_228, hL3⟩ :=
    hl_containsAll_partArr_loop 199 214 217 228 12 13 14 16 10 11 1 9 6 8
      half north (by omega) hp2 hPartL3_exit hPartL3_body hPartL3_true hPartL3_false
      (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> omega)
      (by decide) (by decide)
      north.length 0 [] [] locs199 jh199 fAfterL3 extra2 5 7
      (by simp) (by simp [locs199, Jvm.setLocal, hpres169 3 (by omega), locs140])
      rfl rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl (by simp [jh199])
  simp only [UInt32.toNat_zero, List.drop_zero, List.nil_append] at hj6_228 hj8_228
  -- Step 7: PC 228 -> PC 258
  have hgetSet2 : ∀ (h : Jvm.JvmHeap HLBridgeExt) (a b : Nat) (o : Jvm.HeapObj HLBridgeExt),
      a < h.objects.size → (h.set a o).get? b = if a = b then some o else h.get? b := by
    intro h a b o ha; unfold Jvm.JvmHeap.set Jvm.JvmHeap.get?
    simp only [ha, ↓reduceDIte]
    by_cases hab : a = b
    · subst hab; simp [ha]
    · simp [hab]
  have hgetAlloc : ∀ (h : Jvm.JvmHeap HLBridgeExt) (b : Nat) (o : Jvm.HeapObj HLBridgeExt),
      (h.alloc o).2.get? b = if b = h.objects.size then some o else h.get? b := by
    intro h b o; unfold Jvm.JvmHeap.alloc Jvm.JvmHeap.get?
    by_cases hb : b = h.objects.size
    · subst hb; simp
    · by_cases hlt : b < h.objects.size
      · simp [hb, hlt, Array.getElem?_push_lt]
      · have hge : h.objects.size < b := by omega
        simp [hb, Array.getElem?_eq_none (by omega : h.objects.size ≤ b),
          Array.getElem?_eq_none (by simp; omega : (h.objects.push o).size ≤ b)]
  have h228_258 : ∃ locs258 jh258,
      (∀ i, i ≤ 6 → locs258 i = locs228 i) ∧
      locs258 8 = .heapRef 5 ∧ locs258 9 = .heapRef 7 ∧
      locs258 13 = .heapRef 11 ∧ locs258 14 = .heapRef 13 ∧ locs258 15 = .heapRef 15 ∧
      jh258.objects.size = 16 ∧
      (∀ a, a < 10 → jh258.get? a = jh228.get? a) ∧
      jh258.get? 11 = some (.instance "java/util/ArrayList" [("arr", .heapRef 12)]) ∧
      jh258.get? 12 = some (.objArray "java/lang/Object" #[]) ∧
      jh258.get? 13 = some (.instance "java/util/ArrayList" [("arr", .heapRef 14)]) ∧
      jh258.get? 14 = some (.objArray "java/lang/Object" #[]) ∧
      jh258.get? 15 = some (.instance "java/util/Iterator" [("arr", .heapRef 3), ("idx", .i32 0)]) ∧
      (∀ g, Jvm.runJvmResFast hlBridgeHooks (g + 30) MacroCell_jbKt_containsAll_1_prog 228
          (MacroCell_jbKt_containsAll_1_prog.drop 228) ⟨228, [], locs228, jh228, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 258
          (MacroCell_jbKt_containsAll_1_prog.drop 258) ⟨258, [], locs258, jh258, hp2⟩) := by
    have h228_0 : locs228 6 = .heapRef 2 := by
      rw [hpres228 6 (by omega) (by omega) (by omega)]; rfl
    have h228_10 : locs228 10 = .heapRef 5 := by
      rw [hpres228 10 (by omega) (by omega) (by omega)]; rfl
    have h228_11 : locs228 11 = .heapRef 7 := by
      rw [hpres228 11 (by omega) (by omega) (by omega)]; rfl
    have hsz10 : jh228.objects.size = 10 := hsz228
    have hj2_228 : jh228.get? 2 = some (.instance "java/util/ArrayList" [("arr", .heapRef 3)]) := by
      rw [hpresH228 2 (by omega) (by omega) (by omega)]; rfl
    have hj3_228 : jh228.get? 3 = some (.objArray "java/lang/Object" (south.map (fun q => .ext (.boxedOffset q))).toArray) := by
      rw [hpresH228 3 (by omega) (by omega) (by omega)]; rfl
    have hj5_228 : jh228.get? 5 = some (.instance "java/util/ArrayList" [("arr", .heapRef 6)]) := by
      rw [hpresH228 5 (by omega) (by omega) (by omega)]; rfl
    have hj7_228 : jh228.get? 7 = some (.instance "java/util/ArrayList" [("arr", .heapRef 8)]) := by
      rw [hpresH228 7 (by omega) (by omega) (by omega)]; rfl
    let jhA := (jh228.alloc (.instance "kotlin/Pair" [])).2.set 10
      (.instance "kotlin/Pair" [("first", .heapRef 5), ("second", .heapRef 7)])
    let jhB := ((jhA.alloc (.instance "java/util/ArrayList" [])).2.alloc (.objArray "java/lang/Object" #[])).2.set 11
      (.instance "java/util/ArrayList" [("arr", .heapRef 12)])
    let jhC := ((jhB.alloc (.instance "java/util/ArrayList" [])).2.alloc (.objArray "java/lang/Object" #[])).2.set 13
      (.instance "java/util/ArrayList" [("arr", .heapRef 14)])
    let jh258 := (jhC.alloc (.instance "java/util/Iterator" [("arr", .heapRef 3), ("idx", .i32 0)])).2
    let locs258 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs228
        7 (.heapRef 10)) 8 (.heapRef 5)) 9 (.heapRef 7)) 11 (.heapRef 2)) 12 (.i32 0))
        13 (.heapRef 11)) 14 (.heapRef 13)) 15 (.heapRef 15)
    have hszA : jhA.objects.size = 11 := by
      dsimp only [jhA]; unfold Jvm.JvmHeap.set Jvm.JvmHeap.alloc; split <;> simp [hsz10]
    have hszB : jhB.objects.size = 13 := by
      dsimp only [jhB]; unfold Jvm.JvmHeap.set Jvm.JvmHeap.alloc; split <;> simp [hszA]
    have hszC : jhC.objects.size = 15 := by
      dsimp only [jhC]; unfold Jvm.JvmHeap.set Jvm.JvmHeap.alloc; split <;> simp [hszB]
    have hsz258 : jh258.objects.size = 16 := by simp [jh258, Jvm.JvmHeap.alloc, hszC]
    have hgetA : ∀ a, jhA.get? a = if a = 10 then some (.instance "kotlin/Pair" [("first", .heapRef 5), ("second", .heapRef 7)]) else jh228.get? a := by
      intro a; dsimp only [jhA]
      rw [hgetSet2 _ 10 a _ (by simp [Jvm.JvmHeap.alloc, hsz10]), hgetAlloc _ a _, hsz10]
      by_cases ha : a = 10 <;> simp [ha, eq_comm]
    have hgetB : ∀ a, jhB.get? a =
        if a = 11 then some (.instance "java/util/ArrayList" [("arr", .heapRef 12)])
        else if a = 12 then some (.objArray "java/lang/Object" #[])
        else jhA.get? a := by
      intro a; dsimp only [jhB]
      rw [hgetSet2 _ 11 a _ (by simp [Jvm.JvmHeap.alloc, hszA]), hgetAlloc _ a _, hgetAlloc _ a _]
      simp only [Jvm.JvmHeap.alloc, Array.size_push, hszA]
      by_cases h11 : a = 11
      · subst h11; simp
      · by_cases h12 : a = 12
        · subst h12; simp
        · simp [h11, h12, eq_comm]
    have hgetC : ∀ a, jhC.get? a =
        if a = 13 then some (.instance "java/util/ArrayList" [("arr", .heapRef 14)])
        else if a = 14 then some (.objArray "java/lang/Object" #[])
        else jhB.get? a := by
      intro a; dsimp only [jhC]
      rw [hgetSet2 _ 13 a _ (by simp [Jvm.JvmHeap.alloc, hszB]), hgetAlloc _ a _, hgetAlloc _ a _]
      simp only [Jvm.JvmHeap.alloc, Array.size_push, hszB]
      by_cases h13 : a = 13
      · subst h13; simp
      · by_cases h14 : a = 14
        · subst h14; simp
        · simp [h13, h14, eq_comm]
    have hget258 : ∀ a, jh258.get? a =
        if a = 15 then some (.instance "java/util/Iterator" [("arr", .heapRef 3), ("idx", .i32 0)])
        else jhC.get? a := by
      intro a; dsimp only [jh258]; rw [hgetAlloc _ a _, hszC]
    refine ⟨locs258, jh258, fun i hi => by
        have : i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 := by omega
        simp [locs258, Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
          this.2.2.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2],
      rfl, rfl, rfl, rfl, rfl, hsz258,
      fun a ha => by rw [hget258, ite_eq_right (by omega), hgetC, ite_eq_right (by omega), ite_eq_right (by omega),
        hgetB, ite_eq_right (by omega), ite_eq_right (by omega), hgetA, ite_eq_right (by omega)],
      by rw [hget258, ite_eq_right (by omega), hgetC, ite_eq_right (by omega), ite_eq_right (by omega), hgetB, ite_eq_left rfl],
      by rw [hget258, ite_eq_right (by omega), hgetC, ite_eq_right (by omega), ite_eq_right (by omega), hgetB, ite_eq_right (by omega), ite_eq_left rfl],
      by rw [hget258, ite_eq_right (by omega), hgetC, ite_eq_left rfl],
      by rw [hget258, ite_eq_right (by omega), hgetC, ite_eq_right (by omega), ite_eq_left rfl],
      by rw [hget258, ite_eq_left rfl], ?_⟩
    intro g
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 228 =
        .newClass "kotlin/Pair" :: .dup :: .aload 10 :: .aload 11 ::
        .invokespecial "kotlin/Pair" "<init>" "(Ljava/lang/Object;Ljava/lang/Object;)V" ::
        .astore 7 :: .aload 7 :: .invokevirtual "kotlin/Pair" "component1" "()Ljava/lang/Object;" ::
        .checkcast "java/util/List" :: .astore 8 ::
        .aload 7 :: .invokevirtual "kotlin/Pair" "component2" "()Ljava/lang/Object;" ::
        .checkcast "java/util/List" :: .astore 9 ::
        .aload 6 :: .checkcast "java/lang/Iterable" :: .astore 11 :: .iconst 0 :: .istore 12 ::
        .newClass "java/util/ArrayList" :: .dup :: .invokespecial "java/util/ArrayList" "<init>" "()V" :: .astore 13 ::
        .newClass "java/util/ArrayList" :: .dup :: .invokespecial "java/util/ArrayList" "<init>" "()V" :: .astore 14 ::
        .aload 11 :: .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" :: .astore 15 ::
        MacroCell_jbKt_containsAll_1_prog.drop 258 from rfl]
    -- PC 228..233 (Pair alloc + init + astore 7)
    have hPairInit {pc0 : Nat} : Jvm.stepInstr hlBridgeHooks (.invokespecial "kotlin/Pair" "<init>" "(Ljava/lang/Object;Ljava/lang/Object;)V")
        ⟨pc0, .heapRef 7 :: .heapRef 5 :: .heapRef 10 :: .heapRef 10 :: [], locs228,
          (jh228.alloc (.instance "kotlin/Pair" [])).2, hp2⟩ =
        .inl (some ⟨pc0 + 1, .heapRef 10 :: [], locs228, jhA, hp2⟩) := by
      change hlBridgeHooks.stepInvokeSpecial
        ⟨pc0, .heapRef 7 :: .heapRef 5 :: .heapRef 10 :: .heapRef 10 :: [], locs228,
          (jh228.alloc (.instance "kotlin/Pair" [])).2, hp2⟩
        "kotlin/Pair" "<init>" "(Ljava/lang/Object;Ljava/lang/Object;)V" = _
      unfold hlBridgeHooks
      exact mkSimpleHooks_stepInvokeSpecial_void (args := [.heapRef 10, .heapRef 5, .heapRef 7]) (rest := [.heapRef 10]) rfl
        (by
          change (if hlHasClass (jh228.alloc (.instance "kotlin/Pair" [])).2 10 "kotlin/Pair" &&
              (Jvm.JvmVal.heapRef 5).isRef && (Jvm.JvmVal.heapRef 7).isRef then
            some (none, jhA, hp2) else none) = _
          have hcls : hlHasClass (jh228.alloc (.instance "kotlin/Pair" [])).2 10 "kotlin/Pair" = true := by
            unfold hlHasClass; rw [hgetAlloc, hsz10]; rfl
          rw [hcls]; rfl)
    rw [show g + 30 = (g + 29) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [hsz10]
    rw [show g + 29 = (g + 28) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 28 = (g + 27) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h228_10) rfl]
    rw [show g + 27 = (g + 26) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h228_11) rfl]
    change Jvm.runJvmResFast hlBridgeHooks (g + 26) MacroCell_jbKt_containsAll_1_prog (228 + 1 + 1 + 1 + 1) _
      ⟨228 + 1 + 1 + 1 + 1, [.heapRef 7, .heapRef 5, .heapRef 10, .heapRef 10], locs228,
        (jh228.alloc (.instance "kotlin/Pair" [])).2, hp2⟩ = _
    rw [show g + 26 = (g + 25) + 1 by omega, hl_fast_step rfl (by simp) hPairInit rfl]
    rw [show g + 25 = (g + 24) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    -- PC 234..241 (component1, checkcast List, astore 8, component2, checkcast List, astore 9)
    rw [show g + 24 = (g + 23) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 10) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 23 = (g + 22) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_pair_comp1 (by rw [hgetA, ite_eq_left rfl])) rfl]
    rw [show g + 22 = (g + 21) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast (by rw [hgetA, ite_eq_right (by omega), hj5_228]) rfl) rfl]
    rw [show g + 21 = (g + 20) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 20 = (g + 19) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 10) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 19 = (g + 18) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_pair_comp2 (by rw [hgetA, ite_eq_left rfl])) rfl]
    rw [show g + 18 = (g + 17) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast (by rw [hgetA, ite_eq_right (by omega), hj7_228]) rfl) rfl]
    rw [show g + 17 = (g + 16) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    -- PC 242..246 (aload 6, checkcast Iterable, astore 11, iconst 0, istore 12)
    rw [show g + 16 = (g + 15) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 2) (by simp [Jvm.setLocal, h228_0])) rfl]
    rw [show g + 15 = (g + 14) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast (by rw [hgetA, ite_eq_right (by omega), hj2_228]) rfl) rfl]
    rw [show g + 14 = (g + 13) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 13 = (g + 12) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 12 = (g + 11) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    -- PC 247..254 (two ArrayList inits + astore 13, 14)
    rw [show g + 11 = (g + 8) + 3 by omega, hl_step_newArrayList_init0]
    simp only [hszA]
    change Jvm.runJvmResFast hlBridgeHooks (g + 8) MacroCell_jbKt_containsAll_1_prog _ _
      ⟨_, [.heapRef 11], _, jhB, hp2⟩ = _
    rw [show g + 8 = (g + 7) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 7 = (g + 4) + 3 by omega, hl_step_newArrayList_init0]
    simp only [hszB]
    change Jvm.runJvmResFast hlBridgeHooks (g + 4) MacroCell_jbKt_containsAll_1_prog _ _
      ⟨_, [.heapRef 13], _, jhC, hp2⟩ = _
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    -- PC 255..257 (aload 11, iterator, astore 15)
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 2) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 2 = (g + 1) + 1 by omega, hl_fast_step rfl (by simp)
      (hl_step_iterable_iter_arr (by rw [hgetC, ite_eq_right (by omega), ite_eq_right (by omega), hgetB, ite_eq_right (by omega), ite_eq_right (by omega), hgetA, ite_eq_right (by omega), hj2_228])
        (by rw [hgetC, ite_eq_right (by omega), ite_eq_right (by omega), hgetB, ite_eq_right (by omega), ite_eq_right (by omega), hgetA, ite_eq_right (by omega), hj3_228])) rfl]
    change Jvm.runJvmResFast hlBridgeHooks (g + 1) MacroCell_jbKt_containsAll_1_prog _ _
      ⟨_, [.heapRef jhC.objects.size], _, jh258, hp2⟩ = _
    rw [hszC]
    rw [hl_fast_step rfl (by simp) rfl rfl]
  obtain ⟨locs258, jh258, hpres258, hl8_258, hl9_258, hl13_258, hl14_258, hl15_258,
    hsz258, hpresH258, hj11_258, hj12_258, hj13_258, hj14_258, hj15_258, hstep228_258⟩ := h228_258
  -- Step 8: Loop 4 (PC 258 -> PC 287)
  have hPartL4_exit : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (idx : UInt32),
      locs 15 = .heapRef 15 →
      jh.get? 15 = some (.instance "java/util/Iterator" [("arr", .heapRef 3), ("idx", .i32 idx)]) →
      jh.get? 3 = some (.objArray "java/lang/Object" (south.map (fun q => .ext (.boxedOffset q))).toArray) →
      idx.toNat = south.length →
      Jvm.runJvmResFast hlBridgeHooks (g + 3) MacroCell_jbKt_containsAll_1_prog 258
        (MacroCell_jbKt_containsAll_1_prog.drop 258) ⟨258, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 287
        (MacroCell_jbKt_containsAll_1_prog.drop 287) ⟨287, [], locs, jh, hp2⟩ := by
    intro g locs jh idx h15 hjit hj3 hidx
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 258 =
        .aload 15 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq 287 :: MacroCell_jbKt_containsAll_1_prog.drop 261 from rfl]
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h15) rfl]
    rw [show g + 2 = (g + 1) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_hasNext hjit hj3) rfl]
    have hnotLt : ¬(idx.toNat < (south.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size) := by simp [hidx]
    simp only [hnotLt, ↓reduceIte]
    exact hl_fast_ifeq_branch rfl
  have hPartL4_body : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (idx : UInt32) (hlt : idx.toNat < south.length),
      locs 3 = .i32 half → locs 15 = .heapRef 15 →
      jh.get? 15 = some (.instance "java/util/Iterator" [("arr", .heapRef 3), ("idx", .i32 idx)]) →
      jh.get? 3 = some (.objArray "java/lang/Object" (south.map (fun q => .ext (.boxedOffset q))).toArray) →
      let p := south[idx.toNat]'hlt
      let jh1 := jh.set 15 (.instance "java/util/Iterator" [("arr", .heapRef 3), ("idx", .i32 (idx + 1))])
      let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 16 (.ext (.boxedOffset p))) 17 (.i64 p)) 19 (.i32 0)
      Jvm.runJvmResFast hlBridgeHooks (g + 15) MacroCell_jbKt_containsAll_1_prog 258
        (MacroCell_jbKt_containsAll_1_prog.drop 258) ⟨258, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 273
        (.if_icmpge 276 :: MacroCell_jbKt_containsAll_1_prog.drop 274)
        ⟨273, [.i32 half, .i32 (unpackIntOffsetX p)], locs1, jh1, hp2⟩ := by
    intro g locs jh idx hlt h3 h15 hjit hj3
    have hltArr : idx.toNat < (south.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size := by simp [hlt]
    have helem : (south.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray[idx.toNat]'hltArr =
        .ext (.boxedOffset (south[idx.toNat]'hlt)) := by simp
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 258 =
        .aload 15 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq 287 :: .aload 15 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
        MacroCell_jbKt_containsAll_1_prog.drop 263 from rfl]
    rw [show g + 15 = (g + 14) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h15) rfl]
    rw [show g + 14 = (g + 13) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_hasNext hjit hj3) rfl]
    simp only [hltArr, ↓reduceIte]
    rw [show g + 13 = (g + 12) + 1 by omega, hl_fast_ifeq_fallthrough rfl]
    rw [show g + 12 = (g + 11) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h15) rfl]
    rw [show g + 11 = (g + 10) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_next hjit hj3 hltArr) rfl]
    rw [helem]
    exact hl_partArr_mid_L4 g half (south[idx.toNat]'hlt) locs _ hp2 h3
  have hPartL4_true : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (p : UInt64) (accL : List UInt64),
      locs 16 = .ext (.boxedOffset p) →
      jh.get? 12 = some (.objArray "java/lang/Object" (accL.map (fun q => .ext (.boxedOffset q))).toArray) →
      (∃ lListAddr, locs 13 = .heapRef lListAddr ∧
        jh.get? lListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef 12)])) →
      Jvm.runJvmResFast hlBridgeHooks (g + 9) MacroCell_jbKt_containsAll_1_prog 274
        (MacroCell_jbKt_containsAll_1_prog.drop 274) ⟨274, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 258
        (MacroCell_jbKt_containsAll_1_prog.drop 258)
        ⟨258, [], locs,
          jh.set 12 (.objArray "java/lang/Object" ((accL ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray), hp2⟩ := by
    intro g locs jh p accL h16 hj12 ⟨lAddr, h13, hjl⟩
    have hpush : (accL.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset p)) =
        ((accL ++ [p]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by simp [List.map_append]
    have hpre : Jvm.runJvmResFast hlBridgeHooks (g + 9) MacroCell_jbKt_containsAll_1_prog 274
        (MacroCell_jbKt_containsAll_1_prog.drop 274) ⟨274, [], locs, jh, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks (g + 6) MacroCell_jbKt_containsAll_1_prog 278
        (MacroCell_jbKt_containsAll_1_prog.drop 278) ⟨278, [], locs, jh, hp2⟩ := rfl
    rw [hpre]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 278 =
        .aload 13 :: .aload 16 :: .invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" ::
        MacroCell_jbKt_containsAll_1_prog.drop 281 from rfl]
    rw [show g + 6 = (g + 5) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h13) rfl]
    rw [show g + 5 = (g + 4) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h16) rfl]
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_add hjl hj12) rfl]
    rw [hpush]; rfl
  have hPartL4_false : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt)
      (p : UInt64) (accR : List UInt64),
      locs 16 = .ext (.boxedOffset p) →
      jh.get? 14 = some (.objArray "java/lang/Object" (accR.map (fun q => .ext (.boxedOffset q))).toArray) →
      (∃ rListAddr, locs 14 = .heapRef rListAddr ∧
        jh.get? rListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef 14)])) →
      Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog 276
        (MacroCell_jbKt_containsAll_1_prog.drop 276) ⟨276, [], locs, jh, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 258
        (MacroCell_jbKt_containsAll_1_prog.drop 258)
        ⟨258, [], locs,
          jh.set 14 (.objArray "java/lang/Object" ((accR ++ [p]).map (fun q => .ext (.boxedOffset q))).toArray), hp2⟩ := by
    intro g locs jh p accR h16 hj14 ⟨rAddr, h14, hjr⟩
    have hpush : (accR.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset p)) =
        ((accR ++ [p]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by simp [List.map_append]
    have hpre : Jvm.runJvmResFast hlBridgeHooks (g + 7) MacroCell_jbKt_containsAll_1_prog 276
        (MacroCell_jbKt_containsAll_1_prog.drop 276) ⟨276, [], locs, jh, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks (g + 5) MacroCell_jbKt_containsAll_1_prog 282
        (MacroCell_jbKt_containsAll_1_prog.drop 282) ⟨282, [], locs, jh, hp2⟩ := rfl
    rw [hpre]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 282 =
        .aload 14 :: .aload 16 :: .invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" ::
        MacroCell_jbKt_containsAll_1_prog.drop 285 from rfl]
    rw [show g + 5 = (g + 4) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h14) rfl]
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h16) rfl]
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_add hjr hj14) rfl]
    rw [hpush]; rfl
  let fAfterL4 := 54 * xs.length + 158
  obtain ⟨locs287, jh287, extra4, hpres287, hsz287, hpresH287, hj12_287, hj14_287, hL4⟩ :=
    hl_containsAll_partArr_loop 258 273 276 287 15 16 17 19 13 14 3 15 12 14
      half south (by omega) hp2 hPartL4_exit hPartL4_body hPartL4_true hPartL4_false
      (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> omega)
      (by decide) (by decide)
      south.length 0 [] [] locs258 jh258 fAfterL4 extra3 11 13
      (by simp)
      (by rw [hpres258 3 (by omega), hpres228 3 (by omega) (by omega) (by omega)]; simp [locs199, Jvm.setLocal, hpres169 3 (by omega), locs140])
      hl15_258 hl13_258 hl14_258 (by decide) (by decide)
      hj15_258 (by rw [hpresH258 3 (by omega), hpresH228 3 (by omega) (by omega) (by omega)]; rfl)
      hj11_258 hj13_258 hj12_258 hj14_258 (by omega)
  simp only [UInt32.toNat_zero, List.drop_zero, List.nil_append] at hj12_287 hj14_287
  -- Step 9: PC 287 -> PC 876 (Pair(sw,se), instanceof Level4Node=false, instanceof CellNode=true, containsAll(nw, nwList))
  have hl0_287 : locs287 0 = .ext cell := by
    rw [hpres287 0 (by omega) (by omega) (by omega), hpres258 0 (by omega),
      hpres228 0 (by omega) (by omega) (by omega)]; simp [locs199, Jvm.setLocal, hpres169 0 (by omega), locs140, hpres118 0 (by omega), locs58, st0, initHLState, Jvm.initJvmState]
  have hl3_287 : locs287 3 = .i32 half := by
    rw [hpres287 3 (by omega) (by omega) (by omega), hpres258 3 (by omega),
      hpres228 3 (by omega) (by omega) (by omega)]; simp [locs199, Jvm.setLocal, hpres169 3 (by omega), locs140]
  have hl8_287 : locs287 8 = .heapRef 5 := by rw [hpres287 8 (by omega) (by omega) (by omega), hl8_258]
  have hl9_287 : locs287 9 = .heapRef 7 := by rw [hpres287 9 (by omega) (by omega) (by omega), hl9_258]
  have hl13_287 : locs287 13 = .heapRef 11 := by rw [hpres287 13 (by omega) (by omega) (by omega), hl13_258]
  have hl14_287 : locs287 14 = .heapRef 13 := by rw [hpres287 14 (by omega) (by omega) (by omega), hl14_258]
  have hj5_287 : jh287.get? 5 = some (.instance "java/util/ArrayList" [("arr", .heapRef 6)]) := by
    rw [hpresH287 5 (by omega) (by omega) (by omega), hpresH258 5 (by omega), hpresH228 5 (by omega) (by omega) (by omega)]; rfl
  have hj6_287 : jh287.get? 6 = some (.objArray "java/lang/Object" (nwList.map (fun q => .ext (.boxedOffset q))).toArray) := by
    rw [hpresH287 6 (by omega) (by omega) (by omega), hpresH258 6 (by omega), hj6_228]
  have hj7_287 : jh287.get? 7 = some (.instance "java/util/ArrayList" [("arr", .heapRef 8)]) := by
    rw [hpresH287 7 (by omega) (by omega) (by omega), hpresH258 7 (by omega), hpresH228 7 (by omega) (by omega) (by omega)]; rfl
  have hj8_287 : jh287.get? 8 = some (.objArray "java/lang/Object" (neList.map (fun q => .ext (.boxedOffset q))).toArray) := by
    rw [hpresH287 8 (by omega) (by omega) (by omega), hpresH258 8 (by omega), hj8_228]
  have hj11_287 : jh287.get? 11 = some (.instance "java/util/ArrayList" [("arr", .heapRef 12)]) := by
    rw [hpresH287 11 (by omega) (by omega) (by omega), hj11_258]
  have hj13_287 : jh287.get? 13 = some (.instance "java/util/ArrayList" [("arr", .heapRef 14)]) := by
    rw [hpresH287 13 (by omega) (by omega) (by omega), hj13_258]
  let jh876 := (jh287.alloc (.instance "kotlin/Pair" [])).2.set 16
    (.instance "kotlin/Pair" [("first", .heapRef 11), ("second", .heapRef 13)])
  let locs876 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs287
    10 (.heapRef 16)) 11 (.heapRef 11)) 12 (.heapRef 13)) 13 (.ext cell)
  have hsz876 : jh876.objects.size = 17 := by
    dsimp only [jh876]; unfold Jvm.JvmHeap.set Jvm.JvmHeap.alloc; split <;> simp [hsz287, hsz258]
  have hget876 : ∀ a, jh876.get? a =
      if a = 16 then some (.instance "kotlin/Pair" [("first", .heapRef 11), ("second", .heapRef 13)])
      else jh287.get? a := by
    intro a; dsimp only [jh876]
    rw [hgetSet2 _ 16 a _ (by simp [Jvm.JvmHeap.alloc, hsz287, hsz258]), hgetAlloc _ a _, hsz287, hsz258]
    by_cases ha : a = 16 <;> simp [ha, eq_comm]
  have h287_876 (g : Nat) :
      Jvm.runJvmResFast hlBridgeHooks (g + 28) MacroCell_jbKt_containsAll_1_prog 287
        (MacroCell_jbKt_containsAll_1_prog.drop 287) ⟨287, [], locs287, jh287, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog 876
        (MacroCell_jbKt_containsAll_1_prog.drop 876)
        ⟨876, [.i32 (if cFn nw nwList then 1 else 0)], locs876, jh876, hp2⟩ := by
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 287 =
        .newClass "kotlin/Pair" :: .dup :: .aload 13 :: .aload 14 ::
        .invokespecial "kotlin/Pair" "<init>" "(Ljava/lang/Object;Ljava/lang/Object;)V" ::
        .astore 10 :: .aload 10 :: .invokevirtual "kotlin/Pair" "component1" "()Ljava/lang/Object;" ::
        .checkcast "java/util/List" :: .astore 11 ::
        .aload 10 :: .invokevirtual "kotlin/Pair" "component2" "()Ljava/lang/Object;" ::
        .checkcast "java/util/List" :: .astore 12 ::
        .aload 0 :: .astore 13 :: .aload 13 ::
        .instanceof "com/alexvanyo/composelife/model/MacroCell$Level4Node" :: .ifeq 867 ::
        MacroCell_jbKt_containsAll_1_prog.drop 306 from rfl]
    have hPairInit {pc0 : Nat} : Jvm.stepInstr hlBridgeHooks (.invokespecial "kotlin/Pair" "<init>" "(Ljava/lang/Object;Ljava/lang/Object;)V")
        ⟨pc0, .heapRef 13 :: .heapRef 11 :: .heapRef 16 :: .heapRef 16 :: [], locs287,
          (jh287.alloc (.instance "kotlin/Pair" [])).2, hp2⟩ =
        .inl (some ⟨pc0 + 1, .heapRef 16 :: [], locs287, jh876, hp2⟩) := by
      change hlBridgeHooks.stepInvokeSpecial
        ⟨pc0, .heapRef 13 :: .heapRef 11 :: .heapRef 16 :: .heapRef 16 :: [], locs287,
          (jh287.alloc (.instance "kotlin/Pair" [])).2, hp2⟩
        "kotlin/Pair" "<init>" "(Ljava/lang/Object;Ljava/lang/Object;)V" = _
      unfold hlBridgeHooks
      exact mkSimpleHooks_stepInvokeSpecial_void (args := [.heapRef 16, .heapRef 11, .heapRef 13]) (rest := [.heapRef 16]) rfl
        (by
          change (if hlHasClass (jh287.alloc (.instance "kotlin/Pair" [])).2 16 "kotlin/Pair" &&
              (Jvm.JvmVal.heapRef 11).isRef && (Jvm.JvmVal.heapRef 13).isRef then
            some (none, jh876, hp2) else none) = _
          have hcls : hlHasClass (jh287.alloc (.instance "kotlin/Pair" [])).2 16 "kotlin/Pair" = true := by
            unfold hlHasClass; rw [hgetAlloc, hsz287, hsz258]; rfl
          rw [hcls]; rfl)
    rw [show g + 28 = (g + 27) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [hsz287, hsz258]
    rw [show g + 27 = (g + 26) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 26 = (g + 25) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl13_287) rfl]
    rw [show g + 25 = (g + 24) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl14_287) rfl]
    change Jvm.runJvmResFast hlBridgeHooks (g + 24) MacroCell_jbKt_containsAll_1_prog (287 + 1 + 1 + 1 + 1) _
      ⟨287 + 1 + 1 + 1 + 1, [.heapRef 13, .heapRef 11, .heapRef 16, .heapRef 16], locs287,
        (jh287.alloc (.instance "kotlin/Pair" [])).2, hp2⟩ = _
    rw [show g + 24 = (g + 23) + 1 by omega, hl_fast_step rfl (by simp) hPairInit rfl]
    rw [show g + 23 = (g + 22) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 22 = (g + 21) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 16) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 21 = (g + 20) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_pair_comp1 (by rw [hget876, ite_eq_left rfl])) rfl]
    rw [show g + 20 = (g + 19) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast (by rw [hget876, ite_eq_right (by omega), hj11_287]) rfl) rfl]
    rw [show g + 19 = (g + 18) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 18 = (g + 17) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 16) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 17 = (g + 16) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_pair_comp2 (by rw [hget876, ite_eq_left rfl])) rfl]
    rw [show g + 16 = (g + 15) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast (by rw [hget876, ite_eq_right (by omega), hj13_287]) rfl) rfl]
    rw [show g + 15 = (g + 14) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 14 = (g + 13) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .ext cell) (by simp [Jvm.setLocal, hl0_287])) rfl]
    rw [show g + 13 = (g + 12) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 12 = (g + 11) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .ext cell) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 11 = (g + 10) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 10 = (g + 9) + 1 by omega, hl_fast_ifeq_branch rfl]
    dsimp only
    -- PC 867..875
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 867 =
        .aload 13 :: .instanceof "com/alexvanyo/composelife/model/MacroCell$CellNode" :: .ifeq 1113 ::
        .aload 0 :: .checkcast "com/alexvanyo/composelife/model/MacroCell$CellNode" ::
        .invokevirtual "com/alexvanyo/composelife/model/MacroCell$CellNode" "getNw" "()Lcom/alexvanyo/composelife/model/MacroCell;" ::
        .aload 8 :: .checkcast "java/util/Collection" ::
        .invokestatic "com/alexvanyo/composelife/model/MacroCell_jbKt" "containsAll"
          "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z" ::
        MacroCell_jbKt_containsAll_1_prog.drop 876 from rfl]
    rw [show g + 9 = (g + 8) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .ext cell) (by simp [Jvm.setLocal])) rfl]
    rw [show g + 8 = (g + 7) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 7 = (g + 6) + 1 by omega, hl_fast_ifeq_fallthrough rfl]
    rw [show g + 6 = (g + 5) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .ext cell) (by simp [Jvm.setLocal, hl0_287])) rfl]
    rw [show g + 5 = (g + 4) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload (v := .heapRef 5) (by simp [Jvm.setLocal, hl8_287])) rfl]
    rw [show g + 2 = (g + 1) + 1 by omega, hl_fast_step rfl (by simp)
      (hl_step_arrayList_checkcast (by rw [hget876, ite_eq_right (by omega), hj5_287]) rfl) rfl]
    rw [hl_fast_step rfl (by simp)
      (hl_step_containsAll_arr (by rw [hget876, ite_eq_right (by omega), hj5_287])
        (by rw [hget876, ite_eq_right (by omega), hj6_287])) rfl]
    dsimp only; rfl
  -- Helper: PC 1111 -> return 0
  have h1111_ret0 : ∀ (g : Nat) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt),
      ∃ endSt, Jvm.runJvmResFast hlBridgeHooks (g + 3) MacroCell_jbKt_containsAll_1_prog 1111
        (MacroCell_jbKt_containsAll_1_prog.drop 1111) ⟨1111, [], locs, jh, hp2⟩ = some (.i32 0, endSt) :=
    fun _ _ _ => ⟨_, rfl⟩
  -- Helper: generic shift-map quadrant stage (handles NE, SW, SE!)
  have hShiftStage : ∀ (entryPc loopPc exitPc ifeqPc iterFuel : Nat)
      (getMethod : String) (childTag : Nat) (srcSlot srcListAddr srcArrAddr : Nat)
      (src : List UInt64) (hsrcLen : src.length < 2 ^ 31)
      (dx dy : UInt32) (locs : Nat → HLVal) (jh : Jvm.JvmHeap HLBridgeExt) (g : Nat),
      locs 0 = .ext cell → locs 3 = .i32 half → locs srcSlot = .heapRef srcListAddr →
      jh.get? srcListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef srcArrAddr)]) →
      jh.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      srcListAddr < jh.objects.size → srcArrAddr < jh.objects.size →
      (MacroCell_jbKt_containsAll_1_prog.drop entryPc =
        .aload 0 :: .checkcast "com/alexvanyo/composelife/model/MacroCell$CellNode" ::
        .invokevirtual "com/alexvanyo/composelife/model/MacroCell$CellNode" getMethod
          "()Lcom/alexvanyo/composelife/model/MacroCell;" ::
        .aload srcSlot :: .checkcast "java/lang/Iterable" :: .astore 14 :: .astore 32 ::
        .iconst 0 :: .istore 15 :: .aload 14 :: .astore 16 ::
        .newClass "java/util/ArrayList" :: .dup :: .aload 14 :: .iconst 10 ::
        .invokestatic "kotlin/collections/CollectionsKt" "collectionSizeOrDefault" "(Ljava/lang/Iterable;I)I" ::
        .invokespecial "java/util/ArrayList" "<init>" "(I)V" :: .checkcast "java/util/Collection" :: .astore 17 ::
        .iconst 0 :: .istore 18 :: .aload 16 ::
        .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" :: .astore 19 ::
        MacroCell_jbKt_containsAll_1_prog.drop loopPc) →
      (∀ (k : Nat) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (idx : UInt32) (itA : Nat),
        l 19 = .heapRef itA →
        h.get? itA = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
        h.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
        idx.toNat = src.length →
        Jvm.runJvmResFast hlBridgeHooks (k + 3) MacroCell_jbKt_containsAll_1_prog loopPc
          (MacroCell_jbKt_containsAll_1_prog.drop loopPc) ⟨loopPc, [], l, h, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog exitPc
          (MacroCell_jbKt_containsAll_1_prog.drop exitPc) ⟨exitPc, [], l, h, hp2⟩) →
      (∀ (k : Nat) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt)
        (idx : UInt32) (hlt : idx.toNat < src.length) (acc : List UInt64) (itA dstL dstA : Nat),
        l 3 = .i32 half → l 17 = .heapRef dstL → l 19 = .heapRef itA →
        h.get? itA = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
        h.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
        h.get? dstL = some (.instance "java/util/ArrayList" [("arr", .heapRef dstA)]) →
        h.get? dstA = some (.objArray "java/lang/Object" (acc.map (fun q => .ext (.boxedOffset q))).toArray) →
        itA ≠ dstL → itA ≠ dstA → itA < h.objects.size →
        let p := src[idx.toNat]'hlt
        let shifted := addIntOffset p (packIntOffset dx dy)
        let h' := (h.set itA (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])).set
          dstA (.objArray "java/lang/Object" ((acc ++ [shifted]).map (fun q => .ext (.boxedOffset q))).toArray)
        ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
          Jvm.runJvmResFast hlBridgeHooks (k + iterFuel) MacroCell_jbKt_containsAll_1_prog loopPc
            (MacroCell_jbKt_containsAll_1_prog.drop loopPc) ⟨loopPc, [], l, h, hp2⟩ =
          Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog loopPc
            (MacroCell_jbKt_containsAll_1_prog.drop loopPc) ⟨loopPc, [], l', h', hp2⟩) →
      (MacroCell_jbKt_containsAll_1_prog.drop exitPc =
        .aload 17 :: .checkcast "java/util/List" :: .nop :: .aload 32 :: .swap ::
        .checkcast "java/util/Collection" ::
        .invokestatic "com/alexvanyo/composelife/model/MacroCell_jbKt" "containsAll"
          "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z" ::
        MacroCell_jbKt_containsAll_1_prog.drop ifeqPc) →
      (Jvm.stepInstr hlBridgeHooks (.invokevirtual "com/alexvanyo/composelife/model/MacroCell$CellNode" getMethod
        "()Lcom/alexvanyo/composelife/model/MacroCell;")
        ⟨entryPc + 2, [.ext cell], locs, jh, hp2⟩ =
        .inl (some ⟨entryPc + 3, [.ext (.macroCell (lv - 1) 0 childTag)], locs, jh, hp2⟩)) →
      loopPc = entryPc + 24 → ifeqPc = exitPc + 7 →
      ∃ locs' jh',
        (∀ i, i ≤ 13 → locs' i = locs i) ∧
        jh'.objects.size = jh.objects.size + 3 ∧
        (∀ a, a < jh.objects.size → jh'.get? a = jh.get? a) ∧
        Jvm.runJvmResFast hlBridgeHooks (g + iterFuel * src.length + 34) MacroCell_jbKt_containsAll_1_prog entryPc
          (MacroCell_jbKt_containsAll_1_prog.drop entryPc) ⟨entryPc, [], locs, jh, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks g MacroCell_jbKt_containsAll_1_prog ifeqPc
          (MacroCell_jbKt_containsAll_1_prog.drop ifeqPc)
          ⟨ifeqPc, [.i32 (if cFn childTag (src.map (fun p => addIntOffset p (packIntOffset dx dy))) then 1 else 0)],
            locs', jh', hp2⟩ := by
    intro entryPc loopPc exitPc ifeqPc iterFuel getMethod childTag srcSlot srcListAddr srcArrAddr src hsrcLen
      dx dy locs jh g hl0 hl3 hlSrc hjSrcL hjSrcA hsrcLlt hsrcAlt hDropE hExit hIter hDropX hGetChild hLoopPc hIfeqPc
    subst hLoopPc; subst hIfeqPc
    let dstL := jh.objects.size
    let dstA := jh.objects.size + 1
    let itA := jh.objects.size + 2
    let jh1 := (jh.alloc (.instance "java/util/ArrayList" [])).2
    let jh2 := (jh1.alloc (.objArray "java/lang/Object" #[])).2.set dstL
      (.instance "java/util/ArrayList" [("arr", .heapRef dstA)])
    let jh3 := (jh2.alloc (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 0)])).2
    have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc]
    have hsz2 : jh2.objects.size = jh.objects.size + 2 := by
      dsimp only [jh2]; unfold Jvm.JvmHeap.set Jvm.JvmHeap.alloc; split <;> simp [hsz1]
    have hsz3 : jh3.objects.size = jh.objects.size + 3 := by simp [jh3, Jvm.JvmHeap.alloc, hsz2]
    have hget1 : ∀ a, jh1.get? a = if a = dstL then some (.instance "java/util/ArrayList" []) else jh.get? a :=
      fun a => hgetAlloc jh a _
    have hget2 : ∀ a, jh2.get? a =
        if a = dstL then some (.instance "java/util/ArrayList" [("arr", .heapRef dstA)])
        else if a = dstA then some (.objArray "java/lang/Object" #[])
        else jh.get? a := by
      intro a; dsimp only [jh2]
      rw [hgetSet2 _ dstL a _ (by simp [Jvm.JvmHeap.alloc, hsz1, dstL]; omega), hgetAlloc _ a _, hsz1, hget1 a]
      by_cases hdL : a = dstL
      · subst hdL; simp
      · by_cases hdA : a = dstA
        · subst hdA; simp [dstL, dstA]
        · simp [hdL, hdA, eq_comm, dstA]
    have hget3 : ∀ a, jh3.get? a =
        if a = itA then some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 0)])
        else jh2.get? a := by
      intro a; dsimp only [jh3]; rw [hgetAlloc _ a _, hsz2]
    have hSetup : Jvm.runJvmResFast hlBridgeHooks (g + iterFuel * src.length + 34) MacroCell_jbKt_containsAll_1_prog entryPc
        (MacroCell_jbKt_containsAll_1_prog.drop entryPc) ⟨entryPc, [], locs, jh, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks ((g + 7) + iterFuel * src.length + 3) MacroCell_jbKt_containsAll_1_prog (entryPc + 24)
        (MacroCell_jbKt_containsAll_1_prog.drop (entryPc + 24))
        ⟨entryPc + 24, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
            14 (.heapRef srcListAddr)) 32 (.ext (.macroCell (lv - 1) 0 childTag)))
            15 (.i32 0)) 16 (.heapRef srcListAddr)) 17 (.heapRef dstL)) 18 (.i32 0)) 19 (.heapRef itA),
          jh3, hp2⟩ := by
      rw [hDropE]
      rw [show g + iterFuel * src.length + 34 = (g + iterFuel * src.length + 33) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl0) rfl]
      rw [show g + iterFuel * src.length + 33 = (g + iterFuel * src.length + 32) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 32 = (g + iterFuel * src.length + 31) + 1 by omega, hl_fast_step rfl (by simp) hGetChild rfl]
      rw [show g + iterFuel * src.length + 31 = (g + iterFuel * src.length + 30) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hlSrc) rfl]
      rw [show g + iterFuel * src.length + 30 = (g + iterFuel * src.length + 29) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast hjSrcL rfl) rfl]
      rw [show g + iterFuel * src.length + 29 = (g + iterFuel * src.length + 28) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 28 = (g + iterFuel * src.length + 27) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 27 = (g + iterFuel * src.length + 26) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 26 = (g + iterFuel * src.length + 25) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      dsimp only
      rw [show g + iterFuel * src.length + 25 = (g + iterFuel * src.length + 24) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal] : Jvm.setLocal _ 15 _ 14 = .heapRef srcListAddr)) rfl]
      rw [show g + iterFuel * src.length + 24 = (g + iterFuel * src.length + 23) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 23 = (g + iterFuel * src.length + 22) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 22 = (g + iterFuel * src.length + 21) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      dsimp only
      rw [show g + iterFuel * src.length + 21 = (g + iterFuel * src.length + 20) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal] : Jvm.setLocal _ 16 _ 14 = .heapRef srcListAddr)) rfl]
      rw [show g + iterFuel * src.length + 20 = (g + iterFuel * src.length + 19) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      dsimp only
      change Jvm.runJvmResFast hlBridgeHooks (g + iterFuel * src.length + 19) MacroCell_jbKt_containsAll_1_prog _ _
        ⟨_, .i32 10 :: .heapRef srcListAddr :: .heapRef dstL :: .heapRef dstL :: [], _, jh1, hp2⟩ = _
      rw [show g + iterFuel * src.length + 19 = (g + iterFuel * src.length + 18) + 1 by omega, hl_fast_step rfl (by simp)
        (hl_step_collectionSizeOrDefault_arr (by rw [hget1, ite_eq_right (by omega), hjSrcL]) (by rw [hget1, ite_eq_right (by omega), hjSrcA])) rfl]
      have hcapNonNeg : (UInt32.ofNat (src.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size).toBitVec.slt 0#32 = false := by
        rw [BitVec.slt_eq_decide]
        have hszS : (src.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size = src.length := by simp
        rw [hszS]
        have hlt : 2 * (UInt32.ofNat src.length).toBitVec.toNat < 2 ^ 32 := by
          change 2 * (src.length % 4294967296) < 2 ^ 32; omega
        have htoInt : (UInt32.ofNat src.length).toBitVec.toInt = ↑(UInt32.ofNat src.length).toBitVec.toNat := by
          rw [BitVec.toInt_eq_toNat_cond, ite_eq_left]; exact hlt
        have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
        rw [htoInt, h0]; exact decide_eq_false (by omega)
      rw [show g + iterFuel * src.length + 18 = (g + iterFuel * src.length + 17) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_newArrayList_init1 (by rw [hget1, ite_eq_left rfl]) hcapNonNeg) rfl]
      have hjh2Eq : (jh1.alloc (.objArray "java/lang/Object" #[])).2.set dstL
          (.instance "java/util/ArrayList" [("arr", .heapRef jh1.objects.size)]) = jh2 := by
        rw [hsz1]
      rw [hjh2Eq]
      rw [show g + iterFuel * src.length + 17 = (g + iterFuel * src.length + 16) + 1 by omega, hl_fast_step rfl (by simp)
        (hl_step_arrayList_checkcast (by rw [hget2, ite_eq_left rfl]) rfl) rfl]
      rw [show g + iterFuel * src.length + 16 = (g + iterFuel * src.length + 15) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 15 = (g + iterFuel * src.length + 14) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      rw [show g + iterFuel * src.length + 14 = (g + iterFuel * src.length + 13) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      dsimp only
      rw [show g + iterFuel * src.length + 13 = (g + iterFuel * src.length + 12) + 1 by omega,
        hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal] : Jvm.setLocal _ 18 _ 16 = .heapRef srcListAddr)) rfl]
      rw [show g + iterFuel * src.length + 12 = (g + iterFuel * src.length + 11) + 1 by omega, hl_fast_step rfl (by simp)
        (hl_step_iterable_iter_arr (by rw [hget2, ite_eq_right (by omega), ite_eq_right (by omega), hjSrcL])
          (by rw [hget2, ite_eq_right (by omega), ite_eq_right (by omega), hjSrcA])) rfl]
      rw [show g + iterFuel * src.length + 11 = ((g + 7) + iterFuel * src.length + 3) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
      have hpcEq : entryPc + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = entryPc + 24 := by omega
      have hres1 : (jh2.alloc (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 0)])).1 = itA := hsz2
      simp only [hpcEq, hres1]
      rfl
    let locsBeforeLoop := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      14 (.heapRef srcListAddr)) 32 (.ext (.macroCell (lv - 1) 0 childTag)))
      15 (.i32 0)) 16 (.heapRef srcListAddr)) 17 (.heapRef dstL)) 18 (.i32 0)) 19 (.heapRef itA)
    obtain ⟨locs', jh', hpresL', hsz', hpresH', hjdst', hLoopRun⟩ :=
      hl_containsAll_shiftMap_loop (entryPc + 24) exitPc iterFuel srcArrAddr itA dstL dstA half dx dy src hsrcLen hp2
        (fun k l h idx => hExit k l h idx itA)
        (fun k l h idx hlt acc h3 h17 h19 hjit hjsrc hjdstL hjdstA hitLt =>
          hIter k l h idx hlt acc itA dstL dstA h3 h17 h19 hjit hjsrc hjdstL hjdstA (by omega) (by omega) hitLt)
        ⟨by omega, by omega, by omega, by omega, by omega⟩
        src.length 0 [] locsBeforeLoop jh3 (g + 7) (by simp)
        (by simp [locsBeforeLoop, Jvm.setLocal, hl3])
        (by simp [locsBeforeLoop, Jvm.setLocal])
        (by simp [locsBeforeLoop, Jvm.setLocal])
        (by rw [hget3, ite_eq_left rfl])
        (by rw [hget3, ite_eq_right (by omega), hget2, ite_eq_right (by omega), ite_eq_right (by omega), hjSrcA])
        (by rw [hget3, ite_eq_right (by omega), hget2, ite_eq_left rfl])
        (by rw [hget3, ite_eq_right (by omega), hget2, ite_eq_right (by omega), ite_eq_left rfl]; rfl)
        (by rw [hsz3]; omega)
    simp only [UInt32.toNat_zero, List.drop_zero, List.nil_append] at hjdst'
    refine ⟨locs', jh',
      fun i hi => by
        have : i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 32 := by omega
        rw [hpresL' i (Or.inl (by omega))]
        simp [locsBeforeLoop, Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2.1,
          this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2],
      by rw [hsz', hsz3],
      fun a ha => by rw [hpresH' a (by omega) (by omega), hget3, ite_eq_right (by omega), hget2, ite_eq_right (by omega), ite_eq_right (by omega)],
      ?_⟩
    rw [hSetup, hLoopRun, hDropX]
    have hl17' : locs' 17 = .heapRef dstL := by rw [hpresL' 17 (Or.inl (by omega))]; simp [locsBeforeLoop, Jvm.setLocal]
    have hl32' : locs' 32 = .ext (.macroCell (lv - 1) 0 childTag) := by rw [hpresL' 32 (Or.inr rfl)]; simp [locsBeforeLoop, Jvm.setLocal]
    have hjdstL' : jh'.get? dstL = some (.instance "java/util/ArrayList" [("arr", .heapRef dstA)]) := by
      rw [hpresH' dstL (by omega) (by omega), hget3, ite_eq_right (by omega), hget2, ite_eq_left rfl]
    rw [show g + 7 = (g + 6) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl17') rfl]
    rw [show g + 6 = (g + 5) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast hjdstL' rfl) rfl]
    rw [show g + 5 = (g + 4) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 4 = (g + 3) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl32') rfl]
    rw [show g + 3 = (g + 2) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show g + 2 = (g + 1) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_arrayList_checkcast hjdstL' rfl) rfl]
    rw [hl_fast_step rfl (by simp) (hl_step_containsAll_arr hjdstL' hjdst') rfl]
  -- Helper: generic shift-map exit step
  have hShiftExitGen : ∀ (loopPc exitPc srcArrAddr : Nat) (src : List UInt64)
      (hDrop : MacroCell_jbKt_containsAll_1_prog.drop loopPc =
        .aload 19 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
        .ifeq exitPc :: MacroCell_jbKt_containsAll_1_prog.drop (loopPc + 3))
      (k : Nat) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (idx : UInt32) (itA : Nat),
      l 19 = .heapRef itA →
      h.get? itA = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      h.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      idx.toNat = src.length →
      Jvm.runJvmResFast hlBridgeHooks (k + 3) MacroCell_jbKt_containsAll_1_prog loopPc
        (MacroCell_jbKt_containsAll_1_prog.drop loopPc) ⟨loopPc, [], l, h, hp2⟩ =
      Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog exitPc
        (MacroCell_jbKt_containsAll_1_prog.drop exitPc) ⟨exitPc, [], l, h, hp2⟩ := by
    intro loopPc exitPc srcArrAddr src hDrop k l h idx itA h19 hjit hjsrc hidx
    rw [hDrop]
    rw [show k + 3 = (k + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload h19) rfl]
    rw [show k + 2 = (k + 1) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_hasNext hjit hjsrc) rfl]
    have hnotLt : ¬(idx.toNat < (src.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size) := by simp [hidx]
    simp only [hnotLt, ↓reduceIte]
    exact hl_fast_ifeq_branch rfl
  -- Helper: generic shift-map loop body step (used for NE, SW, SE!)
  have hShiftIterGen : ∀ (loopPc exitPc midFuel addPc srcArrAddr : Nat) (src : List UInt64)
      (dx dy : UInt32)
      (hDropPre : MacroCell_jbKt_containsAll_1_prog.drop loopPc =
        .aload 19 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq exitPc ::
        .aload 19 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" :: .astore 20 ::
        .aload 17 :: .aload 20 :: .checkcast "androidx/compose/ui/unit/IntOffset" ::
        .invokevirtual "androidx/compose/ui/unit/IntOffset" "unbox-impl" "()J" ::
        .lstore 21 :: .astore 33 :: .iconst 0 :: .istore 23 ::
        MacroCell_jbKt_containsAll_1_prog.drop (loopPc + 14))
      (hMid : ∀ (p : UInt64) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (k dstL : Nat),
        l 3 = .i32 half → l 21 = .i64 p → l 33 = .heapRef dstL →
        ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
          Jvm.runJvmResFast hlBridgeHooks (k + midFuel) MacroCell_jbKt_containsAll_1_prog (loopPc + 14)
            (MacroCell_jbKt_containsAll_1_prog.drop (loopPc + 14)) ⟨loopPc + 14, [], l, h, hp2⟩ =
          Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog addPc
            (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
              .pop :: .goto loopPc :: MacroCell_jbKt_containsAll_1_prog.drop exitPc)
            ⟨addPc, [.ext (.boxedOffset (addIntOffset p (packIntOffset dx dy))), .heapRef dstL], l', h, hp2⟩)
      (k : Nat) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt)
      (idx : UInt32) (hlt : idx.toNat < src.length) (acc : List UInt64) (itA dstL dstA : Nat),
      l 3 = .i32 half → l 17 = .heapRef dstL → l 19 = .heapRef itA →
      h.get? itA = some (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 idx)]) →
      h.get? srcArrAddr = some (.objArray "java/lang/Object" (src.map (fun q => .ext (.boxedOffset q))).toArray) →
      h.get? dstL = some (.instance "java/util/ArrayList" [("arr", .heapRef dstA)]) →
      h.get? dstA = some (.objArray "java/lang/Object" (acc.map (fun q => .ext (.boxedOffset q))).toArray) →
      itA ≠ dstL → itA ≠ dstA → itA < h.objects.size →
      let p := src[idx.toNat]'hlt
      let shifted := addIntOffset p (packIntOffset dx dy)
      let h' := (h.set itA (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])).set
        dstA (.objArray "java/lang/Object" ((acc ++ [shifted]).map (fun q => .ext (.boxedOffset q))).toArray)
      ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
        Jvm.runJvmResFast hlBridgeHooks (k + (14 + midFuel + 3)) MacroCell_jbKt_containsAll_1_prog loopPc
          (MacroCell_jbKt_containsAll_1_prog.drop loopPc) ⟨loopPc, [], l, h, hp2⟩ =
        Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog loopPc
          (MacroCell_jbKt_containsAll_1_prog.drop loopPc) ⟨loopPc, [], l', h', hp2⟩ := by
    intro loopPc exitPc midFuel addPc srcArrAddr src dx dy hDropPre hMid
      k l h idx hlt acc itA dstL dstA hl3 hl17 hl19 hjit hjsrc hjdstL hjdstA hneL hneA hitLt
    have hltArr : idx.toNat < (src.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.size := by simp [hlt]
    have helem : (src.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray[idx.toNat]'hltArr =
        .ext (.boxedOffset (src[idx.toNat]'hlt)) := by simp
    let p := src[idx.toNat]'hlt
    let shifted := addIntOffset p (packIntOffset dx dy)
    let h1 := h.set itA (.instance "java/util/Iterator" [("arr", .heapRef srcArrAddr), ("idx", .i32 (idx + 1))])
    let l1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l
      20 (.ext (.boxedOffset p))) 21 (.i64 p)) 33 (.heapRef dstL)) 23 (.i32 0)
    obtain ⟨l', hpres', hMidRun⟩ := hMid p l1 h1 (k + 3) dstL
      (by simp [l1, Jvm.setLocal, hl3]) (by simp [l1, Jvm.setLocal]) (by simp [l1, Jvm.setLocal])
    refine ⟨l', fun i hi => by
        have : i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 23 ∧ i ≠ 33 := by omega
        rw [hpres' i hi]; simp [l1, Jvm.setLocal, this.1, this.2.1, this.2.2.1, this.2.2.2], ?_⟩
    conv => lhs; rw [hDropPre]
    rw [show k + (14 + midFuel + 3) = (k + midFuel + 16) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl19) rfl]
    rw [show k + midFuel + 16 = (k + midFuel + 15) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_hasNext hjit hjsrc) rfl]
    simp only [hltArr, ↓reduceIte]
    rw [show k + midFuel + 15 = (k + midFuel + 14) + 1 by omega, hl_fast_ifeq_fallthrough rfl]
    rw [show k + midFuel + 14 = (k + midFuel + 13) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload hl19) rfl]
    rw [show k + midFuel + 13 = (k + midFuel + 12) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_iter_next hjit hjsrc hltArr) rfl]
    rw [helem]
    rw [show k + midFuel + 12 = (k + midFuel + 11) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    dsimp only
    rw [show k + midFuel + 11 = (k + midFuel + 10) + 1 by omega,
      hl_fast_step rfl (by simp) (hl_step_aload (by simp [Jvm.setLocal, hl17] : Jvm.setLocal l 20 _ 17 = .heapRef dstL)) rfl]
    rw [show k + midFuel + 10 = (k + midFuel + 9) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_aload rfl) rfl]
    rw [show k + midFuel + 9 = (k + midFuel + 8) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show k + midFuel + 8 = (k + midFuel + 7) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show k + midFuel + 7 = (k + midFuel + 6) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show k + midFuel + 6 = (k + midFuel + 5) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show k + midFuel + 5 = (k + midFuel + 4) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    rw [show k + midFuel + 4 = (k + 3 + midFuel) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    dsimp only
    have hpc14 : loopPc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = loopPc + 14 := by omega
    rw [hpc14, hMidRun]
    have hjdstL1 : h1.get? dstL = some (.instance "java/util/ArrayList" [("arr", .heapRef dstA)]) := by
      rw [hgetSet2 h itA dstL _ hitLt, ite_eq_right hneL, hjdstL]
    have hjdstA1 : h1.get? dstA = some (.objArray "java/lang/Object" (acc.map (fun q => .ext (.boxedOffset q))).toArray) := by
      rw [hgetSet2 h itA dstA _ hitLt, ite_eq_right hneA, hjdstA]
    have hpush : (acc.map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray.push (.ext (.boxedOffset shifted)) =
        ((acc ++ [shifted]).map (fun q => Jvm.JvmVal.ext (HLBridgeExt.boxedOffset q))).toArray := by simp [List.map_append]
    rw [show k + 3 = (k + 2) + 1 by omega, hl_fast_step rfl (by simp) (hl_step_collection_add hjdstL1 hjdstA1) rfl]
    rw [hpush]
    rw [show k + 2 = (k + 1) + 1 by omega, hl_fast_step rfl (by simp) rfl rfl]
    dsimp only
    rw [Jvm.runJvmResFast_at_branch_cons hlBridgeHooks (hbr := rfl)]
    simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch]
    rfl
  -- Assemble Steps 1..9 to PC 876
  have h0_876 :
      Jvm.runJvmResFast hlBridgeHooks (150 * xs.length + 300) MacroCell_jbKt_containsAll_1_prog 0
        MacroCell_jbKt_containsAll_1_prog st0 =
      Jvm.runJvmResFast hlBridgeHooks ((fAfterL4 - 28) + extra4) MacroCell_jbKt_containsAll_1_prog 876
        (MacroCell_jbKt_containsAll_1_prog.drop 876)
        ⟨876, [.i32 (if cFn nw nwList then 1 else 0)], locs876, jh876, hp2⟩ := by
    rw [show 150 * xs.length + 300 = (fAfterL1 + 46 * xs.length + 5) + 46 by omega, h0_58]
    rw [hL1]
    rw [show fAfterL1 = (fAfterL2 + 25 * xs.length + 3 + 0) + 22 by omega, h118_140]
    rw [hL2]
    rw [show fAfterL2 + extra2 = (fAfterL3 + 25 * north.length + 3 + extra2) + 30 by omega,
      h169_199]
    rw [hL3]
    rw [show fAfterL3 + extra3 =
      (fAfterL4 + 25 * south.length + 3 + extra3) + 30 by omega,
      hstep228_258]
    rw [hL4]
    rw [show fAfterL4 + extra4 = ((fAfterL4 - 28) + extra4) + 28 by omega]
    exact h287_876 _
  -- Check short-circuit chain at PC 876 (NW -> NE -> SW -> SE)
  have hspecEq : cellNodeContainsAllSpec lv nw ne sw se cFn xs =
      (cFn nw nwList && cFn ne neShifted && cFn sw swShifted && cFn se seShifted) := rfl
  rw [hspecEq]
  cases hnwRes : cFn nw nwList
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [h0_876, hnwRes]
    rw [show MacroCell_jbKt_containsAll_1_prog.drop 876 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 877 from rfl]
    rw [show (fAfterL4 - 28) + extra4 = ((fAfterL4 - 32) + extra4 + 3) + 1 by omega]
    rw [hl_fast_ifeq_branch rfl]
    exact h1111_ret0 _ _ _
  · simp only [Bool.true_and]
    -- NE stage (PC 877 -> PC 953)
    have hMidNE : ∀ (p : UInt64) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (k dstL : Nat),
        l 3 = .i32 half → l 21 = .i64 p → l 33 = .heapRef dstL →
        ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
          Jvm.runJvmResFast hlBridgeHooks (k + 28) MacroCell_jbKt_containsAll_1_prog 915
            (MacroCell_jbKt_containsAll_1_prog.drop 915) ⟨915, [], l, h, hp2⟩ =
          Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 943
            (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
              .pop :: .goto 901 :: MacroCell_jbKt_containsAll_1_prog.drop 946)
            ⟨943, [.ext (.boxedOffset (addIntOffset p (packIntOffset negHalf 0))), .heapRef dstL], l', h, hp2⟩ :=
      fun p l h k dstL hl3 hl21 hl33 => hl_shiftMid_NE half p l h hp2 k dstL hl3 hl21 hl33
    let fAfterNE := (fAfterL4 - 29) - (45 * neList.length + 34) + extra4
    obtain ⟨locs953, jh953, hpres953, hsz953, hpresH953, hNE⟩ :=
      hShiftStage 877 901 946 953 45 "getNe" ne 9 7 8 neList (by omega) negHalf 0 locs876 jh876 fAfterNE
        (by simp [locs876, Jvm.setLocal, hl0_287]) (by simp [locs876, Jvm.setLocal, hl3_287])
        (by simp [locs876, Jvm.setLocal, hl9_287])
        (by rw [hget876, ite_eq_right (by omega), hj7_287]) (by rw [hget876, ite_eq_right (by omega), hj8_287])
        (by omega) (by omega) rfl
        (hShiftExitGen 901 946 8 neList rfl)
        (hShiftIterGen 901 946 28 943 8 neList negHalf 0 rfl hMidNE)
        rfl rfl rfl rfl
    cases hneRes : cFn ne neShifted
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [h0_876, hnwRes]
      rw [show MacroCell_jbKt_containsAll_1_prog.drop 876 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 877 from rfl]
      rw [show (fAfterL4 - 28) + extra4 = (fAfterNE + 45 * neList.length + 34) + 1 by omega]
      rw [hl_fast_ifeq_fallthrough rfl, hNE, hneRes]
      rw [show MacroCell_jbKt_containsAll_1_prog.drop 953 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 954 from rfl]
      rw [show fAfterNE = ((fAfterNE - 4) + 3) + 1 by omega, hl_fast_ifeq_branch rfl]
      exact h1111_ret0 _ _ _
    · simp only [Bool.true_and]
      -- SW stage (PC 954 -> PC 1030)
      have hMidSW : ∀ (p : UInt64) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (k dstL : Nat),
          l 3 = .i32 half → l 21 = .i64 p → l 33 = .heapRef dstL →
          ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
            Jvm.runJvmResFast hlBridgeHooks (k + 28) MacroCell_jbKt_containsAll_1_prog 992
              (MacroCell_jbKt_containsAll_1_prog.drop 992) ⟨992, [], l, h, hp2⟩ =
            Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 1020
              (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
                .pop :: .goto 978 :: MacroCell_jbKt_containsAll_1_prog.drop 1023)
              ⟨1020, [.ext (.boxedOffset (addIntOffset p (packIntOffset 0 negHalf))), .heapRef dstL], l', h, hp2⟩ :=
        fun p l h k dstL hl3 hl21 hl33 => hl_shiftMid_SW half p l h hp2 k dstL hl3 hl21 hl33
      let fAfterSW := (fAfterNE - 1) - (45 * swList.length + 34)
      obtain ⟨locs1030, jh1030, hpres1030, hsz1030, hpresH1030, hSW⟩ :=
        hShiftStage 954 978 1023 1030 45 "getSw" sw 11 11 12 swList (by omega) 0 negHalf locs953 jh953 fAfterSW
          (by rw [hpres953 0 (by omega)]; simp [locs876, Jvm.setLocal, hl0_287])
          (by rw [hpres953 3 (by omega)]; simp [locs876, Jvm.setLocal, hl3_287])
          (by rw [hpres953 11 (by omega)]; simp [locs876, Jvm.setLocal])
          (by rw [hpresH953 11 (by omega), hget876, ite_eq_right (by omega), hj11_287])
          (by rw [hpresH953 12 (by omega), hget876, ite_eq_right (by omega), hj12_287])
          (by omega) (by omega) rfl
          (hShiftExitGen 978 1023 12 swList rfl)
          (hShiftIterGen 978 1023 28 1020 12 swList 0 negHalf rfl hMidSW)
          rfl rfl rfl rfl
      cases hswRes : cFn sw swShifted
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [h0_876, hnwRes]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 876 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 877 from rfl]
        rw [show (fAfterL4 - 28) + extra4 = (fAfterNE + 45 * neList.length + 34) + 1 by omega]
        rw [hl_fast_ifeq_fallthrough rfl, hNE, hneRes]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 953 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 954 from rfl]
        rw [show fAfterNE = (fAfterSW + 45 * swList.length + 34) + 1 by omega]
        rw [hl_fast_ifeq_fallthrough rfl, hSW, hswRes]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 1030 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 1031 from rfl]
        rw [show fAfterSW = ((fAfterSW - 4) + 3) + 1 by omega, hl_fast_ifeq_branch rfl]
        exact h1111_ret0 _ _ _
      · simp only [Bool.true_and]
        -- SE stage (PC 1031 -> PC 1108)
        have hMidSE : ∀ (p : UInt64) (l : Nat → HLVal) (h : Jvm.JvmHeap HLBridgeExt) (k dstL : Nat),
            l 3 = .i32 half → l 21 = .i64 p → l 33 = .heapRef dstL →
            ∃ l', (∀ i, i ≤ 19 ∨ i = 32 → l' i = l i) ∧
              Jvm.runJvmResFast hlBridgeHooks (k + 29) MacroCell_jbKt_containsAll_1_prog 1069
                (MacroCell_jbKt_containsAll_1_prog.drop 1069) ⟨1069, [], l, h, hp2⟩ =
              Jvm.runJvmResFast hlBridgeHooks k MacroCell_jbKt_containsAll_1_prog 1098
                (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
                  .pop :: .goto 1055 :: MacroCell_jbKt_containsAll_1_prog.drop 1101)
                ⟨1098, [.ext (.boxedOffset (addIntOffset p (packIntOffset negHalf negHalf))), .heapRef dstL], l', h, hp2⟩ :=
          fun p l h k dstL hl3 hl21 hl33 => hl_shiftMid_SE half p l h hp2 k dstL hl3 hl21 hl33
        let fAfterSE := (fAfterSW - 1) - (46 * seList.length + 34)
        obtain ⟨locs1108, jh1108, _, _, _, hSE⟩ :=
          hShiftStage 1031 1055 1101 1108 46 "getSe" se 12 13 14 seList (by omega) negHalf negHalf locs1030 jh1030 fAfterSE
            (by rw [hpres1030 0 (by omega), hpres953 0 (by omega)]; simp [locs876, Jvm.setLocal, hl0_287])
            (by rw [hpres1030 3 (by omega), hpres953 3 (by omega)]; simp [locs876, Jvm.setLocal, hl3_287])
            (by rw [hpres1030 12 (by omega), hpres953 12 (by omega)]; simp [locs876, Jvm.setLocal])
            (by rw [hpresH1030 13 (by omega), hpresH953 13 (by omega), hget876, ite_eq_right (by omega), hj13_287])
            (by rw [hpresH1030 14 (by omega), hpresH953 14 (by omega), hget876, ite_eq_right (by omega), hj14_287])
            (by omega) (by omega) rfl
            (hShiftExitGen 1055 1101 14 seList rfl)
            (hShiftIterGen 1055 1101 29 1098 14 seList negHalf negHalf rfl hMidSE)
            rfl rfl rfl rfl
        have hFuelOk : 4 ≤ fAfterSE := by
          dsimp only [fAfterSE, fAfterSW, fAfterNE, fAfterL4]
          omega
        rw [h0_876, hnwRes]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 876 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 877 from rfl]
        rw [show (fAfterL4 - 28) + extra4 = (fAfterNE + 45 * neList.length + 34) + 1 by omega]
        rw [hl_fast_ifeq_fallthrough rfl, hNE, hneRes]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 953 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 954 from rfl]
        rw [show fAfterNE = (fAfterSW + 45 * swList.length + 34) + 1 by omega]
        rw [hl_fast_ifeq_fallthrough rfl, hSW, hswRes]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 1030 = .ifeq 1111 :: MacroCell_jbKt_containsAll_1_prog.drop 1031 from rfl]
        rw [show fAfterSW = (fAfterSE + 46 * seList.length + 34) + 1 by omega]
        rw [hl_fast_ifeq_fallthrough rfl, hSE]
        rw [show MacroCell_jbKt_containsAll_1_prog.drop 1108 =
            .ifeq 1111 :: .iconst 1 :: .goto 1117 :: MacroCell_jbKt_containsAll_1_prog.drop 1111 from rfl]
        cases hseRes : cFn se seShifted
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show fAfterSE = ((fAfterSE - 4) + 3) + 1 by omega, hl_fast_ifeq_branch rfl]
          exact h1111_ret0 _ _ _
        · simp only [↓reduceIte]
          rw [show fAfterSE = (fAfterSE - 4) + 4 by omega]
          exact ⟨_, rfl⟩

end Algorithm.KotlinJvmVerification
