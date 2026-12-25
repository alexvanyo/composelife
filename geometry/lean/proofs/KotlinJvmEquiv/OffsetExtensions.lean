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
import models.GeometryExtensionsModel
import models.SpiralRingModel
import theorems.GeometryExtensionsModelTheorems
import theorems.SpiralRingModelTheorems

namespace Geometry.KotlinJvmVerification
open Geometry.JvmVerification
open Geometry.KotlinJvmBytecode
open Geometry.KotlinModel

local instance (c : UInt64 → Float32) (d : Float32 → Float32) :
    Jvm.HasDefaultIsZero (mkGeomHooks c d) := ⟨rfl⟩

private theorem mkGeomHooks_iteZero? (c : UInt64 → Float32) (d : Float32 → Float32)
    (v : JvmVal) (t e : Option JvmVal) :
    (mkGeomHooks c d).iteZero? v t e =
      match (mkGeomHooks c d).isZero? v with | some true => t | some false => e | none => none := by
  dsimp [mkGeomHooks, Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
  cases hv : Jvm.JvmVal.asI32? v with
  | none => rfl
  | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl

private theorem mkGeomHooks_iteNonZero? (c : UInt64 → Float32) (d : Float32 → Float32)
    (v : JvmVal) (t e : Option JvmVal) :
    (mkGeomHooks c d).iteNonZero? v t e =
      match (mkGeomHooks c d).isZero? v with | some true => e | some false => t | none => none := by
  dsimp [mkGeomHooks, Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
  cases hv : Jvm.JvmVal.asI32? v with
  | none => rfl
  | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl

private theorem geomHooks_iteZero? (v : JvmVal) (t e : Option JvmVal) :
    geomHooks.iteZero? v t e =
      match geomHooks.isZero? v with | some true => t | some false => e | none => none :=
  mkGeomHooks_iteZero? _ _ v t e

private theorem geomHooks_iteNonZero? (v : JvmVal) (t e : Option JvmVal) :
    geomHooks.iteNonZero? v t e =
      match geomHooks.isZero? v with | some true => e | some false => t | none => none :=
  mkGeomHooks_iteNonZero? _ _ v t e

private def ringStop : JvmInstr → Bool
  | .invokestatic _ _ _ | .invokevirtual _ _ _ | .invokespecial _ _ _ | .invokeinterface _ _ _
  | .invokedynamic _ _ _ | .getstatic _ _ _ | .putstatic _ _ _ | .getfield _ _ _ | .putfield _ _ _
  | .newClass _ | .checkcast _ | .instanceof _ | .idiv | .ldiv | .athrow
  | .areturn | .ireturn | .lreturn | .freturn | .dreturn | .vreturn
  | .ifeq _ | .ifne _ | .iflt _ | .ifle _ | .ifgt _ | .ifge _
  | .ifnull _ | .ifnonnull _ | .if_icmpeq _ | .if_icmpne _ | .if_icmplt _
  | .if_icmpge _ | .if_icmpgt _ | .if_icmple _ | .if_acmpeq _ | .if_acmpne _
  | .goto _ | .tableswitch _ _ _ | .lookupswitch _ _ => true
  | _ => false

section StepTactics
open Lean Elab Tactic Meta

private def geomOpaqueConsts : NameSet :=
  NameSet.empty
    |>.insert ``Int32.toUInt32
    |>.insert ``UInt32.toInt32
    |>.insert ``Geometry.JvmVerification.geomHooks
    |>.insert ``Geometry.JvmVerification.mkGeomHooks
    |>.insert ``Geometry.JvmVerification.stepIntOffsetStatic
    |>.insert ``Geometry.JvmVerification.packIntOffset
    |>.insert ``Geometry.JvmVerification.unpackIntOffsetX
    |>.insert ``Geometry.JvmVerification.unpackIntOffsetY
    |>.insert ``Geometry.KotlinModel.packOffset
    |>.insert ``Geometry.KotlinModel.offsetX
    |>.insert ``Geometry.KotlinModel.offsetY
    |>.insert ``Geometry.KotlinModel.absI32UInt
    |>.insert ``Geometry.KotlinModel.maxI32UInt
    |>.insert ``Geometry.KotlinModel.toRingIndexModel
    |>.insert ``Geometry.KotlinModel.toRingOffsetModel
    |>.insert ``Geometry.KotlinModel.toRingOffsetRingD
    |>.insert ``Jvm.i32ToFloat32
    |>.insert ``Jvm.i32ToFloat
    |>.insert ``Jvm.floatToI32
    |>.insert ``Float32.ofBits
    |>.insert ``Float32.toBits
    |>.insert ``Float.sqrt
    |>.insert ``Float.floor

private def geomInitConsts : List Name :=
  [``initJvmState, ``Jvm.initJvmState]

elab "geom_whnf_blk" : conv => withMainContext do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  let res ← Jvm.Tactics.withOpaque geomOpaqueConsts
    (Jvm.Tactics.normJvmBlkExpr geomInitConsts (fun _ => pure none) lhs)
  Lean.Elab.Tactic.Conv.changeLhs res

elab "geom_norm_locals" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic fun g => do
    let tgt ← instantiateMVars (← g.getType)
    let res ← Jvm.Tactics.normJvmLocalsExpr geomInitConsts (fun _ => pure none) [] tgt
    return [← g.replaceTargetDefEq res]

elab "geom_norm_run_args" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic fun g => do
    let tgt ← instantiateMVars (← g.getType)
    let normSt := fun s : Expr => do
      let s1 ← Jvm.Tactics.withOpaque geomOpaqueConsts
        (Jvm.Tactics.normJvmBlkExpr geomInitConsts (fun _ => pure none) s)
      if s1.isAppOfArity ``Jvm.JvmState.mk 7 then
        let sa := s1.getAppArgs
        let pcField ← Jvm.Tactics.normJvmNatWith geomOpaqueConsts sa[2]!
        return mkAppN s1.getAppFn #[sa[0]!, sa[1]!, pcField, sa[3]!, sa[4]!, sa[5]!, sa[6]!]
      else
        return s1
    let normRun := fun b : Expr => do
      if b.isAppOfArity ``Jvm.runJvmResFast 8 then
        let ba := b.getAppArgs
        let fuel' ← Jvm.Tactics.withOpaque geomOpaqueConsts (whnf ba[3]!)
        let pc' ← Jvm.Tactics.withOpaque geomOpaqueConsts (whnf ba[5]!)
        let st' ← normSt ba[7]!
        let mut instrs' := ba[6]!
        let mut instrsEq : Option Expr := none
        if instrs'.isAppOfArity ``List.drop 3 then
          let da := instrs'.getAppArgs
          if let some n ← Jvm.Tactics.evalNatLit? da[1]! then
            let (rhs, eqP) ← Jvm.Tactics.fastDropListEq da[2]! n
            instrs' := rhs
            instrsEq := some eqP
        while instrs'.isLet do
          instrs' := instrs'.letBody!.instantiate1 instrs'.letValue!
        let newB := mkAppN b.getAppFn #[ba[0]!, ba[1]!, ba[2]!, fuel', ba[4]!, pc', instrs', st']
        match instrsEq with
        | none => return (newB, none)
        | some eqP =>
          let lam := mkLambda `x .default (← inferType ba[6]!)
            (mkAppN b.getAppFn #[ba[0]!, ba[1]!, ba[2]!, fuel', ba[4]!, pc', Expr.bvar 0, st'])
          let fullEq ← mkCongrArg lam eqP
          let prefixB := mkAppN b.getAppFn #[ba[0]!, ba[1]!, ba[2]!, fuel', ba[4]!, pc', ba[6]!, st']
          let defEq ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b prefixB)
          return (newB, some (← mkEqTrans defEq fullEq))
      else
        return (b, none)
    if let some (_, lhs, rhs) := tgt.consumeMData.eq? then
      let (lhs', eqOpt) ← normRun lhs
      match eqOpt with
      | none => return [← g.replaceTargetDefEq (← mkEq lhs' rhs)]
      | some eqP =>
        let mvar ← mkFreshExprMVar (← mkEq lhs' rhs)
        g.assign (← mkEqTrans eqP mvar)
        return [mvar.mvarId!]
    return [g]

elab "geom_step_chunk" : tactic => do
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? | return ()
  let lhs := lhs.consumeMData
  if !lhs.isAppOfArity ``Jvm.runJvmResFast 8 then return ()
  evalTactic (← `(tactic| (conv => lhs; tactic => geom_norm_run_args)))
  evalTactic (← `(tactic| rw [Jvm.runJvmResFast_stepBlockChunkWith _ ringStop 64]))
  if !(← getUnsolvedGoals).isEmpty then
    evalTactic (← `(tactic| (conv => lhs; arg 2; geom_whnf_blk)))
    let tgt2 := (← getMainTarget).consumeMData
    let some (_, lhs2, _) := tgt2.eq? | return ()
    let chunkRes := (lhs2.consumeMData.getArg! 3).consumeMData
    if let some cn := chunkRes.getAppFn.constName? then
      if cn == ``Jvm.BlockResChunkRes.cont then
        evalTactic (← `(tactic| rw [Jvm.afterResBlockChunk_cont]))
      else if cn == ``Jvm.BlockResChunkRes.jump then
        evalTactic (← `(tactic| rw [Jvm.afterResBlockChunk_jump]))
      else if cn == ``Jvm.BlockResChunkRes.done then
        evalTactic (← `(tactic| rw [Jvm.afterResBlockChunk_done]))
    if !(← getUnsolvedGoals).isEmpty then
      evalTactic (← `(tactic| (conv => lhs; tactic => geom_norm_locals; geom_norm_run_args)))

end StepTactics

private theorem step_checkNotNullParameter
    (hooks : Jvm.JvmHooks GeomExt Unit)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {tag : String} {v : JvmVal} (hn : Jvm.JvmVal.isNull v = false)
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
          "(Ljava/lang/Object;Ljava/lang/String;)V" :: rest)
        ⟨pc0, .str tag :: v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step hooks ?_
  simp [Jvm.stepInvokeStaticGeneric, hn]

private theorem step_intOffsetCtor
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest ⟨pc + 1, .i64 p :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks, stepIntOffsetStatic]
  rfl

private theorem step_intOffsetGetX
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (unpackIntOffsetX p).toUInt32 :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks, stepIntOffsetStatic, JvmVal.asI64?]
  rfl

private theorem step_intOffsetGetY
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (unpackIntOffsetY p).toUInt32 :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks, stepIntOffsetStatic, JvmVal.asI64?]
  rfl

private theorem step_pairGetFirst
    (hooks : Jvm.JvmHooks GeomExt Unit)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {a b : JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc
        (.invokevirtual "kotlin/Pair" "getFirst" "()Ljava/lang/Object;" :: rest)
        ⟨pc0, .pair a b :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, a :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokevirtual_step hooks ?_
  simp [Jvm.stepInvokeVirtualGeneric]

private theorem step_pairGetSecond
    (hooks : Jvm.JvmHooks GeomExt Unit)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {a b : JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc
        (.invokevirtual "kotlin/Pair" "getSecond" "()Ljava/lang/Object;" :: rest)
        ⟨pc0, .pair a b :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, b :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokevirtual_step hooks ?_
  simp [Jvm.stepInvokeVirtualGeneric]

private theorem step_checkcastNumberBoxedInt
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.checkcast "java/lang/Number" :: rest)
        ⟨pc0, .boxedInt x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest ⟨pc + 1, .boxedInt x :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkGeomHooks c d) rfl (by simp) ?_ rfl
  unfold Jvm.stepInstr Jvm.evalCheckCast
  dsimp only [mkGeomHooks, Jvm.defaultCheckCast, Jvm.defaultCheckInstanceOf]
  have hsub : Jvm.defaultIsSubtypeOf "java/lang/Integer" "java/lang/Number" = true := by decide
  simp [hsub]

private theorem step_numberIntValueBoxedInt
    (hooks : Jvm.JvmHooks GeomExt Unit)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast hooks (f + 1) prog pc
        (.invokevirtual "java/lang/Number" "intValue" "()I" :: rest)
        ⟨pc0, .boxedInt x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .i32 x :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokevirtual_step hooks ?_
  simp [Jvm.stepInvokeVirtualGeneric]

private theorem step_integerValueOf
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;" :: rest)
        ⟨pc0, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest ⟨pc + 1, .boxedInt x :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  simp [Jvm.stepInvokeStaticGeneric, JvmVal.asI32?]

private theorem step_tuplesTo
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {a b : JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "kotlin/TuplesKt" "to" "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;" :: rest)
        ⟨pc0, b :: a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest ⟨pc + 1, .pair a b :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  simp [Jvm.stepInvokeStaticGeneric, stepIntOffsetStatic]

private theorem u64_eq_of_toBitVec {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b; cases h; rfl

private theorem u64_signExtend_shl32 (x : UInt32) :
    ({ toBitVec := BitVec.signExtend 64 x.toBitVec } : UInt64) <<<
        (((32 : UInt32) &&& (63 : UInt32)).toUInt64) =
      x.toUInt64 <<< 32 := by
  apply u64_eq_of_toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hL :
      (({ toBitVec := BitVec.signExtend 64 x.toBitVec } : UInt64) <<<
          (((32 : UInt32) &&& (63 : UInt32)).toUInt64)).toBitVec.getLsbD i =
        (BitVec.signExtend 64 x.toBitVec <<< 32#64).getLsbD i := rfl
  have hR : (x.toUInt64 <<< 32).toBitVec.getLsbD i =
      (BitVec.zeroExtend 64 x.toBitVec <<< 32#64).getLsbD i := rfl
  rw [hL, hR]
  by_cases hi64 : i < 64
  · by_cases hi : i < 32
    · simp [BitVec.getLsbD_shiftLeft, hi]
    · have hlt32 : i - 32 < 32 := by omega
      simp [BitVec.getElem_signExtend, BitVec.getElem_setWidth, hi, hi64, hlt32]
  · simp [BitVec.getLsbD_shiftLeft, hi64]

private theorem u64_signExtend_andMask (y : UInt32) :
    ({ toBitVec := BitVec.signExtend 64 y.toBitVec } : UInt64) &&& (4294967295 : UInt64) =
      y.toUInt64 := by
  apply u64_eq_of_toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hL :
      (({ toBitVec := BitVec.signExtend 64 y.toBitVec } : UInt64) &&&
          (4294967295 : UInt64)).toBitVec.getLsbD i =
        ((BitVec.signExtend 64 y.toBitVec) &&& 4294967295#64).getLsbD i := rfl
  have hR : y.toUInt64.toBitVec.getLsbD i = (BitVec.zeroExtend 64 y.toBitVec).getLsbD i := rfl
  rw [hL, hR]
  by_cases hi64 : i < 64
  · have hm : (4294967295#64).getLsbD i = decide (i < 32) := by
      rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl,
        Nat.testBit_two_pow_sub_one]
      simp [hi64]
    by_cases hi : i < 32
    · have hm' : (4294967295#64).getLsbD i = true := by rw [hm]; exact decide_eq_true hi
      rw [BitVec.getLsbD_and, hm', Bool.and_true]
      simp [hi, hi64, BitVec.getElem_signExtend, BitVec.getElem_setWidth]
    · have hm' : (4294967295#64).getLsbD i = false := by rw [hm]; simp [hi]
      rw [BitVec.getLsbD_and, hm', Bool.and_false]
      have hlt : y.toNat < 2 ^ i := by
        have hy : y.toNat < 2 ^ 32 := y.toBitVec.isLt
        have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [BitVec.getLsbD, hi64, Nat.testBit_lt_two_pow hlt]
  · simp [hi64]

private theorem packOffset_signExt (x y : Int32) :
    ({ toBitVec := BitVec.signExtend 64 x.toUInt32.toBitVec } : UInt64) <<<
        (((32 : UInt32) &&& (63 : UInt32)).toUInt64) |||
      y.toUInt32.toUInt64 = packOffset x y := by
  rw [u64_signExtend_shl32]
  rfl

private theorem step_getCompanionZero
    (hooks : Jvm.JvmHooks GeomExt Unit)
    {f pc pc0 : Nat} {prog rest : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hc : hooks = geomHooks)
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none) :
    Jvm.runJvmResFast hooks (f + 1) prog pc
        (.getstatic "androidx/compose/ui/unit/IntOffset" "Companion"
          "Landroidx/compose/ui/unit/IntOffset$Companion;" :: rest)
        ⟨pc0, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest
        ⟨pc + 1, .allocRef "androidx/compose/ui/unit/IntOffset$Companion" :: stk, locs, jh, ()⟩ := by
  subst hc
  exact Jvm.runJvmResFast_step_of_stepInstr geomHooks rfl (by simp)
    (by
      dsimp only [Jvm.stepInstr, mkGeomHooks]
      rw [hs]
      rfl)
    rfl

private theorem step_getZeroVal
    {f pc pc0 : Nat} {prog rest : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast geomHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/unit/IntOffset$Companion" "getZero-nOcc-ac" "()J" :: rest)
        ⟨pc0, .allocRef "androidx/compose/ui/unit/IntOffset$Companion" :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast geomHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 0 :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokevirtual_step geomHooks ?_
  dsimp only [Jvm.stepInvokeVirtualGeneric, Jvm.JvmHooks.stepInvokeVirtual, mkGeomHooks]
  rfl

private theorem step_intOffsetEq0
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {a b : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast geomHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/IntOffset" "equals-impl0" "(JJ)Z" :: rest)
        ⟨pc0, .i64 b :: .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast geomHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if a == b then 1 else 0) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step geomHooks ?_
  dsimp only [Jvm.stepInvokeStaticGeneric, Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks,
    stepIntOffsetStatic, JvmVal.asI64?]
  rfl

private theorem step_mathAbs
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast geomHooks (f + 1) prog pc
        (.invokestatic "java/lang/Math" "abs" "(I)I" :: rest)
        ⟨pc0, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast geomHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if x.toBitVec.slt 0#32 then -x else x) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step geomHooks ?_
  simp [Jvm.stepInvokeStaticGeneric, JvmVal.asI32?]

private theorem step_mathMax
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {a b : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast geomHooks (f + 1) prog pc
        (.invokestatic "java/lang/Math" "max" "(II)I" :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast geomHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if a.toBitVec.slt b.toBitVec then b else a) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step geomHooks ?_
  simp [Jvm.stepInvokeStaticGeneric, JvmVal.asI32?]

private theorem step_idiv4
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {a : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast geomHooks (f + 1) prog pc (.idiv :: rest)
        ⟨pc0, .i32 4 :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast geomHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (UInt32.ofBitVec (a.toBitVec.sdiv 4#32)) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr geomHooks rfl (by simp)
    (by
      dsimp only [Jvm.stepInstr, JvmVal.asI32?, Jvm.jvmI32Div]
      rfl)
    rfl

private theorem step_floatToRawIntBits
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {x : Float32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "java/lang/Float" "floatToRawIntBits" "(F)I" :: rest)
        ⟨pc0, .f32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .i32 x.toBits :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.stepInvokeStaticGeneric, Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks,
    stepIntOffsetStatic, JvmVal.asF32?]
  rfl

private theorem step_offsetCtor
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/geometry/Offset" "constructor-impl" "(J)J" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest ⟨pc + 1, .i64 p :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.stepInvokeStaticGeneric, Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks, stepIntOffsetStatic]
  rfl

private theorem step_offsetGetDistance
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/geometry/Offset" "getDistance-impl" "(J)F" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .f32 (c p) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.stepInvokeStaticGeneric, Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks,
    stepIntOffsetStatic, JvmVal.asI64?]
  rfl

private theorem step_dpOffsetGetX
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/DpOffset" "getX-D9Ej5fM" "(J)F" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .f32 (Float32.ofBits (p >>> 32).toUInt32) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.stepInvokeStaticGeneric, Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks,
    stepIntOffsetStatic, JvmVal.asI64?]
  rfl

private theorem step_dpOffsetGetY
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/DpOffset" "getY-D9Ej5fM" "(J)F" :: rest)
        ⟨pc0, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .f32 (Float32.ofBits p.toUInt32) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.stepInvokeStaticGeneric, Jvm.JvmHooks.stepInvokeStatic, mkGeomHooks,
    stepIntOffsetStatic, JvmVal.asI64?]
  rfl

private theorem step_densityToPx
    (c : UInt64 → Float32) (d : Float32 → Float32)
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {x : Float32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast (mkGeomHooks c d) (f + 1) prog pc
        (.invokeinterface "androidx/compose/ui/unit/Density" "toPx-0680j_4" "(F)F" :: rest)
        ⟨pc0, .f32 x :: .allocRef "androidx/compose/ui/unit/Density" :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast (mkGeomHooks c d) f prog (pc + 1) rest
        ⟨pc + 1, .f32 (d x) :: stk, locs, jh, ()⟩ := by
  refine Jvm.runJvmResFast_invokeinterface_step (mkGeomHooks c d) ?_
  dsimp only [Jvm.stepInvokeInterfaceGeneric, Jvm.JvmHooks.stepInvokeInterface, mkGeomHooks, JvmVal.asF32?]
  rfl

/-- Bridge theorem: `OffsetExtensionsKt.toIntOffset(Pair<Int, Int>)` packs `(first, second)` via `packOffset`. -/
theorem toIntOffset_equiv (x y : Int32) (jh : Jvm.JvmHeap GeomExt := {}) :
    runJvm 35 OffsetExtensionsKt_toIntOffset_prog
      (initJvmState [(0, .pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32))] jh) =
      some (.i64 (packOffset x y)) := by
  have hfast :
      ∃ st', Jvm.runJvmResFast geomHooks 35 OffsetExtensionsKt_toIntOffset_prog 0 OffsetExtensionsKt_toIntOffset_prog
        (initJvmState [(0, .pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32))] jh) =
        some (.i64 (packOffset x y), st') := by
    refine ⟨?_, ?_⟩; swap
    geom_step_chunk
    rw [step_checkNotNullParameter geomHooks rfl]
    geom_step_chunk
    rw [step_pairGetFirst geomHooks, step_checkcastNumberBoxedInt, step_numberIntValueBoxedInt geomHooks]
    geom_step_chunk
    rw [step_pairGetSecond geomHooks, step_checkcastNumberBoxedInt, step_numberIntValueBoxedInt geomHooks]
    geom_step_chunk
    rw [step_intOffsetCtor, packOffset_signExt]
    rw [Jvm.runJvmResFast.eq_def]
    rfl
  rcases hfast with ⟨st', hfast⟩
  dsimp only [runJvm]
  rw [Jvm.runJvm_eq_runJvmRes geomHooks geomHooks_iteZero? geomHooks_iteNonZero?,
    Jvm.runJvmRes_of_runJvmResFast0 geomHooks 35 OffsetExtensionsKt_toIntOffset_prog _ _ rfl hfast]
  rfl

/-- Bridge theorem: `OffsetExtensionsKt.toPair(IntOffset)` unpacks into `Pair(x, y)`. -/
theorem toPair_equiv (o : UInt64) (jh : Jvm.JvmHeap GeomExt := {}) :
    runJvm 20 OffsetExtensionsKt_toPair_prog (initJvmState [(0, .i64 o)] jh) =
      some (.pair (.boxedInt (offsetX o).toUInt32) (.boxedInt (offsetY o).toUInt32)) := by
  have hfast :
      ∃ st', Jvm.runJvmResFast geomHooks 20 OffsetExtensionsKt_toPair_prog 0 OffsetExtensionsKt_toPair_prog
        (initJvmState [(0, .i64 o)] jh) =
        some (.pair (.boxedInt (offsetX o).toUInt32) (.boxedInt (offsetY o).toUInt32), st') := by
    refine ⟨?_, ?_⟩; swap
    geom_step_chunk
    rw [step_intOffsetGetX, step_integerValueOf]
    geom_step_chunk
    rw [step_intOffsetGetY, step_integerValueOf, step_tuplesTo]
    rw [Jvm.runJvmResFast.eq_def]
    rfl
  rcases hfast with ⟨st', hfast⟩
  dsimp only [runJvm]
  rw [Jvm.runJvm_eq_runJvmRes geomHooks geomHooks_iteZero? geomHooks_iteNonZero?,
    Jvm.runJvmRes_of_runJvmResFast0 geomHooks 20 OffsetExtensionsKt_toPair_prog _ _ rfl hfast]
  rfl

/-- Bridge theorem: `OffsetExtensionsKt.euclideanDistance(IntOffset)` invokes `Offset.getDistance-impl`. -/
theorem euclideanDistance_equiv
    (calcDistance : UInt64 → Float32) (densityToPx : Float32 → Float32)
    (o : UInt64) (jh : Jvm.JvmHeap GeomExt := {}) :
    Jvm.runJvm (mkGeomHooks calcDistance densityToPx) 45 OffsetExtensionsKt_euclideanDistance_prog
      (initJvmState [(0, .i64 o)] jh) =
      some (.f32 (calcDistance (
        ((Jvm.i32ToFloat32 (offsetX o).toUInt32).toBits.toUInt64 <<< 32) |||
        (Jvm.i32ToFloat32 (offsetY o).toUInt32).toBits.toUInt64))) := by
  have hfast :
      ∃ st', Jvm.runJvmResFast (mkGeomHooks calcDistance densityToPx) 45 OffsetExtensionsKt_euclideanDistance_prog 0
        OffsetExtensionsKt_euclideanDistance_prog (initJvmState [(0, .i64 o)] jh) =
        some (.f32 (calcDistance (
          ((Jvm.i32ToFloat32 (offsetX o).toUInt32).toBits.toUInt64 <<< 32) |||
          (Jvm.i32ToFloat32 (offsetY o).toUInt32).toBits.toUInt64)), st') := by
    refine ⟨?_, ?_⟩; swap
    geom_step_chunk
    rw [step_intOffsetGetX]
    geom_step_chunk
    rw [step_intOffsetGetY]
    geom_step_chunk
    rw [step_floatToRawIntBits]
    geom_step_chunk
    rw [step_floatToRawIntBits]
    geom_step_chunk
    rw [u64_signExtend_shl32, u64_signExtend_andMask, step_offsetCtor]
    geom_step_chunk
    rw [step_offsetGetDistance]
    rw [Jvm.runJvmResFast.eq_def]
    rfl
  rcases hfast with ⟨st', hfast⟩
  rw [Jvm.runJvm_eq_runJvmRes (mkGeomHooks calcDistance densityToPx)
      (mkGeomHooks_iteZero? calcDistance densityToPx) (mkGeomHooks_iteNonZero? calcDistance densityToPx),
    Jvm.runJvmRes_of_runJvmResFast0 (mkGeomHooks calcDistance densityToPx) 45 OffsetExtensionsKt_euclideanDistance_prog _ _ rfl hfast]
  rfl

/-- Bridge theorem: `OffsetExtensionsKt.toPx(DpOffset)` converts `x` and `y` via `Density.toPx`. -/
theorem toPx_equiv
    (calcDistance : UInt64 → Float32) (densityToPx : Float32 → Float32)
    (dp : UInt64) (jh : Jvm.JvmHeap GeomExt := {}) :
    Jvm.runJvm (mkGeomHooks calcDistance densityToPx) 45 OffsetExtensionsKt_toPx_prog
      (initJvmState [(0, .allocRef "androidx/compose/ui/unit/Density"), (1, .i64 dp)] jh) =
      some (.i64 (
        ((densityToPx (Float32.ofBits (dp >>> 32).toUInt32)).toBits.toUInt64 <<< 32) |||
        (densityToPx (Float32.ofBits dp.toUInt32)).toBits.toUInt64)) := by
  have hfast :
      ∃ st', Jvm.runJvmResFast (mkGeomHooks calcDistance densityToPx) 45 OffsetExtensionsKt_toPx_prog 0 OffsetExtensionsKt_toPx_prog
        (initJvmState [(0, .allocRef "androidx/compose/ui/unit/Density"), (1, .i64 dp)] jh) =
        some (.i64 (
          ((densityToPx (Float32.ofBits (dp >>> 32).toUInt32)).toBits.toUInt64 <<< 32) |||
          (densityToPx (Float32.ofBits dp.toUInt32)).toBits.toUInt64), st') := by
    refine ⟨?_, ?_⟩; swap
    geom_step_chunk
    rw [step_checkNotNullParameter (mkGeomHooks calcDistance densityToPx) rfl]
    geom_step_chunk
    rw [step_dpOffsetGetX, step_densityToPx]
    geom_step_chunk
    rw [step_dpOffsetGetY, step_densityToPx]
    geom_step_chunk
    rw [step_floatToRawIntBits]
    geom_step_chunk
    rw [step_floatToRawIntBits]
    geom_step_chunk
    rw [u64_signExtend_shl32, u64_signExtend_andMask, step_offsetCtor]
    rw [Jvm.runJvmResFast.eq_def]
    rfl
  rcases hfast with ⟨st', hfast⟩
  rw [Jvm.runJvm_eq_runJvmRes (mkGeomHooks calcDistance densityToPx)
      (mkGeomHooks_iteZero? calcDistance densityToPx) (mkGeomHooks_iteNonZero? calcDistance densityToPx),
    Jvm.runJvmRes_of_runJvmResFast0 (mkGeomHooks calcDistance densityToPx) 45 OffsetExtensionsKt_toPx_prog _ _ rfl hfast]
  rfl

private theorem toRingIndex_zero_equiv_of_fuel (k : Nat) (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    runJvm (k + 7) OffsetExtensionsKt_toRingIndex_prog (initJvmState [(0, .i64 0)] jh) = some (.i32 0) := by
  have hfast :
      ∃ st', Jvm.runJvmResFast geomHooks (k + 7) OffsetExtensionsKt_toRingIndex_prog 0 OffsetExtensionsKt_toRingIndex_prog
        (initJvmState [(0, .i64 0)] jh) = some (.i32 0, st') := by
    refine ⟨?_, ?_⟩; swap
    geom_step_chunk
    rw [step_getCompanionZero geomHooks rfl hs, step_getZeroVal, step_intOffsetEq0]
    rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifeq]
    simp only [beq_self_eq_true, ↓reduceIte, show ((1 : UInt32) == 0) = false from rfl,
      Bool.false_eq_true]
    geom_step_chunk
    rw [Jvm.runJvmResFast.eq_def]
    rfl
  rcases hfast with ⟨st', hfast⟩
  dsimp only [runJvm]
  rw [Jvm.runJvm_eq_runJvmRes geomHooks geomHooks_iteZero? geomHooks_iteNonZero?,
    Jvm.runJvmRes_of_runJvmResFast0 geomHooks (k + 7) OffsetExtensionsKt_toRingIndex_prog _ _ rfl hfast]
  rfl

/-- Zero origin short-circuit of `OffsetExtensionsKt.toRingIndex`. -/
theorem toRingIndex_zero_equiv (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    runJvm 15 OffsetExtensionsKt_toRingIndex_prog (initJvmState [(0, .i64 0)] jh) = some (.i32 0) :=
  toRingIndex_zero_equiv_of_fuel 8 jh hs

private theorem unpackIntOffsetX_eq (p : UInt64) : unpackIntOffsetX p = offsetX p := rfl
private theorem unpackIntOffsetY_eq (p : UInt64) : unpackIntOffsetY p = offsetY p := rfl
private theorem u32_add (a b : Int32) : (a + b).toUInt32 = a.toUInt32 + b.toUInt32 := rfl
private theorem u32_sub (a b : Int32) : (a - b).toUInt32 = a.toUInt32 - b.toUInt32 := rfl
private theorem u32_neg (a : Int32) : (-a).toUInt32 = -a.toUInt32 := rfl
private theorem beq_int32_toUInt32 (a b : Int32) : (a.toUInt32 == b.toUInt32) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    cases a; cases b
    exact congrArg Int32.ofUInt32 h
  · intro h
    subst h
    rfl

private theorem step_ireturn
    {f pc pc0 : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt} :
    Jvm.runJvmResFast geomHooks (f + 1) prog pc (.ireturn :: rest) ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      some (.i32 v, ⟨pc, .i32 v :: stk, locs, jh, ()⟩) := by
  have hstep : Jvm.stepInstr geomHooks Jvm.JvmInstr.ireturn ⟨pc, .i32 v :: stk, locs, jh, ()⟩ =
      .inr (some (.i32 v)) := by
    dsimp only [Jvm.stepInstr, mkGeomHooks]
    rfl
  rw [Jvm.runJvmResFast.eq_def]
  dsimp only
  rw [Jvm.ite_bool_eq_true_right (rfl : Jvm.isBranchInstr Jvm.JvmInstr.ireturn = false), hstep]

@[irreducible] private def hold {α : Type _} (x : α) : α := x

private theorem hold_subst {α : Type _} {x y : α} {P : α → Prop}
    (heq : x = hold y) (hy : P y) : P x := by
  unfold hold at heq
  exact heq ▸ hy

/--
Symbolic equivalence for bounded coordinates `|x|, |y| ≤ 23169`: real compiled `OffsetExtensionsKt_toRingIndex_prog`
never fails `check(...)` assertions and returns the exact `toRingIndexMath x.toInt y.toInt` result
with proved Chebyshev shell bounds.
-/
theorem toRingIndex_equiv_of_bounded (x y : Int32)
    (hx : x.toInt.natAbs ≤ 23169) (hy : y.toInt.natAbs ≤ 23169)
    (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    ∃ idx : Int32,
      runJvm 120 OffsetExtensionsKt_toRingIndex_prog (initJvmState [(0, .i64 (packOffset x y))] jh) =
        some (.i32 idx.toUInt32) ∧
      toRingIndexModel x y = some idx ∧
      idx.toInt = toRingIndexMath x.toInt y.toInt ∧
      (x = 0 ∧ y = 0 → idx = 0) ∧
      (let r : Int := max x.toInt.natAbs y.toInt.natAbs
       1 ≤ r →
       (2 * (r - 1) + 1) * (2 * (r - 1) + 1) ≤ idx.toInt ∧
       idx.toInt < (2 * r + 1) * (2 * r + 1)) := by
  rcases toRingIndex_noCheckFail_and_shellBounds x y hx hy with ⟨idx, hmod, him, hz, hsh⟩
  refine ⟨idx, ?_, hmod, him, hz, hsh⟩
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hidx0 : idx = 0 := hz ⟨rfl, rfl⟩
    subst hidx0
    have hpz : packOffset (0 : Int32) (0 : Int32) = 0 := rfl
    have hzero : (0 : Int32).toUInt32 = 0 := rfl
    rw [hpz, hzero]
    exact toRingIndex_zero_equiv_of_fuel 113 jh hs
  · have hp0 : packOffset x y ≠ 0 := by
      intro hpk
      apply h0
      have hox : offsetX (packOffset x y) = x := offsetX_pack x y
      have hoy : offsetY (packOffset x y) = y := offsetY_pack x y
      rw [hpk] at hox hoy
      exact ⟨hox.symm, hoy.symm⟩
    have hpB : (packOffset x y == 0) = false := beq_false_of_ne hp0
    have hxy0 : (x == 0 && y == 0) = false := by
      cases hx0 : x == 0 <;> cases hy0 : y == 0 <;> simp_all [beq_iff_eq]
    have hxPack : offsetX (packOffset x y) = x := offsetX_pack x y
    have hyPack : offsetY (packOffset x y) = y := offsetY_pack x y
    suffices hfast : ∃ st',
        Jvm.runJvmResFast geomHooks 120 OffsetExtensionsKt_toRingIndex_prog 0 OffsetExtensionsKt_toRingIndex_prog
          (initJvmState [(0, .i64 (packOffset x y))] jh) =
          some (.i32 idx.toUInt32, st') by
      rcases hfast with ⟨st', hfast⟩
      dsimp only [runJvm]
      rw [Jvm.runJvm_eq_runJvmRes geomHooks geomHooks_iteZero? geomHooks_iteNonZero?,
        Jvm.runJvmRes_of_runJvmResFast0 geomHooks 120 OffsetExtensionsKt_toRingIndex_prog _ _ rfl hfast]
      rfl
    set ring32 : UInt32 :=
      if (if x.toUInt32.toBitVec.slt 0#32 then -x.toUInt32 else x.toUInt32).toBitVec.slt
          (if y.toUInt32.toBitVec.slt 0#32 then -y.toUInt32 else y.toUInt32).toBitVec then
        if y.toUInt32.toBitVec.slt 0#32 then -y.toUInt32 else y.toUInt32
      else if x.toUInt32.toBitVec.slt 0#32 then -x.toUInt32 else x.toUInt32
    set ring : Int32 := ring32.toInt32
    have hringEq :
        ring = (maxI32UInt (absI32UInt x.toUInt32) (absI32UInt y.toUInt32)).toInt32 := rfl
    dsimp only [toRingIndexModel] at hmod
    rw [ite_eq_right (fun h => by simp [hxy0] at h), ← hringEq] at hmod
    set ringMin : Int32 := (2 * (ring - 1) + 1) * (2 * (ring - 1) + 1)
    set ringMax : Int32 := (2 * ring + 1) * (2 * ring + 1)
    set ringQ : Int32 := Int32.ofBitVec ((ringMax - ringMin).toBitVec.sdiv 4#32)
    set ringQ1 : Int32 := ringMin + ringQ
    set ringQ2 : Int32 := ringQ1 + ringQ
    set ringQ3 : Int32 := ringQ2 + ringQ
    have hchk : ringMax = ringQ3 + ringQ := by
      by_contra hnc
      have hb := beq_false_of_ne hnc
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmod
      cases hmod
    have hchkB : (ringMax == ringQ3 + ringQ) = true := beq_iff_eq.mpr hchk
    simp only [hchkB, ↓reduceIte] at hmod
    have hringU : ring.toUInt32 = ring32 := rfl
    have hMinU : ringMin.toUInt32 = (2 * (ring32 - 1) + 1) * (2 * (ring32 - 1) + 1) := by
      dsimp only [ringMin]; rw [← hringU]; rfl
    have hMaxU : ringMax.toUInt32 = (2 * ring32 + 1) * (2 * ring32 + 1) := by
      dsimp only [ringMax]; rw [← hringU]; rfl
    have hQU : ringQ.toUInt32 =
        { toBitVec := (ringMax.toUInt32 - ringMin.toUInt32).toBitVec.sdiv 4#32 } := by
      dsimp only [ringQ]; rw [← u32_sub]; rfl
    have hQ1U : ringQ1.toUInt32 = ringMin.toUInt32 + ringQ.toUInt32 := rfl
    have hQ2U : ringQ2.toUInt32 = ringQ1.toUInt32 + ringQ.toUInt32 := rfl
    have hQ3U : ringQ3.toUInt32 = ringQ2.toUInt32 + ringQ.toUInt32 := rfl
    have hChkU : ringMax.toUInt32 = ringQ3.toUInt32 + ringQ.toUInt32 := by
      rw [← u32_add, ← hchk]
    have hringDef :
        (if (if x.toUInt32.toBitVec.slt 0#32 then -x.toUInt32 else x.toUInt32).toBitVec.slt
            (if y.toUInt32.toBitVec.slt 0#32 then -y.toUInt32 else y.toUInt32).toBitVec then
          if y.toUInt32.toBitVec.slt 0#32 then -y.toUInt32 else y.toUInt32
        else if x.toUInt32.toBitVec.slt 0#32 then -x.toUInt32 else x.toUInt32) = ring32 := rfl
    have h1nz : ((1 : UInt32) == 0) = false := rfl
    apply hold_subst (P := fun z => ∃ st', z = some (JvmVal.i32 idx.toUInt32, st'))
    · geom_step_chunk
      rw [step_getCompanionZero geomHooks rfl hs, step_getZeroVal, step_intOffsetEq0]
      simp only [hpB, Bool.false_eq_true, ↓reduceIte]
      rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifeq]
      simp only [show ((0 : UInt32) == 0) = true from rfl, ↓reduceIte]
      geom_step_chunk
      rw [step_intOffsetGetX, step_mathAbs]
      geom_step_chunk
      rw [step_intOffsetGetY, step_mathAbs, step_mathMax]
      geom_step_chunk
      rw [step_idiv4]
      geom_step_chunk
      simp only [unpackIntOffsetX_eq, unpackIntOffsetY_eq, hxPack, hyPack]
      rw [hringDef]
      rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmpne]
      rw [← hMaxU, ← hMinU, ← hQU, ← hQ1U, ← hQ2U, ← hQ3U, ← hChkU]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      geom_step_chunk
      rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_goto]
      geom_norm_run_args
      rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifne]
      simp only [h1nz, Bool.not_false, ↓reduceIte]
      geom_step_chunk
      rw [step_intOffsetGetY]
      simp only [unpackIntOffsetY_eq, hyPack]
      geom_step_chunk
      rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmpne]
      rw [← hringU, ← u32_neg, beq_int32_toUInt32]
      unfold hold
      rfl
    by_cases hyNeg : y = -ring
    · have hb : (y == -ring) = true := beq_iff_eq.mpr hyNeg
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
      injection hmod with hidx
      rw [← hidx]
      refine ⟨?_, ?_⟩; swap
      geom_step_chunk
      rw [step_intOffsetGetX]
      simp only [unpackIntOffsetX_eq, hxPack]
      geom_step_chunk
      rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_goto]
      geom_norm_run_args
      rw [step_ireturn]; simp only [u32_add]; rfl
    · have hb : (y == -ring) = false := beq_false_of_ne hyNeg
      simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
      apply hold_subst (P := fun z => ∃ st', z = some (JvmVal.i32 idx.toUInt32, st'))
      · geom_step_chunk
        rw [step_intOffsetGetX]
        simp only [unpackIntOffsetX_eq, hxPack]
        geom_step_chunk
        rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmpne]
        rw [beq_int32_toUInt32]
        unfold hold
        rfl
      by_cases hxPos : x = ring
      · have hb2 : (x == ring) = true := beq_iff_eq.mpr hxPos
        simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
        injection hmod with hidx
        rw [← hidx]
        refine ⟨?_, ?_⟩; swap
        geom_step_chunk
        rw [step_intOffsetGetY]
        simp only [unpackIntOffsetY_eq, hyPack]
        geom_step_chunk
        rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_goto]
        geom_norm_run_args
        rw [step_ireturn]; simp only [u32_add]; rfl
      · have hb2 : (x == ring) = false := beq_false_of_ne hxPos
        simp only [hb2, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
        apply hold_subst (P := fun z => ∃ st', z = some (JvmVal.i32 idx.toUInt32, st'))
        · geom_step_chunk
          rw [step_intOffsetGetY]
          simp only [unpackIntOffsetY_eq, hyPack]
          geom_step_chunk
          rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmpne]
          rw [beq_int32_toUInt32]
          unfold hold
          rfl
        by_cases hyPos : y = ring
        · have hb3 : (y == ring) = true := beq_iff_eq.mpr hyPos
          simp only [hb3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
          injection hmod with hidx
          rw [← hidx]
          refine ⟨?_, ?_⟩; swap
          geom_step_chunk
          rw [step_intOffsetGetX]
          simp only [unpackIntOffsetX_eq, hxPack]
          geom_step_chunk
          rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_goto]
          geom_norm_run_args
          rw [step_ireturn]; simp only [u32_add, u32_sub]; rfl
        · have hb3 : (y == ring) = false := beq_false_of_ne hyPos
          simp only [hb3, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
          have hxNeg : x = -ring := by
            by_contra hnx
            have hbx := beq_false_of_ne hnx
            simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hmod
            cases hmod
          have hb4 : (x == -ring) = true := beq_iff_eq.mpr hxNeg
          simp only [hb4, ↓reduceIte] at hmod
          injection hmod with hidx
          rw [← hidx]
          refine ⟨?_, ?_⟩; swap
          geom_step_chunk
          rw [step_intOffsetGetX]
          simp only [unpackIntOffsetX_eq, hxPack]
          geom_step_chunk
          rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_if_icmpne]
          rw [← u32_neg, beq_int32_toUInt32, hb4]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          geom_step_chunk
          rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_goto]
          geom_norm_run_args
          rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifne]
          simp only [h1nz, Bool.not_false, ↓reduceIte]
          geom_step_chunk
          rw [step_intOffsetGetY]
          simp only [unpackIntOffsetY_eq, hyPack]
          geom_step_chunk
          rw [step_ireturn]; simp only [u32_add, u32_sub]; rfl

private theorem toRingOffset_zero_equiv_of_fuel (k : Nat) (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    runJvm (k + 6) OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 0)] jh) = some (.i64 0) := by
  have hfast :
      ∃ st', Jvm.runJvmResFast geomHooks (k + 6) OffsetExtensionsKt_toRingOffset_prog 0 OffsetExtensionsKt_toRingOffset_prog
        (initJvmState [(0, .i32 0)] jh) = some (.i64 0, st') := by
    refine ⟨?_, ?_⟩; swap
    geom_step_chunk
    rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl), Jvm.evalResBranchInstrCons_ifne]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [step_getCompanionZero geomHooks rfl hs, step_getZeroVal]
    rw [Jvm.runJvmResFast.eq_def]
    rfl
  rcases hfast with ⟨st', hfast⟩
  dsimp only [runJvm]
  rw [Jvm.runJvm_eq_runJvmRes geomHooks geomHooks_iteZero? geomHooks_iteNonZero?,
    Jvm.runJvmRes_of_runJvmResFast0 geomHooks (k + 6) OffsetExtensionsKt_toRingOffset_prog _ _ rfl hfast]
  rfl

/-- Zero origin short-circuit of `OffsetExtensionsKt.toRingOffset`. -/
theorem toRingOffset_zero_equiv (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    runJvm 15 OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 0)] jh) = some (.i64 0) :=
  toRingOffset_zero_equiv_of_fuel 9 jh hs

private def ringStopNoI2l : JvmInstr → Bool
  | .i2l => true
  | i => ringStop i

private def afterJvmResChunk (hooks : Jvm.JvmHooks GeomExt Unit)
    (res : Jvm.BlockResChunkRes GeomExt Unit) (prog : List JvmInstr) :
    Option (JvmVal × JvmState) :=
  match res with
  | .cont f _ _ st => Jvm.runJvmRes hooks f prog st
  | .jump f st => Jvm.runJvmRes hooks f prog st
  | .done out => out

private theorem stepResBlockChunkWith_noI2l_cons
    (m f1 pc : Nat) (instr : JvmInstr) (rest : List JvmInstr) (st : JvmState) :
    Jvm.stepResBlockChunkWith geomHooks ringStopNoI2l (m + 1) (f1 + 1) pc (instr :: rest) st =
      if Jvm.isBranchInstr instr || ringStopNoI2l instr then .cont (f1 + 1) pc (instr :: rest) st
      else match Jvm.stepInstr geomHooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then Jvm.stepResBlockChunkWith geomHooks ringStopNoI2l m f1 (pc + 1) rest st'
        else .jump f1 st'
      | .inl none => .done none
      | .inr (some v) => .done (some (v, { st with pc := pc }))
      | .inr none => .done none := by
  rw [Jvm.stepResBlockChunkWith.eq_def]
  dsimp only
  split
  · rfl
  · split
    · exfalso; simp_all [ringStopNoI2l]
    · cases Jvm.stepInstr geomHooks instr { st with pc := pc } with
      | inl o => cases o <;> rfl
      | inr r => cases r <;> rfl

private theorem runJvmRes_stepBlockChunkWith_noI2l
    (m fuel pc : Nat) (prog instrs : List JvmInstr) (st : JvmState)
    (hpc : st.pc = pc) (hdrop : prog.drop pc = instrs) :
    Jvm.runJvmRes geomHooks fuel prog st =
      afterJvmResChunk geomHooks
        (Jvm.stepResBlockChunkWith geomHooks ringStopNoI2l m fuel pc instrs st) prog := by
  induction m generalizing fuel pc instrs st with
  | zero =>
    cases fuel with
    | zero => rfl
    | succ f1 => rfl
  | succ m ih =>
    cases fuel with
    | zero => rfl
    | succ f1 =>
      cases instrs with
      | nil =>
        have hg : prog[st.pc]? = none := by
          have : (prog.drop pc)[0]? = prog[pc]? := by simp [List.getElem?_drop]
          rw [hpc, ← this, hdrop]; rfl
        simp [Jvm.runJvmRes, hg, Jvm.stepResBlockChunkWith, afterJvmResChunk]
      | cons instr rest =>
        rw [stepResBlockChunkWith_noI2l_cons]
        by_cases hstop : (Jvm.isBranchInstr instr || ringStopNoI2l instr) = true
        · simp [hstop, afterJvmResChunk]
        · have hbr : Jvm.isBranchInstr instr = false := by
            cases hb : Jvm.isBranchInstr instr <;> simp_all
          have hg : prog[st.pc]? = some instr := by
            have : (prog.drop pc)[0]? = prog[pc]? := by simp [List.getElem?_drop]
            rw [hpc, ← this, hdrop]; rfl
          have hst : { st with pc := pc } = st := by cases st; cases hpc; rfl
          simp only [hstop, Bool.false_eq_true, ↓reduceIte, hst]
          rw [Jvm.runJvmRes_nonbranch geomHooks f1 prog st instr hg hbr]
          cases hs : Jvm.stepInstr geomHooks instr st with
          | inl opt =>
            cases opt with
            | none => rfl
            | some st' =>
              dsimp only
              by_cases hpc' : st'.pc = pc + 1
              · simp only [hpc', ↓reduceIte]
                exact ih f1 (pc + 1) rest st' hpc' (by rw [← List.drop_drop, hdrop]; rfl)
              · simp only [hpc', ↓reduceIte, afterJvmResChunk]
          | inr r =>
            cases r <;> rfl

private theorem res_mathSqrt {f pc : Nat} {prog : List JvmInstr} {x : Float}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.invokestatic "java/lang/Math" "sqrt" "(D)D")) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .f64 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .f64 (Float.sqrt x) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]
  rfl

private theorem res_mathFloor {f pc : Nat} {prog : List JvmInstr} {x : Float}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.invokestatic "java/lang/Math" "floor" "(D)D")) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .f64 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .f64 (Float.floor x) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]
  rfl

private theorem res_idiv4 {f pc : Nat} {prog : List JvmInstr} {a : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .idiv) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 4 :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog
        ⟨pc + 1, .i32 (UInt32.ofBitVec (a.toBitVec.sdiv 4#32)) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]
  rfl

private theorem res_ifne {f pc target : Nat} {prog : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.ifne target)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨if !(x == 0) then target else pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only [mkGeomHooks, Jvm.JvmHooks.isZero?, Jvm.JvmVal.asI32?, Option.map]
  cases (x == 0) <;> rfl

private theorem res_if_icmpne {f pc target : Nat} {prog : List JvmInstr} {a b : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.if_icmpne target)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨if !(a == b) then target else pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only [Jvm.JvmVal.asI32?]
  cases (a == b) <;> rfl

private theorem res_if_icmpge {f pc target : Nat} {prog : List JvmInstr} {a b : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.if_icmpge target)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨if !(a.toBitVec.slt b.toBitVec) then target else pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only [Jvm.JvmVal.asI32?]
  have hle : b.toBitVec.sle a.toBitVec = !(a.toBitVec.slt b.toBitVec) := by
    simp only [BitVec.sle, BitVec.slt]
    by_cases h : a.toBitVec.toInt < b.toBitVec.toInt
    · have h' : ¬ (b.toBitVec.toInt ≤ a.toBitVec.toInt) := by omega
      simp [h, h']
    · have h' : b.toBitVec.toInt ≤ a.toBitVec.toInt := by omega
      simp [h, h']
  rw [hle]
  cases a.toBitVec.slt b.toBitVec <;> rfl

private theorem res_goto {f pc target : Nat} {prog : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.goto target)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  rfl

private theorem res_lreturn {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .lreturn) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      some (.i64 v, ⟨pc, .i64 v :: stk, locs, jh, ()⟩) := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]
  rfl

private theorem res_i2l {f pc : Nat} {prog : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .i2l) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i64 (UInt64.ofBitVec (x.toBitVec.signExtend 64)) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]
  rfl

private theorem res_intOffsetCtor {f pc : Nat} {prog : List JvmInstr} {p : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J")) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i64 p :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i64 p :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]
  rfl

private theorem res_newClass_ise_traps {f pc : Nat} {prog : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (h0 : prog[pc]? = some (.newClass "java/lang/IllegalStateException"))
    (h1 : prog[pc + 1]? = some .dup)
    (h2 : prog[pc + 2]? = some (.ldcStr "Check failed."))
    (h3 : prog[pc + 3]? = some (.invokespecial "java/lang/IllegalStateException" "<init>" "(Ljava/lang/String;)V"))
    (h4 : prog[pc + 4]? = some .athrow) :
    Jvm.runJvmRes geomHooks (f + 5) prog ⟨pc, stk, locs, jh, ()⟩ = none := by
  rw [show f + 5 = (f + 4) + 1 by omega, Jvm.runJvmRes_nonbranch geomHooks _ prog _ _ h0 rfl]
  have hs0 : Jvm.stepInstr geomHooks (.newClass "java/lang/IllegalStateException") ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; rfl
  rw [hs0]; dsimp only
  rw [show f + 4 = (f + 3) + 1 by omega, Jvm.runJvmRes_nonbranch geomHooks _ prog _ _ h1 rfl]
  have hs1 : Jvm.stepInstr geomHooks .dup
      ⟨pc + 1, .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, .allocRef "java/lang/IllegalStateException" ::
        .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; rfl
  rw [hs1]; dsimp only
  rw [show f + 3 = (f + 2) + 1 by omega, Jvm.runJvmRes_nonbranch geomHooks _ prog _ _ h2 rfl]
  have hs2 : Jvm.stepInstr geomHooks (.ldcStr "Check failed.")
      ⟨pc + 2, .allocRef "java/lang/IllegalStateException" ::
        .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, .str "Check failed." :: .allocRef "java/lang/IllegalStateException" ::
        .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; rfl
  rw [hs2]; dsimp only
  rw [show f + 2 = (f + 1) + 1 by omega, Jvm.runJvmRes_nonbranch geomHooks _ prog _ _ h3 rfl]
  have hs3 : Jvm.stepInstr geomHooks
      (.invokespecial "java/lang/IllegalStateException" "<init>" "(Ljava/lang/String;)V")
      ⟨pc + 3, .str "Check failed." :: .allocRef "java/lang/IllegalStateException" ::
        .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 4, .allocRef "java/lang/IllegalStateException" :: stk, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; rfl
  rw [hs3]; dsimp only
  rw [Jvm.runJvmRes_nonbranch geomHooks _ prog _ _ h4 rfl]
  rfl

private theorem res_iconst {f pc : Nat} {prog : List JvmInstr} {c : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.iconst c)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i32 c :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_iload {f pc idx : Nat} {prog : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.iload idx)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_istore {f pc idx : Nat} {prog : List JvmInstr} {v : JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.istore idx)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, stk, Jvm.setLocal locs idx v, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_ineg {f pc : Nat} {prog : List JvmInstr} {x : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .ineg) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i32 (-x) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_iadd {f pc : Nat} {prog : List JvmInstr} {a b : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .iadd) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_isub {f pc : Nat} {prog : List JvmInstr} {a b : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .isub) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i32 (a - b) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_lconst {f pc : Nat} {prog : List JvmInstr} {c : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some (.lconst c)) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i64 c :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_lshl {f pc : Nat} {prog : List JvmInstr} {va : UInt64} {vb : UInt32}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .lshl) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i32 vb :: .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i64 (va <<< (vb &&& 63).toUInt64) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_land {f pc : Nat} {prog : List JvmInstr} {va vb : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .land) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i64 vb :: .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i64 (va &&& vb) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private theorem res_lor {f pc : Nat} {prog : List JvmInstr} {va vb : UInt64}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hget : prog[pc]? = some .lor) :
    Jvm.runJvmRes geomHooks (f + 1) prog ⟨pc, .i64 vb :: .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 1, .i64 (va ||| vb) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch geomHooks f prog _ _ hget rfl]; rfl

private def packIntOffsetLocs (locs : Nat → JvmVal) (x y : Int32) : Nat → JvmVal :=
  Jvm.setLocal
    (Jvm.setLocal
      (Jvm.setLocal
        (Jvm.setLocal locs 10 (.i32 0))
        11 (.i32 x.toUInt32))
      12 (.i32 y.toUInt32))
    13 (.i32 0)

private theorem res_packIntOffset_block {f pc : Nat} {prog tail : List JvmInstr}
    {x y : Int32} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap GeomExt}
    (hx : locs 8 = .i32 x.toUInt32) (hy : locs 9 = .i32 y.toUInt32)
    (hdrop : prog.drop pc =
      .iconst 0 :: .istore 10 :: .iload 8 :: .istore 11 :: .iload 9 :: .istore 12 ::
      .iconst 0 :: .istore 13 :: .iload 11 :: .i2l :: .iconst 32 :: .lshl ::
      .iload 12 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" :: tail) :
    Jvm.runJvmRes geomHooks (f + 18) prog ⟨pc, [], locs, jh, ()⟩ =
      Jvm.runJvmRes geomHooks f prog ⟨pc + 18, [.i64 (packOffset x y)], packIntOffsetLocs locs x y, jh, ()⟩ := by
  have hg : ∀ (k : Nat) (i : JvmInstr),
      (prog.drop pc)[k]? = some i → prog[pc + k]? = some i := by
    intro k i h; rwa [List.getElem?_drop] at h
  have h0 : prog[pc]? = some (.iconst 0) := by simpa using hg 0 _ (by rw [hdrop]; rfl)
  have h1 : prog[pc + 1]? = some (.istore 10) := hg 1 _ (by rw [hdrop]; rfl)
  have h2 : prog[pc + 2]? = some (.iload 8) := hg 2 _ (by rw [hdrop]; rfl)
  have h3 : prog[pc + 3]? = some (.istore 11) := hg 3 _ (by rw [hdrop]; rfl)
  have h4 : prog[pc + 4]? = some (.iload 9) := hg 4 _ (by rw [hdrop]; rfl)
  have h5 : prog[pc + 5]? = some (.istore 12) := hg 5 _ (by rw [hdrop]; rfl)
  have h6 : prog[pc + 6]? = some (.iconst 0) := hg 6 _ (by rw [hdrop]; rfl)
  have h7 : prog[pc + 7]? = some (.istore 13) := hg 7 _ (by rw [hdrop]; rfl)
  have h8 : prog[pc + 8]? = some (.iload 11) := hg 8 _ (by rw [hdrop]; rfl)
  have h9 : prog[pc + 9]? = some .i2l := hg 9 _ (by rw [hdrop]; rfl)
  have h10 : prog[pc + 10]? = some (.iconst 32) := hg 10 _ (by rw [hdrop]; rfl)
  have h11 : prog[pc + 11]? = some .lshl := hg 11 _ (by rw [hdrop]; rfl)
  have h12 : prog[pc + 12]? = some (.iload 12) := hg 12 _ (by rw [hdrop]; rfl)
  have h13 : prog[pc + 13]? = some .i2l := hg 13 _ (by rw [hdrop]; rfl)
  have h14 : prog[pc + 14]? = some (.lconst 4294967295) := hg 14 _ (by rw [hdrop]; rfl)
  have h15 : prog[pc + 15]? = some .land := hg 15 _ (by rw [hdrop]; rfl)
  have h16 : prog[pc + 16]? = some .lor := hg 16 _ (by rw [hdrop]; rfl)
  have h17 : prog[pc + 17]? = some (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J") :=
    hg 17 _ (by rw [hdrop]; rfl)
  have hl1_8 : Jvm.setLocal locs 10 (.i32 0) 8 = .i32 x.toUInt32 := by simp [Jvm.setLocal, hx]
  have hl2_9 : Jvm.setLocal (Jvm.setLocal locs 10 (.i32 0)) 11 (.i32 x.toUInt32) 9 = .i32 y.toUInt32 := by
    simp [Jvm.setLocal, hy]
  have hl4_11 : packIntOffsetLocs locs x y 11 = .i32 x.toUInt32 := by
    simp [packIntOffsetLocs, Jvm.setLocal]
  have hl4_12 : packIntOffsetLocs locs x y 12 = .i32 y.toUInt32 := by
    simp [packIntOffsetLocs, Jvm.setLocal]
  rw [show f + 18 = (f + 17) + 1 by omega, res_iconst h0]
  rw [show f + 17 = (f + 16) + 1 by omega, res_istore h1]
  rw [show f + 16 = (f + 15) + 1 by omega, res_iload h2, hl1_8]
  rw [show f + 15 = (f + 14) + 1 by omega, res_istore h3]
  rw [show f + 14 = (f + 13) + 1 by omega, res_iload h4, hl2_9]
  rw [show f + 13 = (f + 12) + 1 by omega, res_istore h5]
  rw [show f + 12 = (f + 11) + 1 by omega, res_iconst h6]
  rw [show f + 11 = (f + 10) + 1 by omega, res_istore h7]
  change Jvm.runJvmRes geomHooks (f + 10) prog ⟨pc + 8, [], packIntOffsetLocs locs x y, jh, ()⟩ = _
  rw [show f + 10 = (f + 9) + 1 by omega, res_iload h8, hl4_11]
  rw [show f + 9 = (f + 8) + 1 by omega, res_i2l h9]
  rw [show f + 8 = (f + 7) + 1 by omega, res_iconst h10]
  rw [show f + 7 = (f + 6) + 1 by omega, res_lshl h11]
  rw [show f + 6 = (f + 5) + 1 by omega, res_iload h12, hl4_12]
  rw [show f + 5 = (f + 4) + 1 by omega, res_i2l h13]
  rw [show f + 4 = (f + 3) + 1 by omega, res_lconst h14]
  rw [show f + 3 = (f + 2) + 1 by omega, res_land h15]
  rw [show f + 2 = (f + 1) + 1 by omega, res_lor h16]
  rw [show UInt64.ofBitVec (x.toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64 =
      x.toUInt32.toUInt64 <<< 32 from u64_signExtend_shl32 x.toUInt32]
  rw [show UInt64.ofBitVec (y.toUInt32.toBitVec.signExtend 64) &&& 4294967295 =
      y.toUInt32.toUInt64 from u64_signExtend_andMask y.toUInt32]
  rw [res_intOffsetCtor h17]
  rfl

private theorem u32_mul (a b : Int32) : (a * b).toUInt32 = a.toUInt32 * b.toUInt32 := rfl

private theorem int32_slt_iff_lt (a b : Int32) :
    a.toUInt32.toBitVec.slt b.toUInt32.toBitVec = decide (a < b) := by
  change a.toBitVec.slt b.toBitVec = decide (a.toBitVec.slt b.toBitVec = true)
  cases a.toBitVec.slt b.toBitVec <;> rfl

/--
Full symbolic JVM bytecode equivalence for `OffsetExtensionsKt.toRingOffset` over ALL `idx : Int32`:
returns `some (.i64 packed)` matching `toRingOffsetModel` when both `check` assertions hold, and traps
(`none`) whenever either `check` assertion fails.
-/
theorem toRingOffset_equiv (idx : Int32) (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    runJvm 150 OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 idx.toUInt32)] jh) =
      (toRingOffsetModel (fun d => (Jvm.floatToI32 d).toInt32) idx).map (JvmVal.i64 : UInt64 → JvmVal) := by
  by_cases h0 : idx = 0
  · subst h0
    have hmod : (toRingOffsetModel (fun d => (Jvm.floatToI32 d).toInt32) 0).map (JvmVal.i64 : UInt64 → JvmVal) =
        some (.i64 0) := rfl
    rw [hmod]
    exact toRingOffset_zero_equiv_of_fuel 144 jh hs
  · have hidxB : (idx == 0) = false := beq_false_of_ne h0
    have hidxU : (idx.toUInt32 == 0) = false := by
      rw [show (0 : UInt32) = (0 : Int32).toUInt32 from rfl, beq_int32_toUInt32]
      exact hidxB
    dsimp only [runJvm]
    rw [Jvm.runJvm_eq_runJvmRes geomHooks geomHooks_iteZero? geomHooks_iteNonZero?]
    set prog := OffsetExtensionsKt_toRingOffset_prog
    set radInt : Int32 := (16 : Int32) - (16 : Int32) * ((1 : Int32) - idx)
    set ringD : Float := toRingOffsetRingD idx
    set ring : Int32 := (Jvm.floatToI32 ringD).toInt32 + 1
    set ringMin : Int32 := (2 * (ring - 1) + 1) * (2 * (ring - 1) + 1)
    set ringMax : Int32 := (2 * ring + 1) * (2 * ring + 1)
    set ringQ : Int32 := Int32.ofBitVec ((ringMax - ringMin).toBitVec.sdiv 4#32)
    set ringQ1 : Int32 := ringMin + ringQ
    set ringQ2 : Int32 := ringQ1 + ringQ
    set ringQ3 : Int32 := ringQ2 + ringQ
    have hradU : (16 : UInt32) - (16 : UInt32) * ((1 : UInt32) - idx.toUInt32) = radInt.toUInt32 := rfl
    have hringD_eq :
        Float.floor (((Jvm.i32ToFloat (4294967292 : UInt32)) + Float.sqrt (Jvm.i32ToFloat radInt.toUInt32)) /
          Jvm.i32ToFloat 8) = ringD := rfl
    have hringU : Jvm.floatToI32 ringD + 1 = ring.toUInt32 := rfl
    have hMinU : (2 * (ring.toUInt32 - 1) + 1) * (2 * (ring.toUInt32 - 1) + 1) = ringMin.toUInt32 := rfl
    have hMaxU : (2 * ring.toUInt32 + 1) * (2 * ring.toUInt32 + 1) = ringMax.toUInt32 := rfl
    have hQU : UInt32.ofBitVec ((ringMax.toUInt32 - ringMin.toUInt32).toBitVec.sdiv 4#32) = ringQ.toUInt32 := rfl
    have hQ1U : ringMin.toUInt32 + ringQ.toUInt32 = ringQ1.toUInt32 := rfl
    have hQ2U : ringQ1.toUInt32 + ringQ.toUInt32 = ringQ2.toUInt32 := rfl
    have hQ3U : ringQ2.toUInt32 + ringQ.toUInt32 = ringQ3.toUInt32 := rfl
    -- Step from pc 0 to pc 75 (`if_icmpne 78`)
    have hstep0 :
        ∃ locs75,
          locs75 0 = .i32 idx.toUInt32 ∧
          locs75 1 = .i32 ring.toUInt32 ∧
          locs75 2 = .i32 ringMin.toUInt32 ∧
          locs75 3 = .i32 ringMax.toUInt32 ∧
          locs75 4 = .i32 ringQ.toUInt32 ∧
          locs75 5 = .i32 ringQ1.toUInt32 ∧
          locs75 6 = .i32 ringQ2.toUInt32 ∧
          locs75 7 = .i32 ringQ3.toUInt32 ∧
          Jvm.runJvmRes geomHooks 150 prog (initJvmState [(0, .i32 idx.toUInt32)] jh) =
            Jvm.runJvmRes geomHooks 78 prog
              ⟨75, [.i32 (ringQ3 + ringQ).toUInt32, .i32 ringMax.toUInt32], locs75, jh, ()⟩ := by
      let locs75 : Nat → JvmVal :=
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (fun _ => .i32 0) 0 (.i32 idx.toUInt32))
            1 (.i32 ring.toUInt32))
            2 (.i32 ringMin.toUInt32))
            3 (.i32 ringMax.toUInt32))
            4 (.i32 ringQ.toUInt32))
            5 (.i32 ringQ1.toUInt32))
            6 (.i32 ringQ2.toUInt32))
            7 (.i32 ringQ3.toUInt32)
      refine ⟨locs75, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      -- pc 0: iload 0
      rw [runJvmRes_stepBlockChunkWith_noI2l 1 150 0 prog prog _ rfl rfl]
      conv => lhs; arg 2; geom_whnf_blk
      dsimp only [afterJvmResChunk]
      -- pc 1: ifne 5
      rw [res_ifne (prog := prog) (pc := 1) (target := 5) rfl]
      simp only [hidxU, Bool.not_false, ↓reduceIte]
      -- pc 5..14 (10 instrs)
      rw [runJvmRes_stepBlockChunkWith_noI2l 10 148 5 prog (prog.drop 5) _ rfl rfl]
      conv => lhs; arg 2; geom_whnf_blk
      dsimp only [afterJvmResChunk]
      rw [hradU]
      -- pc 15: Math.sqrt
      rw [res_mathSqrt (prog := prog) (pc := 15) rfl]
      -- pc 16..19 (4 instrs)
      rw [runJvmRes_stepBlockChunkWith_noI2l 4 137 16 prog (prog.drop 16) _ rfl rfl]
      conv => lhs; arg 2; geom_whnf_blk
      dsimp only [afterJvmResChunk]
      -- pc 20: Math.floor
      rw [res_mathFloor (prog := prog) (pc := 20) rfl]
      rw [hringD_eq]
      -- pc 21..56 (36 instrs)
      rw [runJvmRes_stepBlockChunkWith_noI2l 36 132 21 prog (prog.drop 21) _ rfl rfl]
      conv => lhs; arg 2; geom_whnf_blk
      dsimp only [afterJvmResChunk]
      simp only [hringU, hMinU, hMaxU]
      -- pc 57: idiv 4
      rw [res_idiv4 (prog := prog) (pc := 57) rfl]
      rw [hQU]
      -- pc 58..74 (17 instrs)
      rw [runJvmRes_stepBlockChunkWith_noI2l 17 95 58 prog (prog.drop 58) _ rfl rfl]
      conv => lhs; arg 2; geom_whnf_blk
      dsimp only [afterJvmResChunk]
      simp only [hQ1U, hQ2U, hQ3U, ← u32_add]
      rfl
    rcases hstep0 with ⟨locs75, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hrun75⟩
    rw [hrun75]
    dsimp only [toRingOffsetModel]
    rw [ite_eq_right (fun h => by simp [hidxB] at h)]
    change
      (Jvm.runJvmRes geomHooks 78 prog
        ⟨75, [.i32 (ringQ3 + ringQ).toUInt32, .i32 ringMax.toUInt32], locs75, jh, ()⟩).map Prod.fst =
      (if (ringMax == ringQ3 + ringQ) = true then
        if idx < ringQ1 then some (packOffset (-ring + idx - ringMin) (-ring))
        else if idx < ringQ2 then some (packOffset ring (-ring + idx - ringQ1))
        else if idx < ringQ3 then some (packOffset (ring - idx + ringQ2) ring)
        else if idx < ringMax then some (packOffset (-ring) (ring - idx + ringQ3))
        else none
      else none).map (JvmVal.i64 : UInt64 → JvmVal)
    rw [res_if_icmpne (prog := prog) (pc := 75) (target := 78) rfl, beq_int32_toUInt32]
    by_cases hchk : ringMax = ringQ3 + ringQ
    · have hchkB : (ringMax == ringQ3 + ringQ) = true := beq_iff_eq.mpr hchk
      simp only [hchkB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- pc 76: iconst 1, pc 77: goto 79, pc 79: ifne 85
      rw [res_iconst (prog := prog) (pc := 76) rfl]
      rw [res_goto (prog := prog) (pc := 77) (target := 79) rfl]
      rw [res_ifne (prog := prog) (pc := 79) (target := 85) rfl]
      simp only [show ((1 : UInt32) == 0) = false from rfl, Bool.not_false, ↓reduceIte]
      -- pc 85..86: iload 0, iload 5
      rw [res_iload (prog := prog) (pc := 85) rfl, hl0]
      rw [res_iload (prog := prog) (pc := 86) rfl, hl5]
      rw [res_if_icmpge (prog := prog) (pc := 87) (target := 117) rfl, int32_slt_iff_lt]
      by_cases c1 : idx < ringQ1
      · simp only [c1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        -- pc 88..97 (10 instrs): iload 1, ineg, iload 0, iadd, iload 2, isub, istore 8, iload 1, ineg, istore 9
        rw [res_iload (prog := prog) (pc := 88) rfl, hl1]
        rw [res_ineg (prog := prog) (pc := 89) rfl]
        rw [res_iload (prog := prog) (pc := 90) rfl, hl0]
        rw [res_iadd (prog := prog) (pc := 91) rfl]
        rw [res_iload (prog := prog) (pc := 92) rfl, hl2]
        rw [res_isub (prog := prog) (pc := 93) rfl]
        rw [res_istore (prog := prog) (pc := 94) rfl]
        rw [res_iload (prog := prog) (pc := 95) rfl, show Jvm.setLocal locs75 8 _ 1 = .i32 ring.toUInt32 by simp [Jvm.setLocal, hl1]]
        rw [res_ineg (prog := prog) (pc := 96) rfl]
        rw [res_istore (prog := prog) (pc := 97) rfl]
        rw [res_packIntOffset_block (f := 43) (pc := 98) (prog := prog) (tail := prog.drop 116)
            (x := -ring + idx - ringMin) (y := -ring)
            (by simp [Jvm.setLocal])
            (by simp [Jvm.setLocal]) rfl]
        rw [res_goto (prog := prog) (pc := 116) (target := 217) rfl,
          res_lreturn (prog := prog) (pc := 217) rfl]
        rfl
      · simp only [c1, decide_false, Bool.not_false, ↓reduceIte]
        -- pc 117..118: iload 0, iload 6
        rw [res_iload (prog := prog) (pc := 117) rfl, hl0]
        rw [res_iload (prog := prog) (pc := 118) rfl, hl6]
        rw [res_if_icmpge (prog := prog) (pc := 119) (target := 148) rfl, int32_slt_iff_lt]
        by_cases c2 : idx < ringQ2
        · simp only [c2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          -- pc 120..128 (9 instrs): iload 1, istore 8, iload 1, ineg, iload 0, iadd, iload 5, isub, istore 9
          rw [res_iload (prog := prog) (pc := 120) rfl, hl1]
          rw [res_istore (prog := prog) (pc := 121) rfl]
          rw [res_iload (prog := prog) (pc := 122) rfl, show Jvm.setLocal locs75 8 _ 1 = .i32 ring.toUInt32 by simp [Jvm.setLocal, hl1]]
          rw [res_ineg (prog := prog) (pc := 123) rfl]
          rw [res_iload (prog := prog) (pc := 124) rfl, show Jvm.setLocal locs75 8 _ 0 = .i32 idx.toUInt32 by simp [Jvm.setLocal, hl0]]
          rw [res_iadd (prog := prog) (pc := 125) rfl]
          rw [res_iload (prog := prog) (pc := 126) rfl, show Jvm.setLocal locs75 8 _ 5 = .i32 ringQ1.toUInt32 by simp [Jvm.setLocal, hl5]]
          rw [res_isub (prog := prog) (pc := 127) rfl]
          rw [res_istore (prog := prog) (pc := 128) rfl]
          rw [res_packIntOffset_block (f := 41) (pc := 129) (prog := prog) (tail := prog.drop 147)
              (x := ring) (y := -ring + idx - ringQ1)
              (by simp [Jvm.setLocal])
              (by simp [Jvm.setLocal]) rfl]
          rw [res_goto (prog := prog) (pc := 147) (target := 217) rfl,
            res_lreturn (prog := prog) (pc := 217) rfl]
          rfl
        · simp only [c2, decide_false, Bool.not_false, ↓reduceIte]
          -- pc 148..149: iload 0, iload 7
          rw [res_iload (prog := prog) (pc := 148) rfl, hl0]
          rw [res_iload (prog := prog) (pc := 149) rfl, hl7]
          rw [res_if_icmpge (prog := prog) (pc := 150) (target := 178) rfl, int32_slt_iff_lt]
          by_cases c3 : idx < ringQ3
          · simp only [c3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            -- pc 151..158 (8 instrs): iload 1, iload 0, isub, iload 6, iadd, istore 8, iload 1, istore 9
            rw [res_iload (prog := prog) (pc := 151) rfl, hl1]
            rw [res_iload (prog := prog) (pc := 152) rfl, hl0]
            rw [res_isub (prog := prog) (pc := 153) rfl]
            rw [res_iload (prog := prog) (pc := 154) rfl, hl6]
            rw [res_iadd (prog := prog) (pc := 155) rfl]
            rw [res_istore (prog := prog) (pc := 156) rfl]
            rw [res_iload (prog := prog) (pc := 157) rfl, show Jvm.setLocal locs75 8 _ 1 = .i32 ring.toUInt32 by simp [Jvm.setLocal, hl1]]
            rw [res_istore (prog := prog) (pc := 158) rfl]
            rw [res_packIntOffset_block (f := 39) (pc := 159) (prog := prog) (tail := prog.drop 177)
                (x := ring - idx + ringQ2) (y := ring)
                (by simp [Jvm.setLocal])
                (by simp [Jvm.setLocal]) rfl]
            rw [res_goto (prog := prog) (pc := 177) (target := 217) rfl,
              res_lreturn (prog := prog) (pc := 217) rfl]
            rfl
          · simp only [c3, decide_false, Bool.not_false, ↓reduceIte]
            -- pc 178..179: iload 0, iload 3
            rw [res_iload (prog := prog) (pc := 178) rfl, hl0]
            rw [res_iload (prog := prog) (pc := 179) rfl, hl3]
            rw [res_if_icmpge (prog := prog) (pc := 180) (target := 183) rfl, int32_slt_iff_lt]
            by_cases c4 : idx < ringMax
            · simp only [c4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              -- pc 181: iconst 1, pc 182: goto 184, pc 184: ifne 190
              rw [res_iconst (prog := prog) (pc := 181) rfl]
              rw [res_goto (prog := prog) (pc := 182) (target := 184) rfl]
              rw [res_ifne (prog := prog) (pc := 184) (target := 190) rfl]
              simp only [show ((1 : UInt32) == 0) = false from rfl, Bool.not_false, ↓reduceIte]
              -- pc 190..198 (9 instrs): iload 1, ineg, istore 8, iload 1, iload 0, isub, iload 7, iadd, istore 9
              rw [res_iload (prog := prog) (pc := 190) rfl, hl1]
              rw [res_ineg (prog := prog) (pc := 191) rfl]
              rw [res_istore (prog := prog) (pc := 192) rfl]
              rw [res_iload (prog := prog) (pc := 193) rfl, show Jvm.setLocal locs75 8 _ 1 = .i32 ring.toUInt32 by simp [Jvm.setLocal, hl1]]
              rw [res_iload (prog := prog) (pc := 194) rfl, show Jvm.setLocal locs75 8 _ 0 = .i32 idx.toUInt32 by simp [Jvm.setLocal, hl0]]
              rw [res_isub (prog := prog) (pc := 195) rfl]
              rw [res_iload (prog := prog) (pc := 196) rfl, show Jvm.setLocal locs75 8 _ 7 = .i32 ringQ3.toUInt32 by simp [Jvm.setLocal, hl7]]
              rw [res_iadd (prog := prog) (pc := 197) rfl]
              rw [res_istore (prog := prog) (pc := 198) rfl]
              rw [res_packIntOffset_block (f := 32) (pc := 199) (prog := prog) (tail := prog.drop 217)
                  (x := -ring) (y := ring - idx + ringQ3)
                  (by simp [Jvm.setLocal])
                  (by simp [Jvm.setLocal]) rfl]
              rw [res_lreturn (prog := prog) (pc := 217) rfl]
              rfl
            · simp only [c4, decide_false, Bool.not_false, ↓reduceIte]
              -- pc 183: iconst 0, pc 184: ifne 190 (fallthrough), pc 185..189: throw IllegalStateException
              rw [res_iconst (prog := prog) (pc := 183) rfl]
              rw [res_ifne (prog := prog) (pc := 184) (target := 190) rfl]
              simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [res_newClass_ise_traps (f := 55) (pc := 185) (prog := prog) rfl rfl rfl rfl rfl]
              rfl
    · have hchkB : (ringMax == ringQ3 + ringQ) = false := beq_false_of_ne hchk
      simp only [hchkB, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      -- pc 78: iconst 0, pc 79: ifne 85 (fallthrough), pc 80..84: throw IllegalStateException
      rw [res_iconst (prog := prog) (pc := 78) rfl]
      rw [res_ifne (prog := prog) (pc := 79) (target := 85) rfl]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [res_newClass_ise_traps (f := 70) (pc := 80) (prog := prog) rfl rfl rfl rfl rfl]
      rfl

private theorem toRingOffsetMath_coord_bounds (n : Int) (hn : 0 ≤ n)
    (hrb : n ≠ 0 → (Nat.sqrt n.toNat + 1) / 2 ≤ 5792) :
    (toRingOffsetMath n).1.natAbs ≤ 5792 ∧ (toRingOffsetMath n).2.natAbs ≤ 5792 := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos : 1 ≤ n := by omega
    have hrbN := hrb h0
    set rNat := (Nat.sqrt n.toNat + 1) / 2
    set r : Int := (rNat : Int)
    have hs_lo : 1 ≤ Nat.sqrt n.toNat := Nat.le_sqrt.mpr (by omega)
    have hs_sq : Nat.sqrt n.toNat * Nat.sqrt n.toNat ≤ n.toNat := Nat.sqrt_le _
    have hs_lt : n.toNat < (Nat.sqrt n.toNat + 1) * (Nat.sqrt n.toNat + 1) := Nat.lt_succ_sqrt _
    have hr1 : 1 ≤ rNat := by omega
    have hloN : (2 * (rNat - 1) + 1) * (2 * (rNat - 1) + 1) ≤ n.toNat :=
      le_trans (Nat.mul_le_mul (by omega) (by omega)) hs_sq
    have hhiN : n.toNat < (2 * rNat + 1) * (2 * rNat + 1) :=
      lt_of_lt_of_le hs_lt (Nat.mul_le_mul (by omega) (by omega))
    have hc1 : ∀ k : Nat, 1 ≤ k →
        (((2 * (k - 1) + 1) * (2 * (k - 1) + 1) : Nat) : Int) =
          (2 * ((k : Int) - 1) + 1) * (2 * ((k : Int) - 1) + 1) := by
      intro k hk
      rcases k with _ | j
      · omega
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    have hc2 : ∀ k : Nat, (((2 * k + 1) * (2 * k + 1) : Nat) : Int) = (2 * (k : Int) + 1) * (2 * (k : Int) + 1) := by
      intro k; push_cast; ring
    have h1 := hc1 rNat hr1
    have h2 := hc2 rNat
    change (((2 * (rNat - 1) + 1) * (2 * (rNat - 1) + 1) : Nat) : Int) = (2 * (r - 1) + 1) * (2 * (r - 1) + 1) at h1
    change (((2 * rNat + 1) * (2 * rNat + 1) : Nat) : Int) = (2 * r + 1) * (2 * r + 1) at h2
    have hdiff : (2 * r + 1) * (2 * r + 1) - (2 * (r - 1) + 1) * (2 * (r - 1) + 1) = 8 * r := by ring
    dsimp only [toRingOffsetMath]
    rw [ite_eq_right (fun h => by omega)]
    have hlet : (↑(Nat.sqrt n.toNat) + (1 : Int)) / 2 = r := by omega
    simp only [hlet]
    split_ifs <;> exact ⟨by omega, by omega⟩

/--
Positive JVM bytecode equivalence + roundtrip for `OffsetExtensionsKt.toRingOffset` on all valid
non-negative indices `idx ≥ 0` whose shell `r ≤ 5792` is recovered by the JVM float formula.
(Shells `r ≥ 5793` exceed the signed `Int32` radicand range of `16 - 16 * (1 - idx)` in
`OffsetExtensions.kt:89`, which overflows at `idx = 2^27 = 134217728` and `idx = 2^27 + 1 = 134217729`.)
-/
theorem toRingOffset_equiv_of_nonneg (idx : Int32) (hnn : 0 ≤ idx.toInt)
    (hshell : idx ≠ 0 →
      let rNat := (Nat.sqrt idx.toInt.toNat + 1) / 2
      rNat ≤ 5792 ∧ ((Jvm.floatToI32 (toRingOffsetRingD idx)).toInt32 + 1).toInt = (rNat : Int))
    (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    ∃ packed : UInt64,
      runJvm 150 OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 idx.toUInt32)] jh) =
        some (.i64 packed) ∧
      (offsetX packed).toInt = (toRingOffsetMath idx.toInt).1 ∧
      (offsetY packed).toInt = (toRingOffsetMath idx.toInt).2 ∧
      runJvm 120 OffsetExtensionsKt_toRingIndex_prog (initJvmState [(0, .i64 packed)] jh) =
        some (.i32 idx.toUInt32) := by
  rcases toRingOffsetModel_eq_math_and_roundtrip (fun d => (Jvm.floatToI32 d).toInt32) idx hnn hshell with
    ⟨packed, hmod, hxEq, hyEq, hrtMod⟩
  have hrunOff : runJvm 150 OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 idx.toUInt32)] jh) =
      some (.i64 packed) := by
    rw [toRingOffset_equiv idx jh hs, hmod]
    rfl
  have hcb := toRingOffsetMath_coord_bounds idx.toInt hnn (fun hne =>
    (hshell (fun hz => hne (by subst hz; rfl))).1)
  have hxB : (offsetX packed).toInt.natAbs ≤ 23169 := by rw [hxEq]; omega
  have hyB : (offsetY packed).toInt.natAbs ≤ 23169 := by rw [hyEq]; omega
  rcases toRingIndex_equiv_of_bounded (offsetX packed) (offsetY packed) hxB hyB jh hs with
    ⟨idx', hrunIdx, hmodIdx, _, _, _⟩
  rw [hrtMod] at hmodIdx
  injection hmodIdx with hidxEq
  subst hidxEq
  rw [packOffset_unpack] at hrunIdx
  exact ⟨packed, hrunOff, hxEq, hyEq, hrunIdx⟩

/--
End-to-end JVM bytecode roundtrip: running `OffsetExtensionsKt.toRingIndex` then
`OffsetExtensionsKt.toRingOffset` recovers the exact packed `IntOffset(x, y)` on `|x|, |y| ≤ 5792`.
(Tightened from `23169` to `5792` because `16 - 16 * (1 - idx)` in `OffsetExtensions.kt:89` overflows
signed `Int32` starting at `idx = 2^27` / `idx = 2^27 + 1` in shell `r = 5793`.)
-/
theorem toRingOffset_toRingIndex_bytecode_roundtrip (x y : Int32)
    (hx : x.toInt.natAbs ≤ 5792) (hy : y.toInt.natAbs ≤ 5792)
    (hshell : ∀ idx : Int32, toRingIndexModel x y = some idx → ¬ (x = 0 ∧ y = 0) →
      (Jvm.floatToI32 (toRingOffsetRingD idx)).toInt32 + 1 =
        (maxI32UInt (absI32UInt x.toUInt32) (absI32UInt y.toUInt32)).toInt32)
    (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    ∃ idx : Int32,
      runJvm 120 OffsetExtensionsKt_toRingIndex_prog (initJvmState [(0, .i64 (packOffset x y))] jh) =
        some (.i32 idx.toUInt32) ∧
      runJvm 150 OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 idx.toUInt32)] jh) =
        some (.i64 (packOffset x y)) := by
  have hx' : x.toInt.natAbs ≤ 23169 := by omega
  have hy' : y.toInt.natAbs ≤ 23169 := by omega
  rcases toRingIndex_equiv_of_bounded x y hx' hy' jh hs with ⟨idx, hrunIdx, hmodIdx, _, _, _⟩
  have hinv := toRingOffsetModel_toRingIndexModel (fun d => (Jvm.floatToI32 d).toInt32) x y idx hx hy
    hmodIdx (hshell idx hmodIdx)
  refine ⟨idx, hrunIdx, ?_⟩
  rw [toRingOffset_equiv idx jh hs, hinv]
  rfl

/-- Trapping characterization of `OffsetExtensionsKt.toRingOffset`: whenever `toRingOffsetModel`
returns `none` (either `check` assertion fails), the compiled JVM bytecode traps (`= none`). -/
theorem toRingOffset_traps_of_model_none (idx : Int32)
    (hnone : toRingOffsetModel (fun d => (Jvm.floatToI32 d).toInt32) idx = none)
    (jh : Jvm.JvmHeap GeomExt := {})
    (hs : jh.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = none := by rfl) :
    runJvm 150 OffsetExtensionsKt_toRingOffset_prog (initJvmState [(0, .i32 idx.toUInt32)] jh) = none := by
  rw [toRingOffset_equiv idx jh hs, hnone]
  rfl

end Geometry.KotlinJvmVerification
