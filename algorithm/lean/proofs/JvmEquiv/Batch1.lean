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

import Std.Tactic.BVDecide
import JvmBytecode
import proofs.JvmEquiv.Infra

namespace Algorithm.JvmVerification
open Algorithm.JvmBytecode

theorem cellToLeafBit_equiv (x y : UInt32) :
    runJvm 60 FlatHashLifeLeanKt_f_Algorithm_cellToLeafBitUInt_prog (initJvmState [(0, .i32 x), (1, .i32 y)]) =
      some (.i32 (Algorithm.cellToLeafBitUInt x y)) := by rfl

theorem cellNodeHash_equiv (l qnw qne qsw qse : UInt32) :
    runJvm 70 FlatHashLifeLeanKt_f_Algorithm_cellNodeHash_prog
      (initJvmState [(0, .i32 l), (1, .i32 qnw), (2, .i32 qne), (3, .i32 qsw), (4, .i32 qse)]) =
      some (.i32 (Algorithm.cellNodeHash l qnw qne qsw qse)) := by rfl

theorem level4Hash_equiv (qnw qne qsw qse : UInt64) :
    runJvm 70 FlatHashLifeLeanKt_f_Algorithm_level4Hash_prog
      (initJvmState [(0, .i64 qnw), (2, .i64 qne), (4, .i64 qsw), (6, .i64 qse)]) =
      some (.i32 (Algorithm.level4Hash qnw qne qsw qse)) := by rfl

theorem centeredSubnodeLevel3_equiv (w : UInt64) :
    runJvm 90 f_Algorithm_centeredSubnodeLevel3BitsUInt_prog (initJvmState [(0, .i64 w)]) =
      some (.i32 (Algorithm.centeredSubnodeLevel3BitsUInt w)) := by rfl

theorem centeredHorizontalSubnodeLevel3_equiv (w e : UInt64) :
    runJvm 90 f_Algorithm_centeredHorizontalSubnodeLevel3BitsUInt_prog
      (initJvmState [(0, .i64 w), (2, .i64 e)]) =
      some (.i32 (Algorithm.centeredHorizontalSubnodeLevel3BitsUInt w e)) := by rfl

theorem centeredVerticalSubnodeLevel3_equiv (n s : UInt64) :
    runJvm 90 f_Algorithm_centeredVerticalSubnodeLevel3BitsUInt_prog
      (initJvmState [(0, .i64 n), (2, .i64 s)]) =
      some (.i32 (Algorithm.centeredVerticalSubnodeLevel3BitsUInt n s)) := by rfl

theorem centeredSubSubnodeLevel4_equiv (qnw qne qsw qse : UInt64) :
    runJvm 90 f_Algorithm_centeredSubSubnodeLevel4BitsUInt_prog
      (initJvmState [(0, .i64 qnw), (2, .i64 qne), (4, .i64 qsw), (6, .i64 qse)]) =
      some (.i32 (Algorithm.centeredSubSubnodeLevel4BitsUInt qnw qne qsw qse)) := by rfl

theorem centeredSubnodeLevel4_equiv (qnw qne qsw qse : UInt64) :
    runJvm 80 f_Algorithm_centeredSubnodeLevel4_prog
      (initJvmState [(0, .i64 qnw), (2, .i64 qne), (4, .i64 qsw), (6, .i64 qse)]) =
      some (.i64 (Algorithm.centeredSubnodeLevel4 qnw qne qsw qse)) := by
  change some (JvmVal.i64 _) = some (JvmVal.i64 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.centeredSubnodeLevel4]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.centeredSubnodeLevel4_equiv.lrat"

theorem centeredHorizontalSubnodeLevel4_equiv (qnw qne qsw qse : UInt64) :
    runJvm 80 f_Algorithm_centeredHorizontalSubnodeLevel4_prog
      (initJvmState [(0, .i64 qnw), (2, .i64 qne), (4, .i64 qsw), (6, .i64 qse)]) =
      some (.i64 (Algorithm.centeredHorizontalSubnodeLevel4 qnw qne qsw qse)) := by
  change some (JvmVal.i64 _) = some (JvmVal.i64 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.centeredHorizontalSubnodeLevel4, Algorithm.centeredSubnodeLevel4]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.centeredHorizontalSubnodeLevel4_equiv.lrat"

theorem centeredVerticalSubnodeLevel4_equiv (qnw qne qsw qse : UInt64) :
    runJvm 80 f_Algorithm_centeredVerticalSubnodeLevel4_prog
      (initJvmState [(0, .i64 qnw), (2, .i64 qne), (4, .i64 qsw), (6, .i64 qse)]) =
      some (.i64 (Algorithm.centeredVerticalSubnodeLevel4 qnw qne qsw qse)) := by
  change some (JvmVal.i64 _) = some (JvmVal.i64 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.centeredVerticalSubnodeLevel4, Algorithm.centeredSubnodeLevel4]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.centeredVerticalSubnodeLevel4_equiv.lrat"

theorem packLeafFrom4x4s_equiv (q0 q1 q2 q3 : UInt32) :
    runJvm 60 f_Algorithm_packLeafFrom4x4sUInt_prog
      (initJvmState [(0, .i32 q0), (1, .i32 q1), (2, .i32 q2), (3, .i32 q3)]) =
      some (.i64 (Algorithm.packLeafFrom4x4sUInt q0 q1 q2 q3)) := by
  change some (JvmVal.i64 _) = some (JvmVal.i64 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.packLeafFrom4x4sUInt]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.packLeafFrom4x4s_equiv.lrat"

theorem expandOffsetDelta_equiv (lvl : UInt32) (h1 : 1 ≤ lvl) (h2 : lvl ≤ 30) :
    runJvm 20 f_Algorithm_expandOffsetDeltaUInt_prog (initJvmState [(0, .i32 lvl)]) =
      some (.i32 (Algorithm.expandOffsetDeltaUInt lvl).toUInt32) := by
  change some (JvmVal.i32 _) = some (JvmVal.i32 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.expandOffsetDeltaUInt]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.expandOffsetDelta_equiv.lrat"

theorem stepOffsetDelta_equiv (lvl : UInt32) (h1 : 2 ≤ lvl) (h2 : lvl ≤ 30) :
    runJvm 20 f_Algorithm_stepOffsetDeltaUInt_prog (initJvmState [(0, .i32 lvl)]) =
      some (.i32 (Algorithm.stepOffsetDeltaUInt lvl).toUInt32) := by
  change some (JvmVal.i32 _) = some (JvmVal.i32 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.stepOffsetDeltaUInt]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.stepOffsetDelta_equiv.lrat"

theorem leafContains_equiv (leaf : UInt64) (x y : UInt32) :
    runJvm 25 FlatHashLifeLeanKt_f_Algorithm_leafContains_prog (initJvmState [(0, .i64 leaf), (2, .i32 x), (3, .i32 y)]) =
      some (.i32 (if Algorithm.leafContains leaf x y then 1 else 0)) := by
  change some (JvmVal.i32 _) = some (JvmVal.i32 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.leafContains, Algorithm.cellToLeafBitUInt]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.leafContains_equiv.lrat"

theorem leafWithCell_equiv (leaf : UInt64) (x y : UInt32) (isAlive : Bool) :
    runJvm 35 FlatHashLifeLeanKt_f_Algorithm_leafWithCell_prog
      (initJvmState [(0, .i64 leaf), (2, .i32 x), (3, .i32 y), (4, .i32 (if isAlive then 1 else 0))]) =
      some (.i64 (Algorithm.leafWithCell leaf x y isAlive)) := by
  change some (JvmVal.i64 _) = some (JvmVal.i64 _)
  congr 2
  dsimp [setLocal, initJvmState, Jvm.initJvmState, List.foldl,
    Algorithm.leafWithCell, Algorithm.cellToLeafBitUInt]
  bv_check "../lrat/JvmEquiv.Algorithm.JvmVerification.leafWithCell_equiv.lrat"


/-! ### Batch 1: Straight-line methods -/

theorem getNEXT_GEN_4X4_LUT_annotations_equiv :
    runJvmRes 5 getNEXT_GEN_4X4_LUT_annotations_prog (initJvmState []) = some (.unit, initJvmState []) := by rfl

theorem exportComputeNextGen4x4BitwiseUInt_equiv (w : UInt32) :
    runJvm 10 f_Algorithm_exportComputeNextGen4x4BitwiseUInt_prog (initJvmState [(0, .i32 w)]) =
      some (.i32 (Algorithm.computeNextGen4x4BitwiseUInt w)) := by rfl

theorem exportComputeLeafNextGen8x8BranchUInt_equiv (w : UInt64) :
    runJvm 10 f_Algorithm_exportComputeLeafNextGen8x8BranchUInt_prog (initJvmState [(0, .i64 w)]) =
      some (.i32 (Algorithm.computeLeafNextGen8x8BranchUInt w)) := by rfl

theorem flatHashLifeArena_setRemapL4_equiv (arena : Algorithm.FlatHashLifeArena) (idx val : UInt32)
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < arena.remapL4.size) :
    runJvmRes 15 f_Algorithm_FlatHashLifeArena_setRemapL4_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]) =
      some (.unit, { (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]) with
        pc := 10, heap := { arenas := [arena.setRemapL4 idx val] },
        locals := setLocal (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]).locals 3 ((.ext (.arenaU32Ref 0 .remapL4))) }) := by
  let st0 := initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]
  let locs3 := setLocal st0.locals 3 (.ext (.arenaU32Ref 0 .remapL4))
  have h1 : runJvmRes 15 f_Algorithm_FlatHashLifeArena_setRemapL4_prog st0 =
      runJvmRes 6 f_Algorithm_FlatHashLifeArena_setRemapL4_prog
        { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .remapL4)], locals := locs3 } := rfl
  have hstep : Jvm.stepInstr algHooks (.invokestatic "kotlin/UIntArray" "set-VXSXFK8" "([III)V")
      { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .remapL4)], locals := locs3 } =
      Sum.inl (some { st0 with pc := 10, stack := [], locals := locs3, heap := { arenas := [arena.setRemapL4 idx val] } }) := by
    have hraw : Jvm.stepInstr algHooks (.invokestatic "kotlin/UIntArray" "set-VXSXFK8" "([III)V")
        { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .remapL4)], locals := locs3 } =
        (if !idx.toBitVec.slt 0#32 then
          if h : idx.toNat < arena.remapL4.size then
            Sum.inl (some { st0 with pc := 10, stack := [], locals := locs3, heap := { arenas := [{ arena with remapL4 := arena.remapL4.set idx.toNat val h }] } })
          else Sum.inr none
        else Sum.inr none) := rfl
    rw [hraw]; simp [hslt, hlt, Algorithm.FlatHashLifeArena.setRemapL4, Array.set!, Array.setIfInBounds]
  show runJvmRes 15 f_Algorithm_FlatHashLifeArena_setRemapL4_prog st0 = _
  rw [h1, runJvmRes, Jvm.runJvmRes_nonbranch algHooks 5 _ _ _ rfl rfl, hstep]
  rfl

theorem flatHashLifeArena_setRemapCell_equiv (arena : Algorithm.FlatHashLifeArena) (idx val : UInt32)
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < arena.remapCell.size) :
    runJvmRes 15 f_Algorithm_FlatHashLifeArena_setRemapCell_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]) =
      some (.unit, { (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]) with
        pc := 10, heap := { arenas := [arena.setRemapCell idx val] },
        locals := setLocal (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]).locals 3 ((.ext (.arenaU32Ref 0 .remapCell))) }) := by
  let st0 := initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]
  let locs3 := setLocal st0.locals 3 (.ext (.arenaU32Ref 0 .remapCell))
  have h1 : runJvmRes 15 f_Algorithm_FlatHashLifeArena_setRemapCell_prog st0 =
      runJvmRes 6 f_Algorithm_FlatHashLifeArena_setRemapCell_prog
        { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .remapCell)], locals := locs3 } := rfl
  have hstep : Jvm.stepInstr algHooks (.invokestatic "kotlin/UIntArray" "set-VXSXFK8" "([III)V")
      { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .remapCell)], locals := locs3 } =
      Sum.inl (some { st0 with pc := 10, stack := [], locals := locs3, heap := { arenas := [arena.setRemapCell idx val] } }) := by
    have hraw : Jvm.stepInstr algHooks (.invokestatic "kotlin/UIntArray" "set-VXSXFK8" "([III)V")
        { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .remapCell)], locals := locs3 } =
        (if !idx.toBitVec.slt 0#32 then
          if h : idx.toNat < arena.remapCell.size then
            Sum.inl (some { st0 with pc := 10, stack := [], locals := locs3, heap := { arenas := [{ arena with remapCell := arena.remapCell.set idx.toNat val h }] } })
          else Sum.inr none
        else Sum.inr none) := rfl
    rw [hraw]; simp [hslt, hlt, Algorithm.FlatHashLifeArena.setRemapCell, Array.set!, Array.setIfInBounds]
  show runJvmRes 15 f_Algorithm_FlatHashLifeArena_setRemapCell_prog st0 = _
  rw [h1, runJvmRes, Jvm.runJvmRes_nonbranch algHooks 5 _ _ _ rfl rfl, hstep]
  rfl

theorem flatHashLifeArena_setCellStepRes_equiv (arena : Algorithm.FlatHashLifeArena) (idx val : UInt32)
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < arena.cellStepRes.size) :
    runJvmRes 15 f_Algorithm_FlatHashLifeArena_setCellStepRes_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]) =
      some (.unit, { (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]) with
        pc := 10, heap := { arenas := [arena.setCellStepRes idx val] },
        locals := setLocal (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]).locals 3 ((.ext (.arenaU32Ref 0 .cellStepRes))) }) := by
  let st0 := initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i32 val)] [arena]
  let locs3 := setLocal st0.locals 3 (.ext (.arenaU32Ref 0 .cellStepRes))
  have h1 : runJvmRes 15 f_Algorithm_FlatHashLifeArena_setCellStepRes_prog st0 =
      runJvmRes 6 f_Algorithm_FlatHashLifeArena_setCellStepRes_prog
        { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .cellStepRes)], locals := locs3 } := rfl
  have hstep : Jvm.stepInstr algHooks (.invokestatic "kotlin/UIntArray" "set-VXSXFK8" "([III)V")
      { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .cellStepRes)], locals := locs3 } =
      Sum.inl (some { st0 with pc := 10, stack := [], locals := locs3, heap := { arenas := [arena.setCellStepRes idx val] } }) := by
    have hraw : Jvm.stepInstr algHooks (.invokestatic "kotlin/UIntArray" "set-VXSXFK8" "([III)V")
        { st0 with pc := 9, stack := [.i32 val, .i32 idx, .ext (.arenaU32Ref 0 .cellStepRes)], locals := locs3 } =
        (if !idx.toBitVec.slt 0#32 then
          if h : idx.toNat < arena.cellStepRes.size then
            Sum.inl (some { st0 with pc := 10, stack := [], locals := locs3, heap := { arenas := [{ arena with cellStepRes := arena.cellStepRes.set idx.toNat val h }] } })
          else Sum.inr none
        else Sum.inr none) := rfl
    rw [hraw]; simp [hslt, hlt, Algorithm.FlatHashLifeArena.setCellStepRes, Array.set!, Array.setIfInBounds]
  show runJvmRes 15 f_Algorithm_FlatHashLifeArena_setCellStepRes_prog st0 = _
  rw [h1, runJvmRes, Jvm.runJvmRes_nonbranch algHooks 5 _ _ _ rfl rfl, hstep]
  rfl

theorem flatHashLifeArena_setL4StepRes_equiv (arena : Algorithm.FlatHashLifeArena) (idx : UInt32) (val : UInt64)
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt1 : idx.toNat < arena.l4StepRes.size) (hlt2 : idx.toNat < arena.l4HasRes.size) :
    runJvmRes 25 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
      (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i64 val)] [arena]) =
      some (.unit, { (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i64 val)] [arena]) with
        pc := 17, heap := { arenas := [arena.setL4StepRes idx val] },
        locals := setLocal (setLocal (initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i64 val)] [arena]).locals 4 ((.ext (.arenaU64Ref 0 .l4StepRes)))) 5 ((.ext (.arenaU8Ref 0 .l4HasRes))) }) := by
  let st0 := initJvmState [(0, (.ext (.arenaRef 0))), (1, .i32 idx), (2, .i64 val)] [arena]
  let locs4 := setLocal st0.locals 4 (.ext (.arenaU64Ref 0 .l4StepRes))
  let locs5 := setLocal locs4 5 (.ext (.arenaU8Ref 0 .l4HasRes))
  let a1 := { arena with l4StepRes := arena.l4StepRes.set! idx.toNat val }
  have h1 : runJvmRes 25 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog st0 =
      runJvmRes 16 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
        { st0 with pc := 9, stack := [.i64 val, .i32 idx, .ext (.arenaU64Ref 0 .l4StepRes)], locals := locs4 } := rfl
  have hstep1 : Jvm.stepInstr algHooks (.invokestatic "kotlin/ULongArray" "set-k8EXiF4" "([JIJ)V")
      { st0 with pc := 9, stack := [.i64 val, .i32 idx, .ext (.arenaU64Ref 0 .l4StepRes)], locals := locs4 } =
      Sum.inl (some { st0 with pc := 10, stack := [], locals := locs4, heap := { arenas := [a1] } }) := by
    have hraw : Jvm.stepInstr algHooks (.invokestatic "kotlin/ULongArray" "set-k8EXiF4" "([JIJ)V")
        { st0 with pc := 9, stack := [.i64 val, .i32 idx, .ext (.arenaU64Ref 0 .l4StepRes)], locals := locs4 } =
        (if !idx.toBitVec.slt 0#32 then
          if h : idx.toNat < arena.l4StepRes.size then
            Sum.inl (some { st0 with pc := 10, stack := [], locals := locs4, heap := { arenas := [{ arena with l4StepRes := arena.l4StepRes.set idx.toNat val h }] } })
          else Sum.inr none
        else Sum.inr none) := rfl
    rw [hraw]; simp [a1, hslt, hlt1, Array.set!, Array.setIfInBounds]
  have h2 : runJvmRes 15 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
      { st0 with pc := 10, stack := [], locals := locs4, heap := { arenas := [a1] } } =
      runJvmRes 9 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
        { st0 with pc := 16, stack := [.i32 1, .i32 idx, .ext (.arenaU8Ref 0 .l4HasRes)], locals := locs5, heap := { arenas := [a1] } } := rfl
  have hstep2 : Jvm.stepInstr algHooks (.invokestatic "kotlin/UByteArray" "set-VurrAj0" "([BIB)V")
      { st0 with pc := 16, stack := [.i32 1, .i32 idx, .ext (.arenaU8Ref 0 .l4HasRes)], locals := locs5, heap := { arenas := [a1] } } =
      Sum.inl (some { st0 with pc := 17, stack := [], locals := locs5, heap := { arenas := [arena.setL4StepRes idx val] } }) := by
    have hraw : Jvm.stepInstr algHooks (.invokestatic "kotlin/UByteArray" "set-VurrAj0" "([BIB)V")
        { st0 with pc := 16, stack := [.i32 1, .i32 idx, .ext (.arenaU8Ref 0 .l4HasRes)], locals := locs5, heap := { arenas := [a1] } } =
        (if !idx.toBitVec.slt 0#32 then
          if h : idx.toNat < a1.l4HasRes.size then
            Sum.inl (some { st0 with pc := 17, stack := [], locals := locs5, heap := { arenas := [{ a1 with l4HasRes := a1.l4HasRes.set idx.toNat 1 h }] } })
          else Sum.inr none
        else Sum.inr none) := rfl
    have hlt2' : idx.toNat < a1.l4HasRes.size := hlt2
    rw [hraw]; simp [a1, hslt, hlt2', Algorithm.FlatHashLifeArena.setL4StepRes, Array.set!, Array.setIfInBounds]
  show runJvmRes 25 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog st0 = _
  rw [h1]
  rw [show runJvmRes 16 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
        { st0 with pc := 9, stack := [.i64 val, .i32 idx, .ext (.arenaU64Ref 0 .l4StepRes)], locals := locs4 } =
      runJvmRes 15 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
        { st0 with pc := 10, stack := [], locals := locs4, heap := { arenas := [a1] } } by
    rw [runJvmRes, Jvm.runJvmRes_nonbranch algHooks 15 _ _ _ rfl rfl, hstep1]]
  rw [h2]
  rw [show runJvmRes 9 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
        { st0 with pc := 16, stack := [.i32 1, .i32 idx, .ext (.arenaU8Ref 0 .l4HasRes)], locals := locs5, heap := { arenas := [a1] } } =
      runJvmRes 8 f_Algorithm_FlatHashLifeArena_setL4StepRes_prog
        { st0 with pc := 17, stack := [], locals := locs5, heap := { arenas := [arena.setL4StepRes idx val] } } by
    rw [runJvmRes, Jvm.runJvmRes_nonbranch algHooks 8 _ _ _ rfl rfl, hstep2]]
  rfl

theorem flatHashLifeArena_setOverflow_equiv (arena : Algorithm.FlatHashLifeArena) :
    runJvmRes 15 f_Algorithm_FlatHashLifeArena_setOverflow_prog (initJvmState [(0, (.ext (.arenaRef 0)))] [arena]) =
      some (.unit, { (initJvmState [(0, (.ext (.arenaRef 0)))] [arena]) with pc := 6, heap := { arenas := [arena.setOverflow] }}) := by rfl

theorem flatHashLifeArena_clearOverflow_equiv (arena : Algorithm.FlatHashLifeArena) :
    runJvmRes 15 f_Algorithm_FlatHashLifeArena_clearOverflow_prog (initJvmState [(0, (.ext (.arenaRef 0)))] [arena]) =
      some (.unit, { (initJvmState [(0, (.ext (.arenaRef 0)))] [arena]) with pc := 6, heap := { arenas := [arena.clearOverflow] }}) := by rfl

theorem flatHashLifeArena_compactRootFrom_closed0_equiv :
    runJvm 15 f_Algorithm_FlatHashLifeArena_compactRootFrom___closed__0_prog (initJvmState []) =
      some (.pair (.boxedUInt 4294967295) (.boxedUByte 0)) := by rfl

theorem leafChunkKey_equiv (x0 y0 : Int64) (k : UInt32) :
    runJvm 45 f_Algorithm_leafChunkKey_prog
      (initJvmState [(0, .i64 x0.toUInt64), (2, .i64 y0.toUInt64), (4, .i32 k)]) =
      some (.i64 (Algorithm.leafChunkKey x0 y0 k)) := by
  apply runJvm_of_stepListAt f_Algorithm_leafChunkKey_prog f_Algorithm_leafChunkKey_prog 45 _ _ rfl
    (by change f_Algorithm_leafChunkKey_prog.length ≤ 45; decide)
  have heval : stepListAt 0 f_Algorithm_leafChunkKey_prog
      (initJvmState [(0, .i64 x0.toUInt64), (2, .i64 y0.toUInt64), (4, .i32 k)]) =
      some (.i64 (((x0.toUInt64 + (({ toBitVec := BitVec.signExtend 64 (k &&& 7).toBitVec } : UInt64) &&& 4294967295)) + 2147483648) <<< 32 +
        ((y0.toUInt64 + (({ toBitVec := BitVec.signExtend 64 (k >>> 3).toBitVec } : UInt64) &&& 4294967295)) + 2147483648))) := by rfl
  exact heval.trans (by rw [signExtend_and_mask, signExtend_and_mask]; rfl)

theorem cellCursorDone_equiv (fs : List Algorithm.CellFrame) :
    runJvm 10 f_Algorithm_cellCursorDone_prog (initJvmState [(0, (.ext (.cellFrames fs)))]) =
      some (.i32 (if Algorithm.cellCursorDone fs then 1 else 0)) := by rfl

theorem cellsToMacroCell_closed0_equiv :
    runJvm 10 f_Algorithm_cellsToMacroCell___closed__0_prog (initJvmState []) =
      some ((.ext (.mc (Algorithm.emptyAtHeight 1)))) := by rfl

theorem cellsToMacroCell_closed1_equiv :
    runJvm 15 f_Algorithm_cellsToMacroCell___closed__1_prog (initJvmState []) =
      some (.pair (.boxedULong 2147483648) ((.ext (.mc (Algorithm.emptyAtHeight 1))))) := by rfl

theorem cellsToMacroCell_closed2_equiv :
    runJvm 15 f_Algorithm_cellsToMacroCell___closed__2_prog (initJvmState []) =
      some (.pair (.boxedULong 2147483648) (.pair (.boxedULong 2147483648) ((.ext (.mc (Algorithm.emptyAtHeight 1)))))) := by rfl

theorem makeLevel4Node_equiv (nw ne sw se : UInt64) :
    runJvm 25 FlatHashLifeLeanKt_f_Algorithm_makeLevel4Node_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some ((.ext (.mc (Algorithm.makeLevel4Node nw ne sw se)))) := by rfl

theorem makeCellNode_equiv (nw ne sw se : Algorithm.MacroCell) :
    runJvm 60 FlatHashLifeLeanKt_f_Algorithm_makeCellNode_prog
      (initJvmState [(0, (.ext (.mc nw))), (1, (.ext (.mc ne))), (2, (.ext (.mc sw))), (3, (.ext (.mc se)))]) =
      some ((.ext (.mc (Algorithm.makeCellNode nw ne sw se)))) := by rfl

theorem access_level4Hash_equiv (nw ne sw se : UInt64) :
    runJvm 15 access_f_Algorithm_level4Hash_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some (.i32 (Algorithm.level4Hash nw ne sw se)) := by rfl

theorem access_cellNodeHash_equiv (l nw ne sw se : UInt32) :
    runJvm 15 access_f_Algorithm_cellNodeHash_prog
      (initJvmState [(0, .i32 l), (1, .i32 nw), (2, .i32 ne), (3, .i32 sw), (4, .i32 se)]) =
      some (.i32 (Algorithm.cellNodeHash l nw ne sw se)) := by rfl

private theorem runJvmValFast_invokestatic_step {f1 : Nat} {prog : List JvmInstr} {pc : Nat}
    {cls method desc : String} {rest : List JvmInstr} {pc0 : Nat} {stk stk' : List JvmVal}
    {locs : Nat → JvmVal} {jh jh' : Jvm.JvmHeap AlgExt} {hp hp' : AlgHeap}
    (hs : stepInvokeStatic ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs, jh', hp'⟩)) :
    runJvmValFast (f1 + 1) prog pc (.invokestatic cls method desc :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      runJvmValFast f1 prog (pc + 1) rest ⟨pc + 1, stk', locs, jh', hp'⟩ := by
  rw [runJvmValFast_step_nonbranch f1 prog pc (.invokestatic cls method desc) rest _ rfl (by intro ⟨h, _⟩; cases h)]
  change (match stepInvokeStatic ⟨pc, stk, locs, jh, hp⟩ cls method desc with
    | .inl (some st') => if st'.pc = pc + 1 then runJvmValFast f1 prog (pc + 1) rest st'
        else runJvmValFast f1 prog st'.pc (prog.drop st'.pc) st'
    | .inl none => none
    | .inr (some v) => some v
    | .inr none => none) = _
  rw [hs]; simp

private theorem stepStatic_asciiReplicate_life105 (pc : Nat) (n v : UInt32)
    (rest : List JvmVal) (locs : Nat → JvmVal) (jh : Jvm.JvmHeap AlgExt)
    (ar : List Algorithm.FlatHashLifeArena) (u64 : List (Array UInt64))
    (hb : v.toUInt8 < 128) (hn : n.toNat < 2147483648) :
    stepInvokeStatic ⟨pc, .i32 v :: .i32 n :: rest, locs, jh, ⟨ar, u64, []⟩⟩
        "com/alexvanyo/composelife/model/Life105LeanKt"
        "f_Algorithm_AsciiBytes_replicate___redArg-LMfZGw8" "(IB)[B" =
      .inl (some ⟨pc + 1, .ext (.asciiRef 0) :: rest, locs, jh,
        ⟨ar, u64, [Algorithm.AsciiBytes.replicate n v.toUInt8 hb]⟩⟩) := by
  have h : stepInvokeStatic ⟨pc, .i32 v :: .i32 n :: rest, locs, jh, ⟨ar, u64, []⟩⟩
      "com/alexvanyo/composelife/model/Life105LeanKt"
      "f_Algorithm_AsciiBytes_replicate___redArg-LMfZGw8" "(IB)[B" =
      (if h : v.toUInt8 < 128 then
        if n.toNat < 2147483648 then
          .inl (some ⟨pc + 1, .ext (.asciiRef 0) :: rest, locs, jh,
            ⟨ar, u64, [Algorithm.AsciiBytes.replicate n v.toUInt8 h]⟩⟩)
        else .inr none
      else .inr none) := rfl
  rw [h]; simp only [hb, hn, ↓reduceIte, ↓reduceDIte]

private theorem stepStatic_asciiReplicate_rle (pc : Nat) (n v : UInt32)
    (rest : List JvmVal) (locs : Nat → JvmVal) (jh : Jvm.JvmHeap AlgExt)
    (ar : List Algorithm.FlatHashLifeArena) (u64 : List (Array UInt64))
    (hb : v.toUInt8 < 128) (hn : n.toNat < 2147483648) :
    stepInvokeStatic ⟨pc, .i32 v :: .i32 n :: rest, locs, jh, ⟨ar, u64, []⟩⟩
        "com/alexvanyo/composelife/model/RleLeanKt"
        "f_Algorithm_AsciiBytes_replicate___redArg-LMfZGw8" "(IB)[B" =
      .inl (some ⟨pc + 1, .ext (.asciiRef 0) :: rest, locs, jh,
        ⟨ar, u64, [Algorithm.AsciiBytes.replicate n v.toUInt8 hb]⟩⟩) := by
  have h : stepInvokeStatic ⟨pc, .i32 v :: .i32 n :: rest, locs, jh, ⟨ar, u64, []⟩⟩
      "com/alexvanyo/composelife/model/RleLeanKt"
      "f_Algorithm_AsciiBytes_replicate___redArg-LMfZGw8" "(IB)[B" =
      (if h : v.toUInt8 < 128 then
        if n.toNat < 2147483648 then
          .inl (some ⟨pc + 1, .ext (.asciiRef 0) :: rest, locs, jh,
            ⟨ar, u64, [Algorithm.AsciiBytes.replicate n v.toUInt8 h]⟩⟩)
        else .inr none
      else .inr none) := rfl
  rw [h]; simp only [hb, hn, ↓reduceIte, ↓reduceDIte]

private theorem stepStatic_fillGrid_life105 (pc : Nat)
    (minX minY w h alive i limit : UInt32)
    (rest : List JvmVal) (locs : Nat → JvmVal) (jh : Jvm.JvmHeap AlgExt)
    (ar : List Algorithm.FlatHashLifeArena) (cells : Array UInt64) (g : Algorithm.AsciiBytes)
    (ha : alive.toUInt8 < 128) (hlim : (limit.toNat ≤ cells.size && limit.toNat < 2147483648) = true) :
    stepInvokeStatic ⟨pc,
        .ext (.asciiRef 0) :: .i32 limit :: .i32 i :: .i32 alive :: .i32 h :: .i32 w ::
          .i32 minY :: .i32 minX :: .ext (.u64Ref 0) :: rest,
        locs, jh, ⟨ar, [cells], [g]⟩⟩
        "com/alexvanyo/composelife/model/Life105LeanKt"
        "f_Algorithm_fillGrid___redArg-RyWfpmY" "([JIIIIBII[B)V" =
      .inl (some ⟨pc + 1, rest, locs, jh,
        ⟨ar, [cells], [Algorithm.fillGrid cells minX.toInt32 minY.toInt32 w h alive.toUInt8 ha i limit g]⟩⟩) := by
  have hfn : stepInvokeStatic ⟨pc,
        .ext (.asciiRef 0) :: .i32 limit :: .i32 i :: .i32 alive :: .i32 h :: .i32 w ::
          .i32 minY :: .i32 minX :: .ext (.u64Ref 0) :: rest,
        locs, jh, ⟨ar, [cells], [g]⟩⟩
      "com/alexvanyo/composelife/model/Life105LeanKt"
      "f_Algorithm_fillGrid___redArg-RyWfpmY" "([JIIIIBII[B)V" =
      (if ha' : alive.toUInt8 < 128 then
        if limit.toNat ≤ cells.size && limit.toNat < 2147483648 then
          .inl (some ⟨pc + 1, rest, locs, jh,
            ⟨ar, [cells], [Algorithm.fillGrid cells minX.toInt32 minY.toInt32 w h alive.toUInt8 ha' i limit g]⟩⟩)
        else .inr none
      else .inr none) := rfl
  rw [hfn]; simp only [ha, hlim, ↓reduceIte, ↓reduceDIte]

theorem serializeLife105Block_equiv (cells : Array UInt64) (minX minY maxY : Int32)
    (hcells31 : cells.size < 2 ^ 31)
    (hwh31 : (80 * (maxY - minY + 1).toUInt32).toNat < 2 ^ 31) :
    runJvm 70 f_Algorithm_serializeLife105Block_prog
      (initJvmState [(0, (.ext (.u64Ref 0))), (1, .i32 minX.toUInt32), (2, .i32 minY.toUInt32), (3, .i32 maxY.toUInt32)] [] [cells]) =
      some (.strArr (Algorithm.serializeLife105Block cells minX minY maxY)) := by
  have h1 : (80 * (maxY.toUInt32 - minY.toUInt32 + 1)).toNat < 2147483648 := by
    rw [Int32.toUInt32_add, Int32.toUInt32_sub] at hwh31
    exact hwh31
  have h2 : cells.size.toUInt32.toNat = cells.size := by
    simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (cells.size.toUInt32.toNat ≤ cells.size && cells.size.toUInt32.toNat < 2147483648) = true := by
    simp [h2]; omega
  apply runJvm_of_runJvmValFast0 70 _ _ _ rfl
  (conv => lhs; rw [runJvmValFast_stepBlockChunk 20]; arg 1; jvm_whnf_blk)
  rw [afterBlockChunk_cont]
  (conv => lhs; norm_jvm_locals; jvm_whnf_run_args)
  rw [runJvmValFast_invokestatic_step (stepStatic_asciiReplicate_life105 _ _ _ _ _ _ _ _ (by decide) h1)]
  (conv => lhs; rw [runJvmValFast_stepBlockChunk 11]; arg 1; jvm_whnf_blk)
  rw [afterBlockChunk_cont]
  (conv => lhs; norm_jvm_locals; jvm_whnf_run_args)
  rw [runJvmValFast_invokestatic_step (stepStatic_fillGrid_life105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) h3)]
  (conv => lhs; rw [runJvmValFast_stepBlockChunk 30]; arg 1; jvm_whnf_blk)
  rw [afterBlockChunk_done]
  unfold Algorithm.serializeLife105Block
  rw [Int32.toUInt32_add, Int32.toUInt32_sub, Int32.toInt32_toUInt32, Int32.toInt32_toUInt32]
  rfl

theorem serializeLife105_equiv (cells : Array UInt64) :
    runJvm 50 f_Algorithm_serializeLife105_prog
      (initJvmState [(0, (.ext (.u64Ref 0)))] [] [cells]) =
      some (.strArr (Algorithm.serializeLife105 cells)) := by rfl

private theorem runJvmResFast_invokestatic_step' {f1 : Nat} {prog : List JvmInstr} {pc : Nat}
    {cls method desc : String} {rest : List JvmInstr} {pc0 : Nat} {stk stk' : List JvmVal}
    {locs : Nat → JvmVal} {jh jh' : Jvm.JvmHeap AlgExt} {hp hp' : AlgHeap}
    (hs : stepInvokeStatic ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs, jh', hp'⟩)) :
    runJvmResFast (f1 + 1) prog pc (.invokestatic cls method desc :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      runJvmResFast f1 prog (pc + 1) rest ⟨pc + 1, stk', locs, jh', hp'⟩ :=
  Jvm.runJvmResFast_invokestatic_step algHooks hs

private theorem runJvmResFast_invokestatic_generic' {f1 : Nat} {prog : List JvmInstr} {pc : Nat}
    {cls method desc : String} {rest : List JvmInstr} {pc0 : Nat} {stk stk' : List JvmVal}
    {locs : Nat → JvmVal} {jh jh' : Jvm.JvmHeap AlgExt} {hp hp' : AlgHeap}
    (hs : Jvm.stepInvokeStaticGeneric algHooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs, jh', hp'⟩)) :
    runJvmResFast (f1 + 1) prog pc (.invokestatic cls method desc :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      runJvmResFast f1 prog (pc + 1) rest ⟨pc + 1, stk', locs, jh', hp'⟩ :=
  Jvm.runJvmResFast_invokestatic_step algHooks hs

private theorem runJvmResFast_step_of_stepInstr' {f1 : Nat} {prog : List JvmInstr} {pc : Nat}
    {instr : JvmInstr} {rest : List JvmInstr} {st st' : JvmState}
    (hbr : isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hs : Jvm.stepInstr algHooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    runJvmResFast (f1 + 1) prog pc (instr :: rest) st =
      runJvmResFast f1 prog (pc + 1) rest st' :=
  Jvm.runJvmResFast_step_of_stepInstr algHooks hbr hno hs hpc

private theorem stepStatic_ulongArrGetSize_u64
    {pc id : Nat} {rest : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap AlgExt} {ar : List Algorithm.FlatHashLifeArena} {u64 : List (Array UInt64)} {asc : List Algorithm.AsciiBytes}
    {arr : Array UInt64} (hget : u64[id]? = some arr) :
    stepInvokeStatic ⟨pc, (.ext (.u64Ref id)) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩
      "kotlin/ULongArray" "getSize-impl" "([J)I" =
      .inl (some ⟨pc + 1, .i32 arr.size.toUInt32 :: rest, locs, jh, ⟨ar, u64, asc⟩⟩) := by
  have h1 : stepInvokeStatic ⟨pc, (.ext (.u64Ref id)) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩
      "kotlin/ULongArray" "getSize-impl" "([J)I" =
      match u64[id]? with
      | some a => .inl (some ⟨pc + 1, .i32 a.size.toUInt32 :: rest, locs, jh, ⟨ar, u64, asc⟩⟩)
      | none => .inr none := rfl
  rw [h1, hget]

private theorem stepStatic_ulongArrGet_u64
    {pc id : Nat} {idx : UInt32} {rest : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap AlgExt} {ar : List Algorithm.FlatHashLifeArena} {u64 : List (Array UInt64)} {asc : List Algorithm.AsciiBytes}
    {arr : Array UInt64} (hget : u64[id]? = some arr)
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < arr.size) :
    stepInvokeStatic ⟨pc, .i32 idx :: (.ext (.u64Ref id)) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩
      "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" =
      .inl (some ⟨pc + 1, .i64 (arr[idx.toNat]!) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩) := by
  have h1 : stepInvokeStatic ⟨pc, .i32 idx :: (.ext (.u64Ref id)) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩
      "kotlin/ULongArray" "get-s-VKNKU" "([JI)J" =
      match u64[id]? with
      | some a =>
        if !idx.toBitVec.slt 0#32 then
          if h : idx.toNat < a.size then
            .inl (some ⟨pc + 1, .i64 a[idx.toNat] :: rest, locs, jh, ⟨ar, u64, asc⟩⟩)
          else .inr none
        else .inr none
      | none => .inr none := rfl
  rw [h1, hget]; simp [hslt, hlt, getElem!_pos]

private theorem stepStatic_coerceIn
    {pc : Nat} {hi lo v : UInt32} {rest : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap AlgExt} {hp : AlgHeap}
    (hlo : hi.toBitVec.slt lo.toBitVec = false) :
    Jvm.stepInvokeStaticGeneric algHooks ⟨pc, .i32 hi :: .i32 lo :: .i32 v :: rest, locs, jh, hp⟩
      "kotlin/ranges/RangesKt" "coerceIn" "(III)I" =
      .inl (some ⟨pc + 1, .i32 (coerceInI32 v lo hi) :: rest, locs, jh, hp⟩) := by
  have h1 : Jvm.stepInvokeStaticGeneric algHooks ⟨pc, .i32 hi :: .i32 lo :: .i32 v :: rest, locs, jh, hp⟩
      "kotlin/ranges/RangesKt" "coerceIn" "(III)I" =
      if hi.toBitVec.slt lo.toBitVec then .inr none
      else .inl (some ⟨pc + 1, .i32 (coerceInI32 v lo hi) :: rest, locs, jh, hp⟩) := rfl
  rw [h1, hlo]; rfl

private theorem stepStatic_ulongArrCtor
    {pc id : Nat} {rest : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap AlgExt} {hp : AlgHeap} :
    Jvm.stepInvokeStaticGeneric algHooks ⟨pc, .ext (.u64Ref id) :: rest, locs, jh, hp⟩
      "kotlin/ULongArray" "constructor-impl" "([J)[J" =
      .inl (some ⟨pc + 1, .ext (.u64Ref id) :: rest, locs, jh, hp⟩) := rfl

private theorem stepStatic_arraysCopyOfRange_u64
    {pc : Nat} {id : Nat} {s e : UInt32} {rest : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap AlgExt} {ar : List Algorithm.FlatHashLifeArena} {u64 : List (Array UInt64)} {asc : List Algorithm.AsciiBytes}
    {arr : Array UInt64} (hget : u64[id]? = some arr)
    (hs : s < 0x80000000) (he : e < 0x80000000) (hse : s ≤ e) (heb : e.toNat ≤ arr.size) :
    stepInvokeStatic ⟨pc, .i32 e :: .i32 s :: (.ext (.u64Ref id)) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩
      "kotlin/collections/ArraysKt" "copyOfRange" "([JII)[J" =
      .inl (some ⟨pc + 1, (.ext (.u64Ref u64.length)) :: rest, locs, jh, ⟨ar, u64 ++ [arr.extract s.toNat e.toNat], asc⟩⟩) := by
  have h1 : stepInvokeStatic ⟨pc, .i32 e :: .i32 s :: (.ext (.u64Ref id)) :: rest, locs, jh, ⟨ar, u64, asc⟩⟩
      "kotlin/collections/ArraysKt" "copyOfRange" "([JII)[J" =
      match u64[id]? with
      | some a =>
        if s < 0x80000000 && e < 0x80000000 && s ≤ e && e.toNat ≤ a.size then
          .inl (some ⟨pc + 1, (.ext (.u64Ref u64.length)) :: rest, locs, jh, ⟨ar, u64 ++ [a.extract s.toNat e.toNat], asc⟩⟩)
        else .inr none
      | none => .inr none := rfl
  rw [h1, hget]
  dsimp only
  have hcond : (s < 0x80000000 && e < 0x80000000 && s ≤ e && e.toNat ≤ arr.size) = true := by
    simp [hs, he, hse, heb]
  rw [hcond]
  rfl

private theorem u64buf_toArray_of_prog (prog : List JvmInstr)
    (hprog : prog = Life105LeanKt_f_Algorithm_U64Buf_toArray_prog)
    (arr : Array UInt64) (h1 : 1 ≤ arr.size) (h2 : arr.size < 2 ^ 31)
    (h3 : arr[0]!.toUInt32.toNat + 1 ≤ arr.size) :
    runJvmRes 35 prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) =
      some ((.ext (.u64Ref 1)), { (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) with
        pc := 24, stack := [(.ext (.u64Ref 1))], heap := { u64Arrays := [arr, Algorithm.U64Buf.toArray arr] } }) := by
  subst hprog
  have hs : arr.size.toUInt32.toNat = arr.size := Nat.mod_eq_of_lt (by omega)
  have hc1 : coerceInI32 1 0 arr.size.toUInt32 = 1 := by
    apply coerceInI32_of_le <;> simp [hs] <;> omega
  have h01 : (arr[0]!.toUInt32 + 1).toNat = arr[0]!.toUInt32.toNat + 1 := by
    rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  have hc2 : coerceInI32 (arr[0]!.toUInt32 + 1) 1 arr.size.toUInt32 = arr[0]!.toUInt32 + 1 := by
    apply coerceInI32_of_le
    · rw [UInt32.toNat_one, h01]; omega
    · rw [h01, hs]; omega
    · rw [hs]; omega
  have hs0 : arr.size.toUInt32.toBitVec.slt (0 : UInt32).toBitVec = false := by
    rw [Bool.eq_false_iff]; intro h
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
    rw [show arr.size.toUInt32.toBitVec.toNat = arr.size from hs,
      show (0 : UInt32).toBitVec.toNat = 0 from rfl] at h
    split at h <;> split at h <;> omega
  have hs1 : arr.size.toUInt32.toBitVec.slt (1 : UInt32).toBitVec = false := by
    rw [Bool.eq_false_iff]; intro h
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
    rw [show arr.size.toUInt32.toBitVec.toNat = arr.size from hs,
      show (1 : UInt32).toBitVec.toNat = 1 from rfl] at h
    split at h <;> split at h <;> omega
  apply runJvmRes_of_runJvmResFast0 _ _ _ _ rfl
  dsimp only [initJvmState, Jvm.initJvmState, List.foldl, Life105LeanKt_f_Algorithm_U64Buf_toArray_prog]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  simp only [setLocal, ite_true]
  rw [runJvmResFast_invokestatic_step' (stepStatic_ulongArrGetSize_u64 rfl)]
  rw [runJvmResFast_invokestatic_generic' (stepStatic_coerceIn hs0), hc1]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  simp only [setLocal, ite_true]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_invokestatic_step' (stepStatic_ulongArrGet_u64 rfl (by decide) (by simp only [UInt32.toNat_zero]; omega))]
  simp only [UInt32.toNat_zero]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_invokestatic_generic' (Jvm.stepInvokeStatic_uint_ctor algHooks)]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_invokestatic_generic' (Jvm.stepInvokeStatic_uint_ctor algHooks)]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  simp only [setLocal, ite_true]
  rw [runJvmResFast_invokestatic_step' (stepStatic_ulongArrGetSize_u64 rfl)]
  rw [runJvmResFast_invokestatic_generic' (stepStatic_coerceIn hs0), hc1]
  rw [runJvmResFast_step_of_stepInstr' rfl (by simp) (hs := rfl) rfl]
  simp only [setLocal, ite_true]
  rw [runJvmResFast_invokestatic_step' (stepStatic_ulongArrGetSize_u64 rfl)]
  rw [runJvmResFast_invokestatic_generic' (stepStatic_coerceIn hs1), hc2]
  have hs_lt : (1 : UInt32) < 0x80000000 := by decide
  have he_lt : arr[0]!.toUInt32 + 1 < 0x80000000 := by
    change (arr[0]!.toUInt32 + 1).toNat < 2147483648; omega
  have hse : (1 : UInt32) ≤ arr[0]!.toUInt32 + 1 := by
    change (1 : UInt32).toNat ≤ (arr[0]!.toUInt32 + 1).toNat
    simp only [UInt32.toNat_one]; omega
  have heb : (arr[0]!.toUInt32 + 1).toNat ≤ arr.size := by omega
  rw [runJvmResFast_invokestatic_step'
    (stepStatic_arraysCopyOfRange_u64 rfl hs_lt he_lt hse heb)]
  rw [runJvmResFast_invokestatic_generic' stepStatic_ulongArrCtor]
  rw [UInt32.toNat_one]
  rfl

theorem u64Buf_toArray_equiv (arr : Array UInt64) (h1 : 1 ≤ arr.size) (h2 : arr.size < 2 ^ 31)
    (h3 : arr[0]!.toUInt32.toNat + 1 ≤ arr.size) :
    runJvmRes 35 Life105LeanKt_f_Algorithm_U64Buf_toArray_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) =
      some ((.ext (.u64Ref 1)), { (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) with
        pc := 24, stack := [(.ext (.u64Ref 1))], heap := { u64Arrays := [arr, Algorithm.U64Buf.toArray arr] } }) :=
  u64buf_toArray_of_prog Life105LeanKt_f_Algorithm_U64Buf_toArray_prog rfl arr h1 h2 h3

theorem u64Buf_toArray_1_equiv (arr : Array UInt64) (h1 : 1 ≤ arr.size) (h2 : arr.size < 2 ^ 31)
    (h3 : arr[0]!.toUInt32.toNat + 1 ≤ arr.size) :
    runJvmRes 35 Life106LeanKt_f_Algorithm_U64Buf_toArray_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) =
      some ((.ext (.u64Ref 1)), { (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) with
        pc := 24, stack := [(.ext (.u64Ref 1))], heap := { u64Arrays := [arr, Algorithm.U64Buf.toArray arr] } }) :=
  u64buf_toArray_of_prog Life106LeanKt_f_Algorithm_U64Buf_toArray_prog rfl arr h1 h2 h3

theorem u64Buf_toArray_2_equiv (arr : Array UInt64) (h1 : 1 ≤ arr.size) (h2 : arr.size < 2 ^ 31)
    (h3 : arr[0]!.toUInt32.toNat + 1 ≤ arr.size) :
    runJvmRes 35 PlaintextLeanKt_f_Algorithm_U64Buf_toArray_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) =
      some ((.ext (.u64Ref 1)), { (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) with
        pc := 24, stack := [(.ext (.u64Ref 1))], heap := { u64Arrays := [arr, Algorithm.U64Buf.toArray arr] } }) :=
  u64buf_toArray_of_prog PlaintextLeanKt_f_Algorithm_U64Buf_toArray_prog rfl arr h1 h2 h3

theorem u64Buf_toArray_3_equiv (arr : Array UInt64) (h1 : 1 ≤ arr.size) (h2 : arr.size < 2 ^ 31)
    (h3 : arr[0]!.toUInt32.toNat + 1 ≤ arr.size) :
    runJvmRes 35 RleLeanKt_f_Algorithm_U64Buf_toArray_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) =
      some ((.ext (.u64Ref 1)), { (initJvmState [(0, (.ext (.u64Ref 0)))] [] [arr]) with
        pc := 24, stack := [(.ext (.u64Ref 1))], heap := { u64Arrays := [arr, Algorithm.U64Buf.toArray arr] } }) :=
  u64buf_toArray_of_prog RleLeanKt_f_Algorithm_U64Buf_toArray_prog rfl arr h1 h2 h3

theorem noCells_equiv :
    runJvmRes 10 Life105LeanKt_f_Algorithm_noCells_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.noCells] } }) := by rfl

theorem noCells_1_equiv :
    runJvmRes 10 Life106LeanKt_f_Algorithm_noCells_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.noCells] } }) := by rfl

theorem noCells_2_equiv :
    runJvmRes 10 RleLeanKt_f_Algorithm_noCells_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.noCells] } }) := by rfl

theorem u64Buf_empty_equiv :
    runJvmRes 10 Life105LeanKt_f_Algorithm_U64Buf_empty_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.U64Buf.empty] } }) := by rfl

theorem u64Buf_empty_1_equiv :
    runJvmRes 10 Life106LeanKt_f_Algorithm_U64Buf_empty_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.U64Buf.empty] } }) := by rfl

theorem u64Buf_empty_2_equiv :
    runJvmRes 10 MacroCellLeanKt_f_Algorithm_U64Buf_empty_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.U64Buf.empty] } }) := by rfl

theorem u64Buf_empty_3_equiv :
    runJvmRes 10 PlaintextLeanKt_f_Algorithm_U64Buf_empty_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.U64Buf.empty] } }) := by rfl

theorem u64Buf_empty_4_equiv :
    runJvmRes 10 RleLeanKt_f_Algorithm_U64Buf_empty_prog (initJvmState []) =
      some ((.ext (.u64Ref 0)), { (initJvmState []) with pc := 2, stack := [(.ext (.u64Ref 0))], heap := { u64Arrays := [Algorithm.U64Buf.empty] } }) := by rfl

theorem uint32ToInt32_equiv (x : UInt32) :
    runJvm 10 Life105LeanKt_f_Algorithm_uint32ToInt32_prog (initJvmState [(0, .i32 x)]) =
      some (.i32 (Algorithm.uint32ToInt32 x).toUInt32) := by rfl

theorem uint32ToInt32_1_equiv (x : UInt32) :
    runJvm 10 Life106LeanKt_f_Algorithm_uint32ToInt32_prog (initJvmState [(0, .i32 x)]) =
      some (.i32 (Algorithm.uint32ToInt32 x).toUInt32) := by rfl

theorem uint32ToInt32_2_equiv (x : UInt32) :
    runJvm 10 RleLeanKt_f_Algorithm_uint32ToInt32_prog (initJvmState [(0, .i32 x)]) =
      some (.i32 (Algorithm.uint32ToInt32 x).toUInt32) := by rfl

theorem serializeLife106_equiv (cells : Array UInt64) :
    runJvm 40 f_Algorithm_serializeLife106_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [cells]) =
      some (.strArr (Algorithm.serializeLife106 cells)) := by rfl

theorem cellToLeafBit_1_equiv (x y : UInt32) :
    runJvm 60 MacroCellLeanKt_f_Algorithm_cellToLeafBitUInt_prog (initJvmState [(0, .i32 x), (1, .i32 y)]) =
      some (.i32 (Algorithm.cellToLeafBitUInt x y)) := by
  exact cellToLeafBit_equiv x y

theorem cellNodeHash_1_equiv (l qnw qne qsw qse : UInt32) :
    runJvm 70 MacroCellLeanKt_f_Algorithm_cellNodeHash_prog
      (initJvmState [(0, .i32 l), (1, .i32 qnw), (2, .i32 qne), (3, .i32 qsw), (4, .i32 qse)]) =
      some (.i32 (Algorithm.cellNodeHash l qnw qne qsw qse)) := by
  exact cellNodeHash_equiv l qnw qne qsw qse

theorem level4Hash_1_equiv (nw ne sw se : UInt64) :
    runJvm 75 MacroCellLeanKt_f_Algorithm_level4Hash_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some (.i32 (Algorithm.level4Hash nw ne sw se)) := by
  exact level4Hash_equiv nw ne sw se

theorem macroCell_level_equiv (m : Algorithm.MacroCell) :
    runJvm 15 f_Algorithm_MacroCell_level_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some (.i32 m.level) := by rfl

theorem macroCell_cellHashCode_equiv (m : Algorithm.MacroCell) :
    runJvm 15 f_Algorithm_MacroCell_cellHashCode_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some (.i32 m.cellHashCode) := by rfl

theorem makeLevel4Node_1_equiv (nw ne sw se : UInt64) :
    runJvm 25 MacroCellLeanKt_f_Algorithm_makeLevel4Node_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some ((.ext (.mc (Algorithm.makeLevel4Node nw ne sw se)))) := by rfl

theorem makeCellNode_1_equiv (nw ne sw se : Algorithm.MacroCell) :
    runJvm 70 MacroCellLeanKt_f_Algorithm_makeCellNode_prog
      (initJvmState [(0, (.ext (.mc nw))), (1, (.ext (.mc ne))), (2, (.ext (.mc sw))), (3, (.ext (.mc se)))]) =
      some ((.ext (.mc (Algorithm.makeCellNode nw ne sw se)))) := by rfl

theorem macroCell_size_equiv (m : Algorithm.MacroCell) :
    runJvm 15 f_Algorithm_MacroCell_size_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some (.i64 m.size) := by rfl

theorem macroCell_hashCode_equiv (m : Algorithm.MacroCell) :
    runJvm 15 f_Algorithm_MacroCell_hashCode_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some (.i32 m.cellHashCode) := by rfl

theorem emptyLevel4_closed0_equiv :
    runJvm 15 f_Algorithm_emptyLevel4___closed__0_prog (initJvmState []) =
      some ((.ext (.mc Algorithm.emptyLevel4))) := by rfl

theorem emptyLevel4_equiv :
    runJvm 15 f_Algorithm_emptyLevel4_prog (initJvmState []) =
      some ((.ext (.mc Algorithm.emptyLevel4))) := by rfl

theorem centeredSubSubnodeFast_equiv (m : Algorithm.MacroCell) :
    runJvm 15 f_Algorithm_centeredSubSubnode_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some ((.ext (.mc (Algorithm.centeredSubSubnodeFast m)))) := by rfl

theorem centeredSubSubnode_equiv (m : Algorithm.MacroCell) (d : Nat) (hm : Algorithm.WFd m d) (h5 : 5 ≤ d) :
    runJvm 15 f_Algorithm_centeredSubSubnode_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some ((.ext (.mc (Algorithm.centeredSubSubnode m)))) := by
  rw [centeredSubSubnodeFast_equiv m, Algorithm.centeredSubSubnodeFast_eq_centeredSubSubnode_Impl hm h5]

theorem centeredSubSubnodeSizeFast_equiv (m : Algorithm.MacroCell) :
    runJvm 15 f_Algorithm_centeredSubSubnodeSize_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some (.i64 (Algorithm.centeredSubSubnodeSizeFast m)) := by rfl

theorem centeredSubSubnodeSize_equiv (m : Algorithm.MacroCell) (d : Nat) (hm : Algorithm.WFd m d) (h5 : 5 ≤ d) :
    runJvm 15 f_Algorithm_centeredSubSubnodeSize_prog (initJvmState [(0, (.ext (.mc m)))]) =
      some (.i64 (Algorithm.centeredSubSubnodeSize m)) := by
  rw [centeredSubSubnodeSizeFast_equiv m, Algorithm.centeredSubSubnodeSizeFast_eq_centeredSubSubnodeSize_Impl hm h5]

theorem stepHashLifeStateWith_equiv (st : Algorithm.HashLifeStepState) (f : Algorithm.MacroCell → Algorithm.MacroCell) :
    runJvm 50 f_Algorithm_stepHashLifeStateWith_prog
      (initJvmState [(0, (.ext (.hlState st))), (1, (.ext (.fnMcToMc f)))]) =
      some ((.ext (.hlState (Algorithm.stepHashLifeStateWith st f)))) := by rfl

theorem computeGenerationStep_equiv (step : UInt32) (st : Algorithm.HashLifeStepState)
    (computedGenerations : UInt64) (macroKeep leafKeep : UInt32)
    (stepOneGen : Algorithm.HashLifeStepState → Algorithm.HashLifeStepState) :
    runJvm 45 f_Algorithm_computeGenerationStep_prog
      (initJvmState [(0, .i32 step), (1, (.ext (.hlState st))), (2, .i64 computedGenerations),
        (4, .i32 macroKeep), (5, .i32 leafKeep), (6, (.ext (.fnHlToHl stepOneGen)))]) =
      some ((.ext (.stepBatch (Algorithm.computeGenerationStep step st computedGenerations macroKeep leafKeep stepOneGen)))) := by
  change some (JvmVal.ext (AlgExt.stepBatch _)) = some (JvmVal.ext (AlgExt.stepBatch _))
  congr 4
  rw [signExtend_and_mask]

theorem computeLevel4NextGen16x16UInt_equiv (nw ne sw se : UInt64) :
    runJvm 15 f_Algorithm_computeLevel4NextGen16x16UInt_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some (.i64 (Algorithm.computeLevel4NextGen16x16UInt nw ne sw se)) := by rfl

theorem findLastLeafX_closed0_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__0_prog (initJvmState []) = some (.boxedUInt 0) := by rfl
theorem findLastLeafX_closed1_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__1_prog (initJvmState []) = some (.boxedUInt 1) := by rfl
theorem findLastLeafX_closed2_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__2_prog (initJvmState []) = some (.boxedUInt 2) := by rfl
theorem findLastLeafX_closed3_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__3_prog (initJvmState []) = some (.boxedUInt 3) := by rfl
theorem findLastLeafX_closed4_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__4_prog (initJvmState []) = some (.boxedUInt 4) := by rfl
theorem findLastLeafX_closed5_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__5_prog (initJvmState []) = some (.boxedUInt 5) := by rfl
theorem findLastLeafX_closed6_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__6_prog (initJvmState []) = some (.boxedUInt 6) := by rfl
theorem findLastLeafX_closed7_equiv :
    runJvm 10 f_Algorithm_findLastLeafX___closed__7_prog (initJvmState []) = some (.boxedUInt 7) := by rfl

theorem macrocellHeader_equiv :
    runJvm 10 f_Algorithm_macrocellHeader_prog (initJvmState []) = some (.str Algorithm.macrocellHeader) := by rfl

theorem emptyMacroCellUInt32_equiv (level : UInt32) :
    runJvm 20 f_Algorithm_emptyMacroCellUInt32_prog (initJvmState [(0, .i32 level)]) =
      some ((.ext (.mc (Algorithm.emptyMacroCellUInt32 level)))) := by rfl

theorem macrocellLeafChild_closed0_equiv :
    runJvm 10 f_Algorithm_macrocellLeafChild___closed__0_prog (initJvmState []) = some (.boxedULong 0) := by rfl

theorem serializePlaintextCells_equiv (cells : Array UInt64) :
    runJvm 45 f_Algorithm_serializePlaintextCells_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [cells]) =
      some (.strArr (Algorithm.serializePlaintextCells cells)) := by rfl

theorem asciiStringLossy_equiv (bytes : ByteArray) (s e : UInt32) (hlen31 : (e - s).toNat < 2 ^ 31) :
    runJvm 35 f_Algorithm_asciiStringLossy_prog
      (initJvmState [(0, (.ext (.byteArr bytes))), (1, .i32 s), (2, .i32 e)]) =
      some (.str (Algorithm.asciiStringLossy bytes s e)) := by
  have h1 : (e - s).toNat < 2147483648 := hlen31
  apply runJvm_of_runJvmValFast0 35 _ _ _ rfl
  (conv => lhs; rw [runJvmValFast_stepBlockChunk 10]; arg 1; jvm_whnf_blk)
  rw [afterBlockChunk_cont]
  (conv => lhs; norm_jvm_locals; jvm_whnf_run_args)
  rw [runJvmValFast_invokestatic_step (stepStatic_asciiReplicate_rle _ _ _ _ _ _ _ _ (by decide) h1)]
  (conv => lhs; rw [runJvmValFast_stepBlockChunk 20]; arg 1; jvm_whnf_blk)
  rw [afterBlockChunk_done]
  rfl

theorem expandRuns_closed0_equiv :
    runJvm 15 f_Algorithm_expandRuns___closed__0_prog (initJvmState []) =
      some (.pair (.boxedUInt 0) (.boxedUInt 0)) := by rfl

theorem parseRLEData_closed0_equiv :
    runJvm 15 f_Algorithm_parseRLEData___closed__0_prog (initJvmState []) =
      some (.pair (.boxedUInt 0) (.boxedUInt 1)) := by rfl

theorem parseRLEComments_closed1_equiv :
    runJvm 15 f_Algorithm_parseRLEComments___closed__1_prog (initJvmState []) =
      some ((.ext (.rleStatus (.invalidHeader "none")))) := by rfl

theorem wrapRLEItems_closed0_equiv :
    runJvm 15 f_Algorithm_wrapRLEItems___closed__0_prog (initJvmState []) =
      some (.pair (.boxedUByte 0) (.boxedUInt 0)) := by rfl

theorem serializeRLE_closed0_equiv :
    runJvm 15 f_Algorithm_serializeRLE___closed__0_prog (initJvmState []) =
      some (.pair (.boxedUByte 33) (.boxedUInt 1)) := by rfl

theorem serializeRLECells_equiv (cells : Array UInt64) :
    runJvm 45 f_Algorithm_serializeRLECells_prog (initJvmState [(0, (.ext (.u64Ref 0)))] [] [cells]) =
      some (.strArr (Algorithm.serializeRLECells cells)) := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem computeLevel4NextGen16x16WithUInt_spec0_equiv (nw ne sw se : UInt64) :
    runJvm 800 FlatHashLifeLeanKt_f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_computeLevel4NextGen16x16UInt_spec__0_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some (.i64 (Algorithm.computeLevel4NextGen16x16UInt nw ne sw se)) := by
  apply runJvm_of_stepListAtClean _ FlatHashLifeLeanKt_f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_computeLevel4NextGen16x16UInt_spec__0_prog _ _ _ rfl (by decide)
  change stepListAtClean 0 FlatHashLifeLeanKt_f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_computeLevel4NextGen16x16UInt_spec__0_prog
    (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
    some (.i64 (Algorithm.computeLevel4NextGen16x16UInt nw ne sw se))
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem computeLevel4NextGen16x16WithUInt_spec0_1_equiv (nw ne sw se : UInt64) :
    runJvm 800 MacroCellLeanKt_f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_computeLevel4NextGen16x16UInt_spec__0_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
      some (.i64 (Algorithm.computeLevel4NextGen16x16UInt nw ne sw se)) := by
  apply runJvm_of_stepListAtClean _ MacroCellLeanKt_f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_computeLevel4NextGen16x16UInt_spec__0_prog _ _ _ rfl (by decide)
  change stepListAtClean 0 MacroCellLeanKt_f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_computeLevel4NextGen16x16UInt_spec__0_prog
    (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se)]) =
    some (.i64 (Algorithm.computeLevel4NextGen16x16UInt nw ne sw se))
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem computeLevel4NextGen16x16WithUInt_equiv (nw ne sw se : UInt64) (fn : UInt64 → UInt32) :
    runJvm 800 f_Algorithm_computeLevel4NextGen16x16WithUInt_prog
      (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se), (8, (.ext (.fnU64ToU32 fn)))]) =
      some (.i64 (Algorithm.computeLevel4NextGen16x16WithUInt nw ne sw se fn)) := by
  apply runJvm_of_stepListAtClean _ f_Algorithm_computeLevel4NextGen16x16WithUInt_prog _ _ _ rfl (by decide)
  change stepListAtClean 0 f_Algorithm_computeLevel4NextGen16x16WithUInt_prog
    (initJvmState [(0, .i64 nw), (2, .i64 ne), (4, .i64 sw), (6, .i64 se), (8, (.ext (.fnU64ToU32 fn)))]) =
    some (.i64 (Algorithm.computeLevel4NextGen16x16WithUInt nw ne sw se fn))
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem stepLevel4NodeWith_spec0_equiv (nw ne sw se : UInt64) (fn : UInt64 → UInt32) :
    runJvm 800 f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_stepLevel4NodeWith_spec__0_prog
      (initJvmState [(0, (.ext (.fnU64ToU32 fn))), (1, .i64 nw), (3, .i64 ne), (5, .i64 sw), (7, .i64 se)]) =
      some (.i64 (Algorithm.computeLevel4NextGen16x16WithUInt nw ne sw se fn)) := by
  apply runJvm_of_stepListAtClean _ f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_stepLevel4NodeWith_spec__0_prog _ _ _ rfl (by decide)
  change stepListAtClean 0 f_Algorithm_computeLevel4NextGen16x16WithUInt___at___00Algorithm_stepLevel4NodeWith_spec__0_prog
    (initJvmState [(0, (.ext (.fnU64ToU32 fn))), (1, .i64 nw), (3, .i64 ne), (5, .i64 sw), (7, .i64 se)]) =
    some (.i64 (Algorithm.computeLevel4NextGen16x16WithUInt nw ne sw se fn))
  rfl


end Algorithm.JvmVerification
