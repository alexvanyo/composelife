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

import proofs.KotlinJvmEquiv.FlatHashLifeIterators

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 12000

-- ============================================================================
-- Inductive Multi-Frame & Node→L4→Leaf Proofs for emitsAnyCellPastX / PastY
-- ============================================================================

/-- Cursor stack frame in an inductive `emitsAnyCellPastX` / `emitsAnyCellPastY` multi-frame stack. -/
inductive FBPastFrame where
  | leaf (bits x0 y0 : UInt64)
  | emptyNode (id : UInt32) (x0 y0 : UInt64)

/-- Linked-list cursor stack invariant on an arbitrary JVM heap `jh`. -/
inductive FBPastStackOk (jh : Jvm.JvmHeap FlatBridgeExt) : Nat → List FBPastFrame → Prop where
  | done {addr : Nat} :
      jh.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 0]) →
      FBPastStackOk jh addr []
  | leaf {addr tailAddr : Nat} {bits x0 y0 : UInt64} {rest : List FBPastFrame} :
      jh.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .ext (FlatBridgeExt.leafFrame bits x0 y0), .heapRef tailAddr]) →
      FBPastStackOk jh tailAddr rest →
      FBPastStackOk jh addr (.leaf bits x0 y0 :: rest)
  | emptyNode {addr nodeAddr tailAddr : Nat} {id : UInt32} {x0 y0 : UInt64} {rest : List FBPastFrame} :
      jh.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef nodeAddr, .heapRef tailAddr]) →
      jh.get? nodeAddr = some (.instance cellFrameNodeCls [("id", .i32 id), ("x0", .i64 x0), ("y0", .i64 y0), ("fuel", .i32 0)]) →
      FBPastStackOk jh tailAddr rest →
      FBPastStackOk jh addr (.emptyNode id x0 y0 :: rest)

/-- Pure specification of `emitsAnyCellPastX` / `emitsAnyCellPastY` over an arbitrary multi-frame stack. -/
def emitsPastFramesSpec (minX minY : UInt64)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    List FBPastFrame → Bool
  | [] => false
  | .leaf bits x0 y0 :: rest =>
    if maskFn bits x0 y0 minX minY 9223372036854775807 9223372036854775807 0 != 0 then true
    else emitsPastFramesSpec minX minY maskFn rest
  | .emptyNode _ _ _ :: rest =>
    emitsPastFramesSpec minX minY maskFn rest

private theorem fb_step_aconstNull {pc : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks .aconstNull ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .null :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_lconst {pc : Nat} {c : UInt64} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.lconst c) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i64 c :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_lcmp {pc : Nat} {a b : UInt64} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks .lcmp ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 (fbLcmp a b) :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_istore {pc slot : Nat} {v : UInt32} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.istore slot) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, Jvm.setLocal locs slot (.i32 v), jh, hp⟩) := rfl

private theorem fb_step_lstore {pc slot : Nat} {v : UInt64} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.lstore slot) ⟨pc, .i64 v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, Jvm.setLocal locs slot (.i64 v), jh, hp⟩) := rfl

private theorem fb_step_dup {pc : Nat} {v : FBVal} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} (hcat : v.isCat2 = false) :
    Jvm.stepInstr fbHooks .dup ⟨pc, v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: v :: stk, locs, jh, hp⟩) := by
  change (if v.isCat2 then Sum.inr none else Sum.inl (some ({ pc := pc + 1, stack := v :: v :: stk, locals := locs, jvmHeap := jh, heap := hp } : FBState))) = _
  rw [hcat]; rfl

private theorem fb_step_ldcStr {pc : Nat} {s : String} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.ldcStr s) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .str s :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_checkNotNull_ref {pc addr : Nat} {msg : String} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, .str msg :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := rfl

private theorem fb_step_checkNotNull_boxedInt {pc : Nat} {v : UInt32} {msg : String} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, .str msg :: .boxedInt v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := rfl

private theorem fb_step_checkNotNull_leaf {pc : Nat} {bits x0 y0 : UInt64} {msg : String} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, .str msg :: .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := rfl

private theorem fb_step_checkcast_boxedInt {pc : Nat} {v : UInt32} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.checkcast "java/lang/Integer") ⟨pc, .boxedInt v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .boxedInt v :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_intValue_boxedInt {pc : Nat} {v : UInt32} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.invokevirtual "java/lang/Integer" "intValue" "()I") ⟨pc, .boxedInt v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 v :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_pop_unit {pc : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks .pop ⟨pc, .unit :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := rfl

private theorem fb_step_pop2_i64 {pc : Nat} {v : UInt64} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks .pop2 ⟨pc, .i64 v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := rfl

private theorem fb_step_nop {pc : Nat} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks .nop ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := rfl

private theorem fb_step_checkcast_objArr {pc addr : Nat} {elems : Array FBVal} {stk : List FBVal}
    {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr fbHooks (.checkcast "[Ljava/lang/Object;") ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef addr :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr; dsimp only
  unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf; dsimp only
  rw [hget]; rfl

private theorem fb_step_aaload_arr {pc addr : Nat} {idx : UInt32} {elems : Array FBVal} {stk : List FBVal}
    {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems))
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < elems.size) :
    Jvm.stepInstr fbHooks .aaload ⟨pc, .i32 idx :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, elems[idx.toNat]'hlt :: stk, locs, jh, hp⟩) :=
  Jvm.stepInstr_aaload fbHooks hget hslt hlt

private theorem fb_step_cellCursorDone_arr {pc addr : Nat} {tag : UInt32} {elems : Array FBVal}
    {stk : List FBVal} {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems))
    (h0 : elems[0]? = some (.boxedInt tag)) :
    Jvm.stepInstr fbHooks
      (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z")
      ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 (if tag == 0 then 1 else 0) :: stk, locs, jh, hp⟩) := by
  change fbHooks.stepInvokeStatic ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩
    "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z" = _
  unfold fbHooks
  exact mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef addr]) (rest := stk) rfl
    (by
      have hobj : jh.objects[addr]? = some (.objArray "java/lang/Object" elems) := hget
      change (match jh.objects[addr]? with
        | some (.objArray _ es) =>
          match (es[0]? : Option FBVal) with
          | some (.boxedInt t) => some (some (Jvm.JvmVal.i32 (if t == 0 then 1 else 0)), jh, hp)
          | some (.ext (.boxedInt t)) => some (some (Jvm.JvmVal.i32 (if t == 0 then 1 else 0)), jh, hp)
          | _ => none
        | _ => none) = _
      rw [hobj]; dsimp only; rw [h0])

private theorem fb_step_checkcast_cellFrame_node {pc addr : Nat} {fs : List (String × FBVal)}
    {stk : List FBVal} {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.instance cellFrameNodeCls fs)) :
    Jvm.stepInstr fbHooks (.checkcast cellFrameCls) ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef addr :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr; dsimp only
  unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf; dsimp only
  rw [hget]; rfl

private theorem fb_step_checkcast_node {pc addr : Nat} {fs : List (String × FBVal)}
    {stk : List FBVal} {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.instance cellFrameNodeCls fs)) :
    Jvm.stepInstr fbHooks (.checkcast cellFrameNodeCls) ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef addr :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr; dsimp only
  unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf; dsimp only
  rw [hget]; rfl

private theorem fb_step_instanceof_node {pc addr : Nat} {fs : List (String × FBVal)}
    {stk : List FBVal} {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.instance cellFrameNodeCls fs)) :
    Jvm.stepInstr fbHooks (.instanceof cellFrameNodeCls) ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, hp⟩) := by
  change (match Jvm.evalInstanceOf? fbHooks jh cellFrameNodeCls (.heapRef addr) with
    | some res => Sum.inl (some ({ pc := pc + 1, stack := .i32 (if res then 1 else 0) :: stk, locals := locs, jvmHeap := jh, heap := hp } : FBState))
    | none => Sum.inr none) = _
  unfold Jvm.evalInstanceOf?; dsimp only; rw [hget]; rfl

private theorem fb_step_node_getter {pc addr : Nat} {id fuel : UInt32} {x0 y0 : UInt64}
    {stk : List FBVal} {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hget : jh.get? addr = some (.instance cellFrameNodeCls
      [("id", .i32 id), ("x0", .i64 x0), ("y0", .i64 y0), ("fuel", .i32 fuel)])) :
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameNodeCls "getId-pVg5ArA" "()I")
        ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
        Sum.inl (some ⟨pc + 1, .i32 id :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameNodeCls "getX0" "()J")
        ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
        Sum.inl (some ⟨pc + 1, .i64 x0 :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameNodeCls "getY0" "()J")
        ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
        Sum.inl (some ⟨pc + 1, .i64 y0 :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameNodeCls "getFuel-pVg5ArA" "()I")
        ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
        Sum.inl (some ⟨pc + 1, .i32 fuel :: stk, locs, jh, hp⟩) := by
  have his : isInstanceOfCls jh cellFrameNodeCls addr = true := by
    unfold isInstanceOfCls; rw [hget]; rfl
  have hid : fbGetField? jh addr "id" = some (.i32 id) := by unfold fbGetField?; rw [hget]; rfl
  have hx0 : fbGetField? jh addr "x0" = some (.i64 x0) := by unfold fbGetField?; rw [hget]; rfl
  have hy0 : fbGetField? jh addr "y0" = some (.i64 y0) := by unfold fbGetField?; rw [hget]; rfl
  have hfl : fbGetField? jh addr "fuel" = some (.i32 fuel) := by unfold fbGetField?; rw [hget]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ cellFrameNodeCls "getId-pVg5ArA" "()I" = _
    unfold fbHooks; exact mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef addr]) (rest := stk) rfl
      (by change (if isInstanceOfCls jh cellFrameNodeCls addr then (fbGetField? jh addr "id").map (fun v => (some v, jh, hp)) else none) = _; rw [his, hid]; rfl)
  · change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ cellFrameNodeCls "getX0" "()J" = _
    unfold fbHooks; exact mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef addr]) (rest := stk) rfl
      (by change (if isInstanceOfCls jh cellFrameNodeCls addr then (fbGetField? jh addr "x0").map (fun v => (some v, jh, hp)) else none) = _; rw [his, hx0]; rfl)
  · change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ cellFrameNodeCls "getY0" "()J" = _
    unfold fbHooks; exact mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef addr]) (rest := stk) rfl
      (by change (if isInstanceOfCls jh cellFrameNodeCls addr then (fbGetField? jh addr "y0").map (fun v => (some v, jh, hp)) else none) = _; rw [his, hy0]; rfl)
  · change fbHooks.stepInvokeVirtual ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ cellFrameNodeCls "getFuel-pVg5ArA" "()I" = _
    unfold fbHooks; exact mkSimpleHooks_stepInvokeVirtual_some (args := [.heapRef addr]) (rest := stk) rfl
      (by change (if isInstanceOfCls jh cellFrameNodeCls addr then (fbGetField? jh addr "fuel").map (fun v => (some v, jh, hp)) else none) = _; rw [his, hfl]; rfl)

private theorem fb_step_leaf_ext_ops {pc : Nat} {bits x0 y0 : UInt64} {stk : List FBVal}
    {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.instanceof cellFrameNodeCls) ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.instanceof cellFrameL4Cls) ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.instanceof cellFrameLeafCls) ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.checkcast cellFrameCls) ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.checkcast cellFrameLeafCls) ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameLeafCls "getBits-s-VKNKU" "()J")
      ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i64 bits :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameLeafCls "getX0" "()J")
      ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i64 x0 :: stk, locs, jh, hp⟩) ∧
    Jvm.stepInstr fbHooks (.invokevirtual cellFrameLeafCls "getY0" "()J")
      ⟨pc, .ext (FlatBridgeExt.leafFrame bits x0 y0) :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i64 y0 :: stk, locs, jh, hp⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fb_step_leafRowMask {pc : Nat} {bits x0 y0 minX minY maxX maxY : UInt64} {flags : UInt32}
    {stk : List FBVal} {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks
      (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_leafRowMask-kBM7J_4" "(JJJJJJJI)J")
      ⟨pc, .i32 flags :: .i64 maxY :: .i64 maxX :: .i64 minY :: .i64 minX :: .i64 y0 :: .i64 x0 :: .i64 bits :: stk, locs, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .i64 (hp.leafRowMaskFn bits x0 y0 minX minY maxX maxY flags) :: stk, locs, jh, hp⟩) := rfl

private theorem fb_step_unit_instance {pc : Nat} {stk : List FBVal}
    {locs : Nat → FBVal} {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hstat : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    Jvm.stepInstr fbHooks (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;") ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .unit :: stk, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr; dsimp only; rw [hstat]; rfl

private theorem fb_lcmp_zero_zero : fbLcmp 0 0 = 0 := rfl

private theorem fb_emitsPast_exit_844 (prog : List Jvm.JvmInstr)
    (hd844 : prog.drop 844 =
      .lload 72 :: .lconst 0 :: .lcmp :: .ifeq 850 :: .iconst 1 :: .goto 851 :: .iconst 0 :: .ireturn :: [])
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap)
    (f : Nat) (m : UInt64) (locs : Nat → FBVal) (hl72 : locs 72 = .i64 m) :
    Jvm.runJvmValFast fbHooks (f + 7) prog 844 (prog.drop 844) ⟨844, [], locs, jh, hp⟩ =
      some (.i32 (if m != 0 then 1 else 0)) := by
  rw [hd844]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload hl72)]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lcmp]
  rw [show f + 4 = (f + 3) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32]
  by_cases hm : m = 0
  · subst hm
    have hdrop850 : prog.drop 850 = [.iconst 0, .ireturn] := by
      have := congrArg (List.drop 6) hd844; simpa [List.drop_drop] using this
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hdrop850]
    rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
    rw [show f + 2 = (f + 1) + 1 by omega, Jvm.runJvmValFast_step_nonbranch fbHooks (hbr := rfl) (hno := by simp)]
    rfl
  · have hcmp := fbLcmp_zero_ne_zero hm
    have hdrop851 : prog.drop 851 = [.ireturn] := by
      have := congrArg (List.drop 7) hd844; simpa [List.drop_drop] using this
    simp only [beq_false_of_ne hcmp, bne_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte]
    rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
    rw [show f + 2 = (f + 1) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
    simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, hdrop851]
    rw [Jvm.runJvmValFast_step_nonbranch fbHooks (hbr := rfl) (hno := by simp)]
    rfl

private theorem fb_emitsPast_step_8_51 (prog : List Jvm.JvmInstr)
    (hd8 : prog.drop 8 =
      .lload 72 :: .lconst 0 :: .lcmp :: .ifne 844 :: .aload 2 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z" ::
      .ifne 844 :: .aload 0 :: .astore 3 :: .aload 2 :: .astore 4 :: .iconst 0 :: .istore 5 ::
      .aload 4 :: .ldcStr "null cannot be cast to non-null type kotlin.Array<*>" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 0 :: .aaload :: .dup ::
      .ldcStr "null cannot be cast to non-null type kotlin.Int" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .checkcast "java/lang/Integer" :: .invokevirtual "java/lang/Integer" "intValue" "()I" ::
      .tableswitch 0 [34, 51] 836 :: prog.drop 34)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap) (arVal : FBVal)
    (f addr : Nat) (elems : Array FBVal) (locs : Nat → FBVal)
    (hl0 : locs 0 = arVal) (hl2 : locs 2 = .heapRef addr) (hl72 : locs 72 = .i64 0)
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems))
    (h0 : elems[0]? = some (.boxedInt 1)) :
    Jvm.runJvmValFast fbHooks (f + 26) prog 8 (prog.drop 8) ⟨8, [], locs, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 51 (prog.drop 51)
      ⟨51, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 3 arVal) 4 (.heapRef addr)) 5 (.i32 0), jh, hp⟩ := by
  have hlt0 : 0 < elems.size := (Array.getElem?_eq_some_iff.mp h0).1
  have he0 : elems[0]'hlt0 = .boxedInt 1 := by simpa [Array.getElem?_eq_getElem hlt0] using h0
  rw [hd8]
  rw [show f + 26 = (f + 25) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload hl72)]
  rw [show f + 25 = (f + 24) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 24 = (f + 23) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lcmp]
  rw [show f + 23 = (f + 22) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32, fb_lcmp_zero_zero, beq_self_eq_true]
  rw [show f + 22 = (f + 21) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl2)]
  rw [show f + 21 = (f + 20) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_cellCursorDone_arr hget h0)]
  rw [show f + 20 = (f + 19) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
    show (1 : UInt32) == 0 ↔ False by decide, beq_self_eq_true]
  rw [show f + 19 = (f + 18) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl0)]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  have hl2' : Jvm.setLocal locs 3 arVal 2 = .heapRef addr := by simp [Jvm.setLocal, hl2]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl2')]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_istore]
  let locs5 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 3 arVal) 4 (.heapRef addr)) 5 (.i32 0)
  have hl4 : locs5 4 = .heapRef addr := rfl
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl4)]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_ldcStr]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_checkNotNull_ref]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl4)]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_objArr hget)]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aaload_arr (idx := 0) hget rfl hlt0)]
  have he0' : elems[(0 : UInt32).toNat]'hlt0 = .boxedInt 1 := he0
  rw [he0']
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_dup rfl)]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_ldcStr]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_checkNotNull_boxedInt]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_checkcast_boxedInt]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_intValue_boxedInt]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch]
  rfl

private theorem fb_emitsPast_step_goto (prog : List Jvm.JvmInstr) {pc target : Nat}
    (hdrop : prog.drop pc = .goto target :: prog.drop (pc + 1))
    (f : Nat) (stk : List FBVal) (locs : Nat → FBVal)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap) :
    Jvm.runJvmValFast fbHooks (f + 1) prog pc (prog.drop pc) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  rw [hdrop, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  rfl

private theorem fb_emitsPast_step_842_8 (prog : List Jvm.JvmInstr)
    (hd842 : prog.drop 842 = .pop :: .goto 8 :: prog.drop 844)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap) (f : Nat) (locs : Nat → FBVal) :
    Jvm.runJvmValFast fbHooks (f + 2) prog 842 (prog.drop 842) ⟨842, [.unit], locs, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 8 (prog.drop 8) ⟨8, [], locs, jh, hp⟩ := by
  rw [hd842]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_pop_unit]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch]

private theorem fb_emitsPast_leaf_51_464 (prog : List Jvm.JvmInstr)
    (hd51 : prog.drop 51 =
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 1 :: .aaload :: .dup ::
      .ldcStr "null cannot be cast to non-null type com.alexvanyo.composelife.algorithm.CellFrame" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .checkcast cellFrameCls :: .astore 14 ::
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 2 :: .aaload :: .astore 15 ::
      .aload 14 :: .astore 16 :: .aload 16 :: .instanceof cellFrameNodeCls ::
      .ifeq 464 :: prog.drop 70)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap)
    (f addr tailAddr : Nat) (bits x0 y0 : UInt64) (locs5 : Nat → FBVal)
    (hl4 : locs5 4 = .heapRef addr)
    (hget : jh.get? addr = some (.objArray "java/lang/Object"
      #[.boxedInt 1, .ext (FlatBridgeExt.leafFrame bits x0 y0), .heapRef tailAddr])) :
    Jvm.runJvmValFast fbHooks (f + 19) prog 51 (prog.drop 51) ⟨51, [], locs5, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 464 (prog.drop 464)
      ⟨464, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs5 14 (.ext (FlatBridgeExt.leafFrame bits x0 y0)))
        15 (.heapRef tailAddr)) 16 (.ext (FlatBridgeExt.leafFrame bits x0 y0)), jh, hp⟩ := by
  let locs16 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs5 14 (.ext (FlatBridgeExt.leafFrame bits x0 y0)))
    15 (.heapRef tailAddr)) 16 (.ext (FlatBridgeExt.leafFrame bits x0 y0))
  rw [hd51]
  rw [show f + 19 = (f + 18) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl4)]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_objArr hget)]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aaload_arr (idx := 1) hget rfl (by simp))]
  rw [show (#[Jvm.JvmVal.boxedInt 1, .ext (FlatBridgeExt.leafFrame bits x0 y0), .heapRef tailAddr])[(1 : UInt32).toNat]'(by simp) =
        .ext (FlatBridgeExt.leafFrame bits x0 y0) from rfl]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_dup rfl)]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_ldcStr]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_checkNotNull_leaf]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.1]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  have hl4' : Jvm.setLocal locs5 14 (.ext (FlatBridgeExt.leafFrame bits x0 y0)) 4 = .heapRef addr := by
    simp [Jvm.setLocal, hl4]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl4')]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_objArr hget)]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aaload_arr (idx := 2) hget rfl (by simp))]
  rw [show (#[Jvm.JvmVal.boxedInt 1, .ext (FlatBridgeExt.leafFrame bits x0 y0), .heapRef tailAddr])[(2 : UInt32).toNat]'(by simp) =
        .heapRef tailAddr from rfl]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  have hl14' : Jvm.setLocal (Jvm.setLocal locs5 14 (.ext (FlatBridgeExt.leafFrame bits x0 y0))) 15 (.heapRef tailAddr) 14 =
      .ext (FlatBridgeExt.leafFrame bits x0 y0) := rfl
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14')]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload (locs := locs16) (slot := 16) (v := .ext (FlatBridgeExt.leafFrame bits x0 y0)) rfl)]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.1]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32, beq_self_eq_true]
  rfl

private theorem fb_emitsPast_leaf_464_719 (prog : List Jvm.JvmInstr)
    (hd464 : prog.drop 464 = .aload 16 :: .instanceof cellFrameL4Cls :: .ifeq 719 :: prog.drop 467)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap)
    (f : Nat) (bits x0 y0 : UInt64) (locs16 : Nat → FBVal)
    (hl16 : locs16 16 = .ext (FlatBridgeExt.leafFrame bits x0 y0)) :
    Jvm.runJvmValFast fbHooks (f + 3) prog 464 (prog.drop 464) ⟨464, [], locs16, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 719 (prog.drop 719) ⟨719, [], locs16, jh, hp⟩ := by
  rw [hd464]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl16)]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.1]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32, beq_self_eq_true]

private theorem fb_emitsPast_leaf_719_842 (prog : List Jvm.JvmInstr) (minX minY : UInt64)
    (hd719 : prog.drop 719 =
      .aload 16 :: .instanceof cellFrameLeafCls :: .ifeq 761 ::
      .aload 14 :: .checkcast cellFrameLeafCls ::
      .invokevirtual cellFrameLeafCls "getBits-s-VKNKU" "()J" :: .lstore 64 ::
      .aload 14 :: .checkcast cellFrameLeafCls ::
      .invokevirtual cellFrameLeafCls "getX0" "()J" :: .lstore 66 ::
      .aload 14 :: .checkcast cellFrameLeafCls ::
      .invokevirtual cellFrameLeafCls "getY0" "()J" :: .lstore 68 ::
      .lload 64 :: .lload 66 :: .lload 68 ::
      .lconst minX :: .lconst minY :: .lconst 9223372036854775807 :: .lconst 9223372036854775807 :: .iconst 0 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_leafRowMask-kBM7J_4" "(JJJJJJJI)J" ::
      .lstore 70 :: .lload 70 :: .lload 66 :: .lload 68 :: .aload 15 :: .astore 47 ::
      .pop2 :: .pop2 :: .lstore 48 :: .iconst 0 :: .istore 50 :: .lload 48 :: .lstore 72 ::
      .aload 47 :: .astore 2 :: .nop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .goto 842 ::
      prog.drop 761)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hstat : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hp : FlatBridgeHeap) (f tailAddr : Nat) (bits x0 y0 : UInt64) (locs16 : Nat → FBVal)
    (hl14 : locs16 14 = .ext (FlatBridgeExt.leafFrame bits x0 y0))
    (hl15 : locs16 15 = .heapRef tailAddr)
    (hl16 : locs16 16 = .ext (FlatBridgeExt.leafFrame bits x0 y0)) :
    let m := hp.leafRowMaskFn bits x0 y0 minX minY 9223372036854775807 9223372036854775807 0
    Jvm.runJvmValFast fbHooks (f + 42) prog 719 (prog.drop 719) ⟨719, [], locs16, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 842 (prog.drop 842)
      ⟨842, [.unit], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16
          64 (.i64 bits)) 66 (.i64 x0)) 68 (.i64 y0)) 70 (.i64 m))
          47 (.heapRef tailAddr)) 48 (.i64 m)) 50 (.i32 0)) 72 (.i64 m)) 2 (.heapRef tailAddr), jh, hp⟩ := by
  intro m
  rw [hd719]
  rw [show f + 42 = (f + 41) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl16)]
  rw [show f + 41 = (f + 40) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.1]
  rw [show f + 40 = (f + 39) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
    show (1 : UInt32) == 0 ↔ False by decide]
  rw [show f + 39 = (f + 38) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14)]
  rw [show f + 38 = (f + 37) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.2.1]
  rw [show f + 37 = (f + 36) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.2.2.1]
  rw [show f + 36 = (f + 35) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  have hl14a : Jvm.setLocal locs16 64 (.i64 bits) 14 = .ext (FlatBridgeExt.leafFrame bits x0 y0) := by
    simp [Jvm.setLocal, hl14]
  rw [show f + 35 = (f + 34) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14a)]
  rw [show f + 34 = (f + 33) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.2.1]
  rw [show f + 33 = (f + 32) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.2.2.2.1]
  rw [show f + 32 = (f + 31) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  have hl14b : Jvm.setLocal (Jvm.setLocal locs16 64 (.i64 bits)) 66 (.i64 x0) 14 =
      .ext (FlatBridgeExt.leafFrame bits x0 y0) := by simp [Jvm.setLocal, hl14]
  rw [show f + 31 = (f + 30) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14b)]
  rw [show f + 30 = (f + 29) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.2.1]
  rw [show f + 29 = (f + 28) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leaf_ext_ops.2.2.2.2.2.2.2]
  rw [show f + 28 = (f + 27) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 27 = (f + 26) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 64) (v := .i64 bits) rfl)]
  rw [show f + 26 = (f + 25) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 66) (v := .i64 x0) rfl)]
  rw [show f + 25 = (f + 24) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 68) (v := .i64 y0) rfl)]
  rw [show f + 24 = (f + 23) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 23 = (f + 22) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 22 = (f + 21) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 21 = (f + 20) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 20 = (f + 19) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 19 = (f + 18) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_leafRowMask]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 70) (v := .i64 m) rfl)]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 66) (v := .i64 x0) rfl)]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 68) (v := .i64 y0) rfl)]
  have hl15' : Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16 64 (.i64 bits)) 66 (.i64 x0)) 68 (.i64 y0)) 70 (.i64 m) 15 =
      .heapRef tailAddr := by simp [Jvm.setLocal, hl15]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl15')]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_pop2_i64]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_pop2_i64]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_istore]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 48) (v := .i64 m) rfl)]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload (slot := 47) (v := .heapRef tailAddr) rfl)]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_nop]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_unit_instance hstat)]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch]

private theorem fb_emitsPast_node_51_70 (prog : List Jvm.JvmInstr)
    (hd51 : prog.drop 51 =
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 1 :: .aaload :: .dup ::
      .ldcStr "null cannot be cast to non-null type com.alexvanyo.composelife.algorithm.CellFrame" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .checkcast cellFrameCls :: .astore 14 ::
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 2 :: .aaload :: .astore 15 ::
      .aload 14 :: .astore 16 :: .aload 16 :: .instanceof cellFrameNodeCls ::
      .ifeq 464 :: prog.drop 70)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap)
    (f addr nodeAddr tailAddr : Nat) (flds : List (String × FBVal)) (locs5 : Nat → FBVal)
    (hl4 : locs5 4 = .heapRef addr)
    (hget : jh.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef nodeAddr, .heapRef tailAddr]))
    (hnode : jh.get? nodeAddr = some (.instance cellFrameNodeCls flds)) :
    Jvm.runJvmValFast fbHooks (f + 19) prog 51 (prog.drop 51) ⟨51, [], locs5, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 70 (prog.drop 70)
      ⟨70, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs5 14 (.heapRef nodeAddr))
        15 (.heapRef tailAddr)) 16 (.heapRef nodeAddr), jh, hp⟩ := by
  let locs16 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs5 14 (.heapRef nodeAddr))
    15 (.heapRef tailAddr)) 16 (.heapRef nodeAddr)
  rw [hd51]
  rw [show f + 19 = (f + 18) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl4)]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_objArr hget)]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aaload_arr (idx := 1) hget rfl (by simp))]
  rw [show (#[Jvm.JvmVal.boxedInt 1, .heapRef nodeAddr, .heapRef tailAddr])[(1 : UInt32).toNat]'(by simp) =
        .heapRef nodeAddr from rfl]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_dup rfl)]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_ldcStr]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_checkNotNull_ref]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_cellFrame_node hnode)]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  have hl4' : Jvm.setLocal locs5 14 (.heapRef nodeAddr) 4 = .heapRef addr := by simp [Jvm.setLocal, hl4]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl4')]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_objArr hget)]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aaload_arr (idx := 2) hget rfl (by simp))]
  rw [show (#[Jvm.JvmVal.boxedInt 1, .heapRef nodeAddr, .heapRef tailAddr])[(2 : UInt32).toNat]'(by simp) =
        .heapRef tailAddr from rfl]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  have hl14' : Jvm.setLocal (Jvm.setLocal locs5 14 (.heapRef nodeAddr)) 15 (.heapRef tailAddr) 14 = .heapRef nodeAddr := rfl
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14')]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload (locs := locs16) (slot := 16) (v := .heapRef nodeAddr) rfl)]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_instanceof_node hnode)]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
    show (1 : UInt32) == 0 ↔ False by decide]
  rfl

private theorem fb_emitsPast_node_70_463 (prog : List Jvm.JvmInstr)
    (hd70 : prog.drop 70 =
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getId-pVg5ArA" "()I" :: .istore 17 ::
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getX0" "()J" :: .lstore 9 ::
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getY0" "()J" :: .lstore 7 ::
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getFuel-pVg5ArA" "()I" :: .istore 6 ::
      .iload 6 :: .ifeq 463 :: prog.drop 88)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap)
    (f nodeAddr : Nat) (id : UInt32) (x0 y0 : UInt64) (locs16 : Nat → FBVal)
    (hl14 : locs16 14 = .heapRef nodeAddr)
    (hnode : jh.get? nodeAddr = some (.instance cellFrameNodeCls
      [("id", .i32 id), ("x0", .i64 x0), ("y0", .i64 y0), ("fuel", .i32 0)])) :
    Jvm.runJvmValFast fbHooks (f + 18) prog 70 (prog.drop 70) ⟨70, [], locs16, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 463 (prog.drop 463)
      ⟨463, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16
        17 (.i32 id)) 9 (.i64 x0)) 7 (.i64 y0)) 6 (.i32 0), jh, hp⟩ := by
  let locs6 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16
    17 (.i32 id)) 9 (.i64 x0)) 7 (.i64 y0)) 6 (.i32 0)
  rw [hd70]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14)]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_node hnode)]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_node_getter (hp := hp) hnode).1]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_istore]
  have hl14a : Jvm.setLocal locs16 17 (.i32 id) 14 = .heapRef nodeAddr := by simp [Jvm.setLocal, hl14]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14a)]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_node hnode)]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_node_getter (hp := hp) hnode).2.1]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  have hl14b : Jvm.setLocal (Jvm.setLocal locs16 17 (.i32 id)) 9 (.i64 x0) 14 = .heapRef nodeAddr := by
    simp [Jvm.setLocal, hl14]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14b)]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_node hnode)]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_node_getter (hp := hp) hnode).2.2.1]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  have hl14c : Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16 17 (.i32 id)) 9 (.i64 x0)) 7 (.i64 y0) 14 =
      .heapRef nodeAddr := by simp [Jvm.setLocal, hl14]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl14c)]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_checkcast_node hnode)]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_node_getter (hp := hp) hnode).2.2.2]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_istore]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_iload (locs := locs6) (slot := 6) (v := .i32 0) rfl)]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32, beq_self_eq_true]
  rfl

private theorem fb_emitsPast_node_785_842 (prog : List Jvm.JvmInstr)
    (hd785 : prog.drop 785 =
      .lconst 0 :: .lconst 0 :: .lconst 0 :: .aload 15 :: .astore 47 :: .pop2 :: .pop2 ::
      .lstore 48 :: .iconst 0 :: .istore 50 :: .lload 48 :: .lstore 72 :: .aload 47 :: .astore 2 ::
      .nop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .goto 842 :: prog.drop 802)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hstat : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hp : FlatBridgeHeap) (f tailAddr : Nat) (locs6 : Nat → FBVal)
    (hl15 : locs6 15 = .heapRef tailAddr) :
    Jvm.runJvmValFast fbHooks (f + 17) prog 785 (prog.drop 785) ⟨785, [], locs6, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog 842 (prog.drop 842)
      ⟨842, [.unit], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs6
        47 (.heapRef tailAddr)) 48 (.i64 0)) 50 (.i32 0)) 72 (.i64 0)) 2 (.heapRef tailAddr), jh, hp⟩ := by
  rw [hd785]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl15)]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_pop2_i64]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_pop2_i64]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_istore]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload (slot := 48) (v := .i64 0) rfl)]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload (slot := 47) (v := .heapRef tailAddr) rfl)]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_nop]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_unit_instance hstat)]
  rw [Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch]

/-- Generic inductive loop proof for `emitsAnyCellPastX` and `emitsAnyCellPastY` over an arbitrary
multi-frame stack (`FBPastStackOk`) containing any sequence of `CellFrame$Leaf` and exhausted
`CellFrame$Node` frames on any JVM heap `jh`. -/
private theorem fb_emitsPast_stack_loop
    (prog : List Jvm.JvmInstr) (minX minY : UInt64)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64)
    (hd8 : prog.drop 8 =
      .lload 72 :: .lconst 0 :: .lcmp :: .ifne 844 :: .aload 2 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_cellCursorDone" "(Ljava/lang/Object;)Z" ::
      .ifne 844 :: .aload 0 :: .astore 3 :: .aload 2 :: .astore 4 :: .iconst 0 :: .istore 5 ::
      .aload 4 :: .ldcStr "null cannot be cast to non-null type kotlin.Array<*>" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 0 :: .aaload :: .dup ::
      .ldcStr "null cannot be cast to non-null type kotlin.Int" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .checkcast "java/lang/Integer" :: .invokevirtual "java/lang/Integer" "intValue" "()I" ::
      .tableswitch 0 [34, 51] 836 :: prog.drop 34)
    (hd51 : prog.drop 51 =
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 1 :: .aaload :: .dup ::
      .ldcStr "null cannot be cast to non-null type com.alexvanyo.composelife.algorithm.CellFrame" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .checkcast cellFrameCls :: .astore 14 ::
      .aload 4 :: .checkcast "[Ljava/lang/Object;" :: .iconst 2 :: .aaload :: .astore 15 ::
      .aload 14 :: .astore 16 :: .aload 16 :: .instanceof cellFrameNodeCls ::
      .ifeq 464 :: prog.drop 70)
    (hd70 : prog.drop 70 =
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getId-pVg5ArA" "()I" :: .istore 17 ::
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getX0" "()J" :: .lstore 9 ::
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getY0" "()J" :: .lstore 7 ::
      .aload 14 :: .checkcast cellFrameNodeCls ::
      .invokevirtual cellFrameNodeCls "getFuel-pVg5ArA" "()I" :: .istore 6 ::
      .iload 6 :: .ifeq 463 :: prog.drop 88)
    (hd463 : prog.drop 463 = .goto 785 :: prog.drop 464)
    (hd464 : prog.drop 464 =
      .aload 16 :: .instanceof cellFrameL4Cls :: .ifeq 719 :: prog.drop 467)
    (hd719 : prog.drop 719 =
      .aload 16 :: .instanceof cellFrameLeafCls :: .ifeq 761 ::
      .aload 14 :: .checkcast cellFrameLeafCls ::
      .invokevirtual cellFrameLeafCls "getBits-s-VKNKU" "()J" :: .lstore 64 ::
      .aload 14 :: .checkcast cellFrameLeafCls ::
      .invokevirtual cellFrameLeafCls "getX0" "()J" :: .lstore 66 ::
      .aload 14 :: .checkcast cellFrameLeafCls ::
      .invokevirtual cellFrameLeafCls "getY0" "()J" :: .lstore 68 ::
      .lload 64 :: .lload 66 :: .lload 68 ::
      .lconst minX :: .lconst minY :: .lconst 9223372036854775807 :: .lconst 9223372036854775807 :: .iconst 0 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" "f_Algorithm_leafRowMask-kBM7J_4" "(JJJJJJJI)J" ::
      .lstore 70 :: .lload 70 :: .lload 66 :: .lload 68 :: .aload 15 :: .astore 47 ::
      .pop2 :: .pop2 :: .lstore 48 :: .iconst 0 :: .istore 50 :: .lload 48 :: .lstore 72 ::
      .aload 47 :: .astore 2 :: .nop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .goto 842 ::
      prog.drop 761)
    (hd785 : prog.drop 785 =
      .lconst 0 :: .lconst 0 :: .lconst 0 :: .aload 15 :: .astore 47 :: .pop2 :: .pop2 ::
      .lstore 48 :: .iconst 0 :: .istore 50 :: .lload 48 :: .lstore 72 :: .aload 47 :: .astore 2 ::
      .nop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .goto 842 :: prog.drop 802)
    (hd842 : prog.drop 842 = .pop :: .goto 8 :: prog.drop 844)
    (hd844 : prog.drop 844 =
      .lload 72 :: .lconst 0 :: .lcmp :: .ifeq 850 :: .iconst 1 :: .goto 851 :: .iconst 0 :: .ireturn :: [])
    (jh : Jvm.JvmHeap FlatBridgeExt) (hstat : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) (arVal : FBVal) :
    ∀ {addr : Nat} {frames : List FBPastFrame},
      FBPastStackOk jh addr frames →
      ∀ (locs : Nat → FBVal) (extra : Nat),
        locs 0 = arVal → locs 2 = .heapRef addr → locs 72 = .i64 0 →
        Jvm.runJvmValFast fbHooks (95 * frames.length + 20 + extra) prog 8 (prog.drop 8)
          ⟨8, [], locs, jh, { leafRowMaskFn := maskFn }⟩ =
        some (.i32 (if emitsPastFramesSpec minX minY maskFn frames then 1 else 0)) := by
  let hp : FlatBridgeHeap := { leafRowMaskFn := maskFn }
  intro addr frames hok
  induction hok with
  | done hget =>
    intro locs extra _ hl2 hl72
    dsimp only [List.length_nil, Nat.mul_zero, Nat.zero_add, emitsPastFramesSpec, Bool.false_eq_true, ↓reduceIte]
    rw [hd8]
    rw [show 20 + extra = (19 + extra) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload hl72)]
    rw [show 19 + extra = (18 + extra) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
    rw [show 18 + extra = (17 + extra) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lcmp]
    rw [show 17 + extra = (16 + extra) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
    simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32, fb_lcmp_zero_zero, beq_self_eq_true]
    rw [show 16 + extra = (15 + extra) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl2)]
    rw [show 15 + extra = (14 + extra) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_cellCursorDone_arr hget rfl)]
    rw [show 14 + extra = (13 + extra) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
    simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
      beq_self_eq_true, show (1 : UInt32) == 0 ↔ False by decide, Bool.false_eq_true]
    rw [show 13 + extra = (6 + extra) + 7 by omega]
    exact fb_emitsPast_exit_844 prog hd844 jh hp (6 + extra) 0 locs hl72
  | @leaf addr tailAddr bits x0 y0 rest hget hrest ih =>
    intro locs extra hl0 hl2 hl72
    dsimp only [List.length_cons, emitsPastFramesSpec]
    let m := maskFn bits x0 y0 minX minY 9223372036854775807 9223372036854775807 0
    have hremFuel : 95 * (rest.length + 1) + 20 + extra = (95 * rest.length + 20 + (extra + 3)) + 92 := by omega
    rw [hremFuel]
    let fNext := 95 * rest.length + 20 + (extra + 3)
    let locs5 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 3 arVal) 4 (.heapRef addr)) 5 (.i32 0)
    let locs16 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs5 14 (.ext (FlatBridgeExt.leafFrame bits x0 y0)))
      15 (.heapRef tailAddr)) 16 (.ext (FlatBridgeExt.leafFrame bits x0 y0))
    let locsEnd := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16
        64 (.i64 bits)) 66 (.i64 x0)) 68 (.i64 y0)) 70 (.i64 m))
        47 (.heapRef tailAddr)) 48 (.i64 m)) 50 (.i32 0)) 72 (.i64 m)) 2 (.heapRef tailAddr)
    rw [show fNext + 92 = (fNext + 66) + 26 by omega]
    rw [fb_emitsPast_step_8_51 prog hd8 jh hp arVal (fNext + 66) addr _ locs hl0 hl2 hl72 hget rfl]
    rw [show fNext + 66 = (fNext + 47) + 19 by omega]
    rw [fb_emitsPast_leaf_51_464 prog hd51 jh hp (fNext + 47) addr tailAddr bits x0 y0 locs5 rfl hget]
    rw [show fNext + 47 = (fNext + 44) + 3 by omega]
    rw [fb_emitsPast_leaf_464_719 prog hd464 jh hp (fNext + 44) bits x0 y0 locs16 rfl]
    rw [show fNext + 44 = (fNext + 2) + 42 by omega]
    rw [fb_emitsPast_leaf_719_842 prog minX minY hd719 jh hstat hp (fNext + 2) tailAddr bits x0 y0 locs16 rfl rfl rfl]
    rw [fb_emitsPast_step_842_8 prog hd842 jh hp fNext locsEnd]
    by_cases hm : m = 0
    · have hmF : (m != 0) = false := by rw [hm]; rfl
      change _ = some (Jvm.JvmVal.i32 (if (if m != 0 then true else emitsPastFramesSpec minX minY maskFn rest) then 1 else 0))
      simp only [hmF, Bool.false_eq_true, ↓reduceIte]
      have hl0' : locsEnd 0 = arVal := by simp [locsEnd, locs16, locs5, Jvm.setLocal, hl0]
      have hl2' : locsEnd 2 = .heapRef tailAddr := rfl
      have hl72' : locsEnd 72 = .i64 0 := by simp [locsEnd, Jvm.setLocal, hm]
      exact ih locsEnd (extra + 3) hl0' hl2' hl72'
    · have hmT : (m != 0) = true := bne_iff_ne.mpr hm
      change _ = some (Jvm.JvmVal.i32 (if (if m != 0 then true else emitsPastFramesSpec minX minY maskFn rest) then 1 else 0))
      simp only [hmT, ↓reduceIte]
      have hcmp := fbLcmp_zero_ne_zero hm
      have hl72' : locsEnd 72 = .i64 m := rfl
      rw [hd8]
      rw [show fNext = (fNext - 1) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload hl72')]
      rw [show fNext - 1 = (fNext - 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
      rw [show fNext - 2 = (fNext - 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lcmp]
      rw [show fNext - 3 = (fNext - 4) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
      simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
        beq_false_of_ne hcmp, Bool.false_eq_true]
      rw [show fNext - 4 = (fNext - 11) + 7 by omega, fb_emitsPast_exit_844 prog hd844 jh hp (fNext - 11) m locsEnd hl72']
      simp only [hmT, ↓reduceIte]
  | @emptyNode addr nodeAddr tailAddr id x0 y0 rest hget hnode hrest ih =>
    intro locs extra hl0 hl2 hl72
    dsimp only [List.length_cons, emitsPastFramesSpec]
    have hremFuel : 95 * (rest.length + 1) + 20 + extra = (95 * rest.length + 20 + (extra + 12)) + 83 := by omega
    rw [hremFuel]
    let fNext := 95 * rest.length + 20 + (extra + 12)
    let locs5 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 3 arVal) 4 (.heapRef addr)) 5 (.i32 0)
    let locs16 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs5 14 (.heapRef nodeAddr))
      15 (.heapRef tailAddr)) 16 (.heapRef nodeAddr)
    let locs6 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs16
      17 (.i32 id)) 9 (.i64 x0)) 7 (.i64 y0)) 6 (.i32 0)
    let locsEnd := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs6
      47 (.heapRef tailAddr)) 48 (.i64 0)) 50 (.i32 0)) 72 (.i64 0)) 2 (.heapRef tailAddr)
    rw [show fNext + 83 = (fNext + 57) + 26 by omega]
    rw [fb_emitsPast_step_8_51 prog hd8 jh hp arVal (fNext + 57) addr _ locs hl0 hl2 hl72 hget rfl]
    rw [show fNext + 57 = (fNext + 38) + 19 by omega]
    rw [fb_emitsPast_node_51_70 prog hd51 jh hp (fNext + 38) addr nodeAddr tailAddr _ locs5 rfl hget hnode]
    rw [show fNext + 38 = (fNext + 20) + 18 by omega]
    rw [fb_emitsPast_node_70_463 prog hd70 jh hp (fNext + 20) nodeAddr id x0 y0 locs16 rfl hnode]
    rw [show fNext + 20 = (fNext + 19) + 1 by omega, fb_emitsPast_step_goto prog hd463]
    rw [show fNext + 19 = (fNext + 2) + 17 by omega]
    rw [fb_emitsPast_node_785_842 prog hd785 jh hstat hp (fNext + 2) tailAddr locs6 rfl]
    rw [fb_emitsPast_step_842_8 prog hd842 jh hp fNext locsEnd]
    have hl0' : locsEnd 0 = arVal := by simp [locsEnd, locs6, locs16, locs5, Jvm.setLocal, hl0]
    exact ih locsEnd (extra + 12) hl0' rfl rfl

private theorem fb_emitsPast_init_0_8 (prog p0 : List Jvm.JvmInstr)
    (hd0 : p0 = .aconstNull :: .astore 2 :: .aload 1 :: .astore 2 :: .lconst 0 :: .lstore 72 :: .lconst 0 :: .lstore 72 :: prog.drop 8)
    (f addr : Nat) (arVal : FBVal) (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap) :
    Jvm.runJvmValFast fbHooks (f + 8) prog 0 p0 (initFBState [(0, arVal), (1, .heapRef addr)] hp jh) =
    Jvm.runJvmValFast fbHooks f prog 8 (prog.drop 8)
      ⟨8, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (initFBState [(0, arVal), (1, .heapRef addr)] hp jh).locals 2 .null) 2 (.heapRef addr))
        72 (.i64 0)) 72 (.i64 0), jh, hp⟩ := by
  let ls0 := (initFBState [(0, arVal), (1, .heapRef addr)] hp jh).locals
  change Jvm.runJvmValFast fbHooks (f + 8) prog 0 p0 ⟨0, [], ls0, jh, hp⟩ = _
  rw [hd0]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_aconstNull]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  have hl1 : Jvm.setLocal ls0 2 .null 1 = .heapRef addr := rfl
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hl1)]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lstore]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [fb_valFast_step rfl (by simp) fb_step_lstore]

/-- Universally quantified inductive equivalence for `emitsAnyCellPastX` over an arbitrary
multi-frame stack `frames : List FBPastFrame` on any JVM heap `jh`, short-circuiting on the
first non-zero leaf mask and returning `0` upon reaching `Done`. -/
theorem flat_emitsAnyCellPastX_stack_equiv (arVal : FBVal) (jh : Jvm.JvmHeap FlatBridgeExt)
    (hstat : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (addr : Nat) (frames : List FBPastFrame) (hok : FBPastStackOk jh addr frames)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    Jvm.runJvm fbHooks (95 * frames.length + 28) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog
      (initFBState [(0, arVal), (1, .heapRef addr)] { leafRowMaskFn := maskFn } jh) =
    some (.i32 (if emitsPastFramesSpec 2147483648 9223372036854775808 maskFn frames then 1 else 0)) := by
  apply Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl
  rw [show 95 * frames.length + 28 = (95 * frames.length + 20 + 0) + 8 by omega]
  rw [fb_emitsPast_init_0_8 FlatHashLifeCellStateKt_emitsAnyCellPastX_prog FlatHashLifeCellStateKt_emitsAnyCellPastX_prog rfl]
  exact fb_emitsPast_stack_loop FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 2147483648 9223372036854775808 maskFn
    rfl rfl rfl rfl rfl rfl rfl rfl rfl jh hstat arVal hok _ 0 rfl rfl rfl

/-- Universally quantified inductive equivalence for `emitsAnyCellPastY` over an arbitrary
multi-frame stack `frames : List FBPastFrame` on any JVM heap `jh`, short-circuiting on the
first non-zero leaf mask and returning `0` upon reaching `Done`. -/
theorem flat_emitsAnyCellPastY_stack_equiv (arVal : FBVal) (jh : Jvm.JvmHeap FlatBridgeExt)
    (hstat : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (addr : Nat) (frames : List FBPastFrame) (hok : FBPastStackOk jh addr frames)
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    Jvm.runJvm fbHooks (95 * frames.length + 28) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog
      (initFBState [(0, arVal), (1, .heapRef addr)] { leafRowMaskFn := maskFn } jh) =
    some (.i32 (if emitsPastFramesSpec 9223372036854775808 2147483648 maskFn frames then 1 else 0)) := by
  apply Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl
  rw [show 95 * frames.length + 28 = (95 * frames.length + 20 + 0) + 8 by omega]
  rw [fb_emitsPast_init_0_8 FlatHashLifeCellStateKt_emitsAnyCellPastY_prog FlatHashLifeCellStateKt_emitsAnyCellPastY_prog rfl]
  exact fb_emitsPast_stack_loop FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 9223372036854775808 2147483648 maskFn
    rfl rfl rfl rfl rfl rfl rfl rfl rfl jh hstat arVal hok _ 0 rfl rfl rfl

private def fbPastChainJh0 : Jvm.JvmHeap FlatBridgeExt := { objects := #[
  .instance arenaCls [
    ("cellCount", .i32 1), ("l4Count", .i32 2),
    ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
    ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 4), ("cellSe", .heapRef 4),
    ("l4Nw", .heapRef 5), ("l4Ne", .heapRef 6), ("l4Sw", .heapRef 6), ("l4Se", .heapRef 6)
  ],
  .byteArray #[5], .longArray #[1], .intArray #[1], .intArray #[0],
  .longArray #[0, 7], .longArray #[0, 0],
  .objArray "java/lang/Object" #[.boxedInt 0],
  .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483648), ("fuel", .i32 4)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7]
] }

private def fbPastChainJh368 : Jvm.JvmHeap FlatBridgeExt := { objects := #[
  .instance arenaCls [
    ("cellCount", .i32 1), ("l4Count", .i32 2),
    ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
    ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 4), ("cellSe", .heapRef 4),
    ("l4Nw", .heapRef 5), ("l4Ne", .heapRef 6), ("l4Sw", .heapRef 6), ("l4Se", .heapRef 6)
  ],
  .byteArray #[5], .longArray #[1], .intArray #[1], .intArray #[0],
  .longArray #[0, 7], .longArray #[0, 0],
  .objArray "java/lang/Object" #[.boxedInt 0],
  .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483648), ("fuel", .i32 4)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7],
  .instance cellFrameL4Cls [("id", .i32 1), ("x0", .i64 2147483648), ("y0", .i64 2147483648)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483664), ("y0", .i64 2147483648)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483664)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483664), ("y0", .i64 2147483664)]
] }

private def fbPastChainJhAfterNode : Jvm.JvmHeap FlatBridgeExt := { objects := #[
  .instance arenaCls [
    ("cellCount", .i32 1), ("l4Count", .i32 2),
    ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
    ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 4), ("cellSe", .heapRef 4),
    ("l4Nw", .heapRef 5), ("l4Ne", .heapRef 6), ("l4Sw", .heapRef 6), ("l4Se", .heapRef 6)
  ],
  .byteArray #[5], .longArray #[1], .intArray #[1], .intArray #[0],
  .longArray #[0, 7], .longArray #[0, 0],
  .objArray "java/lang/Object" #[.boxedInt 0],
  .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483648), ("fuel", .i32 4)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7],
  .instance cellFrameL4Cls [("id", .i32 1), ("x0", .i64 2147483648), ("y0", .i64 2147483648)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483664), ("y0", .i64 2147483648)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483664)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483664), ("y0", .i64 2147483664)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 13, .heapRef 7],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 12, .heapRef 14],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 15],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 10, .heapRef 16]
] }

private def fbPastChainJhAfterL4 : Jvm.JvmHeap FlatBridgeExt := { objects := #[
  .instance arenaCls [
    ("cellCount", .i32 1), ("l4Count", .i32 2),
    ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
    ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 4), ("cellSe", .heapRef 4),
    ("l4Nw", .heapRef 5), ("l4Ne", .heapRef 6), ("l4Sw", .heapRef 6), ("l4Se", .heapRef 6)
  ],
  .byteArray #[5], .longArray #[1], .intArray #[1], .intArray #[0],
  .longArray #[0, 7], .longArray #[0, 0],
  .objArray "java/lang/Object" #[.boxedInt 0],
  .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483648), ("fuel", .i32 4)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7],
  .instance cellFrameL4Cls [("id", .i32 1), ("x0", .i64 2147483648), ("y0", .i64 2147483648)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483664), ("y0", .i64 2147483648)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483648), ("y0", .i64 2147483664)],
  .instance cellFrameL4Cls [("id", .i32 0), ("x0", .i64 2147483664), ("y0", .i64 2147483664)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 13, .heapRef 7],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 12, .heapRef 14],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 15],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 10, .heapRef 16],
  .instance cellFrameLeafCls [("bits", .i64 7), ("x0", .i64 2147483648), ("y0", .i64 2147483648)],
  .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 18, .heapRef 16]
] }

private theorem fb_wrapLocs368 (ls : Nat → FBVal)
    (h0 : ls 0 = .heapRef 0) (h15 : ls 15 = .heapRef 7) (h33 : ls 33 = .heapRef 10)
    (h53 : ls 53 = .heapRef 11) (h56 : ls 56 = .heapRef 12) (h40 : ls 40 = .heapRef 13) :
    ls = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls
      0 (.heapRef 0)) 15 (.heapRef 7)) 33 (.heapRef 10)) 53 (.heapRef 11)) 56 (.heapRef 12)) 40 (.heapRef 13) := by
  funext i
  by_cases c40 : i = 40; · subst c40; simp [Jvm.setLocal, h40]
  by_cases c56 : i = 56; · subst c56; simp [Jvm.setLocal, h56]
  by_cases c53 : i = 53; · subst c53; simp [Jvm.setLocal, h53]
  by_cases c33 : i = 33; · subst c33; simp [Jvm.setLocal, h33]
  by_cases c15 : i = 15; · subst c15; simp [Jvm.setLocal, h15]
  by_cases c0 : i = 0; · subst c0; simp [Jvm.setLocal, h0]
  simp [Jvm.setLocal, c40, c56, c53, c33, c15, c0]

private theorem fb_wrapLocsLoop (ls : Nat → FBVal) (v2 : FBVal) (v72 : UInt64)
    (h0 : ls 0 = .heapRef 0) (h2 : ls 2 = v2) (h72 : ls 72 = .i64 v72) :
    ls = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal ls 0 (.heapRef 0)) 2 v2) 72 (.i64 v72) := by
  funext i
  by_cases c72 : i = 72; · subst c72; simp [Jvm.setLocal, h72]
  by_cases c2 : i = 2; · subst c2; simp [Jvm.setLocal, h2]
  by_cases c0 : i = 0; · subst c0; simp [Jvm.setLocal, h0]
  simp [Jvm.setLocal, c72, c2, c0]

private theorem fb_emitsX_chain_1a (hp : FlatBridgeHeap) :
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 212) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 0
        FlatHashLifeCellStateKt_emitsAnyCellPastX_prog
        (initFBState [(0, .heapRef 0), (1, .heapRef 9)] hp fbPastChainJh0) =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 368
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 368) ⟨368, [], ls, fbPastChainJh368, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 15 = .heapRef 7 ∧ ls 33 = .heapRef 10 ∧
      ls 53 = .heapRef 11 ∧ ls 56 = .heapRef 12 ∧ ls 40 = .heapRef 13 :=
  ⟨_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fb_emitsX_chain_1b (hp : FlatBridgeHeap) (ls368 : Nat → FBVal)
    (h0 : ls368 0 = .heapRef 0) (h15 : ls368 15 = .heapRef 7) (h33 : ls368 33 = .heapRef 10)
    (h53 : ls368 53 = .heapRef 11) (h56 : ls368 56 = .heapRef 12) (h40 : ls368 40 = .heapRef 13) :
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 91) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 368
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 368) ⟨368, [], ls368, fbPastChainJh368, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 8) ⟨8, [], ls, fbPastChainJhAfterNode, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 17 ∧ ls 72 = .i64 0 := by
  let ls440 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal ls368 43 (.heapRef 14)) 41 (.heapRef 14))
    42 (.heapRef 15)) 43 (.heapRef 15)) 44 (.heapRef 16)) 42 (.heapRef 16))
    45 (.heapRef 17)) 44 (.heapRef 17)
  have hcons : ∀ f, Jvm.runJvmValFast fbHooks (f + 91) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 368
      (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 368) ⟨368, [], ls368, fbPastChainJh368, hp⟩ =
      Jvm.runJvmValFast fbHooks (f + 19) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 440
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 440) ⟨440, [], ls440, fbPastChainJhAfterNode, hp⟩ := by
    intro f
    rw [show f + 91 = (f + 73) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 368)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 386)
        (sArr := 43) (sHead := 40) (sTail := 15) (sOut := 41) (headAddr := 13) (tailAddr := 7)
        rfl h40 h15 (by decide) (by decide) rfl rfl]
    rw [show f + 73 = (f + 55) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 386)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 404)
        (sArr := 42) (sHead := 56) (sTail := 41) (sOut := 43) (headAddr := 12) (tailAddr := 14)
        rfl (by simp [Jvm.setLocal, h56]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show f + 55 = (f + 37) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 404)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 422)
        (sArr := 44) (sHead := 53) (sTail := 43) (sOut := 42) (headAddr := 11) (tailAddr := 15)
        rfl (by simp [Jvm.setLocal, h53]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show f + 37 = (f + 19) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 422)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 440)
        (sArr := 45) (sHead := 33) (sTail := 42) (sOut := 44) (headAddr := 10) (tailAddr := 16)
        rfl (by simp [Jvm.setLocal, h33]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rfl
  have hwrap : ls440 = Jvm.setLocal (Jvm.setLocal ls440 0 (.heapRef 0)) 44 (.heapRef 17) := by
    funext i
    by_cases c44 : i = 44; · subst c44; rfl
    by_cases c0 : i = 0; · subst c0; simp [ls440, Jvm.setLocal, h0]
    simp [Jvm.setLocal, c44, c0]
  have htail : ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 19) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 440
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 440) ⟨440, [], ls440, fbPastChainJhAfterNode, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 8) ⟨8, [], ls, fbPastChainJhAfterNode, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 17 ∧ ls 72 = .i64 0 := by
    rw [hwrap]; exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨ls, ht, h0', h2', h72'⟩ := htail
  exact ⟨ls, fun f => (hcons f).trans (ht f), h0', h2', h72'⟩

private theorem fb_emitsX_chain_2 (hp : FlatBridgeHeap) (lsN : Nat → FBVal)
    (h0 : lsN 0 = .heapRef 0) (h2 : lsN 2 = .heapRef 17) (h72 : lsN 72 = .i64 0) :
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 198) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 8) ⟨8, [], lsN, fbPastChainJhAfterNode, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 8) ⟨8, [], ls, fbPastChainJhAfterL4, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 19 ∧ ls 72 = .i64 0 := by
  rw [fb_wrapLocsLoop lsN (.heapRef 17) 0 h0 h2 h72]; exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩

private theorem fb_emitsX_chain_3 (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64)
    (lsL : Nat → FBVal) (h0 : lsL 0 = .heapRef 0) (h2 : lsL 2 = .heapRef 19) (h72 : lsL 72 = .i64 0) :
    let hp : FlatBridgeHeap := { leafRowMaskFn := maskFn }
    let mx := maskFn 7 2147483648 2147483648 2147483648 9223372036854775808 9223372036854775807 9223372036854775807 0
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 95) FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 8) ⟨8, [], lsL, fbPastChainJhAfterL4, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 11
        (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 11)
        ⟨11, [.i32 (fbLcmp mx 0)], ls, fbPastChainJhAfterL4, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 16 ∧ ls 72 = .i64 mx := by
  intro hp mx; rw [fb_wrapLocsLoop lsL (.heapRef 19) 0 h0 h2 h72]; exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩

private theorem fb_emitsX_chain_zero (hp : FlatBridgeHeap) (ls11 : Nat → FBVal)
    (h0 : ls11 0 = .heapRef 0) (h2 : ls11 2 = .heapRef 16) (h72 : ls11 72 = .i64 0) :
    Jvm.runJvmValFast fbHooks 504 FlatHashLifeCellStateKt_emitsAnyCellPastX_prog 11
      (FlatHashLifeCellStateKt_emitsAnyCellPastX_prog.drop 11)
      ⟨11, [.i32 0], ls11, fbPastChainJhAfterL4, hp⟩ = some (.i32 0) := by
  rw [fb_wrapLocsLoop ls11 (.heapRef 16) 0 h0 h2 h72]; rfl

private theorem fb_emitsY_chain_1a (hp : FlatBridgeHeap) :
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 212) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 0
        FlatHashLifeCellStateKt_emitsAnyCellPastY_prog
        (initFBState [(0, .heapRef 0), (1, .heapRef 9)] hp fbPastChainJh0) =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 368
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 368) ⟨368, [], ls, fbPastChainJh368, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 15 = .heapRef 7 ∧ ls 33 = .heapRef 10 ∧
      ls 53 = .heapRef 11 ∧ ls 56 = .heapRef 12 ∧ ls 40 = .heapRef 13 :=
  ⟨_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fb_emitsY_chain_1b (hp : FlatBridgeHeap) (ls368 : Nat → FBVal)
    (h0 : ls368 0 = .heapRef 0) (h15 : ls368 15 = .heapRef 7) (h33 : ls368 33 = .heapRef 10)
    (h53 : ls368 53 = .heapRef 11) (h56 : ls368 56 = .heapRef 12) (h40 : ls368 40 = .heapRef 13) :
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 91) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 368
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 368) ⟨368, [], ls368, fbPastChainJh368, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 8) ⟨8, [], ls, fbPastChainJhAfterNode, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 17 ∧ ls 72 = .i64 0 := by
  let ls440 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal ls368 43 (.heapRef 14)) 41 (.heapRef 14))
    42 (.heapRef 15)) 43 (.heapRef 15)) 44 (.heapRef 16)) 42 (.heapRef 16))
    45 (.heapRef 17)) 44 (.heapRef 17)
  have hcons : ∀ f, Jvm.runJvmValFast fbHooks (f + 91) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 368
      (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 368) ⟨368, [], ls368, fbPastChainJh368, hp⟩ =
      Jvm.runJvmValFast fbHooks (f + 19) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 440
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 440) ⟨440, [], ls440, fbPastChainJhAfterNode, hp⟩ := by
    intro f
    rw [show f + 91 = (f + 73) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 368)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 386)
        (sArr := 43) (sHead := 40) (sTail := 15) (sOut := 41) (headAddr := 13) (tailAddr := 7)
        rfl h40 h15 (by decide) (by decide) rfl rfl]
    rw [show f + 73 = (f + 55) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 386)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 404)
        (sArr := 42) (sHead := 56) (sTail := 41) (sOut := 43) (headAddr := 12) (tailAddr := 14)
        rfl (by simp [Jvm.setLocal, h56]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show f + 55 = (f + 37) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 404)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 422)
        (sArr := 44) (sHead := 53) (sTail := 43) (sOut := 42) (headAddr := 11) (tailAddr := 15)
        rfl (by simp [Jvm.setLocal, h53]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show f + 37 = (f + 19) + 18 by omega,
      fb_cons_valFast (pCons := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 422)
        (rest := FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 440)
        (sArr := 45) (sHead := 33) (sTail := 42) (sOut := 44) (headAddr := 10) (tailAddr := 16)
        rfl (by simp [Jvm.setLocal, h33]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rfl
  have hwrap : ls440 = Jvm.setLocal (Jvm.setLocal ls440 0 (.heapRef 0)) 44 (.heapRef 17) := by
    funext i
    by_cases c44 : i = 44; · subst c44; rfl
    by_cases c0 : i = 0; · subst c0; simp [ls440, Jvm.setLocal, h0]
    simp [Jvm.setLocal, c44, c0]
  have htail : ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 19) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 440
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 440) ⟨440, [], ls440, fbPastChainJhAfterNode, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 8) ⟨8, [], ls, fbPastChainJhAfterNode, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 17 ∧ ls 72 = .i64 0 := by
    rw [hwrap]; exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨ls, ht, h0', h2', h72'⟩ := htail
  exact ⟨ls, fun f => (hcons f).trans (ht f), h0', h2', h72'⟩

private theorem fb_emitsY_chain_2 (hp : FlatBridgeHeap) (lsN : Nat → FBVal)
    (h0 : lsN 0 = .heapRef 0) (h2 : lsN 2 = .heapRef 17) (h72 : lsN 72 = .i64 0) :
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 198) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 8) ⟨8, [], lsN, fbPastChainJhAfterNode, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 8) ⟨8, [], ls, fbPastChainJhAfterL4, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 19 ∧ ls 72 = .i64 0 := by
  rw [fb_wrapLocsLoop lsN (.heapRef 17) 0 h0 h2 h72]; exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩

private theorem fb_emitsY_chain_3 (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64)
    (lsL : Nat → FBVal) (h0 : lsL 0 = .heapRef 0) (h2 : lsL 2 = .heapRef 19) (h72 : lsL 72 = .i64 0) :
    let hp : FlatBridgeHeap := { leafRowMaskFn := maskFn }
    let my := maskFn 7 2147483648 2147483648 9223372036854775808 2147483648 9223372036854775807 9223372036854775807 0
    ∃ ls,
      (∀ f, Jvm.runJvmValFast fbHooks (f + 95) FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 8
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 8) ⟨8, [], lsL, fbPastChainJhAfterL4, hp⟩ =
      Jvm.runJvmValFast fbHooks f FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 11
        (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 11)
        ⟨11, [.i32 (fbLcmp my 0)], ls, fbPastChainJhAfterL4, hp⟩) ∧
      ls 0 = .heapRef 0 ∧ ls 2 = .heapRef 16 ∧ ls 72 = .i64 my := by
  intro hp my; rw [fb_wrapLocsLoop lsL (.heapRef 19) 0 h0 h2 h72]; exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩

private theorem fb_emitsY_chain_zero (hp : FlatBridgeHeap) (ls11 : Nat → FBVal)
    (h0 : ls11 0 = .heapRef 0) (h2 : ls11 2 = .heapRef 16) (h72 : ls11 72 = .i64 0) :
    Jvm.runJvmValFast fbHooks 504 FlatHashLifeCellStateKt_emitsAnyCellPastY_prog 11
      (FlatHashLifeCellStateKt_emitsAnyCellPastY_prog.drop 11)
      ⟨11, [.i32 0], ls11, fbPastChainJhAfterL4, hp⟩ = some (.i32 0) := by
  rw [fb_wrapLocsLoop ls11 (.heapRef 16) 0 h0 h2 h72]; rfl

private theorem fb_emitsPast_pc11_nz (prog : List Jvm.JvmInstr)
    (hd11 : prog.drop 11 = .ifne 844 :: prog.drop 12)
    (hd844 : prog.drop 844 = [.lload 72, .lconst 0, .lcmp, .ifeq 850, .iconst 1, .goto 851, .iconst 0, .ireturn])
    (f : Nat) (m : UInt64) (hm : m ≠ 0) (ls : Nat → FBVal) (hl72 : ls 72 = .i64 m)
    (jh : Jvm.JvmHeap FlatBridgeExt) (hp : FlatBridgeHeap) :
    Jvm.runJvmValFast fbHooks (f + 8) prog 11 (prog.drop 11) ⟨11, [.i32 (fbLcmp m 0)], ls, jh, hp⟩ =
      some (.i32 1) := by
  have hcmp := fbLcmp_zero_ne_zero hm
  have hdrop851 : prog.drop 851 = [.ireturn] := by
    have := congrArg (List.drop 7) hd844; simpa [List.drop_drop] using this
  rw [hd11, show f + 8 = (f + 7) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
    beq_false_of_ne hcmp, Bool.false_eq_true, hd844]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_lload hl72)]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lconst]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_lcmp]
  rw [show f + 4 = (f + 3) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, fb_isZero_i32,
    beq_false_of_ne hcmp, Bool.false_eq_true]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 2 = (f + 1) + 1 by omega, Jvm.runJvmValFast_at_branch_cons fbHooks (hbr := rfl)]
  simp only [Jvm.evalBranchInstrCons, Jvm.isBranchInstr, ↓reduceIte, Jvm.dispatchBranch, hdrop851]
  rw [Jvm.runJvmValFast_step_nonbranch fbHooks (hbr := rfl) (hno := by simp)]
  rfl

/-- Multi-iteration `CellFrame$Node` (level 5) → 4 `CellFrame$L4` → `CellFrame$Leaf` → `maskFn` → `Done`
equivalence for both `emitsAnyCellPastX` and `emitsAnyCellPastY` for any `maskFn`. -/
theorem flat_emitsAnyCellPast_node_l4_expand_equiv
    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64) :
    let mx := maskFn 7 2147483648 2147483648 2147483648 9223372036854775808 9223372036854775807 9223372036854775807 0
    let my := maskFn 7 2147483648 2147483648 9223372036854775808 2147483648 9223372036854775807 9223372036854775807 0
    Jvm.runJvm fbHooks 1100 FlatHashLifeCellStateKt_emitsAnyCellPastX_prog
      (initFBState [(0, .heapRef 0), (1, .heapRef 9)] { leafRowMaskFn := maskFn } fbPastChainJh0) =
      some (.i32 (if mx != 0 then 1 else 0)) ∧
    Jvm.runJvm fbHooks 1100 FlatHashLifeCellStateKt_emitsAnyCellPastY_prog
      (initFBState [(0, .heapRef 0), (1, .heapRef 9)] { leafRowMaskFn := maskFn } fbPastChainJh0) =
      some (.i32 (if my != 0 then 1 else 0)) := by
  intro mx my
  let hp : FlatBridgeHeap := { leafRowMaskFn := maskFn }
  refine ⟨?_, ?_⟩
  · apply Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl
    obtain ⟨ls368, hc1a, h0, h15, h33, h53, h56, h40⟩ := fb_emitsX_chain_1a hp
    obtain ⟨lsN, hc1b, hN0, hN2, hN72⟩ := fb_emitsX_chain_1b hp ls368 h0 h15 h33 h53 h56 h40
    obtain ⟨lsL, hc2, hL0, hL2, hL72⟩ := fb_emitsX_chain_2 hp lsN hN0 hN2 hN72
    obtain ⟨ls11, hc3, h11_0, h11_2, h11_72⟩ := fb_emitsX_chain_3 maskFn lsL hL0 hL2 hL72
    rw [hc1a 888, hc1b 797, hc2 599, hc3 504]
    dsimp only [mx] at *
    by_cases hm : maskFn 7 2147483648 2147483648 2147483648 9223372036854775808 9223372036854775807 9223372036854775807 0 = 0
    · simp only [hm, fb_lcmp_zero_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact fb_emitsX_chain_zero hp ls11 h11_0 h11_2 (by rw [h11_72, hm])
    · simp only [bne_iff_ne.mpr hm, ↓reduceIte]
      exact fb_emitsPast_pc11_nz FlatHashLifeCellStateKt_emitsAnyCellPastX_prog rfl rfl 496 _ hm ls11 h11_72 _ hp
  · apply Jvm.runJvm_of_runJvmValFast0 fbHooks fb_iteZero fb_iteNonZero _ _ _ _ rfl
    obtain ⟨ls368, hc1a, h0, h15, h33, h53, h56, h40⟩ := fb_emitsY_chain_1a hp
    obtain ⟨lsN, hc1b, hN0, hN2, hN72⟩ := fb_emitsY_chain_1b hp ls368 h0 h15 h33 h53 h56 h40
    obtain ⟨lsL, hc2, hL0, hL2, hL72⟩ := fb_emitsY_chain_2 hp lsN hN0 hN2 hN72
    obtain ⟨ls11, hc3, h11_0, h11_2, h11_72⟩ := fb_emitsY_chain_3 maskFn lsL hL0 hL2 hL72
    rw [hc1a 888, hc1b 797, hc2 599, hc3 504]
    dsimp only [my] at *
    by_cases hm : maskFn 7 2147483648 2147483648 9223372036854775808 2147483648 9223372036854775807 9223372036854775807 0 = 0
    · simp only [hm, fb_lcmp_zero_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact fb_emitsY_chain_zero hp ls11 h11_0 h11_2 (by rw [h11_72, hm])
    · simp only [bne_iff_ne.mpr hm, ↓reduceIte]
      exact fb_emitsPast_pc11_nz FlatHashLifeCellStateKt_emitsAnyCellPastY_prog rfl rfl 496 _ hm ls11 h11_72 _ hp

end Algorithm.KotlinJvmVerification
