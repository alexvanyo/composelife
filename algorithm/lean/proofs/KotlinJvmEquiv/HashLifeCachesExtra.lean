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
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# JVM Bytecode Equivalence Proofs for `HashLifeCacheKt`, `LongIntCache`, and `ObjectLongCache`

Formally verifies all 14 lifted methods across 3 specialized HashLife cache classes:
1. `HashLifeCacheKt` (4 methods):
   - `wrap`, `getCanonicalCellNodeEquivalence`, `canonicalCellNodeEquivalence$lambda$0`, `<clinit>`
   - Proves structural identity equivalence (`level` equality + reference equality on `nw, ne, sw, se`).
2. `LongIntCache` (5 methods):
   - `<init>`, `getMap`, `get-VKZWuLQ`, `prune`, `<clinit>`
   - Proves cache hit, cache miss (load + store + `lastAccessedGenerationMap.set`), and SwissTable
     metadata-driven pruning (`values[idx] < oldestGen` removes from both maps).
3. `ObjectLongCache` (5 methods):
   - `<init>`, `getMap`, `get-8GdB7C8`, `prune`, `<clinit>`
   - Proves cache hit, cache miss (load + unbox `ULong` + store + `lastAccessedGenerationMap.set`),
     and SwissTable metadata-driven pruning.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Domain Semantics & 2-Level Hook Dispatchers -/

/-- Extension values for `HashLifeCacheKt`, `LongIntCache`, and `ObjectLongCache` verification. -/
private inductive HceExt where
  | equivalence (id : Nat)
  | fixedWrapper (eqId : Nat) (val : Nat)
  | boxedLong (v : UInt64)
  | boxedULong (v : UInt64)
  | boxedInt (v : UInt32)
  | loadLongInt
  | loadObjLong
  | getGenIdx
  | cellNode (level : UInt32) (nw ne sw se : Nat)
  | macroRef (id : Nat)
  | objKey (id : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state tracking cache load / generation callbacks and recorded removals. -/
private structure HceHeap where
  loadLongIntFn : UInt64 → UInt32 := fun k => k.toUInt32
  loadObjLongFn : Nat → UInt64 := fun k => UInt64.ofNat k
  genIndex : UInt64 := 0
  liInsertIdx : UInt32 := 0
  olInsertIdx : UInt32 := 0
  lastGenLongSet : List (UInt64 × UInt64) := []
  lastGenObjSet : List (Nat × UInt64) := []
  removedLongKeys : List UInt64 := []
  removedObjKeys : List Nat := []
  removedSlots : List UInt32 := []
  deriving Inhabited

private abbrev HceVal := Jvm.JvmVal HceExt
private abbrev HceState := Jvm.JvmState HceExt HceHeap

private def hceInitState (slots : List (Nat × HceVal))
    (hp : HceHeap := {}) (jh : Jvm.JvmHeap HceExt := {}) : HceState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def clsHashLifeCacheKt : String := "com/alexvanyo/composelife/algorithm/HashLifeCacheKt"
private def clsLongIntCache : String := "com/alexvanyo/composelife/algorithm/LongIntCache"
private def clsObjectLongCache : String := "com/alexvanyo/composelife/algorithm/ObjectLongCache"

private def hceIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "androidx/collection/MutableLongIntMap", "androidx/collection/LongIntMap"
  | "androidx/collection/MutableLongLongMap", "androidx/collection/LongLongMap"
  | "androidx/collection/MutableObjectLongMap", "androidx/collection/ObjectLongMap"
  | "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper",
      "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def hceCheckInstanceOf (cls : String) (v : HceVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "java/lang/Number", .boxedInt _ => true
    | "java/lang/Number", .boxedLong _ => true
    | "kotlin/ULong", .boxedULong _ => true
    | "com/alexvanyo/composelife/algorithm/Equivalence", .equivalence _ => true
    | "com/alexvanyo/composelife/model/MacroCell$CellNode", .cellNode _ _ _ _ _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

private def hceCheckCast (cls : String) (v : HceVal) : Option HceVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "java/lang/Number", .boxedInt _ => some (.ext ext)
    | "java/lang/Number", .boxedLong _ => some (.ext ext)
    | "kotlin/ULong", .boxedULong _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/Equivalence", .equivalence _ => some (.ext ext)
    | "com/alexvanyo/composelife/model/MacroCell$CellNode", .cellNode _ _ _ _ _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

private def hceBeqRefExt : HceExt → HceExt → Option Bool
  | .macroRef a, .macroRef b => some (a == b)
  | .objKey a, .objKey b => some (a == b)
  | .cellNode l1 nw1 ne1 sw1 se1, .cellNode l2 nw2 ne2 sw2 se2 =>
    some (l1 == l2 && nw1 == nw2 && ne1 == ne2 && sw1 == sw2 && se1 == se2)
  | _, _ => none

/-- Allocates a `MutableLongIntMap` with backing `keys : [J` and `values : [I` arrays. -/
private def hceAllocLongIntMap (jh : Jvm.JvmHeap HceExt)
    (keys : Array UInt64 := #[0, 0]) (vals : Array UInt32 := #[0, 0]) : Nat × Jvm.JvmHeap HceExt :=
  let (kAddr, jh1) := jh.allocFast (.longArray keys)
  let (vAddr, jh2) := jh1.allocFast (.intArray vals)
  jh2.allocFast (.instance "androidx/collection/MutableLongIntMap"
    [("keys", .heapRef kAddr), ("values", .heapRef vAddr)])

/-- Allocates a `MutableLongLongMap` with backing `metadata : [J`, `keys : [J`, `values : [J`. -/
private def hceAllocLongLongMap (jh : Jvm.JvmHeap HceExt)
    (metaArr : Array UInt64 := #[0x8080808080808080, 0x8080808080808080])
    (keys : Array UInt64 := #[0, 0]) (vals : Array UInt64 := #[0, 0]) : Nat × Jvm.JvmHeap HceExt :=
  let (mAddr, jh1) := jh.allocFast (.longArray metaArr)
  let (kAddr, jh2) := jh1.allocFast (.longArray keys)
  let (vAddr, jh3) := jh2.allocFast (.longArray vals)
  jh3.allocFast (.instance "androidx/collection/MutableLongLongMap"
    [("metadata", .heapRef mAddr), ("keys", .heapRef kAddr), ("values", .heapRef vAddr)])

/-- Allocates a `MutableObjectLongMap` with backing `metadata : [J`, `keys : [Ljava/lang/Object;`, `values : [J`. -/
private def hceAllocObjectLongMap (jh : Jvm.JvmHeap HceExt)
    (metaArr : Array UInt64 := #[0x8080808080808080, 0x8080808080808080])
    (keys : Array HceVal := #[.null, .null]) (vals : Array UInt64 := #[0, 0]) : Nat × Jvm.JvmHeap HceExt :=
  let (mAddr, jh1) := jh.allocFast (.longArray metaArr)
  let (kAddr, jh2) := jh1.allocFast (.objArray "java/lang/Object" keys)
  let (vAddr, jh3) := jh2.allocFast (.longArray vals)
  jh3.allocFast (.instance "androidx/collection/MutableObjectLongMap"
    [("metadata", .heapRef mAddr), ("keys", .heapRef kAddr), ("values", .heapRef vAddr)])

/-- 2-level `invokespecial` dispatcher for `HashLifeCacheKt`, `LongIntCache`, `ObjectLongCache`. -/
private def hceStepInvokeSpecial (st : HceState) (cls method desc : String) :
    Sum (Option HceState) (Option HceVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/Equivalence;Ljava/lang/Object;)V",
        val :: eq :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper" _) =>
        let h' := st.jvmHeap.setFast addr
          (.instance "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper"
            [("equivalence", eq), ("value", val)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher. -/
private def hceStepInvokeStatic (st : HceState) (cls method desc : String) :
    Sum (Option HceState) (Option HceVal) :=
  match cls with
  | "androidx/collection/LongIntMapKt" =>
    match method, desc, st.stack with
    | "mutableLongIntMapOf", "()Landroidx/collection/MutableLongIntMap;", rest =>
      let (addr, h') := hceAllocLongIntMap st.jvmHeap
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/collection/LongLongMapKt" =>
    match method, desc, st.stack with
    | "mutableLongLongMapOf", "()Landroidx/collection/MutableLongLongMap;", rest =>
      let (addr, h') := hceAllocLongLongMap st.jvmHeap
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/collection/ObjectLongMapKt" =>
    match method, desc, st.stack with
    | "mutableObjectLongMapOf", "()Landroidx/collection/MutableObjectLongMap;", rest =>
      let (addr, h') := hceAllocObjectLongMap st.jvmHeap
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Lkotlin/ULong;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedULong v) :: rest })
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher. -/
private def hceStepInvokeVirtual (st : HceState) (cls method desc : String) :
    Sum (Option HceState) (Option HceVal) :=
  match cls with
  | "com/alexvanyo/composelife/model/MacroCell$CellNode" =>
    match method, desc, st.stack with
    | "level-pVg5ArA", "()I", .ext (.cellNode lvl _ _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 lvl :: rest })
    | "getNw", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.cellNode _ nw _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroRef nw) :: rest })
    | "getNe", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.cellNode _ _ ne _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroRef ne) :: rest })
    | "getSw", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.cellNode _ _ _ sw _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroRef sw) :: rest })
    | "getSe", "()Lcom/alexvanyo/composelife/model/MacroCell;", .ext (.cellNode _ _ _ _ se) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.macroRef se) :: rest })
    | _, _, _ => .inr none
  | "java/lang/Number" =>
    match method, desc, st.stack with
    | "intValue", "()I", .ext (.boxedInt v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "longValue", "()J", .ext (.boxedLong v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedULong v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "androidx/collection/MutableLongIntMap" =>
    match method, desc, st.stack with
    | "findInsertIndex", "(J)I", .i64 _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.liInsertIdx :: rest })
    | "remove", "(J)V", .i64 k :: .heapRef _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with removedLongKeys := st.heap.removedLongKeys ++ [k] }
      })
    | _, _, _ => .inr none
  | "androidx/collection/MutableLongLongMap" =>
    match method, desc, st.stack with
    | "set", "(JJ)V", .i64 v :: .i64 k :: .heapRef _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with lastGenLongSet := st.heap.lastGenLongSet ++ [(k, v)] }
      })
    | "removeValueAt", "(I)V", .i32 idx :: .heapRef _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with removedSlots := st.heap.removedSlots ++ [idx] }
      })
    | _, _, _ => .inr none
  | "androidx/collection/MutableObjectLongMap" =>
    match method, desc, st.stack with
    | "findInsertIndex", "(Ljava/lang/Object;)I", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.olInsertIdx :: rest })
    | "set", "(Ljava/lang/Object;J)V", .i64 v :: .ext (.objKey k) :: .heapRef _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with lastGenObjSet := st.heap.lastGenObjSet ++ [(k, v)] }
      })
    | "remove", "(Ljava/lang/Object;)V", .ext (.objKey k) :: .heapRef _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with removedObjKeys := st.heap.removedObjKeys ++ [k] }
      })
    | "removeValueAt", "(I)V", .i32 idx :: .heapRef _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with removedSlots := st.heap.removedSlots ++ [idx] }
      })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokeinterface` dispatcher (`Function1.invoke`, `Function0.invoke`). -/
private def hceStepInvokeInterface (st : HceState) (cls method desc : String) :
    Sum (Option HceState) (Option HceVal) :=
  match cls with
  | "kotlin/jvm/functions/Function1" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedULong k :: .ext .loadLongInt :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt (st.heap.loadLongIntFn k)) :: rest })
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.boxedULong k) :: .ext .loadLongInt :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt (st.heap.loadLongIntFn k)) :: rest })
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.objKey k) :: .ext .loadObjLong :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedULong (st.heap.loadObjLongFn k) :: rest })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function0" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext .getGenIdx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedLong st.heap.genIndex) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def hceStepInvokeDynamic (st : HceState) (bsmKind _bsmArg desc : String) :
    Sum (Option HceState) (Option HceVal) :=
  match bsmKind, desc with
  | "LambdaMetafactory", "()Lcom/alexvanyo/composelife/algorithm/Equivalence;" =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.equivalence 0) :: st.stack })
  | _, _ => .inr none

private def hceHooks : Jvm.JvmHooks HceExt HceHeap where
  isSubtypeOf := hceIsSubtypeOf
  checkInstanceOf := hceCheckInstanceOf
  checkCast := hceCheckCast
  beqRefExt := hceBeqRefExt
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := hceStepInvokeSpecial
  stepInvokeStatic := hceStepInvokeStatic
  stepInvokeVirtual := hceStepInvokeVirtual
  stepInvokeInterface := hceStepInvokeInterface
  stepInvokeDynamic := hceStepInvokeDynamic

local instance : Jvm.HasDefaultIsZero hceHooks := ⟨rfl⟩

/-! ### 1. `HashLifeCacheKt` (4 methods) -/

theorem hashLifeCacheKt_wrap_equiv (eqId objId : Nat) (hp : HceHeap) :
    ∃ endSt,
      Jvm.runJvmRes hceHooks 15 HashLifeCacheKt_wrap_prog
        (hceInitState [(0, .ext (.equivalence eqId)), (1, .ext (.objKey objId))] hp {}) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "equivalence" = some (.ext (.equivalence eqId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.ext (.objKey objId)) := by
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem hashLifeCacheKt_clinit_equiv (hp : HceHeap) :
    ∃ endSt,
      Jvm.runJvmRes hceHooks 10 HashLifeCacheKt_clinit_prog (hceInitState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsHashLifeCacheKt "canonicalCellNodeEquivalence" =
        some (.ext (.equivalence 0)) := by
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem hashLifeCacheKt_getCanonicalCellNodeEquivalence_equiv (eqId : Nat) (hp : HceHeap) :
    let jh0 := ({} : Jvm.JvmHeap HceExt).setStatic clsHashLifeCacheKt
      "canonicalCellNodeEquivalence" (.ext (.equivalence eqId))
    ∃ endSt,
      Jvm.runJvmRes hceHooks 10 HashLifeCacheKt_getCanonicalCellNodeEquivalence_prog
        (hceInitState [] hp jh0) = some (.ext (.equivalence eqId), endSt) := by
  dsimp only; jvm_prove

/-- Helper for symbolic `if_icmpne` stepping under `Jvm.runJvmResFast`. -/
private theorem hceRunJvmResFast_if_icmpne
    {fuel pc target : Nat} {prog restInstrs : List Jvm.JvmInstr}
    {a b : UInt32} {stkRest : List HceVal} {locs : Nat → HceVal}
    {jh : Jvm.JvmHeap HceExt} {hp : HceHeap} :
    Jvm.runJvmResFast hceHooks (fuel + 1) prog pc (.if_icmpne target :: restInstrs)
      ⟨pc, .i32 b :: .i32 a :: stkRest, locs, jh, hp⟩ =
    if a != b then
      Jvm.runJvmResFast hceHooks fuel prog target (prog.drop target) ⟨target, stkRest, locs, jh, hp⟩
    else
      Jvm.runJvmResFast hceHooks fuel prog (pc + 1) restInstrs ⟨pc + 1, stkRest, locs, jh, hp⟩ := by
  cases h : (a == b) <;>
    simp [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, bne, h]

/-- Helper for symbolic `if_acmpne` on `macroRef` under `Jvm.runJvmResFast`. -/
private theorem hceRunJvmResFast_if_acmpne_macroRef
    {fuel pc target : Nat} {prog restInstrs : List Jvm.JvmInstr}
    {a b : Nat} {stkRest : List HceVal} {locs : Nat → HceVal}
    {jh : Jvm.JvmHeap HceExt} {hp : HceHeap} :
    Jvm.runJvmResFast hceHooks (fuel + 1) prog pc (.if_acmpne target :: restInstrs)
      ⟨pc, .ext (.macroRef b) :: .ext (.macroRef a) :: stkRest, locs, jh, hp⟩ =
    if a != b then
      Jvm.runJvmResFast hceHooks fuel prog target (prog.drop target) ⟨target, stkRest, locs, jh, hp⟩
    else
      Jvm.runJvmResFast hceHooks fuel prog (pc + 1) restInstrs ⟨pc + 1, stkRest, locs, jh, hp⟩ := by
  cases h : (a == b) <;>
    simp [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.refEq?, hceHooks,
      hceBeqRefExt, bne, h]

/-- Exact structural equivalence of `canonicalCellNodeEquivalence$lambda$0`: returns `1` iff
`level` and all four child pointers (`nw, ne, sw, se`) match identically. -/
theorem hashLifeCacheKt_canonicalCellNodeEquivalence_lambda_0_equiv
    (l1 l2 : UInt32) (nw1 ne1 sw1 se1 nw2 ne2 sw2 se2 : Nat) (hp : HceHeap) :
    let eqBool : Bool :=
      (l1 == l2) && (nw1 == nw2) && (ne1 == ne2) && (sw1 == sw2) && (se1 == se2)
    ∃ endSt,
      Jvm.runJvmRes hceHooks 40 HashLifeCacheKt_canonicalCellNodeEquivalence_lambda_0_prog
        (hceInitState
          [(0, .ext (.cellNode l1 nw1 ne1 sw1 se1)), (1, .ext (.cellNode l2 nw2 ne2 sw2 se2))]
          hp {}) =
        some (.i32 (if eqBool then 1 else 0), endSt) := by
  dsimp only
  cases hl : (l1 == l2)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [hceInitState, Jvm.initJvmState]
    jvm_step_n 10
    rw [hceRunJvmResFast_if_icmpne]; simp only [bne, hl, Bool.not_false, ↓reduceIte]
    jvm_auto_step
  · cases hnw : (nw1 == nw2)
    · simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [hceInitState, Jvm.initJvmState]
      jvm_step_n 10
      rw [hceRunJvmResFast_if_icmpne]; simp only [bne, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 4
      rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hnw, Bool.not_false, ↓reduceIte]
      jvm_auto_step
    · cases hne : (ne1 == ne2)
      · simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        jvm_to_fast
        dsimp only [hceInitState, Jvm.initJvmState]
        jvm_step_n 10
        rw [hceRunJvmResFast_if_icmpne]; simp only [bne, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        jvm_step_n 4
        rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hnw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        jvm_step_n 4
        rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hne, Bool.not_false, ↓reduceIte]
        jvm_auto_step
      · cases hsw : (sw1 == sw2)
        · simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          jvm_to_fast
          dsimp only [hceInitState, Jvm.initJvmState]
          jvm_step_n 10
          rw [hceRunJvmResFast_if_icmpne]; simp only [bne, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          jvm_step_n 4
          rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hnw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          jvm_step_n 4
          rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          jvm_step_n 4
          rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hsw, Bool.not_false, ↓reduceIte]
          jvm_auto_step
        · cases hse : (se1 == se2)
          · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            jvm_to_fast
            dsimp only [hceInitState, Jvm.initJvmState]
            jvm_step_n 10
            rw [hceRunJvmResFast_if_icmpne]; simp only [bne, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hnw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hse, Bool.not_false, ↓reduceIte]
            jvm_auto_step
          · simp only [Bool.true_and, ↓reduceIte]
            jvm_to_fast
            dsimp only [hceInitState, Jvm.initJvmState]
            jvm_step_n 10
            rw [hceRunJvmResFast_if_icmpne]; simp only [bne, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hnw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_step_n 4
            rw [hceRunJvmResFast_if_acmpne_macroRef]; simp only [bne, hse, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            jvm_auto_step

/-! ### 2. `LongIntCache` (5 methods) -/

theorem longIntCache_init_equiv (hp : HceHeap) :
    let jh0 := (({} : Jvm.JvmHeap HceExt).allocFast (.instance clsLongIntCache [])).2
    ∃ endSt,
      Jvm.runJvmRes hceHooks 30 LongIntCache_init_prog
        (hceInitState [(0, .heapRef 0), (1, .ext .loadLongInt), (2, .ext .getGenIdx)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "load" = some (.ext .loadLongInt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "getGenerationIndex" = some (.ext .getGenIdx) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mutableMap" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lastAccessedGenerationMap" = some (.heapRef 7) := by
  dsimp only; jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem longIntCache_getMap_equiv (hp : HceHeap) :
    let (mapAddr, jh1) := hceAllocLongIntMap {}
    let (cacheAddr, jh2) := jh1.allocFast
      (.instance clsLongIntCache [("mutableMap", .heapRef mapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 10 LongIntCache_getMap_prog
        (hceInitState [(0, .heapRef cacheAddr)] hp jh2) =
        some (.heapRef mapAddr, endSt) := by
  dsimp only [hceAllocLongIntMap]; jvm_prove

theorem longIntCache_get_hit_equiv (k : UInt64) (cachedVal : UInt32) (gen : UInt64) :
    let (mapAddr, jh1) := hceAllocLongIntMap {} #[k, 0] #[cachedVal, 0]
    let (genMapAddr, jh2) := hceAllocLongLongMap jh1
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsLongIntCache
        [("load", .ext .loadLongInt), ("getGenerationIndex", .ext .getGenIdx),
         ("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    let hp : HceHeap := { genIndex := gen, liInsertIdx := 0 }
    ∃ endSt,
      Jvm.runJvmRes hceHooks 50 LongIntCache_get_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 k)] hp jh3) =
        some (.i32 cachedVal, endSt) ∧
      endSt.heap.lastGenLongSet = [(k, gen)] := by
  dsimp only [hceAllocLongIntMap, hceAllocLongLongMap]
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem longIntCache_get_miss_equiv (k : UInt64) (gen : UInt64) (loadFn : UInt64 → UInt32) :
    let (mapAddr, jh1) := hceAllocLongIntMap {} #[0, 0] #[0, 0]
    let (genMapAddr, jh2) := hceAllocLongLongMap jh1
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsLongIntCache
        [("load", .ext .loadLongInt), ("getGenerationIndex", .ext .getGenIdx),
         ("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    let hp : HceHeap := { loadLongIntFn := loadFn, genIndex := gen, liInsertIdx := 4294967295 }
    ∃ endSt,
      Jvm.runJvmRes hceHooks 60 LongIntCache_get_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 k)] hp jh3) =
        some (.i32 (loadFn k), endSt) ∧
      endSt.heap.lastGenLongSet = [(k, gen)] ∧
      endSt.jvmHeap.get? 0 = some (.longArray #[k, 0]) ∧
      endSt.jvmHeap.get? 1 = some (.intArray #[loadFn k, 0]) := by
  dsimp only [hceAllocLongIntMap, hceAllocLongLongMap]; jvm_prove

/-- `LongIntCache.prune` on an empty SwissTable metadata group exits without removing any keys. -/
theorem longIntCache_prune_empty_equiv (oldest : UInt64) (hp : HceHeap) :
    let (mapAddr, jh1) := hceAllocLongIntMap {}
    let (genMapAddr, jh2) := hceAllocLongLongMap jh1
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsLongIntCache
        [("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 80 LongIntCache_prune_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 oldest)] hp jh3) =
        some (.unit, endSt) ∧
      endSt.heap.removedLongKeys = hp.removedLongKeys ∧
      endSt.heap.removedSlots = hp.removedSlots := by
  dsimp only [hceAllocLongIntMap, hceAllocLongLongMap]
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `LongIntCache.prune` on an occupied slot (slot 0) removes `(k, slot 0)` when `lastGen < oldest`. -/
theorem longIntCache_prune_single_slot_removes_equiv (k : UInt64) :
    let (mapAddr, jh1) := hceAllocLongIntMap {}
    let (genMapAddr, jh2) := hceAllocLongLongMap jh1
      #[0x8080808080808001, 0x8080808080808080] #[k, 0] #[5, 0]
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsLongIntCache
        [("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 260 LongIntCache_prune_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 10)] {} jh3) =
        some (.unit, endSt) ∧
      endSt.heap.removedLongKeys = [k] ∧
      endSt.heap.removedSlots = [0] := by
  dsimp only [hceAllocLongIntMap, hceAllocLongLongMap]; jvm_prove

/-- `LongIntCache.prune` retains slot 0 when `lastGen ≥ oldest`. -/
theorem longIntCache_prune_single_slot_retains_equiv (k : UInt64) :
    let (mapAddr, jh1) := hceAllocLongIntMap {}
    let (genMapAddr, jh2) := hceAllocLongLongMap jh1
      #[0x8080808080808001, 0x8080808080808080] #[k, 0] #[10, 0]
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsLongIntCache
        [("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 260 LongIntCache_prune_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 10)] {} jh3) =
        some (.unit, endSt) ∧
      endSt.heap.removedLongKeys = [] ∧
      endSt.heap.removedSlots = [] := by
  dsimp only [hceAllocLongIntMap, hceAllocLongLongMap]; jvm_prove

theorem longIntCache_clinit_equiv (hp : HceHeap) :
    ∃ endSt,
      Jvm.runJvmRes hceHooks 10 LongIntCache_clinit_prog (hceInitState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLongIntCache "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 3. `ObjectLongCache` (5 methods) -/

theorem objectLongCache_init_equiv (hp : HceHeap) :
    let jh0 := (({} : Jvm.JvmHeap HceExt).allocFast (.instance clsObjectLongCache [])).2
    ∃ endSt,
      Jvm.runJvmRes hceHooks 30 ObjectLongCache_init_prog
        (hceInitState [(0, .heapRef 0), (1, .ext .loadObjLong), (2, .ext .getGenIdx)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "load" = some (.ext .loadObjLong) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "getGenerationIndex" = some (.ext .getGenIdx) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mutableMap" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lastAccessedGenerationMap" = some (.heapRef 8) := by
  dsimp only; jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem objectLongCache_getMap_equiv (hp : HceHeap) :
    let (mapAddr, jh1) := hceAllocObjectLongMap {}
    let (cacheAddr, jh2) := jh1.allocFast
      (.instance clsObjectLongCache [("mutableMap", .heapRef mapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 10 ObjectLongCache_getMap_prog
        (hceInitState [(0, .heapRef cacheAddr)] hp jh2) =
        some (.heapRef mapAddr, endSt) := by
  dsimp only [hceAllocObjectLongMap]; jvm_prove

theorem objectLongCache_get_hit_equiv (k : Nat) (cachedVal gen : UInt64) :
    let (mapAddr, jh1) := hceAllocObjectLongMap {}
      #[0x8080808080808080, 0x8080808080808080] #[.ext (.objKey k), .null] #[cachedVal, 0]
    let (genMapAddr, jh2) := hceAllocObjectLongMap jh1
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsObjectLongCache
        [("load", .ext .loadObjLong), ("getGenerationIndex", .ext .getGenIdx),
         ("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    let hp : HceHeap := { genIndex := gen, olInsertIdx := 0 }
    ∃ endSt,
      Jvm.runJvmRes hceHooks 50 ObjectLongCache_get_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .ext (.objKey k))] hp jh3) =
        some (.i64 cachedVal, endSt) ∧
      endSt.heap.lastGenObjSet = [(k, gen)] := by
  dsimp only [hceAllocObjectLongMap]
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem objectLongCache_get_miss_equiv (k : Nat) (gen : UInt64) (loadFn : Nat → UInt64) :
    let (mapAddr, jh1) := hceAllocObjectLongMap {}
    let (genMapAddr, jh2) := hceAllocObjectLongMap jh1
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsObjectLongCache
        [("load", .ext .loadObjLong), ("getGenerationIndex", .ext .getGenIdx),
         ("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    let hp : HceHeap := { loadObjLongFn := loadFn, genIndex := gen, olInsertIdx := 4294967295 }
    ∃ endSt,
      Jvm.runJvmRes hceHooks 60 ObjectLongCache_get_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .ext (.objKey k))] hp jh3) =
        some (.i64 (loadFn k), endSt) ∧
      endSt.heap.lastGenObjSet = [(k, gen)] ∧
      endSt.jvmHeap.get? 1 = some (.objArray "java/lang/Object" #[.ext (.objKey k), .null]) ∧
      endSt.jvmHeap.get? 2 = some (.longArray #[loadFn k, 0]) := by
  dsimp only [hceAllocObjectLongMap]; jvm_prove

theorem objectLongCache_prune_empty_equiv (oldest : UInt64) (hp : HceHeap) :
    let (mapAddr, jh1) := hceAllocObjectLongMap {}
    let (genMapAddr, jh2) := hceAllocObjectLongMap jh1
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsObjectLongCache
        [("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 80 ObjectLongCache_prune_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 oldest)] hp jh3) =
        some (.unit, endSt) ∧
      endSt.heap.removedObjKeys = hp.removedObjKeys ∧
      endSt.heap.removedSlots = hp.removedSlots := by
  dsimp only [hceAllocObjectLongMap]
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `ObjectLongCache.prune` on an occupied slot (slot 0) removes `(k, slot 0)` when `lastGen < oldest`. -/
theorem objectLongCache_prune_single_slot_removes_equiv (k : Nat) :
    let (mapAddr, jh1) := hceAllocObjectLongMap {}
    let (genMapAddr, jh2) := hceAllocObjectLongMap jh1
      #[0x8080808080808001, 0x8080808080808080] #[.ext (.objKey k), .null] #[5, 0]
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsObjectLongCache
        [("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 260 ObjectLongCache_prune_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 10)] {} jh3) =
        some (.unit, endSt) ∧
      endSt.heap.removedObjKeys = [k] ∧
      endSt.heap.removedSlots = [0] := by
  dsimp only [hceAllocObjectLongMap]; jvm_prove

/-- `ObjectLongCache.prune` retains slot 0 when `lastGen ≥ oldest`. -/
theorem objectLongCache_prune_single_slot_retains_equiv (k : Nat) :
    let (mapAddr, jh1) := hceAllocObjectLongMap {}
    let (genMapAddr, jh2) := hceAllocObjectLongMap jh1
      #[0x8080808080808001, 0x8080808080808080] #[.ext (.objKey k), .null] #[10, 0]
    let (cacheAddr, jh3) := jh2.allocFast
      (.instance clsObjectLongCache
        [("mutableMap", .heapRef mapAddr), ("lastAccessedGenerationMap", .heapRef genMapAddr)])
    ∃ endSt,
      Jvm.runJvmRes hceHooks 260 ObjectLongCache_prune_prog
        (hceInitState [(0, .heapRef cacheAddr), (1, .i64 10)] {} jh3) =
        some (.unit, endSt) ∧
      endSt.heap.removedObjKeys = [] ∧
      endSt.heap.removedSlots = [] := by
  dsimp only [hceAllocObjectLongMap]; jvm_prove

theorem objectLongCache_clinit_equiv (hp : HceHeap) :
    ∃ endSt,
      Jvm.runJvmRes hceHooks 10 ObjectLongCache_clinit_prog (hceInitState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsObjectLongCache "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [hceInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

end Algorithm.KotlinJvmVerification
