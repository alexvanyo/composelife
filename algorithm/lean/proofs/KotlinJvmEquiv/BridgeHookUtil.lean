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

namespace Algorithm.KotlinJvmVerification

/-- Count the number of parameter slots in a JVM method descriptor `(params)ret`. -/
def countDescArgsAux : List Char → Bool → Nat → Nat
  | [], _, acc => acc
  | ')' :: _, _, acc => acc
  | ';' :: cs, true, acc => countDescArgsAux cs false (acc + 1)
  | _ :: cs, true, acc => countDescArgsAux cs true acc
  | '(' :: cs, false, acc => countDescArgsAux cs false acc
  | '[' :: cs, false, acc => countDescArgsAux cs false acc
  | 'L' :: cs, false, acc => countDescArgsAux cs true acc
  | _ :: cs, false, acc => countDescArgsAux cs false (acc + 1)

def countDescArgs (desc : String) : Nat :=
  countDescArgsAux desc.toList false 0

/-- Pop `n` values from the top of the operand stack, returning `(argsInCallOrder, remainingStack)`. -/
def popArgs {Ext : Type} (n : Nat) (stk : List (Jvm.JvmVal Ext)) :
    Option (List (Jvm.JvmVal Ext) × List (Jvm.JvmVal Ext)) :=
  if stk.length < n then none
  else some ((stk.take n).reverse, stk.drop n)

/-- Build a `Jvm.JvmHooks` from high-level call-order argument dispatchers. -/
def mkSimpleHooks {Ext Heap : Type}
    (isSubtypeOf : String → String → Bool := Jvm.defaultIsSubtypeOf)
    (instanceOfExt : Ext → String → Bool := fun _ _ => false)
    (checkCastExt : String → Ext → Option (Jvm.JvmVal Ext) := fun _ _ => none)
    (beqRefExt : Ext → Ext → Option Bool := fun _ _ => none)
    (getStatic : Jvm.JvmState Ext Heap → String → String → String → Option (Jvm.JvmVal Ext) :=
      fun st cls field _ => st.jvmHeap.getStatic? cls field)
    (invokeVirtual : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap) := fun _ _ _ _ _ => none)
    (invokeInterface : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap) := fun _ _ _ _ _ => none)
    (invokeSpecial : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap) := fun _ _ _ _ _ => none)
    (invokeStatic : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap) := fun _ _ _ _ _ => none)
    (invokeDynamic : Jvm.JvmState Ext Heap → String → String → String → List (Jvm.JvmVal Ext) →
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap) := fun _ _ _ _ _ => none) :
    Jvm.JvmHooks Ext Heap where
  isSubtypeOf := isSubtypeOf
  beqRefExt := beqRefExt
  checkInstanceOf cls v :=
    match v with
    | .ext e => instanceOfExt e cls
    | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match v with
    | .null => some .null
    | .ext e => if cls == "java/lang/Object" then some (.ext e) else checkCastExt cls e
    | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic := getStatic
  stepInvokeVirtual st cls method desc :=
    match popArgs (countDescArgs desc + 1) st.stack with
    | none => .inr none
    | some (args, rest) =>
      match invokeVirtual st cls method desc args with
      | some (ret?, jh', hp') =>
        let stk' := match ret? with | some v => v :: rest | none => rest
        .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := jh', heap := hp' })
      | none => .inr none
  stepInvokeInterface st cls method desc :=
    match popArgs (countDescArgs desc + 1) st.stack with
    | none => .inr none
    | some (args, rest) =>
      match invokeInterface st cls method desc args with
      | some (ret?, jh', hp') =>
        let stk' := match ret? with | some v => v :: rest | none => rest
        .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := jh', heap := hp' })
      | none => .inr none
  stepInvokeSpecial st cls method desc :=
    match popArgs (countDescArgs desc + 1) st.stack with
    | none => .inr none
    | some (args, rest) =>
      match invokeSpecial st cls method desc args with
      | some (ret?, jh', hp') =>
        let stk' := match ret? with | some v => v :: rest | none => rest
        .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := jh', heap := hp' })
      | none =>
        if method == "<init>" &&
            (cls == "java/lang/Object" || cls == "java/lang/IllegalStateException" ||
             cls == "java/lang/IllegalArgumentException" || cls == "java/util/NoSuchElementException" ||
             cls == "java/lang/UnsupportedOperationException" || cls == "kotlin/NoWhenBranchMatchedException") then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
  stepInvokeStatic st cls method desc :=
    match popArgs (countDescArgs desc) st.stack with
    | none => .inr none
    | some (args, rest) =>
      match invokeStatic st cls method desc args with
      | some (ret?, jh', hp') =>
        let stk' := match ret? with | some v => v :: rest | none => rest
        .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := jh', heap := hp' })
      | none => .inr none
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match popArgs (countDescArgs desc) st.stack with
    | none => .inr none
    | some (args, rest) =>
      match invokeDynamic st bsmKind bsmArg desc args with
      | some (ret?, jh', hp') =>
        let stk' := match ret? with | some v => v :: rest | none => rest
        .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := jh', heap := hp' })
      | none => .inr none

/-- Helper lemma: JVM `i2l` followed by `& 0xFFFFFFFF` equals zero-extension `UInt32.toUInt64`. -/
theorem i2l_and_low32 (x : UInt32) :
    (UInt64.ofBitVec (x.toBitVec.signExtend 64) &&& 4294967295) = x.toUInt64 := by
  cases x with | ofBitVec xb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  by_cases hlt : i < 32
  · have hmask : (4294967295#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
    simp [hlt, hmask, BitVec.getElem_signExtend]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hlt
    have hzero : xb.getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le xb.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hmask, hzero]

/-- Helper lemma: JVM `i2l` followed by `<< 32` equals `UInt32.toUInt64 << 32`. -/
theorem i2l_shl32 (x : UInt32) :
    (UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32) = (x.toUInt64 <<< 32) := by
  cases x with | ofBitVec xb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change ((xb.signExtend 64) <<< (32 : Nat))[i] = ((xb.setWidth 64) <<< (32 : Nat))[i]
  by_cases hlt : i < 32
  · simp [hlt]
  · have hsub : i - 32 < 32 := by omega
    simp [hlt, hsub, BitVec.getElem_signExtend, BitVec.getElem_setWidth]

/-- Helper lemma: `(x.toUInt64 &&& 4294967295) = x.toUInt64` for any `UInt32`. -/
theorem u32_toUInt64_and_low32 (x : UInt32) :
    (x.toUInt64 &&& 4294967295) = x.toUInt64 := by
  rw [← i2l_and_low32 x]
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp [BitVec.getElem_and]

end Algorithm.KotlinJvmVerification
