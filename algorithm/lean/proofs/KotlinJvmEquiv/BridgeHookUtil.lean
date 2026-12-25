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
def countDescArgsAux : List UInt8 → Bool → Nat → Nat
  | [], _, acc => acc
  | 41 :: _, _, acc => acc                                           -- ')'
  | 59 :: bs, true, acc => countDescArgsAux bs false (acc + 1)       -- ';'
  | _ :: bs, true, acc => countDescArgsAux bs true acc
  | 40 :: bs, false, acc => countDescArgsAux bs false acc            -- '('
  | 91 :: bs, false, acc => countDescArgsAux bs false acc            -- '['
  | 76 :: bs, false, acc => countDescArgsAux bs true acc             -- 'L'
  | _ :: bs, false, acc => countDescArgsAux bs false (acc + 1)

def countDescArgs (desc : String) : Nat :=
  countDescArgsAux desc.toUTF8.data.toList false 0

/-- Pop `n` values from the top of the operand stack, returning `(argsInCallOrder, remainingStack)`. -/
def popArgs {Ext : Type} (n : Nat) (stk : List (Jvm.JvmVal Ext)) :
    Option (List (Jvm.JvmVal Ext) × List (Jvm.JvmVal Ext)) :=
  if stk.length < n then none
  else some ((stk.take n).reverse, stk.drop n)

/-- Kernel-reducible standard subtype relation (avoids `String.startsWith` C primitive). -/
def bridgeStdIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls || supCls == "java/lang/Object" ||
  match subCls, supCls with
  | "java/lang/String", "java/lang/CharSequence"
  | "java/lang/String", "java/io/Serializable"
  | "java/lang/String", "java/lang/Comparable"
  | "java/lang/Byte", "java/lang/Number"
  | "java/lang/Byte", "java/io/Serializable"
  | "java/lang/Byte", "java/lang/Comparable"
  | "java/lang/Boolean", "java/io/Serializable"
  | "java/lang/Boolean", "java/lang/Comparable"
  | "java/lang/Integer", "java/lang/Number"
  | "java/lang/Integer", "java/io/Serializable"
  | "java/lang/Integer", "java/lang/Comparable"
  | "java/lang/Long", "java/lang/Number"
  | "java/lang/Long", "java/io/Serializable"
  | "java/lang/Long", "java/lang/Comparable"
  | "java/lang/Number", "java/io/Serializable"
  | "[Ljava/lang/String;", "[Ljava/lang/Object;"
  | "[Ljava/lang/String;", "java/lang/Cloneable"
  | "[Ljava/lang/String;", "java/io/Serializable" => true
  | _, _ => false

/-- Build a `Jvm.JvmHooks` from high-level call-order argument dispatchers. -/
def mkSimpleHooks {Ext Heap : Type}
    (isSubtypeOf : String → String → Bool := bridgeStdIsSubtypeOf)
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
      Option (Option (Jvm.JvmVal Ext) × Jvm.JvmHeap Ext × Heap) := fun _ _ _ _ _ => none)
    (formatConcatArgExt : Jvm.JvmHeap Ext → Heap → Jvm.JvmVal Ext → Option String := fun _ _ _ => none) :
    Jvm.JvmHooks Ext Heap where
  isSubtypeOf := isSubtypeOf
  beqRefExt := beqRefExt
  formatConcatArgExt := formatConcatArgExt
  checkInstanceOf cls v :=
    match v with
    | .ext e => instanceOfExt e cls
    | .null | .unit | .uninit | .i32 _ | .i64 _ | .f32 _ | .f64 _ | .bool _ | .heapRef _ | .allocRef _ => false
    | .boxedBool _ => bridgeStdIsSubtypeOf "java/lang/Boolean" cls
    | .boxedByte _ => bridgeStdIsSubtypeOf "java/lang/Byte" cls
    | .boxedInt _ => bridgeStdIsSubtypeOf "java/lang/Integer" cls
    | .boxedLong _ => bridgeStdIsSubtypeOf "java/lang/Long" cls
    | .boxedUByte _ => cls == "kotlin/UByte" || cls == "java/lang/Object" || cls == "java/lang/Comparable"
    | .boxedUInt _ => cls == "kotlin/UInt" || cls == "java/lang/Object" || cls == "java/lang/Comparable"
    | .boxedULong _ => cls == "kotlin/ULong" || cls == "java/lang/Object" || cls == "java/lang/Comparable"
    | .pair _ _ => cls == "kotlin/Pair" || cls == "java/lang/Object" || cls == "java/io/Serializable"
    | .str _ => bridgeStdIsSubtypeOf "java/lang/String" cls
    | .classRef _ => Jvm.defaultIsSubtypeOf "java/lang/Class" cls
    | .strArr _ => bridgeStdIsSubtypeOf "[Ljava/lang/String;" cls
  checkCast cls v :=
    match v with
    | .null => some .null
    | .ext e => if cls == "java/lang/Object" then some (.ext e) else checkCastExt cls e
    | .boxedBool _ => if bridgeStdIsSubtypeOf "java/lang/Boolean" cls then some v else none
    | .boxedByte _ => if bridgeStdIsSubtypeOf "java/lang/Byte" cls then some v else none
    | .boxedInt _ => if bridgeStdIsSubtypeOf "java/lang/Integer" cls then some v else none
    | .boxedLong _ => if bridgeStdIsSubtypeOf "java/lang/Long" cls then some v else none
    | .boxedUByte _ => if cls == "kotlin/UByte" || cls == "java/lang/Object" || cls == "java/lang/Comparable" then some v else none
    | .boxedUInt _ => if cls == "kotlin/UInt" || cls == "java/lang/Object" || cls == "java/lang/Comparable" then some v else none
    | .boxedULong _ => if cls == "kotlin/ULong" || cls == "java/lang/Object" || cls == "java/lang/Comparable" then some v else none
    | .pair _ _ => if cls == "kotlin/Pair" || cls == "java/lang/Object" || cls == "java/io/Serializable" then some v else none
    | .str _ => if bridgeStdIsSubtypeOf "java/lang/String" cls then some v else none
    | .classRef _ => if Jvm.defaultIsSubtypeOf "java/lang/Class" cls then some v else none
    | .strArr _ => if bridgeStdIsSubtypeOf "[Ljava/lang/String;" cls then some v else none
    | _ => none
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
          match args with
          | .heapRef addr :: _ =>
            match st.jvmHeap.get? addr with
            | some (.instance objCls _) =>
              if cls == "java/lang/Object" || objCls == cls || isSubtypeOf objCls cls then
                .inl (some { st with pc := st.pc + 1, stack := rest })
              else .inr none
            | _ => .inr none
          | _ => .inr none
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

theorem mkSimpleHooks_stepInvokeVirtual_some {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {ret : Jvm.JvmVal Ext}
    {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hcall : invokeVirtual st cls method desc args = some (some ret, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic
      formatConcatArgExt).stepInvokeVirtual st cls method desc =
    .inl (some { st with
      pc := st.pc + 1
      stack := ret :: rest
      jvmHeap := jh'
      heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]
  dsimp only
  rw [hcall]

theorem mkSimpleHooks_stepInvokeInterface_some {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {ret : Jvm.JvmVal Ext}
    {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc + 1) st.stack = some (args, rest))
    (hcall : invokeInterface st cls method desc args = some (some ret, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic
      formatConcatArgExt).stepInvokeInterface st cls method desc =
    .inl (some { st with
      pc := st.pc + 1
      stack := ret :: rest
      jvmHeap := jh'
      heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]
  dsimp only
  rw [hcall]

theorem mkSimpleHooks_stepInvokeStatic_some {Ext Heap : Type}
    {isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic invokeVirtual
     invokeInterface invokeSpecial invokeStatic invokeDynamic formatConcatArgExt}
    {st : Jvm.JvmState Ext Heap} {cls method desc : String}
    {args rest : List (Jvm.JvmVal Ext)} {ret : Jvm.JvmVal Ext}
    {jh' : Jvm.JvmHeap Ext} {hp' : Heap}
    (hpop : popArgs (countDescArgs desc) st.stack = some (args, rest))
    (hcall : invokeStatic st cls method desc args = some (some ret, jh', hp')) :
    (mkSimpleHooks isSubtypeOf instanceOfExt checkCastExt beqRefExt getStatic
      invokeVirtual invokeInterface invokeSpecial invokeStatic invokeDynamic
      formatConcatArgExt).stepInvokeStatic st cls method desc =
    .inl (some { st with
      pc := st.pc + 1
      stack := ret :: rest
      jvmHeap := jh'
      heap := hp' }) := by
  dsimp only [mkSimpleHooks]
  rw [hpop]
  dsimp only
  rw [hcall]

/-- Format a Compose `IntOffset` (`UInt64`) as `"(x, y)"`, matching `IntOffset.toString()`. -/
def formatPackedOffset (p : UInt64) : String :=
  "(" ++ Jvm.i32ToDecimalString (p >>> 32).toUInt32 ++ ", " ++
    Jvm.i32ToDecimalString p.toUInt32 ++ ")"

private def joinBridgeStrings (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinBridgeStrings sep xs

/-- Format a `Set<IntOffset>` as `"[elem1, elem2, ...]"`, matching `AbstractCollection.toString()`. -/
def formatOffsetSet (cells : List UInt64) : String :=
  "[" ++ joinBridgeStrings ", " (cells.map formatPackedOffset) ++ "]"

end Algorithm.KotlinJvmVerification
