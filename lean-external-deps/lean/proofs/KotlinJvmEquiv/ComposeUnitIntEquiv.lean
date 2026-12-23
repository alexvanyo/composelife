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
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.JvmVerification
open ExternalDeps.KotlinJvmBytecode

/-!
# Compose Unit Integer & Enum JVM Bytecode Equivalence

Proves JVM bytecode equivalence for all 61 lifted Compose Unit integer & enum methods:
- `androidx/compose/ui/unit/IntOffset` (27 methods; `IntOffset_jbKt_IntOffset_prog` is in `PlatformFactories.lean`)
- `androidx/compose/ui/unit/IntOffset$Companion` (4 methods)
- `androidx/compose/ui/unit/IntSize` (21 methods)
- `androidx/compose/ui/unit/IntSize$Companion` (3 methods)
- `androidx/compose/ui/unit/LayoutDirection` (6 methods)
-/

/-- Domain extension values for Compose Unit integer & enum bytecode verification. -/
inductive CuiExt where
  | enumEntries (arrAddr : Nat)
  deriving DecidableEq, Repr, Inhabited

def beqCuiExt : CuiExt → CuiExt → Bool
  | .enumEntries a, .enumEntries b => a == b

def initCuiState (slots : List (Nat × Jvm.JvmVal CuiExt))
    (jvmHeap : Jvm.JvmHeap CuiExt := {}) : Jvm.JvmState CuiExt Unit :=
  Jvm.initJvmState slots (.i32 0) () jvmHeap

/-- Pack two 32-bit signed integers into Compose's 64-bit `IntSize` payload. -/
def packIntSize (width height : Int32) : UInt64 :=
  (width.toUInt32.toUInt64 <<< 32) ||| height.toUInt32.toUInt64

/-- Unpack width (upper 32 bits) from a 64-bit `IntSize` payload. -/
def unpackIntSizeWidth (packed : UInt64) : Int32 :=
  (packed >>> 32).toUInt32.toInt32

/-- Unpack height (lower 32 bits) from a 64-bit `IntSize` payload. -/
def unpackIntSizeHeight (packed : UInt64) : Int32 :=
  packed.toUInt32.toInt32

/-- Java `Math.round(float)`: `(int) Math.floor((double) a + 0.5)` with `NaN → 0` and saturation to `Int32`. -/
def mathRoundF32 (a : Float32) : UInt32 :=
  if a.isNaN then 0
  else Jvm.floatToI32 (a.toFloat + 0.5).floor

private def readPackedField (h : Jvm.JvmHeap CuiExt) (cls : String) (v : Jvm.JvmVal CuiExt) :
    Option UInt64 :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == cls then
        match (fields.find? (fun (f, _) => f == "packedValue")).map Prod.snd with
        | some (.i64 p) => some p
        | _ => none
      else none
    | _ => none
  | _ => none

private def checkRefIsInstance (h : Jvm.JvmHeap CuiExt) (cls : String) (v : Jvm.JvmVal CuiExt) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def equalsImplVal (h : Jvm.JvmHeap CuiExt) (cls : String) (p : UInt64)
    (other : Jvm.JvmVal CuiExt) : Option UInt32 :=
  match other with
  | .null => some 0
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == cls then
        match (fields.find? (fun (f, _) => f == "packedValue")).map Prod.snd with
        | some (.i64 q) => some (if p == q then 1 else 0)
        | _ => none
      else some 0
    | some _ => some 0
    | none => none
  | .boxedBool _ | .boxedByte _ | .boxedInt _ | .boxedLong _
  | .boxedUByte _ | .boxedUInt _ | .boxedULong _
  | .pair _ _ | .str _ | .classRef _ | .strArr _ | .ext _ => some 0
  | _ => none

/-- Self-contained JVM hooks for `IntOffset`, `IntSize`, and `LayoutDirection`. -/
def cuiHooks : Jvm.JvmHooks CuiExt Unit where
  beqExt := beqCuiExt
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "androidx/compose/ui/unit/LayoutDirection", "java/lang/Enum" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/ui/unit/IntOffset" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("packedValue", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/IntOffset$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/IntSize" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("packedValue", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/IntSize$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/LayoutDirection" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("name", .null), ("ordinal", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/unit/IntOffset", "<init>", "(J)V", .i64 p :: .heapRef addr :: rest =>
      if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/IntOffset" (.heapRef addr) then
        let h' := st.jvmHeap.writeField addr "packedValue" (.i64 p)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "androidx/compose/ui/unit/IntOffset$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef addr :: rest =>
      if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/IntOffset$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/unit/IntOffset$Companion", "<init>", "()V", .heapRef addr :: rest =>
      if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/IntOffset$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/unit/IntSize", "<init>", "(J)V", .i64 p :: .heapRef addr :: rest =>
      if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/IntSize" (.heapRef addr) then
        let h' := st.jvmHeap.writeField addr "packedValue" (.i64 p)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "androidx/compose/ui/unit/IntSize$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef addr :: rest =>
      if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/IntSize$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/unit/IntSize$Companion", "<init>", "()V", .heapRef addr :: rest =>
      if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/IntSize$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/lang/Enum", "<init>", "(Ljava/lang/String;I)V",
        ordVal :: .str name :: .heapRef addr :: rest =>
      match ordVal.asI32? with
      | some ord =>
        if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/LayoutDirection" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str name), ("ordinal", .i32 ord)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | "androidx/compose/ui/unit/LayoutDirection", "<init>", "(Ljava/lang/String;I)V",
        ordVal :: .str name :: .heapRef addr :: rest =>
      match ordVal.asI32? with
      | some ord =>
        if checkRefIsInstance st.jvmHeap "androidx/compose/ui/unit/LayoutDirection" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str name), ("ordinal", .i32 ord)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", recv :: rest =>
      match readPackedField st.jvmHeap "androidx/compose/ui/unit/IntOffset" recv with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntSize", "unbox-impl", "()J", recv :: rest =>
      match readPackedField st.jvmHeap "androidx/compose/ui/unit/IntSize" recv with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "java/lang/Object", "clone", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.objects.toList[addr]? with
      | some (.objArray elemCls elems) =>
        let (newAddr, h') := st.jvmHeap.allocFast (.objArray elemCls elems)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (unpackIntOffsetX p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (unpackIntOffsetY p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/unit/IntOffset", "copy-iSbpLlY", "(JII)J", y :: x :: p :: rest =>
      match p.asI64?, x.asI32?, y.asI32? with
      | some _, some vx, some vy =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (packIntOffset vx.toInt32 vy.toInt32) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/unit/IntOffset", "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some p =>
        let s := "(" ++ Jvm.i32ToDecimalString (unpackIntOffsetX p).toUInt32 ++ ", " ++
          Jvm.i32ToDecimalString (unpackIntOffsetY p).toUInt32 ++ ")"
        .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (p ^^^ (p >>> 32)).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: v :: rest =>
      match v.asI64? with
      | some p =>
        match equalsImplVal st.jvmHeap "androidx/compose/ui/unit/IntOffset" p other with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
        | none => .inr none
      | none => .inr none
    | "androidx/compose/ui/unit/IntSize", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/unit/IntSize", "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some p =>
        let s := Jvm.i32ToDecimalString (unpackIntSizeWidth p).toUInt32 ++ " x " ++
          Jvm.i32ToDecimalString (unpackIntSizeHeight p).toUInt32
        .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntSize", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (p ^^^ (p >>> 32)).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntSize", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: v :: rest =>
      match v.asI64? with
      | some p =>
        match equalsImplVal st.jvmHeap "androidx/compose/ui/unit/IntSize" p other with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
        | none => .inr none
      | none => .inr none
    | "java/lang/Math", "round", "(F)I", v :: rest =>
      match v.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (mathRoundF32 f) :: rest })
      | none => .inr none
    | "java/lang/Enum", "valueOf", "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;",
        .str name :: .classRef "androidx/compose/ui/unit/LayoutDirection" :: rest =>
      if name == "Ltr" || name == "Rtl" then
        match st.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" name with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      else .inr none
    | "androidx/compose/ui/unit/LayoutDirection", "$values",
        "()[Landroidx/compose/ui/unit/LayoutDirection;", rest =>
      match st.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" "Ltr",
            st.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" "Rtl" with
      | some ltr, some rtl =>
        let (arrAddr, h') :=
          st.jvmHeap.allocFast (.objArray "androidx/compose/ui/unit/LayoutDirection" #[ltr, rtl])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "kotlin/enums/EnumEntriesKt", "enumEntries", "([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;",
        .heapRef arrAddr :: rest =>
      match st.jvmHeap.objects.toList[arrAddr]? with
      | some (.objArray _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.enumEntries arrAddr) :: rest })
      | _ => .inr none
    | _, _, _, _ => .inr none

/-! ### Bit-level Packing, Unpacking & Fast-Step Lemmas -/

private theorem cui_signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64).toBitVec =
      BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := by rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem cui_lshr32_toUInt32 (p : UInt64) :
    (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (p >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32.toBitVec =
      BitVec.setWidth 32 (p.toBitVec.sshiftRight 32) := by rfl
  have h2 : (p >>> 32).toUInt32.toBitVec = BitVec.setWidth 32 (p.toBitVec >>> (32 : Nat)) := by rfl
  rw [h1, h2]
  ext i hi
  have hlt64 : i < 64 := by omega
  have hltAdd : 32 + i < 64 := by omega
  simp [BitVec.getElem_setWidth, BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight, hlt64, hltAdd]

private theorem cui_and_low32_toUInt32 (p : UInt64) :
    (p &&& 4294967295).toUInt32 = p.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  have h1 : (p &&& 4294967295).toUInt32.toBitVec =
      BitVec.setWidth 32 (p.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32)) := by rfl
  have h2 : p.toUInt32.toBitVec = BitVec.setWidth 32 p.toBitVec := by rfl
  rw [h1, h2]
  ext i hi
  have hlt64 : i < 64 := by omega
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, hlt64, decide_true, Bool.and_true]

private theorem cui_pack_raw_intOffset (x y : UInt32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 x.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      y.toUInt64 =
    packIntOffset x.toInt32 y.toInt32 := by
  rw [cui_signExtend_u32_shl32]
  rfl

private theorem cui_pack_raw_intSize (w h : UInt32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 w.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      h.toUInt64 =
    packIntSize w.toInt32 h.toInt32 := by
  rw [cui_signExtend_u32_shl32]
  rfl

private theorem cui_toUInt32_ne_zero {x : Int32} (hx : x ≠ 0) :
    (x.toUInt32 == 0) = false := by
  cases h : (x.toUInt32 == 0) with
  | false => rfl
  | true =>
    exfalso
    apply hx
    have h0 : x.toUInt32 = 0 := beq_iff_eq.mp h
    have h1 : x = x.toUInt32.toInt32 := rfl
    rw [h1, h0]
    rfl

private instance : Jvm.HasDefaultIsZero cuiHooks := ⟨rfl⟩

private theorem cui_runJvmResFast_irem {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal CuiExt)} {locs : Nat → Jvm.JvmVal CuiExt}
    {jh : Jvm.JvmHeap CuiExt} {hp : Unit} (hb : (b == 0) = false) :
    Jvm.runJvmResFast cuiHooks (f + 1) prog pc (.irem :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast cuiHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (UInt32.ofBitVec (a.toBitVec.srem b.toBitVec)) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cuiHooks rfl (by simp)
    (by
      change (match Jvm.jvmI32Rem a b with
        | some res => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 res :: srest) locs jh hp))
        | none => Sum.inr none) = _
      simp only [Jvm.jvmI32Rem, hb, Bool.false_eq_true, ↓reduceIte]) rfl

private theorem cui_runJvmResFast_idiv {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal CuiExt)} {locs : Nat → Jvm.JvmVal CuiExt}
    {jh : Jvm.JvmHeap CuiExt} {hp : Unit} (hb : (b == 0) = false) :
    Jvm.runJvmResFast cuiHooks (f + 1) prog pc (.idiv :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast cuiHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (UInt32.ofBitVec (a.toBitVec.sdiv b.toBitVec)) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cuiHooks rfl (by simp)
    (by
      change (match Jvm.jvmI32Div a b with
        | some res => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 res :: srest) locs jh hp))
        | none => Sum.inr none) = _
      simp only [Jvm.jvmI32Div, hb, Bool.false_eq_true, ↓reduceIte]) rfl

private theorem cui_evalConcat_intOffset (x y : UInt32) :
    Jvm.evalMakeConcatWithConstants (Ext := CuiExt) "(\x01, \x01)" "(II)Ljava/lang/String;"
      [.i32 y, .i32 x] (fun _ => none) =
      some ("(" ++ Jvm.i32ToDecimalString x ++ ", " ++ Jvm.i32ToDecimalString y ++ ")", []) := by
  have hlist : "(\x01, \x01)".toList = ['(', Char.ofNat 1, ',', ' ', Char.ofNat 1, ')'] := by decide
  have htags : Jvm.parseMethodParamTags "(II)Ljava/lang/String;" = ['I', 'I'] := by decide
  unfold Jvm.evalMakeConcatWithConstants
  rw [htags, hlist]
  change some ("(" ++ (Jvm.i32ToDecimalString x ++ ("," ++ (" " ++ (Jvm.i32ToDecimalString y ++ (")" ++ ""))))), []) = _
  have hcs : "," ++ " " = ", " := rfl
  simp only [String.append_empty, ← String.append_assoc, hcs]

private theorem cui_evalConcat_intSize (w h : UInt32) :
    Jvm.evalMakeConcatWithConstants (Ext := CuiExt) "\x01 x \x01" "(II)Ljava/lang/String;"
      [.i32 h, .i32 w] (fun _ => none) =
      some (Jvm.i32ToDecimalString w ++ " x " ++ Jvm.i32ToDecimalString h, []) := by
  have hlist : "\x01 x \x01".toList = [Char.ofNat 1, ' ', 'x', ' ', Char.ofNat 1] := by decide
  have htags : Jvm.parseMethodParamTags "(II)Ljava/lang/String;" = ['I', 'I'] := by decide
  unfold Jvm.evalMakeConcatWithConstants
  rw [htags, hlist]
  change some (Jvm.i32ToDecimalString w ++ (" " ++ ("x" ++ (" " ++ (Jvm.i32ToDecimalString h ++ "")))), []) = _
  have hxs : " " ++ "x" ++ " " = " x " := rfl
  simp only [String.append_empty, ← String.append_assoc, hxs]

private theorem cui_runJvmResFast_concatIntOffset {f pc : Nat} {prog rest : List JvmInstr}
    {x y : UInt32} {locs : Nat → Jvm.JvmVal CuiExt} {jh : Jvm.JvmHeap CuiExt} {hp : Unit} :
    Jvm.runJvmResFast cuiHooks (f + 1) prog pc
        (.invokedynamic "makeConcatWithConstants" "(\x01, \x01)" "(II)Ljava/lang/String;" :: rest)
        ⟨pc, [.i32 y, .i32 x], locs, jh, hp⟩ =
      Jvm.runJvmResFast cuiHooks f prog (pc + 1) rest
        ⟨pc + 1, [.str ("(" ++ Jvm.i32ToDecimalString x ++ ", " ++ Jvm.i32ToDecimalString y ++ ")")],
          locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cuiHooks rfl (by simp)
    (by
      change (match Jvm.evalMakeConcatWithConstants (Ext := CuiExt)
          "(\x01, \x01)" "(II)Ljava/lang/String;" [.i32 y, .i32 x] (fun _ => none) with
        | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.str s :: stk') locs jh hp))
        | none => Sum.inr none) = _
      rw [cui_evalConcat_intOffset]) rfl

private theorem cui_runJvmResFast_concatIntSize {f pc : Nat} {prog rest : List JvmInstr}
    {w h : UInt32} {locs : Nat → Jvm.JvmVal CuiExt} {jh : Jvm.JvmHeap CuiExt} {hp : Unit} :
    Jvm.runJvmResFast cuiHooks (f + 1) prog pc
        (.invokedynamic "makeConcatWithConstants" "\x01 x \x01" "(II)Ljava/lang/String;" :: rest)
        ⟨pc, [.i32 h, .i32 w], locs, jh, hp⟩ =
      Jvm.runJvmResFast cuiHooks f prog (pc + 1) rest
        ⟨pc + 1, [.str (Jvm.i32ToDecimalString w ++ " x " ++ Jvm.i32ToDecimalString h)],
          locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cuiHooks rfl (by simp)
    (by
      change (match Jvm.evalMakeConcatWithConstants (Ext := CuiExt)
          "\x01 x \x01" "(II)Ljava/lang/String;" [.i32 h, .i32 w] (fun _ => none) with
        | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.str s :: stk') locs jh hp))
        | none => Sum.inr none) = _
      rw [cui_evalConcat_intSize]) rfl

/-! ### Part 1: `androidx/compose/ui/unit/IntOffset` (27 methods) -/

/-- 1/61: `IntOffset.getPackedValue()J` reads the `packedValue` instance field. -/
theorem intOffset_getPackedValue_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_getPackedValue_prog
        (initCuiState [(0, .heapRef 0)] h0) = some (.i64 p, endSt) := by
  intro h0
  jvm_prove

/-- 2/61: `IntOffset.getX-impl(J)I` extracts the upper 32 bits as signed `Int32`. -/
theorem intOffset_getX_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntOffset_getX_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntOffsetX p).toUInt32, endSt) := by
  have hx : (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (unpackIntOffsetX p).toUInt32 := by
    rw [cui_lshr32_toUInt32]; rfl
  rw [← hx]
  jvm_prove

/-- 3/61: `IntOffset.getX$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intOffset_getX_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 5 IntOffset_getX_annotations_prog
        (initCuiState []) = some (.unit, endSt) := by
  jvm_prove

/-- 4/61: `IntOffset.getY-impl(J)I` extracts the lower 32 bits as signed `Int32`. -/
theorem intOffset_getY_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntOffset_getY_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntOffsetY p).toUInt32, endSt) := by
  have hy : (p &&& 4294967295).toUInt32 = (unpackIntOffsetY p).toUInt32 := by
    rw [cui_and_low32_toUInt32]; rfl
  rw [← hy]
  jvm_prove

/-- 5/61: `IntOffset.getY$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intOffset_getY_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 5 IntOffset_getY_annotations_prog
        (initCuiState []) = some (.unit, endSt) := by
  jvm_prove

/-- 6/61: `IntOffset.component1-impl(J)I` delegates to `getX-impl(J)I`. -/
theorem intOffset_component1_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_component1_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntOffsetX p).toUInt32, endSt) := by
  jvm_prove

/-- 7/61: `IntOffset.component2-impl(J)I` delegates to `getY-impl(J)I`. -/
theorem intOffset_component2_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_component2_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntOffsetY p).toUInt32, endSt) := by
  jvm_prove

/-- 8/61: `IntOffset.copy-iSbpLlY(JII)J` packs the replacement `(x, y)` coordinates. -/
theorem intOffset_copy_equiv (p : UInt64) (x y : Int32) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 30 IntOffset_copy_prog
        (initCuiState [(0, .i64 p), (2, .i32 x.toUInt32), (3, .i32 y.toUInt32)]) =
        some (.i64 (packIntOffset x y), endSt) := by
  have hpack :
      (UInt64.ofBitVec (BitVec.signExtend 64 x.toUInt32.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        y.toUInt32.toUInt64 =
      packIntOffset x y := by
    rw [cui_signExtend_u32_shl32]; rfl
  rw [← hpack]
  jvm_prove

/-- 9/61: `IntOffset.copy-iSbpLlY$default(JIIILjava/lang/Object;)J` defaults `x` when `mask & 1 ≠ 0`
and `y` when `mask & 2 ≠ 0`. -/
theorem intOffset_copy_default_equiv (p : UInt64) (x y : Int32) (mask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 50 IntOffset_copy_iSbpLlY_default_prog
        (initCuiState [(0, .i64 p), (2, .i32 x.toUInt32), (3, .i32 y.toUInt32),
          (4, .i32 mask), (5, .null)]) =
        some (.i64 (packIntOffset
          (if mask &&& 1 == 0 then x else unpackIntOffsetX p)
          (if mask &&& 2 == 0 then y else unpackIntOffsetY p)), endSt) := by
  have hx : (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32.toInt32 =
      unpackIntOffsetX p := by
    rw [cui_lshr32_toUInt32]; rfl
  have hy : (p &&& 4294967295).toUInt32.toInt32 = unpackIntOffsetY p := by
    rw [cui_and_low32_toUInt32]; rfl
  cases hm1 : (mask &&& 1 == 0) <;> cases hm2 : (mask &&& 2 == 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← hx, ← hy]
    jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_fallthrough cuiHooks hm1]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_fallthrough cuiHooks hm2]
    jvm_auto_step
  · rw [← hx]
    jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_fallthrough cuiHooks hm1]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_branch cuiHooks (beq_iff_eq.mp hm2)]
    dsimp only [IntOffset_copy_iSbpLlY_default_prog, List.drop]
    jvm_auto_step
  · rw [← hy]
    jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_branch cuiHooks (beq_iff_eq.mp hm1)]
    dsimp only [IntOffset_copy_iSbpLlY_default_prog, List.drop]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_fallthrough cuiHooks hm2]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_branch cuiHooks (beq_iff_eq.mp hm1)]
    dsimp only [IntOffset_copy_iSbpLlY_default_prog, List.drop]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_branch cuiHooks (beq_iff_eq.mp hm2)]
    dsimp only [IntOffset_copy_iSbpLlY_default_prog, List.drop]
    jvm_auto_step

/-- 10/61: `IntOffset.minus-qkQi6aY(JJ)J` subtracts `(x, y)` componentwise modulo `2^32`. -/
theorem intOffset_minus_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 80 IntOffset_minus_prog
        (initCuiState [(0, .i64 a), (2, .i64 b)]) =
        some (.i64 (packIntOffset
          (unpackIntOffsetX a - unpackIntOffsetX b)
          (unpackIntOffsetY a - unpackIntOffsetY b)), endSt) := by
  have hres :
      (UInt64.ofBitVec
        (BitVec.signExtend 64
          ((UInt64.ofBitVec (a.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 -
            (UInt64.ofBitVec (b.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32).toBitVec) <<<
          ((32 : UInt32) &&& 63).toUInt64) |||
      ((a &&& 4294967295).toUInt32 - (b &&& 4294967295).toUInt32).toUInt64 =
      packIntOffset (unpackIntOffsetX a - unpackIntOffsetX b)
        (unpackIntOffsetY a - unpackIntOffsetY b) := by
    rw [cui_lshr32_toUInt32, cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_and_low32_toUInt32,
      cui_pack_raw_intOffset]
    rfl
  rw [← hres]
  jvm_prove

/-- 11/61: `IntOffset.plus-qkQi6aY(JJ)J` adds `(x, y)` componentwise modulo `2^32`. -/
theorem intOffset_plus_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 80 IntOffset_plus_prog
        (initCuiState [(0, .i64 a), (2, .i64 b)]) =
        some (.i64 (packIntOffset
          (unpackIntOffsetX a + unpackIntOffsetX b)
          (unpackIntOffsetY a + unpackIntOffsetY b)), endSt) := by
  have hres :
      (UInt64.ofBitVec
        (BitVec.signExtend 64
          ((UInt64.ofBitVec (a.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 +
            (UInt64.ofBitVec (b.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32).toBitVec) <<<
          ((32 : UInt32) &&& 63).toUInt64) |||
      ((a &&& 4294967295).toUInt32 + (b &&& 4294967295).toUInt32).toUInt64 =
      packIntOffset (unpackIntOffsetX a + unpackIntOffsetX b)
        (unpackIntOffsetY a + unpackIntOffsetY b) := by
    rw [cui_lshr32_toUInt32, cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_and_low32_toUInt32,
      cui_pack_raw_intOffset]
    rfl
  rw [← hres]
  jvm_prove

/-- 12/61: `IntOffset.unaryMinus-nOcc-ac(J)J` negates `(x, y)` componentwise modulo `2^32`. -/
theorem intOffset_unaryMinus_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 60 IntOffset_unaryMinus_prog
        (initCuiState [(0, .i64 a)]) =
        some (.i64 (packIntOffset (-unpackIntOffsetX a) (-unpackIntOffsetY a)), endSt) := by
  have hres :
      (UInt64.ofBitVec
        (BitVec.signExtend 64
          (-(UInt64.ofBitVec (a.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32).toBitVec) <<<
          ((32 : UInt32) &&& 63).toUInt64) |||
      (-(a &&& 4294967295).toUInt32).toUInt64 =
      packIntOffset (-unpackIntOffsetX a) (-unpackIntOffsetY a) := by
    rw [cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_pack_raw_intOffset]
    rfl
  rw [← hres]
  jvm_prove

/-- 13/61: `IntOffset.times-Bjo55l4(JF)J` scales `(x, y)` by `operand : Float32` and rounds via `Math.round`. -/
theorem intOffset_times_equiv (p : UInt64) (operand : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 70 IntOffset_times_prog
        (initCuiState [(0, .i64 p), (2, .f32 operand)]) =
        some (.i64 (packIntOffset
          (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetX p).toUInt32 * operand)).toInt32
          (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetY p).toUInt32 * operand)).toInt32), endSt) := by
  have hres :
      (UInt64.ofBitVec
        (BitVec.signExtend 64
          (mathRoundF32
            (Jvm.i32ToFloat32 (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 *
              operand)).toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      (mathRoundF32 (Jvm.i32ToFloat32 (p &&& 4294967295).toUInt32 * operand)).toUInt64 =
      packIntOffset
        (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetX p).toUInt32 * operand)).toInt32
        (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetY p).toUInt32 * operand)).toInt32 := by
    rw [cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_pack_raw_intOffset]
    rfl
  rw [← hres]
  jvm_prove

/-- 14/61: `IntOffset.div-Bjo55l4(JF)J` divides `(x, y)` by `operand : Float32` and rounds via `Math.round`. -/
theorem intOffset_div_equiv (p : UInt64) (operand : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 70 IntOffset_div_prog
        (initCuiState [(0, .i64 p), (2, .f32 operand)]) =
        some (.i64 (packIntOffset
          (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetX p).toUInt32 / operand)).toInt32
          (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetY p).toUInt32 / operand)).toInt32), endSt) := by
  have hres :
      (UInt64.ofBitVec
        (BitVec.signExtend 64
          (mathRoundF32
            (Jvm.i32ToFloat32 (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 /
              operand)).toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      (mathRoundF32 (Jvm.i32ToFloat32 (p &&& 4294967295).toUInt32 / operand)).toUInt64 =
      packIntOffset
        (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetX p).toUInt32 / operand)).toInt32
        (mathRoundF32 (Jvm.i32ToFloat32 (unpackIntOffsetY p).toUInt32 / operand)).toInt32 := by
    rw [cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_pack_raw_intOffset]
    rfl
  rw [← hres]
  jvm_prove

/-- 15/61: `IntOffset.rem-Bjo55l4(JI)J` computes signed 32-bit remainder componentwise for non-zero `operand`. -/
theorem intOffset_rem_equiv (p : UInt64) (operand : Int32) (hb : operand ≠ 0) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 60 IntOffset_rem_prog
        (initCuiState [(0, .i64 p), (2, .i32 operand.toUInt32)]) =
        some (.i64 (packIntOffset
          (UInt32.ofBitVec ((unpackIntOffsetX p).toUInt32.toBitVec.srem operand.toUInt32.toBitVec)).toInt32
          (UInt32.ofBitVec ((unpackIntOffsetY p).toUInt32.toBitVec.srem operand.toUInt32.toBitVec)).toInt32),
          endSt) := by
  have hbnz : (operand.toUInt32 == 0) = false := cui_toUInt32_ne_zero hb
  let rx : UInt32 := UInt32.ofBitVec
    ((UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32.toBitVec.srem
      operand.toUInt32.toBitVec)
  let ry : UInt32 := UInt32.ofBitVec ((p &&& 4294967295).toUInt32.toBitVec.srem operand.toUInt32.toBitVec)
  have hres :
      (UInt64.ofBitVec (BitVec.signExtend 64 rx.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        ry.toUInt64 =
      packIntOffset
        (UInt32.ofBitVec ((unpackIntOffsetX p).toUInt32.toBitVec.srem operand.toUInt32.toBitVec)).toInt32
        (UInt32.ofBitVec ((unpackIntOffsetY p).toUInt32.toBitVec.srem operand.toUInt32.toBitVec)).toInt32 := by
    dsimp only [rx, ry]
    rw [cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_pack_raw_intOffset]
    rfl
  rw [← hres]
  let loc0 : Nat → Jvm.JvmVal CuiExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
      [(0, .i64 p), (2, .i32 operand.toUInt32)]
  let loc1 : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal loc0 3 (.i64 p)) 5 (.i32 0)
  let loc2 : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc1 3 (.i32 rx)) 4 (.i64 p)) 6 (.i32 0)
  let locEnd : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal loc2 4 (.i32 ry)) 5 (.i32 0)
  let endSt : Jvm.JvmState CuiExt Unit :=
    ⟨34, [.i64 ((UInt64.ofBitVec (BitVec.signExtend 64 rx.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      ry.toUInt64)], locEnd, {}, ()⟩
  have hstep1 :
      Jvm.runJvmResFast cuiHooks 60 IntOffset_rem_prog 0 IntOffset_rem_prog
        (initCuiState [(0, .i64 p), (2, .i32 operand.toUInt32)]) =
      Jvm.runJvmResFast cuiHooks 51 IntOffset_rem_prog 9 (.irem :: IntOffset_rem_prog.drop 10)
        ⟨9, [.i32 operand.toUInt32,
          .i32 (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32],
          loc1, {}, ()⟩ :=
    Jvm.runJvmResFast_of_stepFastN cuiHooks 9 60 IntOffset_rem_prog 0 IntOffset_rem_prog
      (initCuiState [(0, .i64 p), (2, .i32 operand.toUInt32)])
      51 9 (.irem :: IntOffset_rem_prog.drop 10)
      ⟨9, [.i32 operand.toUInt32,
        .i32 (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32],
        loc1, {}, ()⟩ (by jvm_rfl)
  have hstep2 :
      Jvm.runJvmResFast cuiHooks 50 IntOffset_rem_prog (9 + 1) (IntOffset_rem_prog.drop 10)
        ⟨9 + 1, [.i32 rx], loc1, {}, ()⟩ =
      Jvm.runJvmResFast cuiHooks 40 IntOffset_rem_prog 20 (.irem :: IntOffset_rem_prog.drop 21)
        ⟨20, [.i32 operand.toUInt32, .i32 (p &&& 4294967295).toUInt32], loc2, {}, ()⟩ :=
    Jvm.runJvmResFast_of_stepFastN cuiHooks 10 50 IntOffset_rem_prog (9 + 1) (IntOffset_rem_prog.drop 10)
      ⟨9 + 1, [.i32 rx], loc1, {}, ()⟩
      40 20 (.irem :: IntOffset_rem_prog.drop 21)
      ⟨20, [.i32 operand.toUInt32, .i32 (p &&& 4294967295).toUInt32], loc2, {}, ()⟩ (by jvm_rfl)
  have hstep3 :
      Jvm.runJvmResFast cuiHooks 39 IntOffset_rem_prog (20 + 1) (IntOffset_rem_prog.drop 21)
        ⟨20 + 1, [.i32 ry], loc2, {}, ()⟩ =
      some (.i64 ((UInt64.ofBitVec (BitVec.signExtend 64 rx.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        ry.toUInt64), endSt) := by jvm_rfl
  refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cuiHooks 60 IntOffset_rem_prog
    (initCuiState [(0, .i64 p), (2, .i32 operand.toUInt32)]) _ rfl ?_⟩
  rw [hstep1, cui_runJvmResFast_irem hbnz, hstep2, cui_runJvmResFast_irem hbnz, hstep3]

/-- 16/61: `IntOffset.toString-impl(J)Ljava/lang/String;` formats `"(x, y)"`. -/
theorem intOffset_toString_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntOffset_toString_impl_prog
        (initCuiState [(0, .i64 p)]) =
        some (.str ("(" ++ Jvm.i32ToDecimalString (unpackIntOffsetX p).toUInt32 ++ ", " ++
          Jvm.i32ToDecimalString (unpackIntOffsetY p).toUInt32 ++ ")"), endSt) := by
  let loc0 : Nat → Jvm.JvmVal CuiExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, .i64 p)]
  let outStr : String :=
    "(" ++ Jvm.i32ToDecimalString (unpackIntOffsetX p).toUInt32 ++ ", " ++
      Jvm.i32ToDecimalString (unpackIntOffsetY p).toUInt32 ++ ")"
  let endSt : Jvm.JvmState CuiExt Unit := ⟨5, [.str outStr], loc0, {}, ()⟩
  have hstep1 :
      Jvm.runJvmResFast cuiHooks 20 IntOffset_toString_impl_prog 0 IntOffset_toString_impl_prog
        (initCuiState [(0, .i64 p)]) =
      Jvm.runJvmResFast cuiHooks 16 IntOffset_toString_impl_prog 4
        (.invokedynamic "makeConcatWithConstants" "(\x01, \x01)" "(II)Ljava/lang/String;" ::
          IntOffset_toString_impl_prog.drop 5)
        ⟨4, [.i32 (unpackIntOffsetY p).toUInt32, .i32 (unpackIntOffsetX p).toUInt32],
          loc0, {}, ()⟩ :=
    Jvm.runJvmResFast_of_stepFastN cuiHooks 4 20 IntOffset_toString_impl_prog 0 IntOffset_toString_impl_prog
      (initCuiState [(0, .i64 p)])
      16 4
      (.invokedynamic "makeConcatWithConstants" "(\x01, \x01)" "(II)Ljava/lang/String;" ::
        IntOffset_toString_impl_prog.drop 5)
      ⟨4, [.i32 (unpackIntOffsetY p).toUInt32, .i32 (unpackIntOffsetX p).toUInt32],
        loc0, {}, ()⟩ (by jvm_rfl)
  have hstep2 :
      Jvm.runJvmResFast cuiHooks 15 IntOffset_toString_impl_prog (4 + 1)
        (IntOffset_toString_impl_prog.drop 5)
        ⟨4 + 1, [.str outStr], loc0, {}, ()⟩ = some (.str outStr, endSt) := by jvm_rfl
  refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cuiHooks 20 IntOffset_toString_impl_prog
    (initCuiState [(0, .i64 p)]) _ rfl ?_⟩
  rw [hstep1, cui_runJvmResFast_concatIntOffset, hstep2]

/-- 17/61: `IntOffset.toString()Ljava/lang/String;` reads `packedValue` and delegates to `toString-impl`. -/
theorem intOffset_toString_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_toString_prog
        (initCuiState [(0, .heapRef 0)] h0) =
        some (.str ("(" ++ Jvm.i32ToDecimalString (unpackIntOffsetX p).toUInt32 ++ ", " ++
          Jvm.i32ToDecimalString (unpackIntOffsetY p).toUInt32 ++ ")"), endSt) := by
  intro h0
  jvm_prove

/-- 18/61: `IntOffset.hashCode-impl(J)I` computes `java.lang.Long.hashCode(packedValue)`. -/
theorem intOffset_hashCode_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_hashCode_impl_prog
        (initCuiState [(0, .i64 p)]) =
        some (.i32 (p ^^^ (p >>> 32)).toUInt32, endSt) := by
  jvm_prove

/-- 19/61: `IntOffset.hashCode()I` reads `packedValue` and delegates to `hashCode-impl`. -/
theorem intOffset_hashCode_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_hashCode_prog
        (initCuiState [(0, .heapRef 0)] h0) =
        some (.i32 (p ^^^ (p >>> 32)).toUInt32, endSt) := by
  intro h0
  jvm_prove

/-- 20/61 (boxed `IntOffset` branch): `IntOffset.equals-impl(JLjava/lang/Object;)Z` compares payloads. -/
theorem intOffset_equals_impl_equiv (a b : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 b)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 30 IntOffset_equals_impl_prog
        (initCuiState [(0, .i64 a), (2, .heapRef 0)] h0) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  intro h0
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState, h0]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState, h0]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState, h0]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

/-- 20/61 (`null` branch): `IntOffset.equals-impl(JLjava/lang/Object;)Z` returns `0` for `null`. -/
theorem intOffset_equals_impl_null_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_equals_impl_prog
        (initCuiState [(0, .i64 a), (2, .null)]) = some (.i32 0, endSt) := by
  jvm_prove

/-- 20/61 (non-`IntOffset` branch): `IntOffset.equals-impl(JLjava/lang/Object;)Z` returns `0` for `IntSize`. -/
theorem intOffset_equals_impl_nonIntOffset_equiv (a b : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 b)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_equals_impl_prog
        (initCuiState [(0, .i64 a), (2, .heapRef 0)] h0) = some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 21/61: `IntOffset.equals(Ljava/lang/Object;)Z` delegates to `equals-impl`. -/
theorem intOffset_equals_equiv (a b : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[
          .instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 a)],
          .instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 b)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_equals_prog
        (initCuiState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  intro h0
  jvm_prove

/-- 22/61: `IntOffset.<init>(J)V` initializes `Object` and stores `packedValue`. -/
theorem intOffset_init_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 0)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_init_prog
        (initCuiState [(0, .heapRef 0), (1, .i64 p)] h0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  intro h0
  jvm_prove

/-- 23/61: `IntOffset.constructor-impl(J)J` is the identity on the packed `UInt64`. -/
theorem intOffset_constructor_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_constructor_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i64 p, endSt) := by
  jvm_prove

/-- 24/61: `IntOffset.box-impl(J)Landroidx/compose/ui/unit/IntOffset;` allocates a boxed `IntOffset`. -/
theorem intOffset_box_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_box_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

/-- 25/61: `IntOffset.unbox-impl()J` reads `packedValue` from a boxed `IntOffset`. -/
theorem intOffset_unbox_impl_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_unbox_impl_prog
        (initCuiState [(0, .heapRef 0)] h0) = some (.i64 p, endSt) := by
  intro h0
  jvm_prove

/-- 26/61: `IntOffset.equals-impl0(JJ)Z` returns `1` iff the packed payloads are equal. -/
theorem intOffset_equals_impl0_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntOffset_equals_impl0_prog
        (initCuiState [(0, .i64 a), (2, .i64 b)]) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

/-- 27/61: `IntOffset.<clinit>()V` initializes `IntOffset.Companion`. -/
theorem intOffset_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntOffset_clinit_prog (initCuiState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/IntOffset" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/unit/IntOffset$Companion" []) := by
  jvm_prove

/-! ### Part 2: `androidx/compose/ui/unit/IntOffset$Companion` (4 methods) -/

/-- 28/61: `IntOffset$Companion.<init>()V` initializes `Object` and returns `Unit`. -/
theorem intOffset_Companion_init_equiv :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_Companion_init_prog
        (initCuiState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 29/61: `IntOffset$Companion.getZero-nOcc-ac()J` returns `packIntOffset 0 0` (`0`). -/
theorem intOffset_Companion_getZero_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_Companion_getZero_prog
        (initCuiState []) = some (.i64 (packIntOffset 0 0), endSt) := by
  jvm_prove

/-- 30/61: `IntOffset$Companion.getMax-nOcc-ac()J` returns `packIntOffset 2147483647 2147483647`. -/
theorem intOffset_Companion_getMax_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_Companion_getMax_prog
        (initCuiState []) = some (.i64 (packIntOffset 2147483647 2147483647), endSt) := by
  jvm_prove

/-- 31/61: `IntOffset$Companion.<init>(DefaultConstructorMarker)V` delegates to `<init>()V`. -/
theorem intOffset_Companion_init_1_equiv :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntOffset_Companion_init_1_prog
        (initCuiState [(0, .heapRef 0), (1, .null)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-! ### Part 3: `androidx/compose/ui/unit/IntSize` (21 methods) -/

/-- 32/61: `IntSize.getPackedValue()J` reads the `packedValue` instance field. -/
theorem intSize_getPackedValue_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_getPackedValue_prog
        (initCuiState [(0, .heapRef 0)] h0) = some (.i64 p, endSt) := by
  intro h0
  jvm_prove

/-- 33/61: `IntSize.getWidth-impl(J)I` extracts the upper 32 bits as signed `Int32`. -/
theorem intSize_getWidth_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntSize_getWidth_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntSizeWidth p).toUInt32, endSt) := by
  have hw : (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (unpackIntSizeWidth p).toUInt32 := by
    rw [cui_lshr32_toUInt32]; rfl
  rw [← hw]
  jvm_prove

/-- 34/61: `IntSize.getWidth$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intSize_getWidth_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 5 IntSize_getWidth_annotations_prog
        (initCuiState []) = some (.unit, endSt) := by
  jvm_prove

/-- 35/61: `IntSize.getHeight-impl(J)I` extracts the lower 32 bits as signed `Int32`. -/
theorem intSize_getHeight_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntSize_getHeight_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntSizeHeight p).toUInt32, endSt) := by
  have hh : (p &&& 4294967295).toUInt32 = (unpackIntSizeHeight p).toUInt32 := by
    rw [cui_and_low32_toUInt32]; rfl
  rw [← hh]
  jvm_prove

/-- 36/61: `IntSize.getHeight$annotations()V` is an empty annotation holder returning `Unit`. -/
theorem intSize_getHeight_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 5 IntSize_getHeight_annotations_prog
        (initCuiState []) = some (.unit, endSt) := by
  jvm_prove

/-- 37/61: `IntSize.component1-impl(J)I` extracts the width component. -/
theorem intSize_component1_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 25 IntSize_component1_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntSizeWidth p).toUInt32, endSt) := by
  have hw : (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (unpackIntSizeWidth p).toUInt32 := by
    rw [cui_lshr32_toUInt32]; rfl
  rw [← hw]
  jvm_prove

/-- 38/61: `IntSize.component2-impl(J)I` extracts the height component. -/
theorem intSize_component2_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 25 IntSize_component2_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i32 (unpackIntSizeHeight p).toUInt32, endSt) := by
  have hh : (p &&& 4294967295).toUInt32 = (unpackIntSizeHeight p).toUInt32 := by
    rw [cui_and_low32_toUInt32]; rfl
  rw [← hh]
  jvm_prove

/-- 39/61: `IntSize.times-YEO4UFw(JI)J` scales `(width, height)` by integer `other` modulo `2^32`. -/
theorem intSize_times_equiv (p : UInt64) (other : Int32) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 60 IntSize_times_prog
        (initCuiState [(0, .i64 p), (2, .i32 other.toUInt32)]) =
        some (.i64 (packIntSize
          (unpackIntSizeWidth p * other)
          (unpackIntSizeHeight p * other)), endSt) := by
  have hres :
      (UInt64.ofBitVec
        (BitVec.signExtend 64
          ((UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 *
            other.toUInt32).toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      ((p &&& 4294967295).toUInt32 * other.toUInt32).toUInt64 =
      packIntSize (unpackIntSizeWidth p * other) (unpackIntSizeHeight p * other) := by
    rw [cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_pack_raw_intSize]
    rfl
  rw [← hres]
  jvm_prove

/-- 40/61: `IntSize.div-YEO4UFw(JI)J` divides `(width, height)` by non-zero integer `other`. -/
theorem intSize_div_equiv (p : UInt64) (other : Int32) (hb : other ≠ 0) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 60 IntSize_div_prog
        (initCuiState [(0, .i64 p), (2, .i32 other.toUInt32)]) =
        some (.i64 (packIntSize
          (UInt32.ofBitVec ((unpackIntSizeWidth p).toUInt32.toBitVec.sdiv other.toUInt32.toBitVec)).toInt32
          (UInt32.ofBitVec ((unpackIntSizeHeight p).toUInt32.toBitVec.sdiv other.toUInt32.toBitVec)).toInt32),
          endSt) := by
  have hbnz : (other.toUInt32 == 0) = false := cui_toUInt32_ne_zero hb
  let qw : UInt32 := UInt32.ofBitVec
    ((UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32.toBitVec.sdiv
      other.toUInt32.toBitVec)
  let qh : UInt32 := UInt32.ofBitVec ((p &&& 4294967295).toUInt32.toBitVec.sdiv other.toUInt32.toBitVec)
  have hres :
      (UInt64.ofBitVec (BitVec.signExtend 64 qw.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        qh.toUInt64 =
      packIntSize
        (UInt32.ofBitVec ((unpackIntSizeWidth p).toUInt32.toBitVec.sdiv other.toUInt32.toBitVec)).toInt32
        (UInt32.ofBitVec ((unpackIntSizeHeight p).toUInt32.toBitVec.sdiv other.toUInt32.toBitVec)).toInt32 := by
    dsimp only [qw, qh]
    rw [cui_lshr32_toUInt32, cui_and_low32_toUInt32, cui_pack_raw_intSize]
    rfl
  rw [← hres]
  let loc0 : Nat → Jvm.JvmVal CuiExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
      [(0, .i64 p), (2, .i32 other.toUInt32)]
  let loc1 : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal loc0 3 (.i64 p)) 5 (.i32 0)
  let loc2 : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc1 3 (.i32 qw)) 4 (.i64 p)) 6 (.i32 0)
  let locEnd : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal loc2 4 (.i32 qh)) 5 (.i32 0)
  let endSt : Jvm.JvmState CuiExt Unit :=
    ⟨34, [.i64 ((UInt64.ofBitVec (BitVec.signExtend 64 qw.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      qh.toUInt64)], locEnd, {}, ()⟩
  have hstep1 :
      Jvm.runJvmResFast cuiHooks 60 IntSize_div_prog 0 IntSize_div_prog
        (initCuiState [(0, .i64 p), (2, .i32 other.toUInt32)]) =
      Jvm.runJvmResFast cuiHooks 51 IntSize_div_prog 9 (.idiv :: IntSize_div_prog.drop 10)
        ⟨9, [.i32 other.toUInt32,
          .i32 (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32],
          loc1, {}, ()⟩ :=
    Jvm.runJvmResFast_of_stepFastN cuiHooks 9 60 IntSize_div_prog 0 IntSize_div_prog
      (initCuiState [(0, .i64 p), (2, .i32 other.toUInt32)])
      51 9 (.idiv :: IntSize_div_prog.drop 10)
      ⟨9, [.i32 other.toUInt32,
        .i32 (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32],
        loc1, {}, ()⟩ (by jvm_rfl)
  have hstep2 :
      Jvm.runJvmResFast cuiHooks 50 IntSize_div_prog (9 + 1) (IntSize_div_prog.drop 10)
        ⟨9 + 1, [.i32 qw], loc1, {}, ()⟩ =
      Jvm.runJvmResFast cuiHooks 40 IntSize_div_prog 20 (.idiv :: IntSize_div_prog.drop 21)
        ⟨20, [.i32 other.toUInt32, .i32 (p &&& 4294967295).toUInt32], loc2, {}, ()⟩ :=
    Jvm.runJvmResFast_of_stepFastN cuiHooks 10 50 IntSize_div_prog (9 + 1) (IntSize_div_prog.drop 10)
      ⟨9 + 1, [.i32 qw], loc1, {}, ()⟩
      40 20 (.idiv :: IntSize_div_prog.drop 21)
      ⟨20, [.i32 other.toUInt32, .i32 (p &&& 4294967295).toUInt32], loc2, {}, ()⟩ (by jvm_rfl)
  have hstep3 :
      Jvm.runJvmResFast cuiHooks 39 IntSize_div_prog (20 + 1) (IntSize_div_prog.drop 21)
        ⟨20 + 1, [.i32 qh], loc2, {}, ()⟩ =
      some (.i64 ((UInt64.ofBitVec (BitVec.signExtend 64 qw.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        qh.toUInt64), endSt) := by jvm_rfl
  refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cuiHooks 60 IntSize_div_prog
    (initCuiState [(0, .i64 p), (2, .i32 other.toUInt32)]) _ rfl ?_⟩
  rw [hstep1, cui_runJvmResFast_idiv hbnz, hstep2, cui_runJvmResFast_idiv hbnz, hstep3]

/-- 41/61: `IntSize.toString-impl(J)Ljava/lang/String;` formats `"width x height"`. -/
theorem intSize_toString_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 40 IntSize_toString_impl_prog
        (initCuiState [(0, .i64 p)]) =
        some (.str (Jvm.i32ToDecimalString (unpackIntSizeWidth p).toUInt32 ++ " x " ++
          Jvm.i32ToDecimalString (unpackIntSizeHeight p).toUInt32), endSt) := by
  let w32 : UInt32 := (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32
  let h32 : UInt32 := (p &&& 4294967295).toUInt32
  have hw : w32 = (unpackIntSizeWidth p).toUInt32 := by
    dsimp only [w32]; rw [cui_lshr32_toUInt32]; rfl
  have hh : h32 = (unpackIntSizeHeight p).toUInt32 := by
    dsimp only [h32]; rw [cui_and_low32_toUInt32]; rfl
  rw [← hw, ← hh]
  let loc0 : Nat → Jvm.JvmVal CuiExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, .i64 p)]
  let loc1 : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc0 2 (.i64 p)) 4 (.i32 0)) 5 (.i64 p)) 7 (.i32 0)
  let loc2 : Nat → Jvm.JvmVal CuiExt :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc1 2 (.i64 p)) 4 (.i32 0)) 5 (.i64 p)) 7 (.i32 0)
  let outStr : String := Jvm.i32ToDecimalString w32 ++ " x " ++ Jvm.i32ToDecimalString h32
  let endSt : Jvm.JvmState CuiExt Unit := ⟨27, [.str outStr], loc2, {}, ()⟩
  have hstep1 :
      Jvm.runJvmResFast cuiHooks 40 IntSize_toString_impl_prog 0 IntSize_toString_impl_prog
        (initCuiState [(0, .i64 p)]) =
      Jvm.runJvmResFast cuiHooks 14 IntSize_toString_impl_prog 26
        (.invokedynamic "makeConcatWithConstants" "\x01 x \x01" "(II)Ljava/lang/String;" ::
          IntSize_toString_impl_prog.drop 27)
        ⟨26, [.i32 h32, .i32 w32], loc2, {}, ()⟩ :=
    Jvm.runJvmResFast_of_stepFastN cuiHooks 26 40 IntSize_toString_impl_prog 0 IntSize_toString_impl_prog
      (initCuiState [(0, .i64 p)])
      14 26
      (.invokedynamic "makeConcatWithConstants" "\x01 x \x01" "(II)Ljava/lang/String;" ::
        IntSize_toString_impl_prog.drop 27)
      ⟨26, [.i32 h32, .i32 w32], loc2, {}, ()⟩ (by jvm_rfl)
  have hstep2 :
      Jvm.runJvmResFast cuiHooks 13 IntSize_toString_impl_prog (26 + 1)
        (IntSize_toString_impl_prog.drop 27)
        ⟨26 + 1, [.str outStr], loc2, {}, ()⟩ = some (.str outStr, endSt) := by jvm_rfl
  refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cuiHooks 40 IntSize_toString_impl_prog
    (initCuiState [(0, .i64 p)]) _ rfl ?_⟩
  rw [hstep1, cui_runJvmResFast_concatIntSize, hstep2]

/-- 42/61: `IntSize.toString()Ljava/lang/String;` reads `packedValue` and delegates to `toString-impl`. -/
theorem intSize_toString_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_toString_prog
        (initCuiState [(0, .heapRef 0)] h0) =
        some (.str (Jvm.i32ToDecimalString (unpackIntSizeWidth p).toUInt32 ++ " x " ++
          Jvm.i32ToDecimalString (unpackIntSizeHeight p).toUInt32), endSt) := by
  intro h0
  jvm_prove

/-- 43/61: `IntSize.hashCode-impl(J)I` computes `java.lang.Long.hashCode(packedValue)`. -/
theorem intSize_hashCode_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_hashCode_impl_prog
        (initCuiState [(0, .i64 p)]) =
        some (.i32 (p ^^^ (p >>> 32)).toUInt32, endSt) := by
  jvm_prove

/-- 44/61: `IntSize.hashCode()I` reads `packedValue` and delegates to `hashCode-impl`. -/
theorem intSize_hashCode_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_hashCode_prog
        (initCuiState [(0, .heapRef 0)] h0) =
        some (.i32 (p ^^^ (p >>> 32)).toUInt32, endSt) := by
  intro h0
  jvm_prove

/-- 45/61 (boxed `IntSize` branch): `IntSize.equals-impl(JLjava/lang/Object;)Z` compares payloads. -/
theorem intSize_equals_impl_equiv (a b : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 b)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 30 IntSize_equals_impl_prog
        (initCuiState [(0, .i64 a), (2, .heapRef 0)] h0) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  intro h0
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState, h0]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState, h0]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState, h0]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

/-- 45/61 (`null` branch): `IntSize.equals-impl(JLjava/lang/Object;)Z` returns `0` for `null`. -/
theorem intSize_equals_impl_null_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntSize_equals_impl_prog
        (initCuiState [(0, .i64 a), (2, .null)]) = some (.i32 0, endSt) := by
  jvm_prove

/-- 45/61 (non-`IntSize` branch): `IntSize.equals-impl(JLjava/lang/Object;)Z` returns `0` for `IntOffset`. -/
theorem intSize_equals_impl_nonIntSize_equiv (a b : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntOffset" [("packedValue", .i64 b)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntSize_equals_impl_prog
        (initCuiState [(0, .i64 a), (2, .heapRef 0)] h0) = some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 46/61: `IntSize.equals(Ljava/lang/Object;)Z` delegates to `equals-impl`. -/
theorem intSize_equals_equiv (a b : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[
          .instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 a)],
          .instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 b)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntSize_equals_prog
        (initCuiState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  intro h0
  jvm_prove

/-- 47/61: `IntSize.<init>(J)V` initializes `Object` and stores `packedValue`. -/
theorem intSize_init_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 0)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntSize_init_prog
        (initCuiState [(0, .heapRef 0), (1, .i64 p)] h0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  intro h0
  jvm_prove

/-- 48/61: `IntSize.constructor-impl(J)J` is the identity on the packed `UInt64`. -/
theorem intSize_constructor_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_constructor_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.i64 p, endSt) := by
  jvm_prove

/-- 49/61: `IntSize.box-impl(J)Landroidx/compose/ui/unit/IntSize;` allocates a boxed `IntSize`. -/
theorem intSize_box_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntSize_box_impl_prog
        (initCuiState [(0, .i64 p)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

/-- 50/61: `IntSize.unbox-impl()J` reads `packedValue` from a boxed `IntSize`. -/
theorem intSize_unbox_impl_equiv (p : UInt64) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize" [("packedValue", .i64 p)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_unbox_impl_prog
        (initCuiState [(0, .heapRef 0)] h0) = some (.i64 p, endSt) := by
  intro h0
  jvm_prove

/-- 51/61: `IntSize.equals-impl0(JJ)Z` returns `1` iff the packed payloads are equal. -/
theorem intSize_equals_impl0_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 20 IntSize_equals_impl0_prog
        (initCuiState [(0, .i64 a), (2, .i64 b)]) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [initCuiState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [initCuiState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

/-- 52/61: `IntSize.<clinit>()V` initializes `IntSize.Companion`. -/
theorem intSize_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 IntSize_clinit_prog (initCuiState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/IntSize" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/unit/IntSize$Companion" []) := by
  jvm_prove

/-! ### Part 4: `androidx/compose/ui/unit/IntSize$Companion` (3 methods) -/

/-- 53/61: `IntSize$Companion.<init>()V` initializes `Object` and returns `Unit`. -/
theorem intSize_Companion_init_equiv :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_Companion_init_prog
        (initCuiState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 54/61: `IntSize$Companion.getZero-YbymL2g()J` returns `packIntSize 0 0` (`0`). -/
theorem intSize_Companion_getZero_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_Companion_getZero_prog
        (initCuiState []) = some (.i64 (packIntSize 0 0), endSt) := by
  jvm_prove

/-- 55/61: `IntSize$Companion.<init>(DefaultConstructorMarker)V` delegates to `<init>()V`. -/
theorem intSize_Companion_init_1_equiv :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[.instance "androidx/compose/ui/unit/IntSize$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 IntSize_Companion_init_1_prog
        (initCuiState [(0, .heapRef 0), (1, .null)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-! ### Part 5: `androidx/compose/ui/unit/LayoutDirection` (6 methods) -/

/-- Heap representing the post-`<clinit>` state of `androidx/compose/ui/unit/LayoutDirection`. -/
def layoutDirectionInitializedHeap : Jvm.JvmHeap CuiExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str "Ltr"), ("ordinal", .i32 0)],
      .instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str "Rtl"), ("ordinal", .i32 1)],
      .objArray "androidx/compose/ui/unit/LayoutDirection" #[.heapRef 0, .heapRef 1]
    ],
    statics := [
      ("androidx/compose/ui/unit/LayoutDirection", "$ENTRIES", .ext (.enumEntries 2)),
      ("androidx/compose/ui/unit/LayoutDirection", "$VALUES", .heapRef 2),
      ("androidx/compose/ui/unit/LayoutDirection", "Rtl", .heapRef 1),
      ("androidx/compose/ui/unit/LayoutDirection", "Ltr", .heapRef 0)
    ] }

/-- 56/61: `LayoutDirection.<init>(Ljava/lang/String;I)V` initializes `Enum` name and ordinal. -/
theorem layoutDirection_init_equiv (name : String) (ord : Int32) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[
          .instance "androidx/compose/ui/unit/LayoutDirection" [("name", .null), ("ordinal", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 LayoutDirection_init_prog
        (initCuiState [(0, .heapRef 0), (1, .str name), (2, .i32 ord.toUInt32)] h0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 ord.toUInt32) := by
  intro h0
  jvm_prove

/-- 57/61: `LayoutDirection.values()[Landroidx/compose/ui/unit/LayoutDirection;` clones `$VALUES`. -/
theorem layoutDirection_values_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 LayoutDirection_values_prog
        (initCuiState [] layoutDirectionInitializedHeap) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.objArray "androidx/compose/ui/unit/LayoutDirection" #[.heapRef 0, .heapRef 1]) := by
  jvm_prove

/-- 58/61 (`Ltr` branch): `LayoutDirection.valueOf("Ltr")` returns `LayoutDirection.Ltr`. -/
theorem layoutDirection_valueOf_ltr_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 LayoutDirection_valueOf_prog
        (initCuiState [(0, .str "Ltr")] layoutDirectionInitializedHeap) =
        some (.heapRef 0, endSt) := by
  jvm_prove

/-- 58/61 (`Rtl` branch): `LayoutDirection.valueOf("Rtl")` returns `LayoutDirection.Rtl`. -/
theorem layoutDirection_valueOf_rtl_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 15 LayoutDirection_valueOf_prog
        (initCuiState [(0, .str "Rtl")] layoutDirectionInitializedHeap) =
        some (.heapRef 1, endSt) := by
  jvm_prove

/-- 59/61: `LayoutDirection.getEntries()Lkotlin/enums/EnumEntries;` returns `$ENTRIES`. -/
theorem layoutDirection_getEntries_equiv (entries : Jvm.JvmVal CuiExt) :
    let h0 : Jvm.JvmHeap CuiExt :=
      { statics := [("androidx/compose/ui/unit/LayoutDirection", "$ENTRIES", entries)] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 10 LayoutDirection_getEntries_prog
        (initCuiState [] h0) = some (entries, endSt) := by
  intro h0
  jvm_prove

/-- 60/61: `LayoutDirection.$values()[Landroidx/compose/ui/unit/LayoutDirection;` builds `[Ltr, Rtl]`. -/
theorem layoutDirection__values_equiv :
    let h0 : Jvm.JvmHeap CuiExt :=
      { objects := #[
          .instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str "Ltr"), ("ordinal", .i32 0)],
          .instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str "Rtl"), ("ordinal", .i32 1)]
        ],
        statics := [
          ("androidx/compose/ui/unit/LayoutDirection", "Ltr", .heapRef 0),
          ("androidx/compose/ui/unit/LayoutDirection", "Rtl", .heapRef 1)
        ] }
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 25 LayoutDirection__values_prog
        (initCuiState [] h0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 =
        some (.objArray "androidx/compose/ui/unit/LayoutDirection" #[.heapRef 0, .heapRef 1]) := by
  intro h0
  jvm_prove

/-- 61/61: `LayoutDirection.<clinit>()V` initializes `Ltr`, `Rtl`, `$VALUES`, and `$ENTRIES`. -/
theorem layoutDirection_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cuiHooks 35 LayoutDirection_clinit_prog (initCuiState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" "Ltr" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str "Ltr"), ("ordinal", .i32 0)]) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" "Rtl" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "androidx/compose/ui/unit/LayoutDirection" [("name", .str "Rtl"), ("ordinal", .i32 1)]) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" "$VALUES" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 2 =
        some (.objArray "androidx/compose/ui/unit/LayoutDirection" #[.heapRef 0, .heapRef 1]) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/LayoutDirection" "$ENTRIES" =
        some (.ext (.enumEntries 2)) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification
