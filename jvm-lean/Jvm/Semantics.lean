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

import Init.Data.UInt
import Jvm.Instr

namespace Jvm

/-- Generic JVM runtime value, parameterized by a module-specific extension type `Ext`. -/
inductive JvmVal (Ext : Type) where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | f32 (v : Float32)
  | f64 (v : Float)
  | bool (b : Bool)
  | boxedBool (b : Bool)
  | null
  | unit
  | uninit
  | str (s : String)
  | classRef (cls : String)
  | allocRef (cls : String)
  | heapRef (addr : Nat)
  | boxedByte (v : UInt32)
  | boxedUByte (v : UInt32)
  | boxedInt (v : UInt32)
  | boxedUInt (v : UInt32)
  | boxedLong (v : UInt64)
  | boxedULong (v : UInt64)
  | pair (fst snd : JvmVal Ext)
  | strArr (xs : Array String)
  | ext (v : Ext)

instance {Ext : Type} : Inhabited (JvmVal Ext) := ⟨.null⟩

def JvmVal.isNull {Ext : Type} : JvmVal Ext → Bool
  | .null => true
  | _ => false

/-- Category-2 (two-slot) computational types: `long` and `double`. `Unit.INSTANCE` and
uninitialized `new` results occupy one stack slot (`isCat2 = false`), while `isRef` conservatively
excludes `.unit` and `.uninit` unless represented via `.heapRef`/`.ext`. -/
def JvmVal.isCat2 {Ext : Type} : JvmVal Ext → Bool
  | .i64 _ | .f64 _ => true
  | _ => false

def JvmVal.isRef {Ext : Type} : JvmVal Ext → Bool
  | .null | .str _ | .classRef _ | .strArr _ | .allocRef _ | .heapRef _
  | .boxedBool _ | .boxedByte _ | .boxedUByte _
  | .boxedInt _ | .boxedUInt _ | .boxedLong _ | .boxedULong _
  | .pair _ _ | .ext _ => true
  | _ => false

def JvmVal.asI32? {Ext : Type} : JvmVal Ext → Option UInt32
  | .i32 v => some v
  | .bool b => some (if b then 1 else 0)
  | _ => none

def JvmVal.asI64? {Ext : Type} : JvmVal Ext → Option UInt64
  | .i64 v => some v
  | _ => none

def JvmVal.asF32? {Ext : Type} : JvmVal Ext → Option Float32
  | .f32 v => some v
  | _ => none

def JvmVal.asF64? {Ext : Type} : JvmVal Ext → Option Float
  | .f64 v => some v
  | _ => none

@[simp] theorem JvmVal.asI32?_i32 {Ext : Type} (v : UInt32) :
    (JvmVal.i32 v : JvmVal Ext).asI32? = some v := rfl

@[simp] theorem JvmVal.asI32?_bool {Ext : Type} (b : Bool) :
    (JvmVal.bool b : JvmVal Ext).asI32? = some (if b then 1 else 0) := rfl

@[simp] theorem JvmVal.asI64?_i64 {Ext : Type} (v : UInt64) :
    (JvmVal.i64 v : JvmVal Ext).asI64? = some v := rfl

@[simp] theorem JvmVal.asF32?_f32 {Ext : Type} (v : Float32) :
    (JvmVal.f32 v : JvmVal Ext).asF32? = some v := rfl

@[simp] theorem JvmVal.asF64?_f64 {Ext : Type} (v : Float) :
    (JvmVal.f64 v : JvmVal Ext).asF64? = some v := rfl

def JvmVal.beqVal {Ext : Type} (beqExt : Ext → Ext → Bool) : JvmVal Ext → JvmVal Ext → Bool
  | .null, .null => true
  | .unit, .unit => true
  | .uninit, .uninit => true
  | .bool a, .bool b => a == b
  | .boxedBool a, .boxedBool b => a == b
  | .boxedByte a, .boxedByte b => (a &&& 0xFF) == (b &&& 0xFF)
  | .boxedUByte a, .boxedUByte b => (a &&& 0xFF) == (b &&& 0xFF)
  | .i32 a, .i32 b => a == b
  | .boxedInt a, .boxedInt b => a == b
  | .boxedUInt a, .boxedUInt b => a == b
  | .i64 a, .i64 b => a == b
  | .boxedLong a, .boxedLong b => a == b
  | .boxedULong a, .boxedULong b => a == b
  | .f32 a, .f32 b => (a.isNaN && b.isNaN) || a.toBits == b.toBits
  | .f64 a, .f64 b => (a.isNaN && b.isNaN) || a.toBits == b.toBits
  | .str a, .str b => a == b
  | .classRef a, .classRef b => a == b
  | .pair a1 a2, .pair b1 b2 => beqVal beqExt a1 b1 && beqVal beqExt a2 b2
  | .heapRef a, .heapRef b => a == b
  | .ext a, .ext b => beqExt a b
  | _, _ => false

/-- Decidable reference identity for `if_acmpeq`/`if_acmpne`; `none` when identity cannot be decided soundly.
    When `extDisjointFromHeap e = true`, `.ext e` is guaranteed to be a JVM object distinct from every
    heap-allocated `.heapRef` object (e.g., `Composer.Companion.Empty`). -/
def JvmVal.refEq? {Ext : Type} (beqRefExt : Ext → Ext → Option Bool)
    (a b : JvmVal Ext) (extDisjointFromHeap : Ext → Bool := fun _ => false) : Option Bool :=
  match a, b with
  | .null, .null => some true
  | .null, v => if v.isRef then some false else none
  | v, .null => if v.isRef then some false else none
  | .unit, .unit => some true
  | .heapRef a, .heapRef b => some (a == b)
  | .classRef a, .classRef b => some (a == b)
  | .heapRef _, .str _ | .str _, .heapRef _
  | .heapRef _, .classRef _ | .classRef _, .heapRef _
  | .heapRef _, .strArr _ | .strArr _, .heapRef _
  | .str _, .classRef _ | .classRef _, .str _
  | .str _, .strArr _ | .strArr _, .str _
  | .classRef _, .strArr _ | .strArr _, .classRef _ => some false
  | .heapRef _, .ext e | .ext e, .heapRef _ => if extDisjointFromHeap e then some false else none
  | .ext a, .ext b => beqRefExt a b
  | _, _ => none

def defaultIteVal {Ext : Type} (c : Bool) (t e : Option (JvmVal Ext)) : Option (JvmVal Ext) :=
  match t, e with
  | some (.i32 vt), some (.i32 ve) => some (.i32 (if c then vt else ve))
  | some (.i64 vt), some (.i64 ve) => some (.i64 (if c then vt else ve))
  | some (.f32 vt), some (.f32 ve) => some (.f32 (if c then vt else ve))
  | some (.f64 vt), some (.f64 ve) => some (.f64 (if c then vt else ve))
  | _, _ => if c then t else e

@[simp] theorem defaultIteVal_eq_if {Ext : Type} (c : Bool) (t e : Option (JvmVal Ext)) :
    defaultIteVal c t e = if c then t else e := by
  cases c <;> cases t with
  | none => simp [defaultIteVal]
  | some v => cases v <;> cases e with | none => simp [defaultIteVal] | some w => cases w <;> simp [defaultIteVal]

/-- Heap-allocated mutable JVM arrays, `StringBuilder` buffers, and object instances. -/
inductive HeapObj (Ext : Type) where
  | boolArray (elems : Array Bool)
  | byteArray (elems : Array UInt8)
  | charArray (elems : Array UInt16)
  | shortArray (elems : Array UInt16)
  | intArray (elems : Array UInt32)
  | longArray (elems : Array UInt64)
  | floatArray (elems : Array Float32)
  | doubleArray (elems : Array Float)
  | objArray (cls : String) (elems : Array (JvmVal Ext))
  | stringBuilder (buf : String)
  | instance (cls : String) (fields : List (String × JvmVal Ext))
  deriving Inhabited

def HeapObj.arrayLength? {Ext : Type} : HeapObj Ext → Option Nat
  | .boolArray elems => some elems.size
  | .byteArray elems => some elems.size
  | .charArray elems => some elems.size
  | .shortArray elems => some elems.size
  | .intArray elems => some elems.size
  | .longArray elems => some elems.size
  | .floatArray elems => some elems.size
  | .doubleArray elems => some elems.size
  | .objArray _ elems => some elems.size
  | _ => none

def jvmArrayTypeName (elemCls : String) : String :=
  if elemCls.toUTF8[0]? == some 91 then "[" ++ elemCls else "[L" ++ elemCls ++ ";"

private def startsWithBracket (s : String) : Bool :=
  s.toUTF8[0]? == some 91

private def extractArrayElemType? (cls : String) : Option String :=
  match cls.toList with
  | '[' :: '[' :: rest => some (String.ofList ('[' :: rest))
  | '[' :: 'L' :: rest =>
    match rest.reverse with
    | ';' :: innerRev =>
      if innerRev.isEmpty then none else some (String.ofList innerRev.reverse)
    | _ => none
  | _ => none

/-- Recursive JVM array subtyping (JVMS §4.10.1.2 / JLS §4.10.3):
- Every array type is a subtype of `java/lang/Object`, `java/lang/Cloneable`, and `java/io/Serializable`.
- Reference/multi-dimensional array types are covariant: `T[] <: U[]` iff `T <: U` (with nested array
  types handled recursively, e.g., `String[][] <: Object[][]`, `int[][] <: Cloneable[]`). -/
def isArraySubtypeOfAux (isSubtypeOf : String → String → Bool) : Nat → String → String → Bool
  | 0, subArr, supCls => subArr == supCls
  | fuel + 1, subArr, supCls =>
    subArr == supCls || supCls == "java/lang/Object" ||
      supCls == "java/lang/Cloneable" || supCls == "java/io/Serializable" ||
    match extractArrayElemType? subArr, extractArrayElemType? supCls with
    | some subElem, some supElem =>
      if startsWithBracket subElem then
        isArraySubtypeOfAux isSubtypeOf fuel subElem supElem
      else if startsWithBracket supElem then
        false
      else
        subElem == supElem || supElem == "java/lang/Object" || isSubtypeOf subElem supElem
    | _, _ => false

def isArraySubtypeOf (isSubtypeOf : String → String → Bool) (subArr supCls : String) : Bool :=
  if subArr == supCls || supCls == "java/lang/Object" ||
      supCls == "java/lang/Cloneable" || supCls == "java/io/Serializable" then
    true
  else
    isArraySubtypeOfAux isSubtypeOf subArr.toUTF8.size subArr supCls

def HeapObj.matchesType {Ext : Type} (isSubtypeOf : String → String → Bool := fun a b => a == b)
    (cls : String) : HeapObj Ext → Bool
  | .boolArray _ =>
    cls == "[Z" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .byteArray _ =>
    cls == "[B" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .charArray _ =>
    cls == "[C" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .shortArray _ =>
    cls == "[S" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .intArray _ =>
    cls == "[I" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .longArray _ =>
    cls == "[J" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .floatArray _ =>
    cls == "[F" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .doubleArray _ =>
    cls == "[D" || cls == "java/lang/Object" || cls == "java/lang/Cloneable" || cls == "java/io/Serializable"
  | .objArray elemCls _ =>
    isArraySubtypeOf isSubtypeOf (jvmArrayTypeName elemCls) cls
  | .stringBuilder _ =>
    cls == "java/lang/StringBuilder" || cls == "java/lang/AbstractStringBuilder" ||
      cls == "java/lang/CharSequence" || cls == "java/lang/Appendable" ||
      cls == "java/lang/Comparable" || cls == "java/io/Serializable" ||
      cls == "java/lang/Object" || isSubtypeOf "java/lang/StringBuilder" cls
  | .instance objCls _ => cls == objCls || cls == "java/lang/Object" || isSubtypeOf objCls cls

def HeapObj.getField? {Ext : Type} (isSubtypeOf : String → String → Bool := fun a b => a == b)
    (owner field : String) : HeapObj Ext → Option (JvmVal Ext)
  | .instance objCls fields =>
    if objCls == owner || isSubtypeOf objCls owner then
      (fields.find? (fun (f, _) => f == field)).map Prod.snd
    else none
  | _ => none

def HeapObj.setField {Ext : Type} (isSubtypeOf : String → String → Bool := fun a b => a == b)
    (owner field : String) (v : JvmVal Ext) : HeapObj Ext → Option (HeapObj Ext)
  | .instance objCls fields =>
    if objCls == owner || isSubtypeOf objCls owner then
      some (.instance objCls ((field, v) :: fields.filter (fun (f, _) => f != field)))
    else none
  | _ => none

/-- Result of a single-pass `putfield` update on a heap object list.
Destructuring `st.jvmHeap` once (instead of calling `get?` followed by `set`) avoids exponential
term duplication during kernel `whnf` across consecutive `putfield` instructions. -/
inductive PutFieldResult (α : Type) where
  | updated (val : α)
  | wrongOwner
  | fallback

@[simp]
def updateInstanceFieldInList {Ext : Type} (isSubtypeOf : String → String → Bool)
    (owner field : String) (v : JvmVal Ext) :
    List (HeapObj Ext) → Nat → PutFieldResult (List (HeapObj Ext))
  | [], _ => .fallback
  | obj :: objs, 0 =>
    match obj with
    | .instance objCls fields =>
      if objCls == owner || isSubtypeOf objCls owner then
        .updated (.instance objCls ((field, v) :: fields.filter (fun (f, _) => f != field)) :: objs)
      else .wrongOwner
    | _ => .fallback
  | obj :: objs, n + 1 =>
    match updateInstanceFieldInList isSubtypeOf owner field v objs n with
    | .updated objs' => .updated (obj :: objs')
    | .wrongOwner => .wrongOwner
    | .fallback => .fallback

/-- Generic simulated JVM heap storing allocated objects/arrays and class static fields. -/
structure JvmHeap (Ext : Type) where
  objects : Array (HeapObj Ext) := #[]
  statics : List (String × String × JvmVal Ext) := []
  deriving Inhabited

def JvmHeap.alloc {Ext : Type} (h : JvmHeap Ext) (obj : HeapObj Ext) : Nat × JvmHeap Ext :=
  (h.objects.size, { h with objects := h.objects.push obj })

def JvmHeap.get? {Ext : Type} (h : JvmHeap Ext) (addr : Nat) : Option (HeapObj Ext) :=
  h.objects[addr]?

def JvmHeap.set {Ext : Type} (h : JvmHeap Ext) (addr : Nat) (obj : HeapObj Ext) : JvmHeap Ext :=
  if lt : addr < h.objects.size then { h with objects := h.objects.set addr obj lt } else h

/-- Proof-free `List`-backed heap allocation for symbolic-heap hooks (avoids `Array.push` proof overhead). -/
def JvmHeap.allocFast {Ext : Type} (h : JvmHeap Ext) (obj : HeapObj Ext) : Nat × JvmHeap Ext :=
  (h.objects.toList.length, { h with objects := Array.mk (h.objects.toList ++ [obj]) })

/-- Proof-free `List`-backed heap update for symbolic-heap hooks (avoids dependent `Array.set` `lt` proofs). -/
def JvmHeap.setFast {Ext : Type} (h : JvmHeap Ext) (addr : Nat) (obj : HeapObj Ext) : JvmHeap Ext :=
  { h with objects := Array.mk (h.objects.toList.set addr obj) }

/-- Fast instance-field reader on a `.heapRef` value (avoids dependent `Array` proof reduction). -/
def JvmHeap.readField? {Ext : Type} (h : JvmHeap Ext) (v : JvmVal Ext) (fname : String) :
    Option (JvmVal Ext) :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance _ fields) => (fields.find? (fun (f, _) => f == fname)).map Prod.snd
    | _ => none
  | _ => none

/-- Fast instance-field writer at `addr` (overwrites existing field binding if present, proof-free). -/
def JvmHeap.writeField {Ext : Type} (h : JvmHeap Ext) (addr : Nat) (fname : String)
    (v : JvmVal Ext) : JvmHeap Ext :=
  match h.objects.toList[addr]? with
  | some (.instance c fields) =>
    h.setFast addr (.instance c ((fname, v) :: fields.filter (fun (f, _) => f != fname)))
  | _ => h

def JvmHeap.getStatic? {Ext : Type} (h : JvmHeap Ext) (cls field : String) : Option (JvmVal Ext) :=
  (h.statics.find? (fun (c, f, _) => c == cls && f == field)).map (fun (_, _, v) => v)

def JvmHeap.setStatic {Ext : Type} (h : JvmHeap Ext) (cls field : String) (v : JvmVal Ext) : JvmHeap Ext :=
  { h with statics := (cls, field, v) :: h.statics.filter (fun (c, f, _) => !(c == cls && f == field)) }

/-- Narrow a primitive value to match a JVM field descriptor (`Z`/`B`/`S`/`C`) per JVMS §6.5.
Reference, `I`, `J`, `F`, and `D` descriptors leave `v` unchanged. -/
@[simp]
def narrowForFieldDesc {Ext : Type} (desc : String) (v : JvmVal Ext) : JvmVal Ext :=
  match desc with
  | "Z" => match v.asI32? with | some x => .i32 (x &&& 1) | none => v
  | "B" => match v.asI32? with | some x => .i32 (UInt32.ofBitVec ((x.toBitVec.setWidth 8).signExtend 32)) | none => v
  | "S" => match v.asI32? with | some x => .i32 (UInt32.ofBitVec ((x.toBitVec.setWidth 16).signExtend 32)) | none => v
  | "C" => match v.asI32? with | some x => .i32 (x &&& 0xFFFF) | none => v
  | _ => v

/-- Whether the generic model knows `v.equals(_)`: explicit whitelist of values with modeled equality.
Rejects `.instance` heap objects (which may override `equals`), dangling `.heapRef`, `.strArr` (lacks heap
reference identity), `.allocRef`, `.uninit`, and unmodeled `.ext` values (`extModeled e = false`). -/
def JvmVal.equalsModeled {Ext : Type} (h : JvmHeap Ext)
    (extModeled : Ext → Bool := fun _ => false) : JvmVal Ext → Bool
  | .null | .unit | .bool _ | .boxedBool _ | .boxedByte _ | .boxedUByte _
  | .i32 _ | .boxedInt _ | .boxedUInt _ | .i64 _ | .boxedLong _ | .boxedULong _
  | .f32 _ | .f64 _ | .str _ | .classRef _ => true
  | .strArr _ | .allocRef _ | .uninit => false
  | .heapRef addr =>
    match h.get? addr with
    | some (.instance _ _) => false
    | some _ => true
    | none => false
  | .pair a b => equalsModeled h extModeled a && equalsModeled h extModeled b
  | .ext e => extModeled e

def JvmHeap.checkInstanceOf {Ext : Type} (h : JvmHeap Ext)
    (cls : String) (addr : Nat) (isSubtypeOf : String → String → Bool := fun a b => a == b) : Bool :=
  match h.get? addr with
  | some obj => obj.matchesType isSubtypeOf cls
  | none => false

def JvmHeap.checkCast {Ext : Type} (h : JvmHeap Ext)
    (cls : String) (addr : Nat) (isSubtypeOf : String → String → Bool := fun a b => a == b) :
    Option (JvmVal Ext) :=
  if h.checkInstanceOf cls addr isSubtypeOf then some (.heapRef addr) else none

/-- Generic JVM execution state, parameterized by extension value `Ext` and heap `Heap`. -/
structure JvmState (Ext Heap : Type) where
  pc : Nat
  stack : List (JvmVal Ext)
  locals : Nat → JvmVal Ext
  jvmHeap : JvmHeap Ext := {}
  heap : Heap

def setLocal {Ext : Type} (locals : Nat → JvmVal Ext) (idx : Nat) (v : JvmVal Ext) : Nat → JvmVal Ext :=
  fun i => if i = idx then v else locals i

def initJvmState {Ext Heap : Type} (slots : List (Nat × JvmVal Ext))
    (defaultVal : JvmVal Ext := .i32 0) (heap : Heap) (jvmHeap : JvmHeap Ext := {}) : JvmState Ext Heap where
  pc := 0
  stack := []
  locals := slots.foldl (fun loc (idx, v) => setLocal loc idx v) (fun _ => defaultVal)
  jvmHeap := jvmHeap
  heap := heap

def coerceInI32 (v lo hi : UInt32) : UInt32 :=
  if v.toBitVec.slt lo.toBitVec then lo
  else if hi.toBitVec.slt v.toBitVec then hi
  else v

def nlz32 (x : UInt32) : UInt32 :=
  if x == 0 then 32 else 31 - x.log2

def i32ToDecimalString (v : UInt32) : String :=
  if v < 0x80000000 then toString v.toNat
  else "-" ++ toString (0x100000000 - v.toNat)

def i64ToDecimalString (v : UInt64) : String :=
  if v < 0x8000000000000000 then toString v.toNat
  else "-" ++ toString (0x10000000000000000 - v.toNat)

/-- A JVM `char` (UTF-16 code unit, low 16 bits of `v`) as a Lean `Char`, or `none` for a surrogate:
a lone surrogate has no Lean `String` representation, and `Char.ofNat` would silently map it to `'\0'`. -/
def utf16UnitToChar? (v : UInt32) : Option Char :=
  let u := v &&& 0xFFFF
  if 0xD800 ≤ u && u ≤ 0xDFFF then none else some (Char.ofNat u.toNat)

/-- Decodes UTF-16 code units (a JVM `char[]`) into Lean characters, combining surrogate pairs;
`none` on an unpaired surrogate, which a Lean `String` cannot represent. -/
def decodeUtf16? : List UInt16 → Option (List Char)
  | [] => some []
  | hi :: rest =>
    if 0xD800 ≤ hi && hi ≤ 0xDBFF then
      match rest with
      | lo :: rest' =>
        if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
          (decodeUtf16? rest').map
            (Char.ofNat (0x10000 + (hi.toNat - 0xD800) * 0x400 + (lo.toNat - 0xDC00)) :: ·)
        else none
      | [] => none
    else if 0xDC00 ≤ hi && hi ≤ 0xDFFF then none
    else (decodeUtf16? rest).map (Char.ofNat hi.toNat :: ·)

def i32ToFloat (v : UInt32) : Float :=
  v.toInt32.toFloat

theorem float_le_eq_lt_or_beq (a b : Float) :
    (decide (a ≤ b)) = (decide (a < b) || (a == b)) := by
  have h1 : decide (a ≤ b) = a.toModel.le b.toModel := by
    cases hb : a.toModel.le b.toModel with
    | true => exact decide_eq_true (show a.le b = true from decide_eq_true hb)
    | false =>
      apply decide_eq_false
      intro h
      have h' : decide (a.toModel.le b.toModel = true) = true := h
      rw [hb] at h'
      contradiction
  have h2 : decide (a < b) = a.toModel.lt b.toModel := by
    cases hb : a.toModel.lt b.toModel with
    | true => exact decide_eq_true (show a.lt b = true from decide_eq_true hb)
    | false =>
      apply decide_eq_false
      intro h
      have h' : decide (a.toModel.lt b.toModel = true) = true := h
      rw [hb] at h'
      contradiction
  rw [h1, h2]
  change (Option.any (·.isLE) (a.toModel.unpack.compare b.toModel.unpack)) =
    ((a.toModel.unpack.compare b.toModel.unpack == some .lt) ||
      (a.toModel.unpack.compare b.toModel.unpack == some .eq))
  cases a.toModel.unpack.compare b.toModel.unpack with
  | none => rfl
  | some o => cases o <;> rfl

def floatToI32 (x : Float) : UInt32 :=
  if x.isNaN then 0
  else if x >= 2147483647.0 then 0x7FFFFFFF
  else if x <= -2147483648.0 then 0x80000000
  else if x >= 0.0 then UInt32.ofNat x.toUInt64.toNat
  else UInt32.ofNat (0x100000000 - (-x).toUInt64.toNat)

def i64ToFloat (v : UInt64) : Float :=
  if v.toBitVec.slt 0#64 then -(Float.ofNat (-v).toNat)
  else Float.ofNat v.toNat

def floatToI64 (x : Float) : UInt64 :=
  if x.isNaN then 0
  else if x >= 9223372036854775808.0 then 0x7FFFFFFFFFFFFFFF
  else if x <= -9223372036854775808.0 then 0x8000000000000000
  else if x >= 0.0 then x.toUInt64
  else UInt64.ofNat (0x10000000000000000 - (-x).toUInt64.toNat)

def i32ToFloat32 (v : UInt32) : Float32 :=
  (i32ToFloat v).toFloat32

def float32ToI32 (x : Float32) : UInt32 :=
  floatToI32 x.toFloat

def float32ToI64 (x : Float32) : UInt64 :=
  floatToI64 x.toFloat

/-- JVM `l2f`: rounds the signed 64-bit value to the nearest `float` once (JLS §5.1.2). Going through
`double` first rounds twice and differs from the JVM, e.g. `(1L shl 60) + (1L shl 36) + 1` is
`0x5d800001` on the JVM but `0x5d800000` via `double`. -/
def i64ToFloat32 (v : UInt64) : Float32 :=
  if v.toBitVec.slt 0#64 then -(Float32.ofNat (-v).toNat)
  else Float32.ofNat v.toNat

def jvmI32Div (a b : UInt32) : Option UInt32 :=
  if b == 0 then none else some (UInt32.ofBitVec (a.toBitVec.sdiv b.toBitVec))

def jvmI32Rem (a b : UInt32) : Option UInt32 :=
  if b == 0 then none else some (UInt32.ofBitVec (a.toBitVec.srem b.toBitVec))

def jvmI64Div (a b : UInt64) : Option UInt64 :=
  if b == 0 then none else some (UInt64.ofBitVec (a.toBitVec.sdiv b.toBitVec))

def jvmI64Rem (a b : UInt64) : Option UInt64 :=
  if b == 0 then none else some (UInt64.ofBitVec (a.toBitVec.srem b.toBitVec))

/-- Computes `(r * 2^n) % b` via iterated doubling modulo `b`, keeping intermediate values `< 2 * b`. -/
def mulPow2Mod (r b : Nat) : Nat → Nat
  | 0 => r % b
  | n + 1 => mulPow2Mod ((r % b) <<< 1) b n

/-- Normalizes a nonzero positive remainder `(exp, rem)` (`0 < rem < 2^(mantBits + 1)`) back into
IEEE 754 `(biasedExp, frac)` fields (`exp ≥ 1`, `bias` implicit). -/
def normalizeRem (mantBits : Nat) : Nat → Nat → Nat × Nat
  | exp, rem =>
    if _ : exp ≤ 1 then
      if rem ≥ (1 <<< mantBits) then (exp, rem &&& ((1 <<< mantBits) - 1))
      else (0, rem)
    else if rem ≥ (1 <<< mantBits) then
      (exp, rem &&& ((1 <<< mantBits) - 1))
    else
      normalizeRem mantBits (exp - 1) (rem <<< 1)
termination_by exp => exp

/-- Exact JVMS §6.5 `frem` (`float` remainder, matching HotSpot / IEEE 754 truncated remainder `fmodf`). -/
def frem32 (a b : Float32) : Float32 :=
  if a.isNaN || b.isNaN || !a.isFinite || b == 0.0 then
    Float32.ofBits 0x7FC00000
  else if !b.isFinite || a == 0.0 then
    a
  else
    let ba := a.toBits
    let bb := b.toBits
    let signA : UInt32 := ba >>> 31
    let eA : Nat := ((ba >>> 23) &&& 0xFF).toNat
    let fA : Nat := (ba &&& 0x7FFFFF).toNat
    let eB : Nat := ((bb >>> 23) &&& 0xFF).toNat
    let fB : Nat := (bb &&& 0x7FFFFF).toNat
    let expA : Nat := if eA == 0 then 1 else eA
    let sigA : Nat := if eA == 0 then fA else (1 <<< 23) ||| fA
    let expB : Nat := if eB == 0 then 1 else eB
    let sigB : Nat := if eB == 0 then fB else (1 <<< 23) ||| fB
    if expA < expB then
      a
    else
      let rem := mulPow2Mod sigA sigB (expA - expB)
      if rem == 0 then
        Float32.ofBits (signA <<< 31)
      else
        let (resE, resF) := normalizeRem 23 expB rem
        Float32.ofBits ((signA <<< 31) ||| (UInt32.ofNat resE <<< 23) ||| UInt32.ofNat resF)

/-- Exact JVMS §6.5 `drem` (`double` remainder, matching HotSpot / IEEE 754 truncated remainder `fmod`). -/
def drem64 (a b : Float) : Float :=
  if a.isNaN || b.isNaN || !a.isFinite || b == 0.0 then
    Float.ofBits 0x7FF8000000000000
  else if !b.isFinite || a == 0.0 then
    a
  else
    let ba := a.toBits
    let bb := b.toBits
    let signA : UInt64 := ba >>> 63
    let eA : Nat := ((ba >>> 52) &&& 0x7FF).toNat
    let fA : Nat := (ba &&& 0xFFFFFFFFFFFFF).toNat
    let eB : Nat := ((bb >>> 52) &&& 0x7FF).toNat
    let fB : Nat := (bb &&& 0xFFFFFFFFFFFFF).toNat
    let expA : Nat := if eA == 0 then 1 else eA
    let sigA : Nat := if eA == 0 then fA else (1 <<< 52) ||| fA
    let expB : Nat := if eB == 0 then 1 else eB
    let sigB : Nat := if eB == 0 then fB else (1 <<< 52) ||| fB
    if expA < expB then
      a
    else
      let rem := mulPow2Mod sigA sigB (expA - expB)
      if rem == 0 then
        Float.ofBits (signA <<< 63)
      else
        let (resE, resF) := normalizeRem 52 expB rem
        Float.ofBits ((signA <<< 63) ||| (UInt64.ofNat resE <<< 52) ||| UInt64.ofNat resF)

/-- Exact `java.lang.Float.floatToIntBits` / `Float.hashCode(float)` (canonicalizes NaN to `0x7FC00000`). -/
def floatToIntBits (f : Float32) : UInt32 :=
  if f.isNaN then 0x7FC00000 else f.toBits

/-- Exact `java.lang.Float.compare(float, float)` total ordering (`-1`, `0`, `1`). -/
def floatCompare (a b : Float32) : UInt32 :=
  if a < b then 4294967295
  else if a > b then 1
  else
    let ba := floatToIntBits a
    let bb := floatToIntBits b
    if ba == bb then 0
    else if ba.toBitVec.slt bb.toBitVec then 4294967295
    else 1

/-- Exact `java.lang.Double.doubleToLongBits` (canonicalizes NaN to `0x7FF8000000000000`). -/
def doubleToLongBits (d : Float) : UInt64 :=
  if d.isNaN then 0x7FF8000000000000 else d.toBits

/-- Exact `java.lang.Double.hashCode(double)`. -/
def doubleHashCode (d : Float) : UInt32 :=
  let bits := doubleToLongBits d
  (bits ^^^ (bits >>> 32)).toUInt32

/-- Exact `java.lang.Double.compare(double, double)` total ordering (`-1`, `0`, `1`). -/
def doubleCompare (a b : Float) : UInt32 :=
  if a < b then 4294967295
  else if a > b then 1
  else
    let ba := doubleToLongBits a
    let bb := doubleToLongBits b
    if ba == bb then 0
    else if ba.toBitVec.slt bb.toBitVec then 4294967295
    else 1

/-- Exact `java.lang.Math.abs(float)` (clears IEEE 754 sign bit). -/
def mathAbsF32 (a : Float32) : Float32 :=
  Float32.ofBits (a.toBits &&& 0x7FFFFFFF)

/-- Exact `java.lang.Math.min(float, float)` (propagates NaN and prefers `-0.0f` over `+0.0f`). -/
def mathMinF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if b.isNaN then b
  else if a == 0.0 && b == 0.0 && b.toBits == 0x80000000 then b
  else if a <= b then a
  else b

/-- Exact `java.lang.Math.max(float, float)` (propagates NaN and prefers `+0.0f` over `-0.0f`). -/
def mathMaxF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if b.isNaN then b
  else if a == 0.0 && b == 0.0 && a.toBits == 0x80000000 then b
  else if a >= b then a
  else b

/-- Exact `java.lang.Long.bitCount(long)` (SWAR population count). -/
def longBitCount (v : UInt64) : UInt32 :=
  let i : UInt64 := v - ((v >>> 1) &&& (0x5555555555555555 : UInt64))
  let i : UInt64 := (i &&& (0x3333333333333333 : UInt64)) + ((i >>> 2) &&& (0x3333333333333333 : UInt64))
  let i : UInt64 := (i + (i >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  let i : UInt64 := i + (i >>> 8)
  let i : UInt64 := i + (i >>> 16)
  let i : UInt64 := i + (i >>> 32)
  (i &&& (0x7F : UInt64)).toUInt32

/-- Exact `java.lang.Long.numberOfTrailingZeros(long)`. -/
def longNumberOfTrailingZeros (v : UInt64) : UInt32 :=
  if v == 0 then 64
  else
    let (n, x) : Nat × UInt64 := if (v &&& (0xFFFFFFFF : UInt64)) == 0 then (32, v >>> 32) else (0, v)
    let (n, x) : Nat × UInt64 := if (x &&& (0xFFFF : UInt64)) == 0 then (n + 16, x >>> 16) else (n, x)
    let (n, x) : Nat × UInt64 := if (x &&& (0xFF : UInt64)) == 0 then (n + 8, x >>> 8) else (n, x)
    let (n, x) : Nat × UInt64 := if (x &&& (0xF : UInt64)) == 0 then (n + 4, x >>> 4) else (n, x)
    let (n, x) : Nat × UInt64 := if (x &&& (0x3 : UInt64)) == 0 then (n + 2, x >>> 2) else (n, x)
    let n : Nat := if (x &&& (0x1 : UInt64)) == 0 then n + 1 else n
    UInt32.ofNat n

/-- Exact `java.lang.String.hashCode()` over UTF-16 code units (`h = 31 * h + u`), encoding
supplementary Unicode scalar values as surrogate pairs. -/
def javaStringHashCode (s : String) : UInt32 :=
  s.toList.foldl (fun h c =>
    let cp := c.toNat
    if cp < 0x10000 then
      h * 31 + UInt32.ofNat cp
    else
      let v := cp - 0x10000
      let hi := 0xD800 + v / 0x400
      let lo := 0xDC00 + v % 0x400
      (h * 31 + UInt32.ofNat hi) * 31 + UInt32.ofNat lo) 0

def tableswitchTarget (key : UInt32) (low : Int32) (targets : List Nat) (defaultTarget : Nat) : Nat :=
  let offset := key.toBitVec.toInt - low.toInt
  if 0 ≤ offset ∧ offset < targets.length then targets[offset.toNat]! else defaultTarget

def lookupswitchTarget (key : UInt32) (cases : List (Int32 × Nat)) (defaultTarget : Nat) : Nat :=
  match cases.find? (fun (k, _) => k.toUInt32 == key) with
  | some (_, t) => t
  | none => defaultTarget

@[simp] def defaultClassIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls || supCls == "java/lang/Object" ||
  match subCls, supCls with
  | "java/util/ArrayList", "java/util/AbstractList" => true
  | "java/util/ArrayList", "java/util/AbstractCollection" => true
  | "java/util/ArrayList", "java/util/List" => true
  | "java/util/ArrayList", "java/util/SequencedCollection" => true
  | "java/util/ArrayList", "java/util/Collection" => true
  | "java/util/ArrayList", "java/lang/Iterable" => true
  | "java/util/ArrayList", "java/io/Serializable" => true
  | "java/util/ArrayList", "java/lang/Cloneable" => true
  | "java/util/ArrayList", "java/util/RandomAccess" => true
  | "java/util/List", "java/util/SequencedCollection" => true
  | "java/util/List", "java/util/Collection" => true
  | "java/util/List", "java/lang/Iterable" => true
  | "java/util/SequencedCollection", "java/util/Collection" => true
  | "java/util/SequencedCollection", "java/lang/Iterable" => true
  | "java/util/Set", "java/util/Collection" => true
  | "java/util/Set", "java/lang/Iterable" => true
  | "java/lang/String", "java/lang/CharSequence" => true
  | "java/lang/String", "java/io/Serializable" => true
  | "java/lang/String", "java/lang/Comparable" => true
  | "java/lang/String", "java/lang/constant/Constable" => true
  | "java/lang/String", "java/lang/constant/ConstantDesc" => true
  | "java/lang/StringBuilder", "java/lang/AbstractStringBuilder" => true
  | "java/lang/StringBuilder", "java/lang/CharSequence" => true
  | "java/lang/StringBuilder", "java/lang/Appendable" => true
  | "java/lang/StringBuilder", "java/lang/Comparable" => true
  | "java/lang/StringBuilder", "java/io/Serializable" => true
  | "java/lang/Byte", "java/lang/Number" => true
  | "java/lang/Byte", "java/io/Serializable" => true
  | "java/lang/Byte", "java/lang/Comparable" => true
  | "java/lang/Byte", "java/lang/constant/Constable" => true
  | "java/lang/Boolean", "java/io/Serializable" => true
  | "java/lang/Boolean", "java/lang/Comparable" => true
  | "java/lang/Boolean", "java/lang/constant/Constable" => true
  | "java/lang/Integer", "java/lang/Number" => true
  | "java/lang/Integer", "java/io/Serializable" => true
  | "java/lang/Integer", "java/lang/Comparable" => true
  | "java/lang/Integer", "java/lang/constant/Constable" => true
  | "java/lang/Integer", "java/lang/constant/ConstantDesc" => true
  | "java/lang/Long", "java/lang/Number" => true
  | "java/lang/Long", "java/io/Serializable" => true
  | "java/lang/Long", "java/lang/Comparable" => true
  | "java/lang/Long", "java/lang/constant/Constable" => true
  | "java/lang/Long", "java/lang/constant/ConstantDesc" => true
  | "java/lang/Number", "java/io/Serializable" => true
  | "java/lang/Class", "java/io/Serializable" => true
  | "java/lang/Class", "java/lang/reflect/GenericDeclaration" => true
  | "java/lang/Class", "java/lang/reflect/Type" => true
  | "java/lang/Class", "java/lang/reflect/AnnotatedElement" => true
  | "java/lang/Class", "java/lang/invoke/TypeDescriptor" => true
  | "java/lang/Class", "java/lang/invoke/TypeDescriptor$OfField" => true
  | "java/lang/Class", "java/lang/constant/Constable" => true
  | _, _ => false

def defaultIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls || supCls == "java/lang/Object" ||
  if startsWithBracket subCls then
    isArraySubtypeOf defaultClassIsSubtypeOf subCls supCls
  else
    defaultClassIsSubtypeOf subCls supCls

def defaultCheckInstanceOf {Ext : Type} (extFn : String → Ext → Bool) (cls : String) (v : JvmVal Ext) : Bool :=
  match v with
  | .null | .unit | .uninit | .i32 _ | .i64 _ | .f32 _ | .f64 _ | .bool _ | .heapRef _ | .allocRef _ => false
  | .boxedBool _ => defaultIsSubtypeOf "java/lang/Boolean" cls
  | .boxedByte _ => defaultIsSubtypeOf "java/lang/Byte" cls
  | .boxedInt _ => defaultIsSubtypeOf "java/lang/Integer" cls
  | .boxedLong _ => defaultIsSubtypeOf "java/lang/Long" cls
  | .boxedUByte _ => cls == "kotlin/UByte" || cls == "java/lang/Object" || cls == "java/lang/Comparable"
  | .boxedUInt _ => cls == "kotlin/UInt" || cls == "java/lang/Object" || cls == "java/lang/Comparable"
  | .boxedULong _ => cls == "kotlin/ULong" || cls == "java/lang/Object" || cls == "java/lang/Comparable"
  | .pair _ _ => cls == "kotlin/Pair" || cls == "java/lang/Object" || cls == "java/io/Serializable"
  | .str _ => defaultIsSubtypeOf "java/lang/String" cls
  | .classRef _ => defaultIsSubtypeOf "java/lang/Class" cls
  | .strArr _ => defaultIsSubtypeOf "[Ljava/lang/String;" cls
  | .ext e => extFn cls e

def defaultCheckCast {Ext : Type} (extFn : String → Ext → Option (JvmVal Ext))
    (cls : String) (v : JvmVal Ext) : Option (JvmVal Ext) :=
  match v with
  | .null => some .null
  | .ext e => extFn cls e
  | _ => if defaultCheckInstanceOf (fun _ _ => false) cls v then some v else none

/-- Domain extension hooks configuring per-module types, calls, and heap interactions. -/
structure JvmHooks (Ext Heap : Type) where
  beqExt : Ext → Ext → Bool := fun _ _ => false
  beqRefExt : Ext → Ext → Option Bool := fun _ _ => none
  extDisjointFromHeap : Ext → Bool := fun _ => false
  iteVal : Bool → Option (JvmVal Ext) → Option (JvmVal Ext) → Option (JvmVal Ext) := defaultIteVal
  isZero? : JvmVal Ext → Option Bool := fun v => v.asI32?.map (· == 0)
  iteZero? : JvmVal Ext → Option (JvmVal Ext) → Option (JvmVal Ext) → Option (JvmVal Ext) :=
    fun v jump fall => match v.asI32? with | some x => defaultIteVal (x == 0) jump fall | none => none
  iteNonZero? : JvmVal Ext → Option (JvmVal Ext) → Option (JvmVal Ext) → Option (JvmVal Ext) :=
    fun v jump fall => match v.asI32? with | some x => defaultIteVal (!(x == 0)) jump fall | none => none
  ireturnVal : JvmVal Ext → JvmVal Ext := id
  stepNewClass : JvmState Ext Heap → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun st cls => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  checkInstanceOf : String → JvmVal Ext → Bool := defaultCheckInstanceOf (fun _ _ => false)
  checkCast : String → JvmVal Ext → Option (JvmVal Ext) := defaultCheckCast (fun _ _ => none)
  isSubtypeOf : String → String → Bool := defaultIsSubtypeOf
  resolveStatic : JvmState Ext Heap → String → String → String → Option (JvmVal Ext) := fun _ _ _ _ => none
  stepInvokeVirtual : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepInvokeSpecial : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepInvokeStatic : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepInvokeInterface : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepInvokeDynamic : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepGetField : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepPutField : JvmState Ext Heap → String → String → String → Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
    fun _ _ _ _ => .inr none
  stepPutStatic : JvmState Ext Heap → String → String → String → Option (Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext)) :=
    fun _ _ _ _ => none
  formatConcatArgExt : JvmHeap Ext → Heap → JvmVal Ext → Option String := fun _ _ _ => none

private def parseParamTagsAux (inArr inClass : Bool := false) : List Char → List Char
  | [] => []
  | c :: rest =>
    if inClass then
      if c == ';' then 'L' :: parseParamTagsAux false false rest
      else parseParamTagsAux false true rest
    else if inArr then
      if c == '[' then parseParamTagsAux true false rest
      else if c == 'L' then parseParamTagsAux false true rest
      else 'L' :: parseParamTagsAux false false rest
    else
      match c with
      | ')' => []
      | 'L' => parseParamTagsAux false true rest
      | '[' => parseParamTagsAux true false rest
      | _ => c :: parseParamTagsAux false false rest

def parseMethodParamTags (desc : String) : List Char :=
  match desc.toList.dropWhile (· != '(') with
  | '(' :: rest => parseParamTagsAux false false rest
  | _ => []

def formatConcatArg {Ext : Type} (formatExt : JvmVal Ext → Option String := fun _ => none)
    (tag : Char) (v : JvmVal Ext) : Option String :=
  match tag with
  | 'I' => v.asI32?.map i32ToDecimalString
  | 'B' => v.asI32?.map fun x => i32ToDecimalString (UInt32.ofBitVec ((x.toBitVec.setWidth 8).signExtend 32))
  | 'S' => v.asI32?.map fun x => i32ToDecimalString (UInt32.ofBitVec ((x.toBitVec.setWidth 16).signExtend 32))
  | 'J' => v.asI64?.map i64ToDecimalString
  | 'C' => v.asI32? >>= utf16UnitToChar? |>.map String.singleton
  | 'Z' => v.asI32?.map fun x => if x != 0 then "true" else "false"
  | 'D' => match v with | .f64 _ => formatExt v | _ => none
  | 'F' => match v with | .f32 _ => formatExt v | _ => none
  | _ =>
    match v with
    | .str s => some s
    | .null => some "null"
    | .boxedInt n => some (i32ToDecimalString n)
    | .boxedLong n => some (i64ToDecimalString n)
    | .boxedByte n => some (i32ToDecimalString (UInt32.ofBitVec ((n.toBitVec.setWidth 8).signExtend 32)))
    | .boxedUByte n => some (Nat.repr (n &&& 0xFF).toNat)
    | .boxedUInt n => some (Nat.repr n.toNat)
    | .boxedULong n => some (Nat.repr n.toNat)
    | .boxedBool b => some (if b then "true" else "false")
    | .i32 n => some (i32ToDecimalString n)
    | .i64 n => some (i64ToDecimalString n)
    | _ => formatExt v

private def interpConcatRecipeAux {Ext : Type} (formatExt : JvmVal Ext → Option String) :
    List Char → List (Char × JvmVal Ext) → Option String
  | [], [] => some ""
  | [], _ :: _ => none
  | c :: cs, tagged =>
    -- `\u0002` splices a bootstrap-method constant, which the lifted recipe does not carry: fail closed.
    if c.toNat == 2 then none
    else if c.toNat == 1 then
      match tagged with
      | (tag, v) :: tRest =>
        match formatConcatArg formatExt tag v, interpConcatRecipeAux formatExt cs tRest with
        | some s1, some s2 => some (s1 ++ s2)
        | _, _ => none
      | [] => none
    else
      match interpConcatRecipeAux formatExt cs tagged with
      | some s2 => some (String.singleton c ++ s2)
      | none => none

def evalMakeConcatWithConstants {Ext : Type} (recipe desc : String)
    (stack : List (JvmVal Ext))
    (formatExt : JvmVal Ext → Option String := fun _ => none) :
    Option (String × List (JvmVal Ext)) :=
  let tags := parseMethodParamTags desc
  let n := tags.length
  if stack.length < n then none
  else
    let args := (stack.take n).reverse
    let rest := stack.drop n
    match interpConcatRecipeAux formatExt recipe.toList (tags.zip args) with
    | some s => some (s, rest)
    | none => none

def evalInstanceOf {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (jh : JvmHeap Ext) (cls : String) (v : JvmVal Ext) : Bool :=
  match v with
  | .null => false
  | .heapRef addr => jh.checkInstanceOf cls addr hooks.isSubtypeOf
  | _ => hooks.checkInstanceOf cls v

/-- Fail-closed `instanceof` evaluation: returns `none` on dangling `.heapRef` addresses,
uninitialized/opaque `.uninit`/`.allocRef`, or non-reference primitive values (per JVMS §6.5),
`some false` on `.null`, and otherwise delegates to `HeapObj.matchesType` or `evalInstanceOf`. -/
def evalInstanceOf? {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (jh : JvmHeap Ext) (cls : String) (v : JvmVal Ext) : Option Bool :=
  match v with
  | .null => some false
  | .heapRef addr => (jh.get? addr).map fun obj => obj.matchesType hooks.isSubtypeOf cls
  | .i32 _ | .i64 _ | .f32 _ | .f64 _ | .bool _ | .unit | .uninit | .allocRef _ => none
  | _ => some (evalInstanceOf hooks jh cls v)

def evalCheckCast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (jh : JvmHeap Ext) (cls : String) (v : JvmVal Ext) : Option (JvmVal Ext) :=
  match v with
  | .null => some .null
  | .heapRef addr => jh.checkCast cls addr hooks.isSubtypeOf
  | _ => hooks.checkCast cls v

def isArrayElemCompat {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (jh : JvmHeap Ext) (elemCls : String) (v : JvmVal Ext) : Bool :=
  match v with
  | .null => true
  | .heapRef addr =>
    if elemCls == "java/lang/Object" then (jh.get? addr).isSome
    else jh.checkInstanceOf elemCls addr hooks.isSubtypeOf
  | _ =>
    if elemCls == "java/lang/Object" then v.isRef
    else evalInstanceOf hooks jh elemCls v

def dedupJvmVals {Ext : Type} (beq : JvmVal Ext → JvmVal Ext → Bool)
    (xs : List (JvmVal Ext)) : List (JvmVal Ext) :=
  xs.foldl (fun acc x => if acc.any (fun y => beq x y) then acc else acc ++ [x]) []

def extractListArray? {Ext : Type} (h : JvmHeap Ext) (addr : Nat) : Option (Array (JvmVal Ext)) :=
  match h.get? addr with
  | some (.instance cls fields) =>
    if cls == "java/util/List" || cls == "java/util/ArrayList" || cls == "java/util/Set" then
      match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
      | some (.heapRef arrAddr) =>
        match h.get? arrAddr with
        | some (.objArray _ elems) => some elems
        | _ => none
      | _ => none
    else none
  | _ => none

private def stepCopyOfRange {Ext Heap : Type} (st : JvmState Ext Heap)
    (addr : Nat) (fromIdx toIdx : Int) (rest : List (JvmVal Ext)) :
    Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match st.jvmHeap.get? addr with
  | some (.byteArray elems) =>
    if fromIdx < 0 || toIdx < fromIdx || toIdx > elems.size then .inr none
    else
      let f := fromIdx.toNat
      let n := toIdx.toNat - f
      let sliced := Array.ofFn (n := n) (fun i => elems[f + i.val]!)
      let (newAddr, h') := st.jvmHeap.alloc (.byteArray sliced)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
  | some (.longArray elems) =>
    if fromIdx < 0 || toIdx < fromIdx || toIdx > elems.size then .inr none
    else
      let f := fromIdx.toNat
      let n := toIdx.toNat - f
      let sliced := Array.ofFn (n := n) (fun i => elems[f + i.val]!)
      let (newAddr, h') := st.jvmHeap.alloc (.longArray sliced)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
  | some (.intArray elems) =>
    if fromIdx < 0 || toIdx < fromIdx || toIdx > elems.size then .inr none
    else
      let f := fromIdx.toNat
      let n := toIdx.toNat - f
      let sliced := Array.ofFn (n := n) (fun i => elems[f + i.val]!)
      let (newAddr, h') := st.jvmHeap.alloc (.intArray sliced)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
  | some (.objArray cls elems) =>
    if fromIdx < 0 || toIdx < fromIdx || toIdx > elems.size then .inr none
    else
      let f := fromIdx.toNat
      let n := toIdx.toNat - f
      let sliced := Array.ofFn (n := n) (fun i => elems[f + i.val]!)
      let (newAddr, h') := st.jvmHeap.alloc (.objArray cls sliced)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
  | _ => .inr none

private def stepFillRange {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (st : JvmState Ext Heap)
    (addr : Nat) (elem fromVal toVal maskVal : JvmVal Ext) (rest : List (JvmVal Ext)) :
    Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match maskVal.asI32? with
  | none => .inr none
  | some mask =>
    let resolveBounds (size : Nat) : Option (Int × Int) :=
      let f? := if (mask &&& 2) != 0 then some (0 : Int) else fromVal.asI32?.map (·.toBitVec.toInt)
      let t? := if (mask &&& 4) != 0 then some (size : Int) else toVal.asI32?.map (·.toBitVec.toInt)
      match f?, t? with
      | some f, some t => if f < 0 || t < f || t > size then none else some (f, t)
      | _, _ => none
    match st.jvmHeap.get? addr with
    | some (.objArray cls elems) =>
      if !isArrayElemCompat hooks st.jvmHeap cls elem then .inr none
      else match resolveBounds elems.size with
        | none => .inr none
        | some (fromIdx, toIdx) =>
          let filled := Array.ofFn (n := elems.size) (fun i =>
            if fromIdx.toNat ≤ i.val && i.val < toIdx.toNat then elem else elems[i.val])
          let h' := st.jvmHeap.set addr (.objArray cls filled)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | some (.byteArray elems) =>
      match resolveBounds elems.size, elem.asI32? with
      | some (fromIdx, toIdx), some ev =>
        let b := ev.toUInt8
        let filled := Array.ofFn (n := elems.size) (fun i =>
          if fromIdx.toNat ≤ i.val && i.val < toIdx.toNat then b else elems[i.val])
        let h' := st.jvmHeap.set addr (.byteArray filled)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | some (.intArray elems) =>
      match resolveBounds elems.size, elem.asI32? with
      | some (fromIdx, toIdx), some v =>
        let filled := Array.ofFn (n := elems.size) (fun i =>
          if fromIdx.toNat ≤ i.val && i.val < toIdx.toNat then v else elems[i.val])
        let h' := st.jvmHeap.set addr (.intArray filled)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | some (.longArray elems) =>
      match resolveBounds elems.size, elem.asI64? with
      | some (fromIdx, toIdx), some v =>
        let filled := Array.ofFn (n := elems.size) (fun i =>
          if fromIdx.toNat ≤ i.val && i.val < toIdx.toNat then v else elems[i.val])
        let h' := st.jvmHeap.set addr (.longArray filled)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none

def stepInvokeVirtualGeneric {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (st : JvmState Ext Heap) (cls method desc : String) : Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match cls with
  | "kotlin/UInt" =>
    match method, st.stack with
    | "unbox-impl", .boxedUInt v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "kotlin/Pair" =>
    match method, st.stack with
    | "getFirst", .pair a _ :: rest => .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "getSecond", .pair _ b :: rest => .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/Integer" =>
    match method, st.stack with
    | "intValue", .boxedInt v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/Byte" =>
    match method, st.stack with
    | "byteValue", .boxedByte v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofBitVec ((v.toBitVec.setWidth 8).signExtend 32)) :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/Long" =>
    match method, st.stack with
    | "longValue", .boxedLong v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/Number" =>
    match method, st.stack with
    | "byteValue", .boxedByte v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofBitVec ((v.toBitVec.setWidth 8).signExtend 32)) :: rest })
    | "intValue", .boxedInt v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "longValue", .boxedLong v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "kotlin/UByte" =>
    match method, st.stack with
    | "unbox-impl", .boxedUByte v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofBitVec ((v.toBitVec.setWidth 8).signExtend 32)) :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "kotlin/ULong" =>
    match method, st.stack with
    | "unbox-impl", .boxedULong v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/Boolean" =>
    match method, st.stack with
    | "booleanValue", .boxedBool b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/StringBuilder" =>
    match method, desc, st.stack with
    | "append", "(Ljava/lang/String;)Ljava/lang/StringBuilder;", arg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.stringBuilder buf) =>
        match arg with
        | .str str =>
          let h' := st.jvmHeap.set addr (.stringBuilder (buf ++ str))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | .null =>
          let h' := st.jvmHeap.set addr (.stringBuilder (buf ++ "null"))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "append", "(I)Ljava/lang/StringBuilder;", arg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, arg.asI32? with
      | some (.stringBuilder buf), some v =>
        let h' := st.jvmHeap.set addr (.stringBuilder (buf ++ i32ToDecimalString v))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "append", "(C)Ljava/lang/StringBuilder;", arg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, arg.asI32? >>= utf16UnitToChar? with
      | some (.stringBuilder buf), some ch =>
        let h' := st.jvmHeap.set addr (.stringBuilder (buf ++ String.singleton ch))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "append", "(J)Ljava/lang/StringBuilder;", arg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, arg.asI64? with
      | some (.stringBuilder buf), some v =>
        let h' := st.jvmHeap.set addr (.stringBuilder (buf ++ i64ToDecimalString v))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "toString", "()Ljava/lang/String;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.stringBuilder buf) =>
        .inl (some { st with pc := st.pc + 1, stack := .str buf :: rest })
      | _ => .inr none
    | _, _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/String" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (javaStringHashCode s) :: rest })
    | "equals", "(Ljava/lang/Object;)Z", other :: .str s :: rest =>
      let eq := match other with | .str t => s == t | _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | _, _, _ => hooks.stepInvokeVirtual st cls method desc
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "toString", "()Ljava/lang/String;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.stringBuilder buf) => .inl (some { st with pc := st.pc + 1, stack := .str buf :: rest })
      | _ => hooks.stepInvokeVirtual st cls method desc
    | _, _, _ => hooks.stepInvokeVirtual st cls method desc
  | _ => hooks.stepInvokeVirtual st cls method desc

def stepInvokeSpecialGeneric {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (st : JvmState Ext Heap) (cls method desc : String) : Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match cls with
  | "kotlin/Pair" =>
    match method, st.stack with
    | "<init>", b :: a :: .allocRef "kotlin/Pair" :: .allocRef "kotlin/Pair" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | "<init>", b :: a :: .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | _, _ => hooks.stepInvokeSpecial st cls method desc
  | "kotlin/NoWhenBranchMatchedException" =>
    match method, st.stack with
    | "<init>",
        .allocRef "kotlin/NoWhenBranchMatchedException" :: .allocRef "kotlin/NoWhenBranchMatchedException" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "kotlin/NoWhenBranchMatchedException" :: rest })
    | "<init>", .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "kotlin/NoWhenBranchMatchedException" :: rest })
    | _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/lang/IllegalArgumentException" =>
    match method, st.stack with
    | "<init>", _msg :: .allocRef "java/lang/IllegalArgumentException" :: .allocRef "java/lang/IllegalArgumentException" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/IllegalArgumentException" :: rest })
    | "<init>", _msg :: .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/IllegalArgumentException" :: rest })
    | _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/lang/IllegalStateException" =>
    match method, st.stack with
    | "<init>", _msg :: .allocRef "java/lang/IllegalStateException" :: .allocRef "java/lang/IllegalStateException" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/IllegalStateException" :: rest })
    | "<init>", _msg :: .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/IllegalStateException" :: rest })
    | _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => hooks.stepInvokeSpecial st cls method desc
    | "<init>", "()V", .allocRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/lang/UnsupportedOperationException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V",
        _msg :: .allocRef "java/lang/UnsupportedOperationException" :: .allocRef "java/lang/UnsupportedOperationException" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/UnsupportedOperationException" :: rest })
    | "<init>", "(Ljava/lang/String;)V", _msg :: .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/UnsupportedOperationException" :: rest })
    | _, _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/lang/RuntimeException" =>
    match method, desc, st.stack with
    | "<init>", "()V",
        .allocRef "java/lang/RuntimeException" :: .allocRef "java/lang/RuntimeException" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/RuntimeException" :: rest })
    | "<init>", "()V", .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/RuntimeException" :: rest })
    | "<init>", "(Ljava/lang/String;)V",
        _msg :: .allocRef "java/lang/RuntimeException" :: .allocRef "java/lang/RuntimeException" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/RuntimeException" :: rest })
    | "<init>", "(Ljava/lang/String;)V", _msg :: .uninit :: .uninit :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/lang/RuntimeException" :: rest })
    | _, _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/lang/StringBuilder" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.stringBuilder _) =>
        let h' := st.jvmHeap.set addr (.stringBuilder "")
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "<init>", "(Ljava/lang/String;)V", .str s :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.stringBuilder _) =>
        let h' := st.jvmHeap.set addr (.stringBuilder s)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => hooks.stepInvokeSpecial st cls method desc
  | "java/util/ArrayList" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", capVal :: .allocRef "java/util/ArrayList" :: .allocRef "java/util/ArrayList" :: rest =>
      match capVal.asI32? with
      | some cap =>
        if cap.toBitVec.slt 0#32 then .inr none
        else
          let (arrAddr, h1) := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
          let (listAddr, h2) := h1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h2 })
      | none => .inr none
    | "<init>", "()V", .allocRef "java/util/ArrayList" :: .allocRef "java/util/ArrayList" :: rest =>
      let (arrAddr, h1) := st.jvmHeap.alloc (.objArray "java/lang/Object" #[])
      let (listAddr, h2) := h1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h2 })
    | _, _, _ => hooks.stepInvokeSpecial st cls method desc
  | _ => hooks.stepInvokeSpecial st cls method desc

def stepInvokeStaticKotlin25 {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (st : JvmState Ext Heap) (cls method desc : String) : Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match cls with
  | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
    match method, desc, st.stack with
    | "wrapContinuation", "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;", cont :: spilled :: lineNum :: fName :: mName :: declCls :: rest =>
      if declCls.isNull || mName.isNull || fName.isNull || lineNum.asI32?.isNone || spilled.isNull || cont.isNull then
        .inr none
      else
        .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
    match method, desc, st.stack with
    | "throwNoWhenBranchMatchedException", "(Ljava/lang/Object;)Ljava/lang/Void;", _ :: _ =>
      .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | _ => hooks.stepInvokeStatic st cls method desc

def stepInvokeStaticGeneric {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (st : JvmState Ext Heap) (cls method desc : String) : Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match cls with
  | "kotlin/UInt" =>
    match method, desc, st.stack with
    | "constructor-impl", "(I)I", v :: _ =>
      if v.asI32?.isSome then .inl (some { st with pc := st.pc + 1 }) else .inr none
    | "box-impl", "(I)Lkotlin/UInt;", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedUInt x :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", v :: _ =>
      if v.asI64?.isSome then .inl (some { st with pc := st.pc + 1 }) else .inr none
    | "box-impl", "(J)Lkotlin/ULong;", v :: rest =>
      match v.asI64? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedULong x :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/UByte" =>
    match method, desc, st.stack with
    | "constructor-impl", "(B)B", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | none => .inr none
    | "box-impl", "(B)Lkotlin/UByte;", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedUByte (x &&& 0xFF) :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/ULongArray" =>
    match method, desc, st.stack with
    | "constructor-impl", "([J)[J", v :: _ =>
      if v.isRef then .inl (some { st with pc := st.pc + 1 }) else .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "compare", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        let res : UInt32 := if va == vb then 0 else if va.toBitVec.slt vb.toBitVec then 4294967295 else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
      if a.equalsModeled st.jvmHeap (fun e => hooks.beqExt e e) &&
          b.equalsModeled st.jvmHeap (fun e => hooks.beqExt e e) then
        .inl (some { st with pc := st.pc + 1, stack := .bool (JvmVal.beqVal hooks.beqExt a b) :: rest })
      else hooks.stepInvokeStatic st cls method desc
    | "checkNotNull", "(Ljava/lang/Object;Ljava/lang/String;)V", _msg :: obj :: rest
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _msg :: obj :: rest
    | "checkNotNullExpressionValue", "(Ljava/lang/Object;Ljava/lang/String;)V", _msg :: obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Integer" =>
    match method, desc, st.stack with
    | "valueOf", "(I)Ljava/lang/Integer;", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedInt x :: rest })
      | none => .inr none
    | "compareUnsigned", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        let res : UInt32 := if va == vb then 0 else if va < vb then 4294967295 else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "divideUnsigned", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        if vb == 0 then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := .i32 (va / vb) :: rest })
      | _, _ => .inr none
    | "remainderUnsigned", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        if vb == 0 then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := .i32 (va % vb) :: rest })
      | _, _ => .inr none
    | "numberOfLeadingZeros", "(I)I", a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (nlz32 va) :: rest })
      | none => .inr none
    | "hashCode", "(I)I", a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 va :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Character" =>
    match method, desc, st.stack with
    | "hashCode", "(C)I", a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (va &&& 0xFFFF) :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Long" =>
    match method, desc, st.stack with
    | "compareUnsigned", "(JJ)I", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        let res : UInt32 := if va == vb then 0 else if va < vb then 4294967295 else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "hashCode", "(J)I", a :: rest =>
      match a.asI64? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (va ^^^ (va >>> 32)).toUInt32 :: rest })
      | none => .inr none
    | "bitCount", "(J)I", a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (longBitCount va) :: rest })
      | none => .inr none
    | "numberOfTrailingZeros", "(J)I", a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (longNumberOfTrailingZeros va) :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Float" =>
    match method, desc, st.stack with
    | "floatToRawIntBits", "(F)I", a :: rest =>
      match a.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 f.toBits :: rest })
      | none => .inr none
    | "intBitsToFloat", "(I)F", a :: rest =>
      match a.asI32? with
      | some bits => .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits bits) :: rest })
      | none => .inr none
    | "isNaN", "(F)Z", a :: rest =>
      match a.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (if f.isNaN then 1 else 0) :: rest })
      | none => .inr none
    | "hashCode", "(F)I", a :: rest =>
      match a.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (floatToIntBits f) :: rest })
      | none => .inr none
    | "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (floatCompare va vb) :: rest })
      | _, _ => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Double" =>
    match method, desc, st.stack with
    | "doubleToRawLongBits", "(D)J", a :: rest =>
      match a.asF64? with
      | some d => .inl (some { st with pc := st.pc + 1, stack := .i64 d.toBits :: rest })
      | none => .inr none
    | "isNaN", "(D)Z", a :: rest =>
      match a.asF64? with
      | some d => .inl (some { st with pc := st.pc + 1, stack := .i32 (if d.isNaN then 1 else 0) :: rest })
      | none => .inr none
    | "hashCode", "(D)I", a :: rest =>
      match a.asF64? with
      | some d => .inl (some { st with pc := st.pc + 1, stack := .i32 (doubleHashCode d) :: rest })
      | none => .inr none
    | "compare", "(DD)I", b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (doubleCompare va vb) :: rest })
      | _, _ => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Math" =>
    match method, desc, st.stack with
    | "abs", "(I)I", a :: rest =>
      match a.asI32? with
      | some va =>
        let res : UInt32 := if va.toBitVec.slt 0#32 then -va else va
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | none => .inr none
    | "abs", "(J)J", a :: rest =>
      match a.asI64? with
      | some va =>
        let res : UInt64 := if va.toBitVec.slt 0#64 then -va else va
        .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
      | none => .inr none
    | "abs", "(F)F", a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (mathAbsF32 va) :: rest })
      | none => .inr none
    | "min", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        let res : UInt32 := if va.toBitVec.slt vb.toBitVec then va else vb
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "max", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        let res : UInt32 := if va.toBitVec.slt vb.toBitVec then vb else va
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "min", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (mathMinF32 va vb) :: rest })
      | _, _ => .inr none
    | "max", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (mathMaxF32 va vb) :: rest })
      | _, _ => .inr none
    | "floor", "(D)D", a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 va.floor :: rest })
      | none => .inr none
    | "sqrt", "(D)D", a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.sqrt va) :: rest })
      | none => .inr none
    | "signum", "(F)F", a :: rest =>
      match a.asF32? with
      | some va =>
        let s := if va.isNaN || va == 0.0 then va else if va < 0.0 then (-1.0 : Float32) else (1.0 : Float32)
        .inl (some { st with pc := st.pc + 1, stack := .f32 s :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/ranges/RangesKt" =>
    match method, desc, st.stack with
    | "coerceIn", "(III)I", hi :: lo :: v :: rest =>
      match v.asI32?, lo.asI32?, hi.asI32? with
      | some vv, some vlo, some vhi =>
        -- Kotlin `Int.coerceIn(lo, hi)` throws `IllegalArgumentException` when `lo > hi`.
        if vhi.toBitVec.slt vlo.toBitVec then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := .i32 (coerceInI32 vv vlo vhi) :: rest })
      | _, _, _ => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/jvm/internal/TypeIntrinsics" =>
    match method, desc, st.stack with
    | "beforeCheckcastToFunctionOfArity", "(Ljava/lang/Object;I)Ljava/lang/Object;", arity :: fnObj :: rest =>
      -- Throws `ClassCastException` unless `fnObj` is null or a function of exactly this arity.
      match arity.asI32? with
      | some n =>
        if fnObj.isNull ||
            evalInstanceOf hooks st.jvmHeap ("kotlin/jvm/functions/Function" ++ toString n.toNat) fnObj then
          .inl (some { st with pc := st.pc + 1, stack := fnObj :: rest })
        else hooks.stepInvokeStatic st cls method desc
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/UByteArray" =>
    match method, desc, st.stack with
    | "constructor-impl", "(I)[B", sizeVal :: rest =>
      match sizeVal.asI32? with
      | some sz =>
        if sz.toBitVec.slt 0#32 then .inr none
        else
          let (addr, h') := st.jvmHeap.alloc (.byteArray (Array.replicate sz.toNat 0))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "get-w2LRezQ", "([BI)B", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | none => .inr none
      | some idx =>
        if idx.toBitVec.slt 0#32 then .inr none
        else match st.jvmHeap.get? addr with
          | some (.byteArray elems) =>
            if h : idx.toNat < elems.size then
              let b := UInt32.ofBitVec (elems[idx.toNat].toBitVec.signExtend 32)
              .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
            else .inr none
          | _ => .inr none
    | "set-VurrAj0", "([BIB)V", val :: idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32?, val.asI32? with
      | some idx, some v =>
        if idx.toBitVec.slt 0#32 then .inr none
        else match st.jvmHeap.get? addr with
          | some (.byteArray elems) =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.byteArray (elems.set idx.toNat v.toUInt8 h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | _ => .inr none
      | _, _ => .inr none
    | "getSize-impl", "([B)I", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.byteArray elems) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
      | _ => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/UIntArray" =>
    match method, desc, st.stack with
    | "constructor-impl", "(I)[I", sizeVal :: rest =>
      match sizeVal.asI32? with
      | some sz =>
        if sz.toBitVec.slt 0#32 then .inr none
        else
          let (addr, h') := st.jvmHeap.alloc (.intArray (Array.replicate sz.toNat 0))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "get-pVg5ArA", "([II)I", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | none => .inr none
      | some idx =>
        if idx.toBitVec.slt 0#32 then .inr none
        else match st.jvmHeap.get? addr with
          | some (.intArray elems) =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .i32 elems[idx.toNat] :: rest })
            else .inr none
          | _ => .inr none
    | "set-VXSXFK8", "([III)V", val :: idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32?, val.asI32? with
      | some idx, some v =>
        if idx.toBitVec.slt 0#32 then .inr none
        else match st.jvmHeap.get? addr with
          | some (.intArray elems) =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.intArray (elems.set idx.toNat v h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | _ => .inr none
      | _, _ => .inr none
    | "getSize-impl", "([I)I", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.intArray elems) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
      | _ => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/Boolean" =>
    match method, desc, st.stack with
    | "valueOf", "(Z)Ljava/lang/Boolean;", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (x != 0) :: rest })
      | none => .inr none
    | "hashCode", "(Z)I", a :: rest =>
      match a.asI32? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if va != 0 then 1231 else 1237) :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/lang/String" =>
    match method, desc, st.stack with
    | "valueOf", "(I)Ljava/lang/String;", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .str (i32ToDecimalString x) :: rest })
      | none => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "java/util/Arrays" =>
    match method, desc, st.stack with
    | "copyOf", "([Ljava/lang/Object;I)[Ljava/lang/Object;", newLenVal :: .heapRef addr :: rest =>
      match newLenVal.asI32? with
      | none => .inr none
      | some newLen =>
        if newLen.toBitVec.slt 0#32 then .inr none
        else match st.jvmHeap.get? addr with
          | some (.objArray elemCls elems) =>
            let n := newLen.toNat
            let copied := Array.ofFn (n := n) (fun i => if h : i.val < elems.size then elems[i.val] else .null)
            let (newAddr, h') := st.jvmHeap.alloc (.objArray elemCls copied)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
          | _ => .inr none
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/collections/CollectionsKt" =>
    match method, desc, st.stack with
    | "listOf", "([Ljava/lang/Object;)Ljava/util/List;", .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray _ _) =>
        let (listAddr, h') := st.jvmHeap.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
      | _ => .inr none
    | "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I", _dflt :: .heapRef colAddr :: rest =>
      match extractListArray? st.jvmHeap colAddr with
      | some elems => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
      | none => hooks.stepInvokeStatic st cls method desc
    | "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;", .heapRef colAddr :: rest =>
      match extractListArray? st.jvmHeap colAddr with
      | some elems =>
        if !elems.toList.all (·.equalsModeled st.jvmHeap (fun e => hooks.beqExt e e)) then
          hooks.stepInvokeStatic st cls method desc
        else
        let dedup := (dedupJvmVals (JvmVal.beqVal hooks.beqExt) elems.toList).toArray
        let (arrAddr, h1) := st.jvmHeap.alloc (.objArray "java/lang/Object" dedup)
        let (setAddr, h2) := h1.alloc (.instance "java/util/Set" [("arr", .heapRef arrAddr)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := h2 })
      | none => hooks.stepInvokeStatic st cls method desc
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/collections/ArraysKt" =>
    match method, st.stack with
    | "copyOfRange", toVal :: fromVal :: .heapRef addr :: rest =>
      match fromVal.asI32?, toVal.asI32? with
      | some f, some t => stepCopyOfRange st addr f.toBitVec.toInt t.toBitVec.toInt rest
      | _, _ => .inr none
    | "fill$default", handler :: maskVal :: toVal :: fromVal :: elem :: .heapRef addr :: rest =>
      if handler.isNull then stepFillRange hooks st addr elem fromVal toVal maskVal rest else .inr none
    | _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/collections/unsigned/UArraysKt" =>
    match method, st.stack with
    | "fill-WpHrYlw$default", handler :: maskVal :: toVal :: fromVal :: elem :: .heapRef addr :: rest =>
      if handler.isNull then stepFillRange hooks st addr elem fromVal toVal maskVal rest else .inr none
    | _, _ => hooks.stepInvokeStatic st cls method desc
  | "kotlin/text/StringsKt" =>
    match method, desc, st.stack with
    | "concatToString", "([C)Ljava/lang/String;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.charArray elems) =>
        match decodeUtf16? elems.toList with
        | some cs => .inl (some { st with pc := st.pc + 1, stack := .str (String.ofList cs) :: rest })
        | none => .inr none
      | _ => .inr none
    | "decodeToString", "([B)Ljava/lang/String;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.byteArray elems) =>
        match String.fromUTF8? ⟨elems⟩ with
        | some s => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | none => .inr none
      | _ => .inr none
    | "encodeToByteArray", "(Ljava/lang/String;)[B", .str s :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.byteArray s.toUTF8.data)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => hooks.stepInvokeStatic st cls method desc
  | _ => stepInvokeStaticKotlin25 hooks st cls method desc

def stepInvokeInterfaceGeneric {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (st : JvmState Ext Heap) (cls method desc : String) : Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match cls, method, desc, st.stack with
  | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .heapRef colAddr :: rest =>
    match extractListArray? st.jvmHeap colAddr with
    | some _ =>
      match st.jvmHeap.get? colAddr with
      | some (.instance _ fields) =>
        match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
        | some arrRef =>
          let (itAddr, h1) := st.jvmHeap.alloc (.instance "java/util/Iterator" [("arr", arrRef), ("idx", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := h1 })
        | none => .inr none
      | _ => .inr none
    | none => hooks.stepInvokeInterface st cls method desc
  | "java/util/Iterator", "hasNext", "()Z", .heapRef itAddr :: rest =>
    match st.jvmHeap.get? itAddr with
    | some (.instance "java/util/Iterator" fields) =>
      match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd,
          (fields.find? (fun (f, _) => f == "idx")).map Prod.snd with
      | some (.heapRef arrAddr), some (.i32 idx) =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          let has : UInt32 := if idx.toNat < elems.size then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 has :: rest })
        | _ => .inr none
      | _, _ => .inr none
    | _ => hooks.stepInvokeInterface st cls method desc
  | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef itAddr :: rest =>
    match st.jvmHeap.get? itAddr with
    | some (.instance "java/util/Iterator" fields) =>
      match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd,
          (fields.find? (fun (f, _) => f == "idx")).map Prod.snd with
      | some (.heapRef arrAddr), some (.i32 idx) =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          if h : idx.toNat < elems.size then
            let h1 := st.jvmHeap.set itAddr
              (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))])
            .inl (some { st with pc := st.pc + 1, stack := elems[idx.toNat] :: rest, jvmHeap := h1 })
          else .inr none
        | _ => .inr none
      | _, _ => .inr none
    | _ => hooks.stepInvokeInterface st cls method desc
  | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef listAddr :: rest =>
    match st.jvmHeap.get? listAddr with
    | some (.instance "java/util/ArrayList" fields) =>
      match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
      | some (.heapRef arrAddr) =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray arrCls elems) =>
          if isArrayElemCompat hooks st.jvmHeap arrCls elem then
            let h1 := st.jvmHeap.set arrAddr (.objArray arrCls (elems.push elem))
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h1 })
          else .inr none
        | _ => .inr none
      | _ => hooks.stepInvokeInterface st cls method desc
    | _ => hooks.stepInvokeInterface st cls method desc
  | _, _, _, _ => hooks.stepInvokeInterface st cls method desc


private def stepNewArray {Ext Heap : Type} (st : JvmState Ext Heap) (elemType : String) :
    Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match st.stack with
  | lenVal :: rest =>
    match lenVal.asI32? with
    | none => .inr none
    | some len =>
      if len.toBitVec.slt 0#32 then .inr none
      else
        let n := len.toNat
        let obj? : Option (HeapObj Ext) :=
          match elemType with
          | "boolean" => some (.boolArray (Array.replicate n false))
          | "byte" => some (.byteArray (Array.replicate n 0))
          | "char" => some (.charArray (Array.replicate n 0))
          | "short" => some (.shortArray (Array.replicate n 0))
          | "int" => some (.intArray (Array.replicate n 0))
          | "long" => some (.longArray (Array.replicate n 0))
          | "float" => some (.floatArray (Array.replicate n 0.0))
          | "double" => some (.doubleArray (Array.replicate n 0.0))
          | _ => none
        match obj? with
        | some obj =>
          let (addr, h') := st.jvmHeap.alloc obj
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
  | _ => .inr none

private def stepArrayLoad {Ext Heap : Type} (st : JvmState Ext Heap) (kind : UInt8) :
    Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match st.stack with
  | idxVal :: arrVal :: rest =>
    match idxVal.asI32? with
    | none => .inr none
    | some idx =>
      if idx.toBitVec.slt 0#32 then .inr none
      else match arrVal with
        | .heapRef addr =>
          match st.jvmHeap.get? addr, kind with
          | some (.objArray _ elems), 0 =>
            if h : idx.toNat < elems.size then .inl (some { st with pc := st.pc + 1, stack := elems[idx.toNat] :: rest })
            else .inr none
          | some (.byteArray elems), 1 =>
            if h : idx.toNat < elems.size then
              let v := UInt32.ofBitVec (elems[idx.toNat].toBitVec.signExtend 32)
              .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
            else .inr none
          | some (.boolArray elems), 1 =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .i32 (if elems[idx.toNat] then 1 else 0) :: rest })
            else .inr none
          | some (.charArray elems), 2 =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems[idx.toNat].toNat) :: rest })
            else .inr none
          | some (.intArray elems), 3 =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .i32 elems[idx.toNat] :: rest })
            else .inr none
          | some (.longArray elems), 4 =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .i64 elems[idx.toNat] :: rest })
            else .inr none
          | some (.doubleArray elems), 5 =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .f64 elems[idx.toNat] :: rest })
            else .inr none
          | some (.shortArray elems), 6 =>
            if h : idx.toNat < elems.size then
              let v := UInt32.ofBitVec (elems[idx.toNat].toBitVec.signExtend 32)
              .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
            else .inr none
          | some (.floatArray elems), 7 =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := .f32 elems[idx.toNat] :: rest })
            else .inr none
          | _, _ => .inr none
        | .strArr xs =>
          if kind == 0 then
            if h : idx.toNat < xs.size then .inl (some { st with pc := st.pc + 1, stack := .str xs[idx.toNat] :: rest })
            else .inr none
          else .inr none
        | _ => .inr none
  | _ => .inr none

private def stepArrayStore {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (st : JvmState Ext Heap) (kind : UInt8) :
    Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match st.stack with
  | val :: idxVal :: .heapRef addr :: rest =>
    match idxVal.asI32? with
    | none => .inr none
    | some idx =>
      if idx.toBitVec.slt 0#32 then .inr none
      else match st.jvmHeap.get? addr, kind with
        | some (.objArray cls elems), 0 =>
          if isArrayElemCompat hooks st.jvmHeap cls val then
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.objArray cls (elems.set idx.toNat val h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          else .inr none
        | some (.byteArray elems), 1 =>
          match val.asI32? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.byteArray (elems.set idx.toNat v.toUInt8 h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.boolArray elems), 1 =>
          match val.asI32? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.boolArray (elems.set idx.toNat ((v &&& 1) != 0) h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.charArray elems), 2 =>
          match val.asI32? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.charArray (elems.set idx.toNat v.toUInt16 h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.intArray elems), 3 =>
          match val.asI32? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.intArray (elems.set idx.toNat v h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.longArray elems), 4 =>
          match val.asI64? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.longArray (elems.set idx.toNat v h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.doubleArray elems), 5 =>
          match val.asF64? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.doubleArray (elems.set idx.toNat v h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.shortArray elems), 6 =>
          match val.asI32? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.shortArray (elems.set idx.toNat v.toUInt16 h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | some (.floatArray elems), 7 =>
          match val.asF32? with
          | some v =>
            if h : idx.toNat < elems.size then
              let h' := st.jvmHeap.set addr (.floatArray (elems.set idx.toNat v h))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | _, _ => .inr none
  | _ => .inr none

def stepInstr {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (instr : JvmInstr) (st : JvmState Ext Heap) :
    Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  match instr with
  | .nop => .inl (some { st with pc := st.pc + 1 })
  | .aconstNull => .inl (some { st with pc := st.pc + 1, stack := .null :: st.stack })
  | .dup =>
    match st.stack with
    | v :: _ =>
      if v.isCat2 then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := v :: st.stack })
    | _ => .inr none
  | .pop =>
    match st.stack with
    | v :: rest =>
      if v.isCat2 then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | .pop2 =>
    match st.stack with
    | v :: rest =>
      if v.isCat2 then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else
        match rest with
        | v2 :: rest2 =>
          if v2.isCat2 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest2 })
        | [] => .inr none
    | [] => .inr none
  | .swap =>
    match st.stack with
    | a :: b :: rest =>
      if a.isCat2 || b.isCat2 then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := b :: a :: rest })
    | _ => .inr none
  | .athrow => .inr none
  | .monitorenter | .monitorexit => .inr none
  | .iconst v => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: st.stack })
  | .lconst v => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: st.stack })
  | .fconst bits => .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits bits) :: st.stack })
  | .dconst bits => .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.ofBits bits) :: st.stack })
  | .dconst0 => .inl (some { st with pc := st.pc + 1, stack := .f64 0.0 :: st.stack })
  | .dconst1 => .inl (some { st with pc := st.pc + 1, stack := .f64 1.0 :: st.stack })
  | .ldcStr s => .inl (some { st with pc := st.pc + 1, stack := .str s :: st.stack })
  | .ldcClass cls => .inl (some { st with pc := st.pc + 1, stack := .classRef cls :: st.stack })
  | .iload idx | .lload idx | .aload idx | .fload idx | .dload idx =>
    .inl (some { st with pc := st.pc + 1, stack := st.locals idx :: st.stack })
  | .istore idx | .lstore idx | .astore idx | .fstore idx | .dstore idx =>
    match st.stack with
    | v :: rest => .inl (some { st with pc := st.pc + 1, stack := rest, locals := setLocal st.locals idx v })
    | _ => .inr none
  | .iinc idx delta =>
    match (st.locals idx).asI32? with
    | some cur =>
      .inl (some { st with pc := st.pc + 1, locals := setLocal st.locals idx (.i32 (cur + delta.toUInt32)) })
    | none => .inr none
  | .iadd =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va + vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .isub =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va - vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .imul =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va * vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .idiv =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        match jvmI32Div va vb with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none
  | .irem =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        match jvmI32Rem va vb with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none
  | .ineg =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (-va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .iand =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va &&& vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ior =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va ||| vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ixor =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va ^^^ vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ishl =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va <<< (vb &&& 31)) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ishr =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        let res := va.toBitVec.sshiftRight (vb &&& 31).toNat
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofBitVec res) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .iushr =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (va >>> (vb &&& 31)) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ladd =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va + vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lsub =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va - vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lmul =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va * vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ldiv =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        match jvmI64Div va vb with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none
  | .lrem =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        match jvmI64Rem va vb with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none
  | .lneg =>
    match st.stack with
    | a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i64 (-va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .land =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va &&& vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lor =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va ||| vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lxor =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va ^^^ vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lshl =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va <<< (vb &&& 63).toUInt64) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lshr =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI32? with
      | some va, some vb =>
        let res := va.toBitVec.sshiftRight (vb &&& 63).toNat
        .inl (some { st with pc := st.pc + 1, stack := .i64 (UInt64.ofBitVec res) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .lushr =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (va >>> (vb &&& 63).toUInt64) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .fadd =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (va + vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .fsub =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (va - vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .fmul =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (va * vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .fdiv =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (va / vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .frem =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f32 (frem32 va vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .fneg =>
    match st.stack with
    | a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (-va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .fcmpg =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        let res : UInt32 :=
          if va < vb then 4294967295
          else if va == vb then 0
          else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .fcmpl =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        let res : UInt32 :=
          if vb < va then 1
          else if va == vb then 0
          else 4294967295
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .dadd =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f64 (va + vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .dsub =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f64 (va - vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .dmul =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f64 (va * vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .ddiv =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f64 (va / vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .drem =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f64 (drem64 va vb) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .dneg =>
    match st.stack with
    | a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 (-va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .dcmpg =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb =>
        let res : UInt32 :=
          if va < vb then 4294967295
          else if va == vb then 0
          else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .dcmpl =>
    match st.stack with
    | b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb =>
        let res : UInt32 :=
          if vb < va then 1
          else if va == vb then 0
          else 4294967295
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .i2l =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (UInt64.ofBitVec (va.toBitVec.signExtend 64)) :: rest })
      | none => .inr none
    | _ => .inr none
  | .l2i =>
    match st.stack with
    | a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 va.toUInt32 :: rest })
      | none => .inr none
    | _ => .inr none
  | .i2b =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va =>
        let res := UInt32.ofBitVec ((va.toBitVec.setWidth 8).signExtend 32)
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | none => .inr none
    | _ => .inr none
  | .i2c =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (va &&& 0xFFFF) :: rest })
      | none => .inr none
    | _ => .inr none
  | .i2s =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va =>
        let res := UInt32.ofBitVec ((va.toBitVec.setWidth 16).signExtend 32)
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | none => .inr none
    | _ => .inr none
  | .i2f =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (i32ToFloat32 va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .l2f =>
    match st.stack with
    | a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (i64ToFloat32 va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .f2i =>
    match st.stack with
    | a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (float32ToI32 va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .f2l =>
    match st.stack with
    | a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i64 (float32ToI64 va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .i2d =>
    match st.stack with
    | a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 (i32ToFloat va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .l2d =>
    match st.stack with
    | a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 (i64ToFloat va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .d2i =>
    match st.stack with
    | a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (floatToI32 va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .d2l =>
    match st.stack with
    | a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i64 (floatToI64 va) :: rest })
      | none => .inr none
    | _ => .inr none
  | .f2d =>
    match st.stack with
    | a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 va.toFloat :: rest })
      | none => .inr none
    | _ => .inr none
  | .d2f =>
    match st.stack with
    | a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 va.toFloat32 :: rest })
      | none => .inr none
    | _ => .inr none
  | .lcmp =>
    match st.stack with
    | b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        let res : UInt32 :=
          if va == vb then 0
          else if va.toBitVec.slt vb.toBitVec then (4294967295 : UInt32)
          else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | .goto target => .inl (some { st with pc := target })
  | .newClass cls =>
    if cls == "java/lang/StringBuilder" then
      let (addr, h') := st.jvmHeap.alloc (.stringBuilder "")
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else hooks.stepNewClass st cls
  | .newarray elemType => stepNewArray st elemType
  | .anewarray cls =>
    match st.stack with
    | lenVal :: rest =>
      match lenVal.asI32? with
      | none => .inr none
      | some len =>
        if len.toBitVec.slt 0#32 then .inr none
        else
          let (addr, h') := st.jvmHeap.alloc (.objArray cls (Array.replicate len.toNat .null))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _ => .inr none
  | .arraylength =>
    match st.stack with
    | .heapRef addr :: rest =>
      match st.jvmHeap.get? addr >>= HeapObj.arrayLength? with
      | some len => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat len) :: rest })
      | none => .inr none
    | .strArr xs :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.size) :: rest })
    | _ => .inr none
  | .aaload => stepArrayLoad st 0
  | .baload => stepArrayLoad st 1
  | .caload => stepArrayLoad st 2
  | .iaload => stepArrayLoad st 3
  | .laload => stepArrayLoad st 4
  | .daload => stepArrayLoad st 5
  | .saload => stepArrayLoad st 6
  | .faload => stepArrayLoad st 7
  | .aastore => stepArrayStore hooks st 0
  | .bastore => stepArrayStore hooks st 1
  | .castore => stepArrayStore hooks st 2
  | .iastore => stepArrayStore hooks st 3
  | .lastore => stepArrayStore hooks st 4
  | .dastore => stepArrayStore hooks st 5
  | .sastore => stepArrayStore hooks st 6
  | .fastore => stepArrayStore hooks st 7
  | .checkcast cls =>
    match st.stack with
    | v :: rest =>
      match evalCheckCast hooks st.jvmHeap cls v with
      | some v' => .inl (some { st with pc := st.pc + 1, stack := v' :: rest })
      | none => .inr none
    | _ => .inr none
  | .instanceof cls =>
    match st.stack with
    | v :: rest =>
      match evalInstanceOf? hooks st.jvmHeap cls v with
      | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 (if res then 1 else 0) :: rest })
      | none => .inr none
    | _ => .inr none
  | .invokevirtual cls method desc => stepInvokeVirtualGeneric hooks st cls method desc
  | .invokespecial cls method desc => stepInvokeSpecialGeneric hooks st cls method desc
  | .invokestatic cls method desc => stepInvokeStaticGeneric hooks st cls method desc
  | .invokeinterface cls method desc => stepInvokeInterfaceGeneric hooks st cls method desc
  | .invokedynamic bsmKind bsmArg desc =>
    if bsmKind == "makeConcatWithConstants" then
      match evalMakeConcatWithConstants bsmArg desc st.stack (hooks.formatConcatArgExt st.jvmHeap st.heap) with
      | some (s, rest) => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | none => .inr none
    else hooks.stepInvokeDynamic st bsmKind bsmArg desc
  | .getfield cls field desc =>
    match st.stack with
    | .null :: _ => .inr none
    | .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if objCls == cls || hooks.isSubtypeOf objCls cls then
          match (fields.find? (fun (f, _) => f == field)).map Prod.snd with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        else .inr none
      | _ => hooks.stepGetField st cls field desc
    | _ => hooks.stepGetField st cls field desc
  | .putfield cls field desc =>
    match st.stack with
    | _ :: .null :: _ => .inr none
    | v :: .heapRef addr :: rest =>
      match st.jvmHeap with
      | ⟨⟨objs⟩, statics⟩ =>
        let nv := narrowForFieldDesc desc v
        match updateInstanceFieldInList hooks.isSubtypeOf cls field nv objs addr with
        | .updated objs' =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := ⟨⟨objs'⟩, statics⟩ })
        | .wrongOwner => .inr none
        | .fallback => hooks.stepPutField st cls field desc
    | _ => hooks.stepPutField st cls field desc
  | .getstatic cls field desc =>
    match st.jvmHeap.getStatic? cls field with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: st.stack })
    | none =>
      match hooks.resolveStatic st cls field desc with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: st.stack })
      | none => .inr none
  | .putstatic cls field desc =>
    match st.stack with
    | v :: rest =>
      match hooks.stepPutStatic st cls field desc with
      | some (.inl (some st')) => .inl (some st')
      | some (.inl none) => .inr none
      | some (.inr (some res)) => .inr (some res)
      | some (.inr none) => .inr none
      | none =>
        let nv := narrowForFieldDesc desc v
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setStatic cls field nv })
    | _ => .inr none
  | .ireturn =>
    match st.stack with
    | v :: _ => .inr (some (hooks.ireturnVal v))
    | _ => .inr none
  | .lreturn | .areturn | .freturn | .dreturn =>
    match st.stack with
    | v :: _ => .inr (some v)
    | _ => .inr none
  | .vreturn => .inr (some .unit)
  | _ => .inr none

/-- `Intrinsics.areEqual` on operands whose `equals` the generic model decides (`JvmVal.equalsModeled`). -/
theorem stepInstr_areEqual {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {a b : JvmVal Ext} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    (ha : a.equalsModeled jh (fun e => hooks.beqExt e e) = true)
    (hb : b.equalsModeled jh (fun e => hooks.beqExt e e) = true) :
    stepInstr hooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, b :: a :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .bool (JvmVal.beqVal hooks.beqExt a b) :: stkRest, locs, jh, hp⟩) := by
  have h : stepInstr hooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, b :: a :: stkRest, locs, jh, hp⟩ =
      if (a.equalsModeled jh (fun e => hooks.beqExt e e) &&
          b.equalsModeled jh (fun e => hooks.beqExt e e)) = true then
        .inl (some ⟨pc + 1, .bool (JvmVal.beqVal hooks.beqExt a b) :: stkRest, locs, jh, hp⟩)
      else hooks.stepInvokeStatic ⟨pc, b :: a :: stkRest, locs, jh, hp⟩
        "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" := rfl
  rw [h, ha, hb]
  rfl

theorem stepInstr_aaload {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {cls : String} {elems : Array (JvmVal Ext)}
    (hget : jh.get? addr = some (.objArray cls elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .aaload ⟨pc, .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, elems[idx.toNat] :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepArrayLoad
  simp [hget, hslt, hlt]

theorem stepInstr_baload {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt8}
    (hget : jh.get? addr = some (.byteArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .baload ⟨pc, .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofBitVec (elems[idx.toNat].toBitVec.signExtend 32)) :: stkRest,
        locs, jh, hp⟩) := by
  unfold stepInstr stepArrayLoad
  simp [hget, hslt, hlt]

theorem stepInstr_bastore {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {v idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt8}
    (hget : jh.get? addr = some (.byteArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .bastore ⟨pc, .i32 v :: .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stkRest, locs, jh.set addr (.byteArray (elems.set idx.toNat v.toUInt8 hlt)), hp⟩) := by
  unfold stepInstr stepArrayStore
  simp [hget, hslt, hlt]

theorem stepInstr_aastore {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {v : JvmVal Ext} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {cls : String} {elems : Array (JvmVal Ext)}
    (hcompat : isArrayElemCompat hooks jh cls v = true)
    (hget : jh.get? addr = some (.objArray cls elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .aastore ⟨pc, v :: .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stkRest, locs, jh.set addr (.objArray cls (elems.set idx.toNat v hlt)), hp⟩) := by
  unfold stepInstr stepArrayStore
  simp [hcompat, hget, hslt, hlt]

theorem stepInstr_newarray_byte {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {n : UInt32} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    (hslt : n.toBitVec.slt 0#32 = false) :
    stepInstr hooks (.newarray "byte") ⟨pc, .i32 n :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stkRest, locs,
        (jh.alloc (.byteArray (Array.replicate n.toNat 0))).2, hp⟩) := by
  unfold stepInstr stepNewArray
  simp [hslt, JvmHeap.alloc]

theorem stepInstr_iaload {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt32}
    (hget : jh.get? addr = some (.intArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .iaload ⟨pc, .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 elems[idx.toNat] :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepArrayLoad
  simp [hget, hslt, hlt]

theorem stepInstr_iastore {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {v idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt32}
    (hget : jh.get? addr = some (.intArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .iastore ⟨pc, .i32 v :: .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stkRest, locs, jh.set addr (.intArray (elems.set idx.toNat v hlt)), hp⟩) := by
  unfold stepInstr stepArrayStore
  simp [hget, hslt, hlt]

theorem stepInstr_faload {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array Float32}
    (hget : jh.get? addr = some (.floatArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .faload ⟨pc, .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .f32 elems[idx.toNat] :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepArrayLoad
  simp [hget, hslt, hlt]

theorem stepInstr_fastore {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {v : Float32} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array Float32}
    (hget : jh.get? addr = some (.floatArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInstr hooks .fastore ⟨pc, .f32 v :: .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stkRest, locs, jh.set addr (.floatArray (elems.set idx.toNat v hlt)), hp⟩) := by
  unfold stepInstr stepArrayStore
  simp [hget, hslt, hlt]

theorem stepInstr_newarray_int {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {n : UInt32} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    (hslt : n.toBitVec.slt 0#32 = false) :
    stepInstr hooks (.newarray "int") ⟨pc, .i32 n :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stkRest, locs,
        (jh.alloc (.intArray (Array.replicate n.toNat 0))).2, hp⟩) := by
  unfold stepInstr stepNewArray
  simp [hslt, JvmHeap.alloc]

theorem stepInstr_anewarray {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (cls : String)
    {pc : Nat} {n : UInt32} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    (hslt : n.toBitVec.slt 0#32 = false) :
    stepInstr hooks (.anewarray cls) ⟨pc, .i32 n :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stkRest, locs,
        (jh.alloc (.objArray cls (Array.replicate n.toNat .null))).2, hp⟩) := by
  unfold stepInstr
  simp [hslt, JvmHeap.alloc]

theorem stepInvokeStatic_arraysFillAll_obj {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {handler elem : JvmVal Ext} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {cls : String} {elems : Array (JvmVal Ext)} {desc : String}
    (hcompat : isArrayElemCompat hooks jh cls elem = true)
    (hget : jh.get? addr = some (.objArray cls elems))
    (hhandler : handler.isNull = true := by rfl) :
    stepInvokeStaticGeneric hooks
        ⟨pc, handler :: .i32 6 :: .i32 0 :: .i32 0 :: elem :: .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/collections/ArraysKt" "fill$default" desc =
      .inl (some ⟨pc + 1, stkRest, locs,
        jh.set addr (.objArray cls (Array.ofFn (n := elems.size) fun _ => elem)), hp⟩) := by
  simp +decide [stepInvokeStaticGeneric, stepFillRange, hhandler, hcompat, hget]
  have hnn : ¬((elems.size : Int) < 0) := by omega
  simp [hnn]

theorem stepInvokeStatic_uarraysFillAll_byte {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {handler : JvmVal Ext} {ev : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt8} {desc : String}
    (hget : jh.get? addr = some (.byteArray elems))
    (hhandler : handler.isNull = true := by rfl) :
    stepInvokeStaticGeneric hooks
        ⟨pc, handler :: .i32 6 :: .i32 0 :: .i32 0 :: .i32 ev :: .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/collections/unsigned/UArraysKt" "fill-WpHrYlw$default" desc =
      .inl (some ⟨pc + 1, stkRest, locs,
        jh.set addr (.byteArray (Array.ofFn (n := elems.size) fun _ => ev.toUInt8)), hp⟩) := by
  simp +decide [stepInvokeStaticGeneric, stepFillRange, hhandler, hget]
  have hnn : ¬((elems.size : Int) < 0) := by omega
  simp [hnn]

theorem stepInvokeStatic_arraysCopyOfRange_obj {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {fromIdx toIdx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {cls : String} {elems : Array (JvmVal Ext)} {desc : String}
    (hget : jh.get? addr = some (.objArray cls elems))
    (h1 : 0 ≤ fromIdx.toBitVec.toInt)
    (h2 : fromIdx.toBitVec.toInt ≤ toIdx.toBitVec.toInt)
    (h3 : toIdx.toBitVec.toInt ≤ elems.size) :
    stepInvokeStaticGeneric hooks
        ⟨pc, .i32 toIdx :: .i32 fromIdx :: .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/collections/ArraysKt" "copyOfRange" desc =
      let f := fromIdx.toBitVec.toInt.toNat
      let n := toIdx.toBitVec.toInt.toNat - f
      let sliced := Array.ofFn (n := n) (fun i => elems[f + i.val]!)
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stkRest, locs, (jh.alloc (.objArray cls sliced)).2, hp⟩) := by
  have hn1 : ¬(fromIdx.toBitVec.toInt < 0) := by omega
  have hn2 : ¬(toIdx.toBitVec.toInt < fromIdx.toBitVec.toInt) := by omega
  have hn3 : ¬((elems.size : Int) < toIdx.toBitVec.toInt) := by omega
  simp [stepInvokeStaticGeneric, stepCopyOfRange, hget, hn1, hn2, hn3, JvmHeap.alloc]

theorem stepInvokeStatic_arraysCopyOfRange_byte {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {fromIdx toIdx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt8} {desc : String}
    (hget : jh.get? addr = some (.byteArray elems))
    (h1 : 0 ≤ fromIdx.toBitVec.toInt)
    (h2 : fromIdx.toBitVec.toInt ≤ toIdx.toBitVec.toInt)
    (h3 : toIdx.toBitVec.toInt ≤ elems.size) :
    stepInvokeStaticGeneric hooks
        ⟨pc, .i32 toIdx :: .i32 fromIdx :: .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/collections/ArraysKt" "copyOfRange" desc =
      let f := fromIdx.toBitVec.toInt.toNat
      let n := toIdx.toBitVec.toInt.toNat - f
      let sliced := Array.ofFn (n := n) (fun i => elems[f + i.val]!)
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stkRest, locs, (jh.alloc (.byteArray sliced)).2, hp⟩) := by
  have hn1 : ¬(fromIdx.toBitVec.toInt < 0) := by omega
  have hn2 : ¬(toIdx.toBitVec.toInt < fromIdx.toBitVec.toInt) := by omega
  have hn3 : ¬((elems.size : Int) < toIdx.toBitVec.toInt) := by omega
  simp [stepInvokeStaticGeneric, stepCopyOfRange, hget, hn1, hn2, hn3, JvmHeap.alloc]

theorem stepInvokeStatic_stringsDecodeToString {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    {elems : Array UInt8} {s : String}
    (hget : jh.get? addr = some (.byteArray elems))
    (hutf8 : String.fromUTF8? ⟨elems⟩ = some s) :
    stepInvokeStaticGeneric hooks
        ⟨pc, .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/text/StringsKt" "decodeToString" "([B)Ljava/lang/String;" =
      .inl (some ⟨pc + 1, .str s :: stkRest, locs, jh, hp⟩) := by
  simp [stepInvokeStaticGeneric, hget, hutf8]

theorem stepInvokeStatic_ubyteArrayCtor {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {n : UInt32} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap}
    (hslt : n.toBitVec.slt 0#32 = false) :
    stepInvokeStaticGeneric hooks
        ⟨pc, .i32 n :: stkRest, locs, jh, hp⟩
        "kotlin/UByteArray" "constructor-impl" "(I)[B" =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stkRest, locs,
        (jh.alloc (.byteArray (Array.replicate n.toNat 0))).2, hp⟩) := by
  simp [stepInvokeStaticGeneric, hslt, JvmHeap.alloc]

theorem stepInvokeStatic_ubyteArrayGetSize {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap} {elems : Array UInt8}
    (hget : jh.get? addr = some (.byteArray elems)) :
    stepInvokeStaticGeneric hooks
        ⟨pc, .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/UByteArray" "getSize-impl" "([B)I" =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofNat elems.size) :: stkRest, locs, jh, hp⟩) := by
  simp [stepInvokeStaticGeneric, hget]

theorem stepInvokeStatic_ubyteArrayGet {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {idx : UInt32} {addr : Nat} {stkRest : List (JvmVal Ext)}
    {locs : Nat → JvmVal Ext} {jh : JvmHeap Ext} {hp : Heap} {elems : Array UInt8}
    (hget : jh.get? addr = some (.byteArray elems))
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    stepInvokeStaticGeneric hooks
        ⟨pc, .i32 idx :: .heapRef addr :: stkRest, locs, jh, hp⟩
        "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofBitVec (elems[idx.toNat].toBitVec.signExtend 32)) :: stkRest,
        locs, jh, hp⟩) := by
  simp [stepInvokeStaticGeneric, hget, hslt, hlt]

def runJvm {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → List JvmInstr → JvmState Ext Heap → Option (JvmVal Ext)
  | 0, _, _ => none
  | fuel + 1, prog, st =>
    match prog[st.pc]? with
    | none => none
    | some (.ifeq target) =>
      match st.stack with
      | v :: rest =>
        hooks.iteZero? v
          (runJvm hooks fuel prog { st with pc := target, stack := rest })
          (runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest })
      | _ => none
    | some (.ifne target) =>
      match st.stack with
      | v :: rest =>
        hooks.iteNonZero? v
          (runJvm hooks fuel prog { st with pc := target, stack := rest })
          (runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest })
      | _ => none
    | some (.iflt target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if iv.toBitVec.slt 0#32 then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifle target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if iv.toBitVec.sle 0#32 then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifgt target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if (0#32).slt iv.toBitVec then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifge target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if (0#32).sle iv.toBitVec then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifnull target) =>
      match st.stack with
      | v :: rest =>
        if v.isNull then runJvm hooks fuel prog { st with pc := target, stack := rest }
        else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
      | _ => none
    | some (.ifnonnull target) =>
      match st.stack with
      | v :: rest =>
        if !v.isNull then runJvm hooks fuel prog { st with pc := target, stack := rest }
        else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
      | _ => none
    | some (.if_icmpeq target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av == bv then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpne target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if !(av == bv) then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmplt target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av.toBitVec.slt bv.toBitVec then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpge target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if bv.toBitVec.sle av.toBitVec then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpgt target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if bv.toBitVec.slt av.toBitVec then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmple target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av.toBitVec.sle bv.toBitVec then runJvm hooks fuel prog { st with pc := target, stack := rest }
          else runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_acmpeq target) =>
      match st.stack with
      | b :: a :: rest =>
        match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => runJvm hooks fuel prog { st with pc := target, stack := rest }
        | some false => runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.if_acmpne target) =>
      match st.stack with
      | b :: a :: rest =>
        match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => runJvm hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | some false => runJvm hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.tableswitch low targets defaultTarget) =>
      match st.stack with
      | key :: rest =>
        match key.asI32? with
        | some kv =>
          let target := tableswitchTarget kv low targets defaultTarget
          runJvm hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.lookupswitch cases defaultTarget) =>
      match st.stack with
      | key :: rest =>
        match key.asI32? with
        | some kv =>
          let target := lookupswitchTarget kv cases defaultTarget
          runJvm hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some instr =>
      match stepInstr hooks instr st with
      | .inl (some st') => runJvm hooks fuel prog st'
      | .inl none => none
      | .inr res => res

def runJvmRes {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → List JvmInstr → JvmState Ext Heap → Option (JvmVal Ext × JvmState Ext Heap)
  | 0, _, _ => none
  | fuel + 1, prog, st =>
    match prog[st.pc]? with
    | none => none
    | some (.ifeq target) =>
      match st.stack with
      | v :: rest =>
        match hooks.isZero? v with
        | some true => runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        | some false => runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifne target) =>
      match st.stack with
      | v :: rest =>
        match hooks.isZero? v with
        | some true => runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | some false => runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.iflt target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if iv.toBitVec.slt 0#32 then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifle target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if iv.toBitVec.sle 0#32 then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifgt target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if (0#32).slt iv.toBitVec then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifge target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if (0#32).sle iv.toBitVec then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifnull target) =>
      match st.stack with
      | v :: rest =>
        if v.isNull then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
      | _ => none
    | some (.ifnonnull target) =>
      match st.stack with
      | v :: rest =>
        if !v.isNull then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
      | _ => none
    | some (.if_icmpeq target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av == bv then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpne target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if !(av == bv) then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmplt target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av.toBitVec.slt bv.toBitVec then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpge target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if bv.toBitVec.sle av.toBitVec then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpgt target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if bv.toBitVec.slt av.toBitVec then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmple target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av.toBitVec.sle bv.toBitVec then runJvmRes hooks fuel prog { st with pc := target, stack := rest }
          else runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_acmpeq target) =>
      match st.stack with
      | b :: a :: rest =>
        match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        | some false => runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.if_acmpne target) =>
      match st.stack with
      | b :: a :: rest =>
        match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := rest }
        | some false => runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.tableswitch low targets defaultTarget) =>
      match st.stack with
      | key :: rest =>
        match key.asI32? with
        | some kv =>
          let target := tableswitchTarget kv low targets defaultTarget
          runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.lookupswitch cases defaultTarget) =>
      match st.stack with
      | key :: rest =>
        match key.asI32? with
        | some kv =>
          let target := lookupswitchTarget kv cases defaultTarget
          runJvmRes hooks fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some instr =>
      match stepInstr hooks instr st with
      | .inl (some st') => runJvmRes hooks fuel prog st'
      | .inl none => none
      | .inr (some res) => some (res, st)
      | .inr none => none

/-- Outcome of executing a JVM method with exception-table dispatch: either normal return with
the returned `JvmVal`, or an uncaught exception propagating out of the frame. -/
inductive JvmExecOutcome (Ext : Type) where
  | returned (val : JvmVal Ext)
  | thrown (ex : JvmVal Ext)

/-- Optional hook allowing potentially-throwing JVM instructions (such as `invoke*` calls inside a
`try` block or trapping array/field/div instructions) to throw a modeled exception `(exVal, jh', hp')`
before normal `stepInstr` execution. Returning `none` means the instruction executes normally. -/
abbrev JvmThrowHook (Ext Heap : Type) :=
  JvmState Ext Heap → JvmInstr → Option (JvmVal Ext × JvmHeap Ext × Heap)

/-- Instructions that may throw an exception at runtime per JVMS §6.5 (excluding `.athrow`, which
always throws explicitly from the operand stack). Pure local/stack/arithmetic/branch/return
instructions return `false`, ensuring symbolic `throwHook`s never block straight-line reduction. -/
def canThrowInstr : JvmInstr → Bool
  | .invokevirtual _ _ _ | .invokespecial _ _ _ | .invokestatic _ _ _
  | .invokeinterface _ _ _ | .invokedynamic _ _ _
  | .idiv | .irem | .ldiv | .lrem
  | .getfield _ _ _ | .putfield _ _ _ | .getstatic _ _ _ | .putstatic _ _ _
  | .newClass _ | .newarray _ | .anewarray _ | .arraylength
  | .aaload | .aastore | .baload | .bastore | .caload | .castore
  | .saload | .sastore | .iaload | .iastore | .laload | .lastore
  | .faload | .fastore | .daload | .dastore
  | .checkcast _ | .monitorenter | .monitorexit => true
  | _ => false

/-- Checks that `exVal` is a valid non-null reference value that can be thrown by `athrow` or a
modeled throw hook. Per JVMS §6.5 `athrow`, throwing `.null` is rejected fail-closed (`false`)
rather than silently caught by an `any` handler. -/
def isValidThrowableRef {Ext : Type} (jh : JvmHeap Ext) : JvmVal Ext → Bool
  | .heapRef addr => (jh.get? addr).isSome
  | .ext _ => true
  | _ => false

/-- Checks whether exception-table entry `h` matches thrown value `exVal` (JVMS §2.10).
`catchType? = none` (`any`, e.g. `finally`) matches every valid throwable; `catchType? = some cls`
delegates to `evalInstanceOf?`. -/
def handlerMatches {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (jh : JvmHeap Ext)
    (exVal : JvmVal Ext) (h : JvmExceptionHandler) : Option Bool :=
  match h.catchType? with
  | none => some true
  | some cls => evalInstanceOf? hooks jh cls exVal

/-- Dispatches a thrown value `exVal` at `pc` through `handlers` in table order (JVMS §2.10).
Returns:
- `none` if `exVal` is null/invalid or a matching handler's subtype check is unmodeled,
- `some (.inl st')` if a handler matched (clears operand stack to `[exVal]`, jumps to `handlerPc`),
- `some (.inr exVal)` if no handler matched (exception escapes the frame uncaught). -/
def dispatchException {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (pc : Nat) (st : JvmState Ext Heap)
    (exVal : JvmVal Ext) : Option (Sum (JvmState Ext Heap) (JvmVal Ext)) :=
  if !isValidThrowableRef st.jvmHeap exVal then none
  else
    let rec go : List JvmExceptionHandler → Option (Sum (JvmState Ext Heap) (JvmVal Ext))
      | [] => some (.inr exVal)
      | h :: rest =>
        if h.fromPc ≤ pc && pc < h.toPc then
          match handlerMatches hooks st.jvmHeap exVal h with
          | some true => some (.inl { st with pc := h.handlerPc, stack := [exVal] })
          | some false => go rest
          | none => none
        else
          go rest
    go handlers

/-- Runs a lifted JVM program with exception-table dispatch (`handlers`) and an optional
`throwHook` for exceptions raised by potentially-throwing instructions inside `try` blocks. -/
def runJvmResWithHandlers {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler)
    (throwHook : JvmThrowHook Ext Heap := fun _ _ => none) :
    Nat → List JvmInstr → JvmState Ext Heap → Option (JvmExecOutcome Ext × JvmState Ext Heap)
  | 0, _, _ => none
  | fuel + 1, prog, st =>
    match prog[st.pc]? with
    | none => none
    | some .athrow =>
      match st.stack with
      | exVal :: _ =>
        match dispatchException hooks handlers st.pc st exVal with
        | some (.inl st') => runJvmResWithHandlers hooks handlers throwHook fuel prog st'
        | some (.inr ex) => some (.thrown ex, st)
        | none => none
      | _ => none
    | some (.ifeq target) =>
      match st.stack with
      | v :: rest =>
        match hooks.isZero? v with
        | some true => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        | some false => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifne target) =>
      match st.stack with
      | v :: rest =>
        match hooks.isZero? v with
        | some true => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | some false => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.iflt target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if iv.toBitVec.slt 0#32 then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifle target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if iv.toBitVec.sle 0#32 then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifgt target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if (0#32).slt iv.toBitVec then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifge target) =>
      match st.stack with
      | v :: rest =>
        match v.asI32? with
        | some iv =>
          if (0#32).sle iv.toBitVec then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.ifnull target) =>
      match st.stack with
      | v :: rest =>
        if v.isNull then
          runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        else
          runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
      | _ => none
    | some (.ifnonnull target) =>
      match st.stack with
      | v :: rest =>
        if !v.isNull then
          runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        else
          runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
      | _ => none
    | some (.if_icmpeq target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av == bv then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpne target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if !(av == bv) then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmplt target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av.toBitVec.slt bv.toBitVec then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpge target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if bv.toBitVec.sle av.toBitVec then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmpgt target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if bv.toBitVec.slt av.toBitVec then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_icmple target) =>
      match st.stack with
      | b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some av, some bv =>
          if av.toBitVec.sle bv.toBitVec then
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
          else
            runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | _, _ => none
      | _ => none
    | some (.if_acmpeq target) =>
      match st.stack with
      | b :: a :: rest =>
        match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        | some false => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | none => none
      | _ => none
    | some (.if_acmpne target) =>
      match st.stack with
      | b :: a :: rest =>
        match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := st.pc + 1, stack := rest }
        | some false => runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.tableswitch low targets defaultTarget) =>
      match st.stack with
      | key :: rest =>
        match key.asI32? with
        | some kv =>
          let target := tableswitchTarget kv low targets defaultTarget
          runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some (.lookupswitch cases defaultTarget) =>
      match st.stack with
      | key :: rest =>
        match key.asI32? with
        | some kv =>
          let target := lookupswitchTarget kv cases defaultTarget
          runJvmResWithHandlers hooks handlers throwHook fuel prog { st with pc := target, stack := rest }
        | none => none
      | _ => none
    | some instr =>
      match if canThrowInstr instr then throwHook st instr else none with
      | some (exVal, jh', hp') =>
        let stThrown := { st with jvmHeap := jh', heap := hp' }
        match dispatchException hooks handlers st.pc stThrown exVal with
        | some (.inl st') => runJvmResWithHandlers hooks handlers throwHook fuel prog st'
        | some (.inr ex) => some (.thrown ex, stThrown)
        | none => none
      | none =>
        match stepInstr hooks instr st with
        | .inl (some st') => runJvmResWithHandlers hooks handlers throwHook fuel prog st'
        | .inl none => none
        | .inr (some res) => some (.returned res, st)
        | .inr none => none

/-- Runs a lifted JVM program with exception-table dispatch and returns only the outcome
(`.returned val` or `.thrown ex`). -/
def runJvmWithHandlers {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler)
    (throwHook : JvmThrowHook Ext Heap := fun _ _ => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) : Option (JvmExecOutcome Ext) :=
  (runJvmResWithHandlers hooks handlers throwHook fuel prog st).map Prod.fst

/-- Reusable no-op static step for standard Jetpack Compose runtime bookkeeping calls
    (`ComposerKt.sourceInformation*`, `isTraceInProgress`, `traceEventStart/End`, `updateChangedFlags`,
    `Updater.constructor-impl/set-impl/reconcile-impl`, `ComposablesKt.getCurrentCompositeKeyHashCode/invalidApplier`,
    `ComposedModifierKt.materializeModifier`). Returns `none` when `method` is not handled so module
    hooks can chain cleanly via `<|>`. -/
def composeStdStaticStep {Ext Heap : Type} (st : JvmState Ext Heap) (method : String) :
    Option (Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext)) :=
  match method, st.stack with
  | "sourceInformationMarkerStart", _ :: _ :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "sourceInformationMarkerEnd", _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "sourceInformation", _ :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "isTraceInProgress", rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest }))
  | "traceEventStart", _ :: _ :: _ :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "traceEventEnd", rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "updateChangedFlags", .i32 v :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest }))
  | "getCurrentCompositeKeyHashCode", _ :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest }))
  | "invalidApplier", rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "materializeModifier", m :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := m :: rest }))
  | "constructor-impl", c :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := c :: rest }))
  | "set-impl", _ :: _ :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "reconcile-impl", _ :: _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | _, _ => none

/-- Reusable static step for Kotlin coroutine state-machine helpers
    (`IntrinsicsKt.getCOROUTINE_SUSPENDED`, `ResultKt.throwOnFailure`, `SpillingKt.nullOutSpilledVariable`). -/
def kotlinCoroStdStaticStep {Ext Heap : Type} (st : JvmState Ext Heap) (method : String)
    (suspendedVal : JvmVal Ext) :
    Option (Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext)) :=
  match method, st.stack with
  | "getCOROUTINE_SUSPENDED", rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := suspendedVal :: rest }))
  | "throwOnFailure", _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest }))
  | "nullOutSpilledVariable", _ :: rest =>
    some (.inl (some { st with pc := st.pc + 1, stack := .null :: rest }))
  | _, _ => none

/-- Pops `arity` captured arguments from `st.stack` and pushes `mkLambda captured` without
    comparing long `LambdaMetafactory` descriptor strings in kernel `String.decEq`. -/
def stepInvokeDynamicPopN {Ext Heap : Type} (st : JvmState Ext Heap) (arity : Nat)
    (mkLambda : List (JvmVal Ext) → JvmVal Ext) : Option (JvmState Ext Heap) ⊕ Option (JvmVal Ext) :=
  if st.stack.length < arity then
    .inl none
  else
    let captured := st.stack.take arity
    let rest := st.stack.drop arity
    .inl (some { st with pc := st.pc + 1, stack := mkLambda captured :: rest })

end Jvm
