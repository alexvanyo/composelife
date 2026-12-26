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

import JvmSemantics
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Jetpack Compose `Offset`, `Velocity`, `Velocity$Companion`, `VelocityKt`, and `Color$Companion` JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 95 lifted methods in Wave 8A Slice 1:
- `androidx/compose/ui/geometry/Offset` (30 methods; `Offset$Companion` is proved in `ComposeGeomAndMathEquiv.lean`)
- `androidx/compose/ui/unit/Velocity` (26 methods)
- `androidx/compose/ui/unit/Velocity$Companion` (4 methods)
- `androidx/compose/ui/unit/VelocityKt` (1 method)
- `androidx/compose/ui/graphics/Color$Companion` (34 methods)
-/

/-! ### Self-Contained Extension Domain & Heaps -/

/-- Symbolic model of a Compose `Rgb` / `ColorSpace` value for `Color$Companion` verification. -/
structure OvcRgbSpace where
  id : UInt32
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- Standard sRGB color space (`ColorSpaces.Srgb`). -/
def ovcSrgbSpace : OvcRgbSpace :=
  { id := 0, name := "sRGB IEC61966-2.1" }

/-- Unspecified color space (`ColorSpaces.Unspecified`). -/
def ovcUnspecifiedSpace : OvcRgbSpace :=
  { id := 16, name := "Unspecified" }

/-- Private extension domain for `Offset`, `Velocity`, `Velocity$Companion`, `VelocityKt`,
    and `Color$Companion` JVM verification. -/
inductive OvcExt where
  | colorSpacesInstance
  | rgbSpace (cs : OvcRgbSpace)
  deriving DecidableEq, Repr, Inhabited

/-- Environment parameterizing float formatting and `ColorKt.Color(Float, Float, Float, Float, ColorSpace)`. -/
structure OvcEnv where
  formatF32 : Float32 → String := toString
  toStringAsFixed : Float32 → UInt32 → String := fun f _ => toString f
  mkColor : Float32 → Float32 → Float32 → Float32 → OvcRgbSpace → UInt64 :=
    fun _ _ _ _ cs => cs.id.toUInt64 &&& 63

abbrev OvcVal := JvmVal OvcExt
abbrev OvcState := JvmState OvcExt OvcEnv

/-- Initial JVM state builder for Wave 8A Slice 1 bytecode execution. -/
def ovcInitState (slots : List (Nat × OvcVal))
    (jvmHeap : JvmHeap OvcExt := {})
    (env : OvcEnv := {}) : OvcState :=
  initJvmState slots (.i32 0) env jvmHeap

/-- Heap containing a single boxed `androidx/compose/ui/geometry/Offset` at address `0`. -/
def ovcOffsetHeap (p : UInt64) : JvmHeap OvcExt :=
  { objects := #[.instance "androidx/compose/ui/geometry/Offset" [("packedValue", .i64 p)]] }

/-- Heap containing two boxed `Offset` instances at addresses `0` and `1`. -/
def ovcTwoOffsetHeap (a b : UInt64) : JvmHeap OvcExt :=
  { objects := #[
      .instance "androidx/compose/ui/geometry/Offset" [("packedValue", .i64 a)],
      .instance "androidx/compose/ui/geometry/Offset" [("packedValue", .i64 b)]
    ] }

/-- Heap containing a boxed `Offset` at address `0` and a plain `java/lang/Object` at address `1`. -/
def ovcOffsetAndObjHeap (p : UInt64) : JvmHeap OvcExt :=
  { objects := #[
      .instance "androidx/compose/ui/geometry/Offset" [("packedValue", .i64 p)],
      .instance "java/lang/Object" []
    ] }

/-- Heap containing a single boxed `androidx/compose/ui/unit/Velocity` at address `0`. -/
def ovcVelocityHeap (p : UInt64) : JvmHeap OvcExt :=
  { objects := #[.instance "androidx/compose/ui/unit/Velocity" [("packedValue", .i64 p)]] }

/-- Heap containing two boxed `Velocity` instances at addresses `0` and `1`. -/
def ovcTwoVelocityHeap (a b : UInt64) : JvmHeap OvcExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/Velocity" [("packedValue", .i64 a)],
      .instance "androidx/compose/ui/unit/Velocity" [("packedValue", .i64 b)]
    ] }

/-- Heap containing a boxed `Velocity` at address `0` and a plain `java/lang/Object` at address `1`. -/
def ovcVelocityAndObjHeap (p : UInt64) : JvmHeap OvcExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/Velocity" [("packedValue", .i64 p)],
      .instance "java/lang/Object" []
    ] }

/-- Heap containing a single plain `java/lang/Object` at address `0`. -/
def ovcPlainObjHeap : JvmHeap OvcExt :=
  { objects := #[.instance "java/lang/Object" []] }

/-- Heap containing a single `androidx/compose/ui/unit/Velocity$Companion` at address `0`. -/
def ovcVelocityCompanionHeap : JvmHeap OvcExt :=
  { objects := #[.instance "androidx/compose/ui/unit/Velocity$Companion" []] }

/-- Heap containing a single `androidx/compose/ui/graphics/Color$Companion` at address `0`. -/
def ovcColorCompanionHeap : JvmHeap OvcExt :=
  { objects := #[.instance "androidx/compose/ui/graphics/Color$Companion" []] }

/-- Read the `packedValue : J` field from a heap-allocated `androidx/compose/ui/geometry/Offset`. -/
def ovcReadOffsetPacked? (jh : JvmHeap OvcExt) (v : OvcVal) : Option UInt64 :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/geometry/Offset" fields) =>
      match (fields.find? (fun (f, _) => f == "packedValue")).map Prod.snd with
      | some (.i64 p) => some p
      | _ => none
    | _ => none
  | _ => none

/-- Read the `packedValue : J` field from a heap-allocated `androidx/compose/ui/unit/Velocity`. -/
def ovcReadVelocityPacked? (jh : JvmHeap OvcExt) (v : OvcVal) : Option UInt64 :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/unit/Velocity" fields) =>
      match (fields.find? (fun (f, _) => f == "packedValue")).map Prod.snd with
      | some (.i64 p) => some p
      | _ => none
    | _ => none
  | _ => none

/-! ### Pure Mathematical Specifications -/

/-- IEEE-754 binary32 `0.0f`. -/
def ovcZeroF32 : Float32 := Float32.ofBits 0

/-- IEEE-754 binary32 `1.0f` (`0x3F800000`). -/
def ovcOneF32 : Float32 := Float32.ofBits 1065353216

/-- IEEE-754 binary32 `-1.0f` (`0xBF800000`). -/
def ovcNegOneF32 : Float32 := Float32.ofBits 3212836864

/-- IEEE-754 binary32 `6.0f` (`0x40C00000`). -/
def ovc6F32 : Float32 := Float32.ofBits 1086324736

/-- IEEE-754 binary32 `12.0f` (`0x41400000`). -/
def ovc12F32 : Float32 := Float32.ofBits 1094713344

/-- IEEE-754 binary32 `30.0f` (`0x41F00000`). -/
def ovc30F32 : Float32 := Float32.ofBits 1106247680

/-- IEEE-754 binary32 `60.0f` (`0x42700000`). -/
def ovc60F32 : Float32 := Float32.ofBits 1114636288

/-- IEEE-754 binary32 `360.0f` (`0x43B40000`). -/
def ovc360F32 : Float32 := Float32.ofBits 1135869952

/-- Pack two `Float32` components into a 64-bit `Offset` / `Velocity` payload. -/
def ovcPackFloatPair (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

/-- Unpack the high 32-bit `Float32` component (`x`) from a 64-bit payload. -/
def ovcUnpackX (p : UInt64) : Float32 :=
  Float32.ofBits (p >>> 32).toUInt32

/-- Unpack the low 32-bit `Float32` component (`y`) from a 64-bit payload. -/
def ovcUnpackY (p : UInt64) : Float32 :=
  Float32.ofBits p.toUInt32

/-- Exact `Offset.isValid-impl` bit-parallel finiteness/NaN test. -/
def ovcOffsetIsValid (p : UInt64) : Bool :=
  (((p &&& 9223372034707292159) + 36028792732385279) &&& 9223372039002259456) == 0

/-- Exact `Offset.isSpecified` predicate (`(packedValue & 0x7FFFFFFF_7FFFFFFF) != 0x7FC00000_7FC00000`). -/
def ovcOffsetIsSpecified (p : UInt64) : Bool :=
  (p &&& 9223372034707292159) != 9205357640488583168

/-- Exact `Offset.toString-impl` specification. -/
def ovcOffsetToString (env : OvcEnv) (p : UInt64) : String :=
  if ovcOffsetIsSpecified p then
    "Offset(" ++ env.toStringAsFixed (ovcUnpackX p) 1 ++ ", " ++
      env.toStringAsFixed (ovcUnpackY p) 1 ++ ")"
  else
    "Offset.Unspecified"

/-- Exact `Velocity.toString-impl` specification. -/
def ovcVelocityToString (env : OvcEnv) (p : UInt64) : String :=
  "(" ++ env.formatF32 (ovcUnpackX p) ++ ", " ++ env.formatF32 (ovcUnpackY p) ++ ") px/sec"

/-- Exact `java.lang.Long.hashCode(long)`. -/
def ovcLongHashCode (p : UInt64) : UInt32 :=
  (p ^^^ (p >>> 32)).toUInt32

/-- Exact JVMS `frem` (`Float32` truncated remainder). -/
abbrev ovcFrem32 (a b : Float32) : Float32 :=
  Jvm.frem32 a b

/-- Exact `java.lang.Math.min(float, float)`. -/
abbrev ovcMathMinF32 (a b : Float32) : Float32 :=
  Jvm.mathMinF32 a b

/-- Exact `java.lang.Math.max(float, float)`. -/
abbrev ovcMathMaxF32 (a b : Float32) : Float32 :=
  Jvm.mathMaxF32 a b

/-- IEEE-754 ordered `a ≤ b` predicate matching `fcmpg; ifgt` fallthrough (`false` when either operand is `NaN`). -/
def ovcF32Le (a b : Float32) : Bool :=
  decide (a < b) || (a == b)

/-- Range precondition for `Color.Companion.hsv` and `Color.Companion.hsl`. -/
def ovcHsvHslInRange (hue sat val : Float32) : Bool :=
  ovcF32Le ovcZeroF32 hue && ovcF32Le hue ovc360F32 &&
    ovcF32Le ovcZeroF32 sat && ovcF32Le sat ovcOneF32 &&
    ovcF32Le ovcZeroF32 val && ovcF32Le val ovcOneF32

/-- Pure specification of `Color.Companion.hsvToRgbComponent(Int, Float, Float, Float)`. -/
def ovcHsvToRgbComponent (n : UInt32) (hue saturation value : Float32) : Float32 :=
  let k := ovcFrem32 (Jvm.i32ToFloat32 n + hue / ovc60F32) ovc6F32
  value - (value * saturation) *
    ovcMathMaxF32 ovcZeroF32 (ovcMathMinF32 k (ovcMathMinF32 (Jvm.i32ToFloat32 4 - k) ovcOneF32))

/-- Pure specification of `Color.Companion.hslToRgbComponent(Int, Float, Float, Float)`. -/
def ovcHslToRgbComponent (n : UInt32) (hue saturation lightness : Float32) : Float32 :=
  let k := ovcFrem32 (Jvm.i32ToFloat32 n + hue / ovc30F32) ovc12F32
  let a := saturation * ovcMathMinF32 lightness (ovcOneF32 - lightness)
  lightness - a *
    ovcMathMaxF32 ovcNegOneF32
      (ovcMathMinF32 (k - Jvm.i32ToFloat32 3) (ovcMathMinF32 (Jvm.i32ToFloat32 9 - k) ovcOneF32))

/-- Pure specification of `Color.Companion.hsv-JlNiLsg` on valid inputs. -/
def ovcColorHsv (env : OvcEnv) (hue sat val alpha : Float32) (cs : OvcRgbSpace) : UInt64 :=
  let r := ovcHsvToRgbComponent 5 hue sat val
  let g := ovcHsvToRgbComponent 3 hue sat val
  let b := ovcHsvToRgbComponent 1 hue sat val
  env.mkColor r g b alpha cs

/-- Pure specification of `Color.Companion.hsl-JlNiLsg` on valid inputs. -/
def ovcColorHsl (env : OvcEnv) (hue sat lightness alpha : Float32) (cs : OvcRgbSpace) : UInt64 :=
  let r := ovcHslToRgbComponent 0 hue sat lightness
  let g := ovcHslToRgbComponent 8 hue sat lightness
  let b := ovcHslToRgbComponent 4 hue sat lightness
  env.mkColor r g b alpha cs

/-! ### Self-Contained JVM Hooks -/

def ovcHooks : JvmHooks OvcExt OvcEnv where
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "androidx/compose/ui/graphics/colorspace/Rgb",
        "androidx/compose/ui/graphics/colorspace/ColorSpace" => true
    | _, _ => defaultIsSubtypeOf subCls supCls
  checkCast := defaultCheckCast fun cls e =>
    match cls, e with
    | "java/lang/Object", _ => some (.ext e)
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", .rgbSpace cs =>
      some (.ext (.rgbSpace cs))
    | "androidx/compose/ui/graphics/colorspace/Rgb", .rgbSpace cs =>
      some (.ext (.rgbSpace cs))
    | _, _ => none
  resolveStatic _st cls field desc :=
    match cls, field, desc with
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "INSTANCE",
        "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;" =>
      some (.ext .colorSpacesInstance)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/ui/geometry/Offset" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "androidx/compose/ui/geometry/Offset" [("packedValue", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/geometry/Offset$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "androidx/compose/ui/geometry/Offset$Companion" [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/Velocity" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "androidx/compose/ui/unit/Velocity" [("packedValue", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/Velocity$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "androidx/compose/ui/unit/Velocity$Companion" [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/geometry/Offset", "<init>", "(J)V", v :: .heapRef addr :: rest =>
      match v.asI64? with
      | some p =>
        let h' := st.jvmHeap.writeField addr "packedValue" (.i64 p)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/unit/Velocity", "<init>", "(J)V", v :: .heapRef addr :: rest =>
      match v.asI64? with
      | some p =>
        let h' := st.jvmHeap.writeField addr "packedValue" (.i64 p)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity$Companion", "<init>", "()V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/unit/Velocity$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/graphics/Color$Companion", "<init>", "()V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/graphics/Color$Companion", "hsvToRgbComponent", "(IFFF)F",
        valV :: satV :: hueV :: nV :: recv :: rest =>
      if recv.isNull then .inr none
      else match nV.asI32?, hueV.asF32?, satV.asF32?, valV.asF32? with
      | some n, some h, some s, some v =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (ovcHsvToRgbComponent n h s v) :: rest })
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/graphics/Color$Companion", "hslToRgbComponent", "(IFFF)F",
        lV :: satV :: hueV :: nV :: recv :: rest =>
      if recv.isNull then .inr none
      else match nV.asI32?, hueV.asF32?, satV.asF32?, lV.asF32? with
      | some n, some h, some s, some l =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (ovcHslToRgbComponent n h s l) :: rest })
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J", obj :: rest =>
      match ovcReadOffsetPacked? st.jvmHeap obj with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "unbox-impl", "()J", obj :: rest =>
      match ovcReadVelocityPacked? st.jvmHeap obj with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "getSrgb",
        "()Landroidx/compose/ui/graphics/colorspace/Rgb;",
        .ext .colorSpacesInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rgbSpace ovcSrgbSpace) :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces",
        "getUnspecified$org_jetbrains_compose_ui_ui_graphics",
        "()Landroidx/compose/ui/graphics/colorspace/Rgb;",
        .ext .colorSpacesInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rgbSpace ovcUnspecifiedSpace) :: rest })
    | "androidx/compose/ui/graphics/Color$Companion", "hsv-JlNiLsg",
        "(FFFFLandroidx/compose/ui/graphics/colorspace/Rgb;)J",
        .ext (.rgbSpace cs) :: alphaV :: valV :: satV :: hueV :: recv :: rest =>
      if recv.isNull then .inr none
      else match hueV.asF32?, satV.asF32?, valV.asF32?, alphaV.asF32? with
      | some h, some s, some v, some a =>
        if ovcHsvHslInRange h s v then
          .inl (some { st with pc := st.pc + 1, stack := .i64 (ovcColorHsv st.heap h s v a cs) :: rest })
        else .inr none
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/graphics/Color$Companion", "hsl-JlNiLsg",
        "(FFFFLandroidx/compose/ui/graphics/colorspace/Rgb;)J",
        .ext (.rgbSpace cs) :: alphaV :: lV :: satV :: hueV :: recv :: rest =>
      if recv.isNull then .inr none
      else match hueV.asF32?, satV.asF32?, lV.asF32?, alphaV.asF32? with
      | some h, some s, some l, some a =>
        if ovcHsvHslInRange h s l then
          .inl (some { st with pc := st.pc + 1, stack := .i64 (ovcColorHsl st.heap h s l a cs) :: rest })
        else .inr none
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/GeometryUtilsKt", "toStringAsFixed", "(FI)Ljava/lang/String;",
        digits :: a :: rest =>
      match a.asF32?, digits.asI32? with
      | some va, some vd =>
        .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.toStringAsFixed va vd) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "copy-dBAh8RU", "(JFF)J", y :: x :: _self :: rest =>
      match x.asF32?, y.asF32? with
      | some vx, some vy =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (ovcPackFloatPair vx vy) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .str (ovcOffsetToString st.heap p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ovcLongHashCode p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: v :: rest =>
      match v.asI64? with
      | some pa =>
        let eq := match ovcReadOffsetPacked? st.jvmHeap other with
          | some pb => pa == pb
          | none => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "getX-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (ovcUnpackX p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "getY-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (ovcUnpackY p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "copy-OhffZ5M", "(JFF)J", y :: x :: _self :: rest =>
      match x.asF32?, y.asF32? with
      | some vx, some vy =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (ovcPackFloatPair vx vy) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/Velocity", "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .str (ovcVelocityToString st.heap p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ovcLongHashCode p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Velocity", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: v :: rest =>
      match v.asI64? with
      | some pa =>
        let eq := match ovcReadVelocityPacked? st.jvmHeap other with
          | some pb => pa == pb
          | none => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "Color", "(J)J", v :: rest =>
      match v.asI64? with
      | some argb =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (argb <<< 32) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "Color", "(I)J", v :: rest =>
      match v.asI32? with
      | some argb =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (argb.toUInt64 <<< 32) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "Color",
        "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
        .ext (.rgbSpace cs) :: a :: b :: g :: r :: rest =>
      match r.asF32?, g.asF32?, b.asF32?, a.asF32? with
      | some vr, some vg, some vb, some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.mkColor vr vg vb va cs) :: rest })
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/graphics/InlineClassHelperKt",
        "throwIllegalArgumentException", "(Ljava/lang/String;)V", _msg :: _rest =>
      .inr none
    | _, _, _, _ => .inr none
  formatConcatArgExt _ env v :=
    match v with
    | .f32 f => some (env.formatF32 f)
    | _ => none

local instance : HasDefaultIsZero ovcHooks := ⟨rfl⟩

/-! ### Bit-Vector, IEEE-754 Comparison, String Concatenation, and Branch Helper Lemmas -/

private theorem ovc_signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64).toBitVec =
      BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem ovc_signExtend_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 = a.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
      BitVec.signExtend 64 a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  have h2 : a.toUInt64.toBitVec = BitVec.setWidth 64 a.toBitVec := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_allOnes, hlt, ↓reduceDIte, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_allOnes, hlt, ↓reduceDIte, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a.toBitVec i hge).symm

private theorem ovc_lshr32_toUInt32 (p : UInt64) :
    (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (p >>> 32).toUInt32 := by
  change (UInt64.ofBitVec (p.toBitVec.sshiftRight 32)).toUInt32 = (p >>> 32).toUInt32
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec.sshiftRight 32).setWidth 32).getLsbD i = ((p.toBitVec >>> 32).setWidth 32).getLsbD i
  have hle : ¬ (64 ≤ i) := by omega
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hi, hle, hadd, decide_true, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem ovc_and_low32_toUInt32 (p : UInt64) :
    (p &&& 4294967295).toUInt32 = p.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec &&& 4294967295#64).setWidth 32).getLsbD i = (p.toBitVec.setWidth 32).getLsbD i
  have hmask : (4294967295#64).getLsbD i = true := by
    have hi64 : i < 64 := by omega
    rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
    simp [hi, hi64]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, hmask, decide_true, Bool.and_true, Bool.true_and]

private theorem ovc_pack_eq (x y : Float32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 x.toBits.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec (BitVec.signExtend 64 y.toBits.toBitVec) &&& 4294967295) =
    ovcPackFloatPair x y := by
  rw [ovc_signExtend_u32_shl32, ovc_signExtend_u32_and_low32]
  rfl

private theorem ovc_fcmpg_sgt0 (a b : Float32) :
    (0#32).slt (if a < b then (4294967295 : UInt32) else if a == b then 0 else 1).toBitVec =
      !(ovcF32Le a b) := by
  unfold ovcF32Le
  by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem ovc_runRes_ifgt_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List OvcVal} {locs : Nat → OvcVal}
    {jh : JvmHeap OvcExt} {env : OvcEnv}
    (h : (0#32).slt x.toBitVec = true) :
    runJvmResFast ovcHooks (f1 + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, env⟩ =
      runJvmResFast ovcHooks f1 prog target (prog.drop target)
        ⟨target, srest, locs, jh, env⟩ := by
  rw [runJvmResFast_at_branch_cons ovcHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem ovc_runRes_ifgt_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List OvcVal} {locs : Nat → OvcVal}
    {jh : JvmHeap OvcExt} {env : OvcEnv}
    (h : (0#32).slt x.toBitVec = false) :
    runJvmResFast ovcHooks (f1 + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, env⟩ =
      runJvmResFast ovcHooks f1 prog (pc + 1) rest
        ⟨pc + 1, srest, locs, jh, env⟩ := by
  rw [runJvmResFast_at_branch_cons ovcHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem ovc_concat_offset_str (sx sy : String) :
    String.singleton 'O' ++ (String.singleton 'f' ++ (String.singleton 'f' ++
      (String.singleton 's' ++ (String.singleton 'e' ++ (String.singleton 't' ++
        (String.singleton '(' ++ (sx ++ (String.singleton ',' ++
          (String.singleton ' ' ++ (sy ++ (String.singleton ')' ++ ""))))))))))) =
      "Offset(" ++ sx ++ ", " ++ sy ++ ")" := by
  have hO : String.singleton 'O' = "O" := rfl
  have hf : String.singleton 'f' = "f" := rfl
  have hs : String.singleton 's' = "s" := rfl
  have he : String.singleton 'e' = "e" := rfl
  have ht : String.singleton 't' = "t" := rfl
  have hlp : String.singleton '(' = "(" := rfl
  have hc : String.singleton ',' = "," := rfl
  have hsp : String.singleton ' ' = " " := rfl
  have hrp : String.singleton ')' = ")" := rfl
  rw [hO, hf, hs, he, ht, hlp, hc, hsp, hrp, String.append_empty]
  simp only [String.append_assoc]
  rfl

private theorem ovc_runRes_invokevirtual_hsv {f1 pc addr : Nat} {prog rest : List JvmInstr}
    {hue sat val alpha : Float32} {cs : OvcRgbSpace} {srest : List OvcVal}
    {locs : Nat → OvcVal} {jh : JvmHeap OvcExt} {env : OvcEnv}
    (hin : ovcHsvHslInRange hue sat val = true) :
    runJvmResFast ovcHooks (f1 + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/Color$Companion" "hsv-JlNiLsg"
          "(FFFFLandroidx/compose/ui/graphics/colorspace/Rgb;)J" :: rest)
        ⟨pc, .ext (.rgbSpace cs) :: .f32 alpha :: .f32 val :: .f32 sat :: .f32 hue :: .heapRef addr :: srest,
          locs, jh, env⟩ =
      runJvmResFast ovcHooks f1 prog (pc + 1) rest
        ⟨pc + 1, .i64 (ovcColorHsv env hue sat val alpha cs) :: srest, locs, jh, env⟩ := by
  refine runJvmResFast_step_of_stepInstr ovcHooks rfl (by simp) ?_ rfl
  change (if ovcHsvHslInRange hue sat val = true then
      Sum.inl (some (⟨pc + 1, .i64 (ovcColorHsv env hue sat val alpha cs) :: srest, locs, jh, env⟩ : OvcState))
    else Sum.inr none) = _
  rw [hin]
  rfl

private theorem ovc_runRes_invokevirtual_hsl {f1 pc addr : Nat} {prog rest : List JvmInstr}
    {hue sat lightness alpha : Float32} {cs : OvcRgbSpace} {srest : List OvcVal}
    {locs : Nat → OvcVal} {jh : JvmHeap OvcExt} {env : OvcEnv}
    (hin : ovcHsvHslInRange hue sat lightness = true) :
    runJvmResFast ovcHooks (f1 + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/Color$Companion" "hsl-JlNiLsg"
          "(FFFFLandroidx/compose/ui/graphics/colorspace/Rgb;)J" :: rest)
        ⟨pc, .ext (.rgbSpace cs) :: .f32 alpha :: .f32 lightness :: .f32 sat :: .f32 hue :: .heapRef addr :: srest,
          locs, jh, env⟩ =
      runJvmResFast ovcHooks f1 prog (pc + 1) rest
        ⟨pc + 1, .i64 (ovcColorHsl env hue sat lightness alpha cs) :: srest, locs, jh, env⟩ := by
  refine runJvmResFast_step_of_stepInstr ovcHooks rfl (by simp) ?_ rfl
  change (if ovcHsvHslInRange hue sat lightness = true then
      Sum.inl (some (⟨pc + 1, .i64 (ovcColorHsl env hue sat lightness alpha cs) :: srest, locs, jh, env⟩ : OvcState))
    else Sum.inr none) = _
  rw [hin]
  rfl

private theorem ovc_runRes_throwIllegalArgumentException {f1 pc : Nat} {prog rest : List JvmInstr}
    {msg : OvcVal} {srest : List OvcVal} {locs : Nat → OvcVal}
    {jh : JvmHeap OvcExt} {env : OvcEnv} :
    runJvmResFast ovcHooks (f1 + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/InlineClassHelperKt"
          "throwIllegalArgumentException" "(Ljava/lang/String;)V" :: rest)
        ⟨pc, msg :: srest, locs, jh, env⟩ = none := by
  rfl

private theorem ovc_concat_velocity_str (sx sy : String) :
    String.singleton '(' ++ (sx ++ (String.singleton ',' ++ (String.singleton ' ' ++
      (sy ++ (String.singleton ')' ++ (String.singleton ' ' ++ (String.singleton 'p' ++
        (String.singleton 'x' ++ (String.singleton '/' ++ (String.singleton 's' ++
          (String.singleton 'e' ++ (String.singleton 'c' ++ "")))))))))))) =
      "(" ++ sx ++ ", " ++ sy ++ ") px/sec" := by
  have hlp : String.singleton '(' = "(" := rfl
  have hc : String.singleton ',' = "," := rfl
  have hsp : String.singleton ' ' = " " := rfl
  have hrp : String.singleton ')' = ")" := rfl
  have hp : String.singleton 'p' = "p" := rfl
  have hx : String.singleton 'x' = "x" := rfl
  have hsl : String.singleton '/' = "/" := rfl
  have hs : String.singleton 's' = "s" := rfl
  have he : String.singleton 'e' = "e" := rfl
  have hch : String.singleton 'c' = "c" := rfl
  rw [hlp, hc, hsp, hrp, hp, hx, hsl, hs, he, hch, String.append_empty]
  simp only [String.append_assoc]
  rfl

/-! ### Section 1: `androidx.compose.ui.geometry.Offset` (30 methods) -/

theorem offset_getPackedValue_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Offset_getPackedValue_prog
        (ovcInitState [(0, .heapRef 0)] (ovcOffsetHeap p) env) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem offset_getX_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Offset_getX_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackX p), endSt) := by
  unfold ovcUnpackX
  rw [← ovc_lshr32_toUInt32 p]
  jvm_prove

theorem offset_getX_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Offset_getX_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem offset_getY_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Offset_getY_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackY p), endSt) := by
  unfold ovcUnpackY
  rw [← ovc_and_low32_toUInt32 p]
  jvm_prove

theorem offset_getY_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Offset_getY_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem offset_component1_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 35 Offset_component1_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackX p), endSt) := by
  unfold ovcUnpackX
  rw [← ovc_lshr32_toUInt32 p]
  jvm_prove

theorem offset_component2_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 35 Offset_component2_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackY p), endSt) := by
  unfold ovcUnpackY
  rw [← ovc_and_low32_toUInt32 p]
  jvm_prove

theorem offset_copy_equiv (self : UInt64) (x y : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 35 Offset_copy_prog
        (ovcInitState [(0, .i64 self), (2, .f32 x), (3, .f32 y)] {} env) =
        some (.i64 (ovcPackFloatPair x y), endSt) := by
  rw [← ovc_pack_eq x y]
  jvm_prove

theorem offset_copy_default_equiv (self : UInt64) (x y : Float32) (mask : UInt32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 60 Offset_copy_dBAh8RU_default_prog
        (ovcInitState [(0, .i64 self), (2, .f32 x), (3, .f32 y), (4, .i32 mask), (5, .null)] {} env) =
        some (.i64 (ovcPackFloatPair
          (if (mask &&& 1) == 0 then x else ovcUnpackX self)
          (if (mask &&& 2) == 0 then y else ovcUnpackY self)), endSt) := by
  cases h1 : ((mask &&& 1) == 0)
  · cases h2 : ((mask &&& 2) == 0)
    · unfold ovcUnpackX ovcUnpackY
      rw [← ovc_lshr32_toUInt32 self, ← ovc_and_low32_toUInt32 self]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
    · unfold ovcUnpackX
      rw [← ovc_lshr32_toUInt32 self]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Offset_copy_dBAh8RU_default_prog, List.drop]
      jvm_auto_step
  · cases h2 : ((mask &&& 2) == 0)
    · unfold ovcUnpackY
      rw [← ovc_and_low32_toUInt32 self]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Offset_copy_dBAh8RU_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Offset_copy_dBAh8RU_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Offset_copy_dBAh8RU_default_prog, List.drop]
      jvm_auto_step

theorem offset_isValid_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Offset_isValid_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i32 (if ovcOffsetIsValid p then 1 else 0), endSt) := by
  unfold ovcOffsetIsValid
  cases heq : ((((p &&& 9223372034707292159) + 36028792732385279) &&& 9223372039002259456) == 0)
  · cases hslt :
      ((((p &&& 9223372034707292159) + 36028792732385279) &&& 9223372039002259456).toBitVec.slt
        (0 : UInt64).toBitVec)
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [ovcInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem offset_getDistance_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 55 Offset_getDistance_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (Float.sqrt ((ovcUnpackX p * ovcUnpackX p + ovcUnpackY p * ovcUnpackY p).toFloat)).toFloat32,
          endSt) := by
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 p, ← ovc_and_low32_toUInt32 p]
  jvm_prove

theorem offset_getDistanceSquared_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 50 Offset_getDistanceSquared_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackX p * ovcUnpackX p + ovcUnpackY p * ovcUnpackY p), endSt) := by
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 p, ← ovc_and_low32_toUInt32 p]
  jvm_prove

theorem offset_unaryMinus_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_unaryMinus_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i64 (p ^^^ 9223372039002259456), endSt) := by
  jvm_prove

theorem offset_minus_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 100 Offset_minus_prog
        (ovcInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a - ovcUnpackX b)
          (ovcUnpackY a - ovcUnpackY b)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_lshr32_toUInt32 b,
    ← ovc_and_low32_toUInt32 a, ← ovc_and_low32_toUInt32 b]
  jvm_prove

theorem offset_plus_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 100 Offset_plus_prog
        (ovcInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a + ovcUnpackX b)
          (ovcUnpackY a + ovcUnpackY b)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_lshr32_toUInt32 b,
    ← ovc_and_low32_toUInt32 a, ← ovc_and_low32_toUInt32 b]
  jvm_prove

theorem offset_times_equiv (a : UInt64) (operand : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 75 Offset_times_prog
        (ovcInitState [(0, .i64 a), (2, .f32 operand)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a * operand)
          (ovcUnpackY a * operand)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_and_low32_toUInt32 a]
  jvm_prove

theorem offset_div_equiv (a : UInt64) (operand : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 75 Offset_div_prog
        (ovcInitState [(0, .i64 a), (2, .f32 operand)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a / operand)
          (ovcUnpackY a / operand)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_and_low32_toUInt32 a]
  jvm_prove

theorem offset_rem_equiv (a : UInt64) (operand : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 75 Offset_rem_prog
        (ovcInitState [(0, .i64 a), (2, .f32 operand)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcFrem32 (ovcUnpackX a) operand)
          (ovcFrem32 (ovcUnpackY a) operand)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_and_low32_toUInt32 a]
  jvm_prove

theorem offset_toString_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 80 Offset_toString_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.str (ovcOffsetToString env p), endSt) := by
  unfold ovcOffsetToString ovcOffsetIsSpecified
  cases heq : ((p &&& 9223372034707292159) == 9205357640488583168)
  · cases hslt :
      ((p &&& 9223372034707292159).toBitVec.slt (9205357640488583168 : UInt64).toBitVec)
    · unfold ovcUnpackX ovcUnpackY
      rw [← ovc_lshr32_toUInt32 p, ← ovc_and_low32_toUInt32 p]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [bne, heq, hslt, Bool.not_false, ↓reduceIte]
      jvm_auto_step
      have hstr := ovc_concat_offset_str
        (env.toStringAsFixed (Float32.ofBits (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32) 1)
        (env.toStringAsFixed (Float32.ofBits (p &&& 4294967295).toUInt32) 1)
      exact congrArg (fun s => some (Jvm.JvmVal.str s, _)) hstr
    · unfold ovcUnpackX ovcUnpackY
      rw [← ovc_lshr32_toUInt32 p, ← ovc_and_low32_toUInt32 p]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [bne, heq, hslt, Bool.not_false, ↓reduceIte]
      jvm_auto_step
      have hstr := ovc_concat_offset_str
        (env.toStringAsFixed (Float32.ofBits (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32) 1)
        (env.toStringAsFixed (Float32.ofBits (p &&& 4294967295).toUInt32) 1)
      exact congrArg (fun s => some (Jvm.JvmVal.str s, _)) hstr
  · jvm_to_fast
    dsimp only [ovcInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [bne, heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step

theorem offset_toString_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_toString_prog
        (ovcInitState [(0, .heapRef 0)] (ovcOffsetHeap p) env) =
        some (.str (ovcOffsetToString env p), endSt) := by
  jvm_prove

theorem offset_hashCode_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Offset_hashCode_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i32 (ovcLongHashCode p), endSt) := by
  jvm_prove

theorem offset_hashCode_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_hashCode_prog
        (ovcInitState [(0, .heapRef 0)] (ovcOffsetHeap p) env) =
        some (.i32 (ovcLongHashCode p), endSt) := by
  jvm_prove

theorem offset_equals_impl_boxed_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 25 Offset_equals_impl_prog
        (ovcInitState [(0, .i64 a), (2, .heapRef 0)] (ovcOffsetHeap b) env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [ovcInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem offset_equals_impl_null_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_equals_impl_prog
        (ovcInitState [(0, .i64 a), (2, .null)] {} env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem offset_equals_impl_other_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_equals_impl_prog
        (ovcInitState [(0, .i64 a), (2, .heapRef 0)] ovcPlainObjHeap env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem offset_equals_boxed_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_equals_prog
        (ovcInitState [(0, .heapRef 0), (1, .heapRef 1)] (ovcTwoOffsetHeap a b) env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  jvm_prove

theorem offset_equals_null_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_equals_prog
        (ovcInitState [(0, .heapRef 0), (1, .null)] (ovcOffsetHeap a) env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem offset_equals_other_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_equals_prog
        (ovcInitState [(0, .heapRef 0), (1, .heapRef 1)] (ovcOffsetAndObjHeap a) env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem offset_init_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_init_prog
        (ovcInitState [(0, .heapRef 0), (1, .i64 p)] (ovcOffsetHeap 0) env) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

theorem offset_constructor_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Offset_constructor_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem offset_box_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_box_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

theorem offset_unbox_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Offset_unbox_impl_prog
        (ovcInitState [(0, .heapRef 0)] (ovcOffsetHeap p) env) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem offset_equals_impl0_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_equals_impl0_prog
        (ovcInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [ovcInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem offset_clinit_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Offset_clinit_prog (ovcInitState [] {} env) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/geometry/Offset" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/geometry/Offset$Companion" []) := by
  jvm_prove

/-! ### Section 2: `androidx.compose.ui.unit.Velocity` (26 methods) -/

theorem velocity_getX_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Velocity_getX_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackX p), endSt) := by
  unfold ovcUnpackX
  rw [← ovc_lshr32_toUInt32 p]
  jvm_prove

theorem velocity_getX_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Velocity_getX_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem velocity_getY_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Velocity_getY_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackY p), endSt) := by
  unfold ovcUnpackY
  rw [← ovc_and_low32_toUInt32 p]
  jvm_prove

theorem velocity_getY_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Velocity_getY_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem velocity_component1_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_component1_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackX p), endSt) := by
  jvm_prove

theorem velocity_component2_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_component2_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.f32 (ovcUnpackY p), endSt) := by
  jvm_prove

theorem velocity_copy_equiv (self : UInt64) (x y : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 35 Velocity_copy_prog
        (ovcInitState [(0, .i64 self), (2, .f32 x), (3, .f32 y)] {} env) =
        some (.i64 (ovcPackFloatPair x y), endSt) := by
  rw [← ovc_pack_eq x y]
  jvm_prove

theorem velocity_copy_default_equiv (self : UInt64) (x y : Float32) (mask : UInt32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 60 Velocity_copy_OhffZ5M_default_prog
        (ovcInitState [(0, .i64 self), (2, .f32 x), (3, .f32 y), (4, .i32 mask), (5, .null)] {} env) =
        some (.i64 (ovcPackFloatPair
          (if (mask &&& 1) == 0 then x else ovcUnpackX self)
          (if (mask &&& 2) == 0 then y else ovcUnpackY self)), endSt) := by
  cases h1 : ((mask &&& 1) == 0)
  · cases h2 : ((mask &&& 2) == 0)
    · unfold ovcUnpackX ovcUnpackY
      rw [← ovc_lshr32_toUInt32 self, ← ovc_and_low32_toUInt32 self]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
    · unfold ovcUnpackX
      rw [← ovc_lshr32_toUInt32 self]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Velocity_copy_OhffZ5M_default_prog, List.drop]
      jvm_auto_step
  · cases h2 : ((mask &&& 2) == 0)
    · unfold ovcUnpackY
      rw [← ovc_and_low32_toUInt32 self]
      jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Velocity_copy_OhffZ5M_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Velocity_copy_OhffZ5M_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Velocity_copy_OhffZ5M_default_prog, List.drop]
      jvm_auto_step

theorem velocity_unaryMinus_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_unaryMinus_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i64 (p ^^^ 9223372039002259456), endSt) := by
  jvm_prove

theorem velocity_minus_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 100 Velocity_minus_prog
        (ovcInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a - ovcUnpackX b)
          (ovcUnpackY a - ovcUnpackY b)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_lshr32_toUInt32 b,
    ← ovc_and_low32_toUInt32 a, ← ovc_and_low32_toUInt32 b]
  jvm_prove

theorem velocity_plus_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 100 Velocity_plus_prog
        (ovcInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a + ovcUnpackX b)
          (ovcUnpackY a + ovcUnpackY b)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_lshr32_toUInt32 b,
    ← ovc_and_low32_toUInt32 a, ← ovc_and_low32_toUInt32 b]
  jvm_prove

theorem velocity_times_equiv (a : UInt64) (operand : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 75 Velocity_times_prog
        (ovcInitState [(0, .i64 a), (2, .f32 operand)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a * operand)
          (ovcUnpackY a * operand)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_and_low32_toUInt32 a]
  jvm_prove

theorem velocity_div_equiv (a : UInt64) (operand : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 75 Velocity_div_prog
        (ovcInitState [(0, .i64 a), (2, .f32 operand)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcUnpackX a / operand)
          (ovcUnpackY a / operand)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_and_low32_toUInt32 a]
  jvm_prove

theorem velocity_rem_equiv (a : UInt64) (operand : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 75 Velocity_rem_prog
        (ovcInitState [(0, .i64 a), (2, .f32 operand)] {} env) =
        some (.i64 (ovcPackFloatPair
          (ovcFrem32 (ovcUnpackX a) operand)
          (ovcFrem32 (ovcUnpackY a) operand)), endSt) := by
  rw [← ovc_pack_eq]
  unfold ovcUnpackX ovcUnpackY
  rw [← ovc_lshr32_toUInt32 a, ← ovc_and_low32_toUInt32 a]
  jvm_prove

theorem velocity_toString_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 20 Velocity_toString_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.str (ovcVelocityToString env p), endSt) := by
  unfold ovcVelocityToString
  jvm_to_fast
  dsimp only [ovcInitState, Jvm.initJvmState]
  jvm_auto_step
  have hstr := ovc_concat_velocity_str (env.formatF32 (ovcUnpackX p)) (env.formatF32 (ovcUnpackY p))
  exact congrArg (fun s => some (Jvm.JvmVal.str s, _)) hstr

theorem velocity_toString_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_toString_prog
        (ovcInitState [(0, .heapRef 0)] (ovcVelocityHeap p) env) =
        some (.str (ovcVelocityToString env p), endSt) := by
  jvm_prove

theorem velocity_hashCode_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Velocity_hashCode_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i32 (ovcLongHashCode p), endSt) := by
  jvm_prove

theorem velocity_hashCode_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_hashCode_prog
        (ovcInitState [(0, .heapRef 0)] (ovcVelocityHeap p) env) =
        some (.i32 (ovcLongHashCode p), endSt) := by
  jvm_prove

theorem velocity_equals_impl_boxed_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 25 Velocity_equals_impl_prog
        (ovcInitState [(0, .i64 a), (2, .heapRef 0)] (ovcVelocityHeap b) env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [ovcInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem velocity_equals_impl_null_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_equals_impl_prog
        (ovcInitState [(0, .i64 a), (2, .null)] {} env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem velocity_equals_impl_other_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_equals_impl_prog
        (ovcInitState [(0, .i64 a), (2, .heapRef 0)] ovcPlainObjHeap env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem velocity_equals_boxed_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_equals_prog
        (ovcInitState [(0, .heapRef 0), (1, .heapRef 1)] (ovcTwoVelocityHeap a b) env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  jvm_prove

theorem velocity_equals_null_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_equals_prog
        (ovcInitState [(0, .heapRef 0), (1, .null)] (ovcVelocityHeap a) env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem velocity_equals_other_equiv (a : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_equals_prog
        (ovcInitState [(0, .heapRef 0), (1, .heapRef 1)] (ovcVelocityAndObjHeap a) env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem velocity_init_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_init_prog
        (ovcInitState [(0, .heapRef 0), (1, .i64 p)] (ovcVelocityHeap 0) env) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

theorem velocity_constructor_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Velocity_constructor_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem velocity_box_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_box_impl_prog
        (ovcInitState [(0, .i64 p)] {} env) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

theorem velocity_unbox_impl_equiv (p : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Velocity_unbox_impl_prog
        (ovcInitState [(0, .heapRef 0)] (ovcVelocityHeap p) env) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem velocity_equals_impl0_equiv (a b : UInt64) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_equals_impl0_prog
        (ovcInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [ovcInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem velocity_clinit_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Velocity_clinit_prog (ovcInitState [] {} env) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/Velocity" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/unit/Velocity$Companion" []) := by
  jvm_prove

/-! ### Section 3: `androidx.compose.ui.unit.Velocity$Companion` (4 methods) & `VelocityKt` (1 method) -/

theorem velocity_Companion_init_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Velocity_Companion_init_prog
        (ovcInitState [(0, .heapRef 0)] ovcVelocityCompanionHeap env) =
        some (.unit, endSt) := by
  jvm_prove

theorem velocity_Companion_getZero_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Velocity_Companion_getZero_prog
        (ovcInitState [(0, .heapRef 0)] ovcVelocityCompanionHeap env) =
        some (.i64 0, endSt) := by
  jvm_prove

theorem velocity_Companion_getZero_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Velocity_Companion_getZero_9UxMQ8M_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem velocity_Companion_init_1_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Velocity_Companion_init_1_prog
        (ovcInitState [(0, .heapRef 0), (1, .null)] ovcVelocityCompanionHeap env) =
        some (.unit, endSt) := by
  jvm_prove

theorem velocityKt_Velocity_equiv (x y : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 35 VelocityKt_Velocity_prog
        (ovcInitState [(0, .f32 x), (1, .f32 y)] {} env) =
        some (.i64 (ovcPackFloatPair x y), endSt) := by
  rw [← ovc_pack_eq x y]
  jvm_prove

/-! ### Section 4: `androidx.compose.ui.graphics.Color$Companion` (34 methods) -/

theorem color_Companion_init_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_init_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_init_1_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_init_1_prog
        (ovcInitState [(0, .heapRef 0), (1, .null)] ovcColorCompanionHeap env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getBlack_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getBlack_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4278190080 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getBlack_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getBlack_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getDarkGray_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getDarkGray_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4282664004 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getDarkGray_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getDarkGray_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getGray_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getGray_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4287137928 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getGray_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getGray_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getLightGray_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getLightGray_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4291611852 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getLightGray_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getLightGray_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getWhite_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getWhite_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4294967295 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getWhite_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getWhite_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getRed_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getRed_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4294901760 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getRed_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getRed_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getGreen_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getGreen_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4278255360 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getGreen_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getGreen_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getBlue_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getBlue_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4278190335 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getBlue_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getBlue_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getYellow_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getYellow_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4294967040 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getYellow_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getYellow_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getCyan_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getCyan_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4278255615 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getCyan_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getCyan_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getMagenta_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getMagenta_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 ((4294902015 : UInt64) <<< 32), endSt) := by
  jvm_prove

theorem color_Companion_getMagenta_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getMagenta_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getTransparent_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 10 Color_Companion_getTransparent_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 0, endSt) := by
  jvm_prove

theorem color_Companion_getTransparent_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getTransparent_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_getUnspecified_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 15 Color_Companion_getUnspecified_prog
        (ovcInitState [(0, .heapRef 0)] ovcColorCompanionHeap env) =
        some (.i64 (env.mkColor ovcZeroF32 ovcZeroF32 ovcZeroF32 ovcZeroF32 ovcUnspecifiedSpace), endSt) := by
  jvm_prove

theorem color_Companion_getUnspecified_annotations_equiv (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 5 Color_Companion_getUnspecified_0d7_KjU_annotations_prog
        (ovcInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_Companion_hsvToRgbComponent_equiv
    (n : UInt32) (hue saturation value : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 35 Color_Companion_hsvToRgbComponent_prog
        (ovcInitState
          [(0, .heapRef 0), (1, .i32 n), (2, .f32 hue), (3, .f32 saturation), (4, .f32 value)]
          ovcColorCompanionHeap env) =
        some (.f32 (ovcHsvToRgbComponent n hue saturation value), endSt) := by
  jvm_prove

theorem color_Companion_hslToRgbComponent_equiv
    (n : UInt32) (hue saturation lightness : Float32) (env : OvcEnv) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 45 Color_Companion_hslToRgbComponent_prog
        (ovcInitState
          [(0, .heapRef 0), (1, .i32 n), (2, .f32 hue), (3, .f32 saturation), (4, .f32 lightness)]
          ovcColorCompanionHeap env) =
        some (.f32 (ovcHslToRgbComponent n hue saturation lightness), endSt) := by
  jvm_prove

theorem color_Companion_hsv_equiv
    (hue sat val alpha : Float32) (cs : OvcRgbSpace) (env : OvcEnv)
    (hin : ovcHsvHslInRange hue sat val = true) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 120 Color_Companion_hsv_prog
        (ovcInitState
          [(0, .heapRef 0), (1, .f32 hue), (2, .f32 sat), (3, .f32 val),
            (4, .f32 alpha), (5, .ext (.rgbSpace cs))]
          ovcColorCompanionHeap env) =
        some (.i64 (ovcColorHsv env hue sat val alpha cs), endSt) := by
  unfold ovcHsvHslInRange at hin
  simp only [Bool.and_eq_true] at hin
  rcases hin with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hb1 : (0#32).slt (if Float32.ofBits 0 < hue then (4294967295 : UInt32)
      else if Float32.ofBits 0 == hue then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h1
  have hb2 : (0#32).slt (if hue < Float32.ofBits 1135869952 then (4294967295 : UInt32)
      else if hue == Float32.ofBits 1135869952 then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h2
  have hb3 : (0#32).slt (if Float32.ofBits 0 < sat then (4294967295 : UInt32)
      else if Float32.ofBits 0 == sat then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h3
  have hb4 : (0#32).slt (if sat < Float32.ofBits 1065353216 then (4294967295 : UInt32)
      else if sat == Float32.ofBits 1065353216 then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h4
  have hb5 : (0#32).slt (if Float32.ofBits 0 < val then (4294967295 : UInt32)
      else if Float32.ofBits 0 == val then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h5
  have hb6 : (0#32).slt (if val < Float32.ofBits 1065353216 then (4294967295 : UInt32)
      else if val == Float32.ofBits 1065353216 then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h6
  jvm_to_fast
  dsimp only [ovcInitState, Jvm.initJvmState]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb1]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb2]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb3]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb4]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb5]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb6]
  jvm_auto_step

theorem color_Companion_hsv_outOfRange_equiv
    (hue sat val alpha : Float32) (cs : OvcRgbSpace) (env : OvcEnv)
    (hout : ovcHsvHslInRange hue sat val = false) :
    Jvm.runJvmResFast ovcHooks 120 Color_Companion_hsv_prog 0 Color_Companion_hsv_prog
      (ovcInitState
        [(0, .heapRef 0), (1, .f32 hue), (2, .f32 sat), (3, .f32 val),
          (4, .f32 alpha), (5, .ext (.rgbSpace cs))]
        ovcColorCompanionHeap env) = none := by
  dsimp only [ovcInitState, Jvm.initJvmState]
  cases h1 : ovcF32Le ovcZeroF32 hue
  · have hb1 : (0#32).slt (if Float32.ofBits 0 < hue then (4294967295 : UInt32)
        else if Float32.ofBits 0 == hue then 0 else 1).toBitVec = true := by
      rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h1
    jvm_auto_step
    rw [ovc_runRes_ifgt_branch hb1]
    dsimp only [Color_Companion_hsv_prog, List.drop]
    jvm_auto_step
    exact ovc_runRes_throwIllegalArgumentException
  · have hb1 : (0#32).slt (if Float32.ofBits 0 < hue then (4294967295 : UInt32)
        else if Float32.ofBits 0 == hue then 0 else 1).toBitVec = false := by
      rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h1
    cases h2 : ovcF32Le hue ovc360F32
    · have hb2 : (0#32).slt (if hue < Float32.ofBits 1135869952 then (4294967295 : UInt32)
          else if hue == Float32.ofBits 1135869952 then 0 else 1).toBitVec = true := by
        rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h2
      jvm_auto_step
      rw [ovc_runRes_ifgt_fallthrough hb1]
      jvm_auto_step
      rw [ovc_runRes_ifgt_branch hb2]
      dsimp only [Color_Companion_hsv_prog, List.drop]
      jvm_auto_step
      exact ovc_runRes_throwIllegalArgumentException
    · have hb2 : (0#32).slt (if hue < Float32.ofBits 1135869952 then (4294967295 : UInt32)
          else if hue == Float32.ofBits 1135869952 then 0 else 1).toBitVec = false := by
        rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h2
      cases h3 : ovcF32Le ovcZeroF32 sat
      · have hb3 : (0#32).slt (if Float32.ofBits 0 < sat then (4294967295 : UInt32)
            else if Float32.ofBits 0 == sat then 0 else 1).toBitVec = true := by
          rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h3
        jvm_auto_step
        rw [ovc_runRes_ifgt_fallthrough hb1]
        jvm_auto_step
        rw [ovc_runRes_ifgt_fallthrough hb2]
        jvm_auto_step
        rw [ovc_runRes_ifgt_branch hb3]
        dsimp only [Color_Companion_hsv_prog, List.drop]
        jvm_auto_step
        exact ovc_runRes_throwIllegalArgumentException
      · have hb3 : (0#32).slt (if Float32.ofBits 0 < sat then (4294967295 : UInt32)
            else if Float32.ofBits 0 == sat then 0 else 1).toBitVec = false := by
          rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h3
        cases h4 : ovcF32Le sat ovcOneF32
        · have hb4 : (0#32).slt (if sat < Float32.ofBits 1065353216 then (4294967295 : UInt32)
              else if sat == Float32.ofBits 1065353216 then 0 else 1).toBitVec = true := by
            rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h4
          jvm_auto_step
          rw [ovc_runRes_ifgt_fallthrough hb1]
          jvm_auto_step
          rw [ovc_runRes_ifgt_fallthrough hb2]
          jvm_auto_step
          rw [ovc_runRes_ifgt_fallthrough hb3]
          jvm_auto_step
          rw [ovc_runRes_ifgt_branch hb4]
          dsimp only [Color_Companion_hsv_prog, List.drop]
          jvm_auto_step
          exact ovc_runRes_throwIllegalArgumentException
        · have hb4 : (0#32).slt (if sat < Float32.ofBits 1065353216 then (4294967295 : UInt32)
              else if sat == Float32.ofBits 1065353216 then 0 else 1).toBitVec = false := by
            rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h4
          cases h5 : ovcF32Le ovcZeroF32 val
          · have hb5 : (0#32).slt (if Float32.ofBits 0 < val then (4294967295 : UInt32)
                else if Float32.ofBits 0 == val then 0 else 1).toBitVec = true := by
              rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h5
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb1]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb2]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb3]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb4]
            jvm_auto_step
            rw [ovc_runRes_ifgt_branch hb5]
            dsimp only [Color_Companion_hsv_prog, List.drop]
            jvm_auto_step
            exact ovc_runRes_throwIllegalArgumentException
          · have hb5 : (0#32).slt (if Float32.ofBits 0 < val then (4294967295 : UInt32)
                else if Float32.ofBits 0 == val then 0 else 1).toBitVec = false := by
              rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h5
            have h6 : ovcF32Le val ovcOneF32 = false := by
              simp [ovcHsvHslInRange, h1, h2, h3, h4, h5] at hout
              exact hout
            have hb6 : (0#32).slt (if val < Float32.ofBits 1065353216 then (4294967295 : UInt32)
                else if val == Float32.ofBits 1065353216 then 0 else 1).toBitVec = true := by
              rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h6
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb1]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb2]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb3]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb4]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb5]
            jvm_auto_step
            rw [ovc_runRes_ifgt_branch hb6]
            dsimp only [Color_Companion_hsv_prog, List.drop]
            jvm_auto_step
            exact ovc_runRes_throwIllegalArgumentException

theorem color_Companion_hsv_default_equiv
    (hue sat val alpha : Float32) (cs : OvcRgbSpace) (mask : UInt32) (env : OvcEnv)
    (hin : ovcHsvHslInRange hue sat val = true) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Color_Companion_hsv_JlNiLsg_default_prog
        (ovcInitState
          [(0, .heapRef 0), (1, .f32 hue), (2, .f32 sat), (3, .f32 val),
            (4, .f32 alpha), (5, .ext (.rgbSpace cs)), (6, .i32 mask), (7, .null)]
          ovcColorCompanionHeap env) =
        some (.i64 (ovcColorHsv env hue sat val
          (if (mask &&& 8) == 0 then alpha else ovcOneF32)
          (if (mask &&& 16) == 0 then cs else ovcSrgbSpace)), endSt) := by
  cases h1 : ((mask &&& 8) == 0)
  · cases h2 : ((mask &&& 16) == 0)
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsv hin]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Color_Companion_hsv_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsv hin]
      jvm_auto_step
  · cases h2 : ((mask &&& 16) == 0)
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Color_Companion_hsv_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsv hin]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Color_Companion_hsv_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Color_Companion_hsv_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsv hin]
      jvm_auto_step

theorem color_Companion_hsl_equiv
    (hue sat lightness alpha : Float32) (cs : OvcRgbSpace) (env : OvcEnv)
    (hin : ovcHsvHslInRange hue sat lightness = true) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 120 Color_Companion_hsl_prog
        (ovcInitState
          [(0, .heapRef 0), (1, .f32 hue), (2, .f32 sat), (3, .f32 lightness),
            (4, .f32 alpha), (5, .ext (.rgbSpace cs))]
          ovcColorCompanionHeap env) =
        some (.i64 (ovcColorHsl env hue sat lightness alpha cs), endSt) := by
  unfold ovcHsvHslInRange at hin
  simp only [Bool.and_eq_true] at hin
  rcases hin with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hb1 : (0#32).slt (if Float32.ofBits 0 < hue then (4294967295 : UInt32)
      else if Float32.ofBits 0 == hue then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h1
  have hb2 : (0#32).slt (if hue < Float32.ofBits 1135869952 then (4294967295 : UInt32)
      else if hue == Float32.ofBits 1135869952 then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h2
  have hb3 : (0#32).slt (if Float32.ofBits 0 < sat then (4294967295 : UInt32)
      else if Float32.ofBits 0 == sat then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h3
  have hb4 : (0#32).slt (if sat < Float32.ofBits 1065353216 then (4294967295 : UInt32)
      else if sat == Float32.ofBits 1065353216 then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h4
  have hb5 : (0#32).slt (if Float32.ofBits 0 < lightness then (4294967295 : UInt32)
      else if Float32.ofBits 0 == lightness then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h5
  have hb6 : (0#32).slt (if lightness < Float32.ofBits 1065353216 then (4294967295 : UInt32)
      else if lightness == Float32.ofBits 1065353216 then 0 else 1).toBitVec = false := by
    rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h6
  jvm_to_fast
  dsimp only [ovcInitState, Jvm.initJvmState]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb1]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb2]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb3]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb4]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb5]
  jvm_auto_step
  rw [ovc_runRes_ifgt_fallthrough hb6]
  jvm_auto_step

theorem color_Companion_hsl_outOfRange_equiv
    (hue sat lightness alpha : Float32) (cs : OvcRgbSpace) (env : OvcEnv)
    (hout : ovcHsvHslInRange hue sat lightness = false) :
    Jvm.runJvmResFast ovcHooks 120 Color_Companion_hsl_prog 0 Color_Companion_hsl_prog
      (ovcInitState
        [(0, .heapRef 0), (1, .f32 hue), (2, .f32 sat), (3, .f32 lightness),
          (4, .f32 alpha), (5, .ext (.rgbSpace cs))]
        ovcColorCompanionHeap env) = none := by
  dsimp only [ovcInitState, Jvm.initJvmState]
  cases h1 : ovcF32Le ovcZeroF32 hue
  · have hb1 : (0#32).slt (if Float32.ofBits 0 < hue then (4294967295 : UInt32)
        else if Float32.ofBits 0 == hue then 0 else 1).toBitVec = true := by
      rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h1
    jvm_auto_step
    rw [ovc_runRes_ifgt_branch hb1]
    dsimp only [Color_Companion_hsl_prog, List.drop]
    jvm_auto_step
    exact ovc_runRes_throwIllegalArgumentException
  · have hb1 : (0#32).slt (if Float32.ofBits 0 < hue then (4294967295 : UInt32)
        else if Float32.ofBits 0 == hue then 0 else 1).toBitVec = false := by
      rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h1
    cases h2 : ovcF32Le hue ovc360F32
    · have hb2 : (0#32).slt (if hue < Float32.ofBits 1135869952 then (4294967295 : UInt32)
          else if hue == Float32.ofBits 1135869952 then 0 else 1).toBitVec = true := by
        rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h2
      jvm_auto_step
      rw [ovc_runRes_ifgt_fallthrough hb1]
      jvm_auto_step
      rw [ovc_runRes_ifgt_branch hb2]
      dsimp only [Color_Companion_hsl_prog, List.drop]
      jvm_auto_step
      exact ovc_runRes_throwIllegalArgumentException
    · have hb2 : (0#32).slt (if hue < Float32.ofBits 1135869952 then (4294967295 : UInt32)
          else if hue == Float32.ofBits 1135869952 then 0 else 1).toBitVec = false := by
        rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h2
      cases h3 : ovcF32Le ovcZeroF32 sat
      · have hb3 : (0#32).slt (if Float32.ofBits 0 < sat then (4294967295 : UInt32)
            else if Float32.ofBits 0 == sat then 0 else 1).toBitVec = true := by
          rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h3
        jvm_auto_step
        rw [ovc_runRes_ifgt_fallthrough hb1]
        jvm_auto_step
        rw [ovc_runRes_ifgt_fallthrough hb2]
        jvm_auto_step
        rw [ovc_runRes_ifgt_branch hb3]
        dsimp only [Color_Companion_hsl_prog, List.drop]
        jvm_auto_step
        exact ovc_runRes_throwIllegalArgumentException
      · have hb3 : (0#32).slt (if Float32.ofBits 0 < sat then (4294967295 : UInt32)
            else if Float32.ofBits 0 == sat then 0 else 1).toBitVec = false := by
          rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h3
        cases h4 : ovcF32Le sat ovcOneF32
        · have hb4 : (0#32).slt (if sat < Float32.ofBits 1065353216 then (4294967295 : UInt32)
              else if sat == Float32.ofBits 1065353216 then 0 else 1).toBitVec = true := by
            rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h4
          jvm_auto_step
          rw [ovc_runRes_ifgt_fallthrough hb1]
          jvm_auto_step
          rw [ovc_runRes_ifgt_fallthrough hb2]
          jvm_auto_step
          rw [ovc_runRes_ifgt_fallthrough hb3]
          jvm_auto_step
          rw [ovc_runRes_ifgt_branch hb4]
          dsimp only [Color_Companion_hsl_prog, List.drop]
          jvm_auto_step
          exact ovc_runRes_throwIllegalArgumentException
        · have hb4 : (0#32).slt (if sat < Float32.ofBits 1065353216 then (4294967295 : UInt32)
              else if sat == Float32.ofBits 1065353216 then 0 else 1).toBitVec = false := by
            rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h4
          cases h5 : ovcF32Le ovcZeroF32 lightness
          · have hb5 : (0#32).slt (if Float32.ofBits 0 < lightness then (4294967295 : UInt32)
                else if Float32.ofBits 0 == lightness then 0 else 1).toBitVec = true := by
              rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h5
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb1]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb2]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb3]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb4]
            jvm_auto_step
            rw [ovc_runRes_ifgt_branch hb5]
            dsimp only [Color_Companion_hsl_prog, List.drop]
            jvm_auto_step
            exact ovc_runRes_throwIllegalArgumentException
          · have hb5 : (0#32).slt (if Float32.ofBits 0 < lightness then (4294967295 : UInt32)
                else if Float32.ofBits 0 == lightness then 0 else 1).toBitVec = false := by
              rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h5
            have h6 : ovcF32Le lightness ovcOneF32 = false := by
              simp [ovcHsvHslInRange, h1, h2, h3, h4, h5] at hout
              exact hout
            have hb6 : (0#32).slt (if lightness < Float32.ofBits 1065353216 then (4294967295 : UInt32)
                else if lightness == Float32.ofBits 1065353216 then 0 else 1).toBitVec = true := by
              rw [ovc_fcmpg_sgt0]; exact congrArg (!·) h6
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb1]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb2]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb3]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb4]
            jvm_auto_step
            rw [ovc_runRes_ifgt_fallthrough hb5]
            jvm_auto_step
            rw [ovc_runRes_ifgt_branch hb6]
            dsimp only [Color_Companion_hsl_prog, List.drop]
            jvm_auto_step
            exact ovc_runRes_throwIllegalArgumentException

theorem color_Companion_hsl_default_equiv
    (hue sat lightness alpha : Float32) (cs : OvcRgbSpace) (mask : UInt32) (env : OvcEnv)
    (hin : ovcHsvHslInRange hue sat lightness = true) :
    ∃ endSt,
      Jvm.runJvmRes ovcHooks 30 Color_Companion_hsl_JlNiLsg_default_prog
        (ovcInitState
          [(0, .heapRef 0), (1, .f32 hue), (2, .f32 sat), (3, .f32 lightness),
            (4, .f32 alpha), (5, .ext (.rgbSpace cs)), (6, .i32 mask), (7, .null)]
          ovcColorCompanionHeap env) =
        some (.i64 (ovcColorHsl env hue sat lightness
          (if (mask &&& 8) == 0 then alpha else ovcOneF32)
          (if (mask &&& 16) == 0 then cs else ovcSrgbSpace)), endSt) := by
  cases h1 : ((mask &&& 8) == 0)
  · cases h2 : ((mask &&& 16) == 0)
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsl hin]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Color_Companion_hsl_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsl hin]
      jvm_auto_step
  · cases h2 : ((mask &&& 16) == 0)
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Color_Companion_hsl_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := ovcHooks) (h := h2)]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsl hin]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [ovcInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [Color_Companion_hsl_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := ovcHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [Color_Companion_hsl_JlNiLsg_default_prog, List.drop]
      jvm_auto_step
      simp only [List.foldl, setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [ovc_runRes_invokevirtual_hsl hin]
      jvm_auto_step

end ExternalDeps.KotlinJvmVerification
