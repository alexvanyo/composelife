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
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode
import LeanDisplay

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Jetpack Compose `Color` & `ColorKt` JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 51 lifted Compose graphics color methods:
- `androidx/compose/ui/graphics/Color` (31 methods)
- `androidx/compose/ui/graphics/ColorKt` (20 methods)

Plus exact round-trip bridge theorems connecting `ColorKt.Color(Int)` + `ColorKt.toArgb()`
and `ColorKt.Color(Int, Int, Int, Int)` to `ComposeJvm.Display.RGBA.fromArgb` / `RGBA.toArgb`.
-/

/-! ### Constants & ColorSpace / ColorModel Domain -/

/-- Compose `ColorModel.Rgb` packed value (`packInts(3, 0)`). -/
def colorExtModelRgb : UInt64 := 12884901888

/-- Compose `ColorModel.Lab` packed value (`packInts(3, 2)`). -/
def colorExtModelLab : UInt64 := 12884901890

/-- IEEE-754 binary32 `0.0f`. -/
def colorExtZeroF32 : Float32 := Float32.ofBits 0

/-- IEEE-754 binary32 `0.5f` (`0x3F000000`, also `Float16Kt.Fp32DenormalFloat`). -/
def colorExtHalfF32 : Float32 := Float32.ofBits 1056964608

/-- IEEE-754 binary32 `1.0f` (`0x3F800000`). -/
def colorExtOneF32 : Float32 := Float32.ofBits 1065353216

/-- IEEE-754 binary32 `255.0f` (`0x437F0000`). -/
def colorExt255F32 : Float32 := Float32.ofBits 1132396544

/-- IEEE-754 binary32 `1023.0f` (`0x447FC000`). -/
def colorExt1023F32 : Float32 := Float32.ofBits 1149222912

/-- IEEE-754 binary64 Rec. 709 red luminance coefficient (`0.2126`). -/
def colorExtLumRF64 : Float := Float.ofBits 4596827742536767164

/-- IEEE-754 binary64 Rec. 709 green luminance coefficient (`0.7152`). -/
def colorExtLumGF64 : Float := Float.ofBits 4604617168452267173

/-- IEEE-754 binary64 Rec. 709 blue luminance coefficient (`0.0722`). -/
def colorExtLumBF64 : Float := Float.ofBits 4589866978952703325

/-- Compose `Color.Unspecified` raw 64-bit value (`0x0000000000000010`). -/
def colorExtUnspecifiedBits : UInt64 := 16

/-- Symbolic model of `androidx.compose.ui.graphics.colorspace.ColorSpace` (including `Rgb`). -/
structure ColorExtSpace where
  id : UInt32
  name : String
  isSrgb : Bool
  isRgb : Bool
  componentCount : UInt32
  model : UInt64
  min0 : Float32 := colorExtZeroF32
  min1 : Float32 := colorExtZeroF32
  min2 : Float32 := colorExtZeroF32
  max0 : Float32 := colorExtOneF32
  max1 : Float32 := colorExtOneF32
  max2 : Float32 := colorExtOneF32
  eotfId : Nat := 0
  deriving Inhabited

/-- Component lower bound matching `ColorSpace.getMinValue(Int)`. -/
def ColorExtSpace.getMinValue (cs : ColorExtSpace) (idx : UInt32) : Float32 :=
  if idx == 0 then cs.min0 else if idx == 1 then cs.min1 else cs.min2

/-- Component upper bound matching `ColorSpace.getMaxValue(Int)`. -/
def ColorExtSpace.getMaxValue (cs : ColorExtSpace) (idx : UInt32) : Float32 :=
  if idx == 0 then cs.max0 else if idx == 1 then cs.max1 else cs.max2

/-- Standard sRGB color space (`ColorSpaces.Srgb`, ID `0`). -/
def colorExtSrgbSpace : ColorExtSpace where
  id := 0
  name := "sRGB IEC61966-2.1"
  isSrgb := true
  isRgb := true
  componentCount := 3
  model := colorExtModelRgb

/-- Standard Oklab color space (`ColorSpaces.Oklab`, ID `23`). -/
def colorExtOklabSpace : ColorExtSpace where
  id := 23
  name := "Oklab"
  isSrgb := false
  isRgb := false
  componentCount := 3
  model := colorExtModelLab

/-- Generic non-sRGB color space placeholder for IDs `1..63`. -/
def colorExtGenericSpace (id : UInt32) : ColorExtSpace where
  id := id
  name := "ColorSpace(" ++ toString id.toNat ++ ")"
  isSrgb := false
  isRgb := true
  componentCount := 3
  model := colorExtModelRgb

/-- Domain extension values for Compose `Color` / `ColorKt` JVM bytecode verification. -/
inductive ColorExt where
  | colorSpacesInstance
  | colorSpace (cs : ColorExtSpace)
  | connector (src dst : ColorExtSpace)
  | colorModelCompanion
  | doubleFn (fnId : Nat)
  | fn0 (fnId : Nat)
  deriving Inhabited

/-- Environment parameterizing color-space tables, conversions, EOTF, callbacks, and formatting. -/
structure ColorExtEnv where
  spaceById : Nat → ColorExtSpace := fun id =>
    if id == 0 then colorExtSrgbSpace
    else if id == 23 then colorExtOklabSpace
    else colorExtGenericSpace (UInt32.ofNat id)
  convertColor : ColorExtSpace → ColorExtSpace → UInt64 → UInt64 :=
    fun _ _ packed => packed
  eotf : Nat → Float → Float := fun _ d => d
  fn0Eval : Nat → JvmVal ColorExt := fun _ => .null
  formatF32 : Float32 → String := toString
  formatColorModel : UInt64 → String := fun m => "ColorModel(" ++ toString m.toNat ++ ")"

abbrev ColorExtVal := JvmVal ColorExt
abbrev ColorExtState := JvmState ColorExt ColorExtEnv

/-- Initial JVM state builder for Compose `Color` / `ColorKt` bytecode execution. -/
def colorExtInitState (slots : List (Nat × ColorExtVal))
    (jvmHeap : JvmHeap ColorExt := {})
    (env : ColorExtEnv := {}) : ColorExtState :=
  initJvmState slots (.i32 0) env jvmHeap

/-- Heap containing a single boxed `androidx/compose/ui/graphics/Color` instance at address `0`. -/
def colorExtColorHeap (v : UInt64) : JvmHeap ColorExt :=
  { objects := #[.instance "androidx/compose/ui/graphics/Color" [("value", .i64 v)]] }

/-- Heap containing two boxed `Color` instances at addresses `0` and `1`. -/
def colorExtTwoColorHeap (a b : UInt64) : JvmHeap ColorExt :=
  { objects := #[
      .instance "androidx/compose/ui/graphics/Color" [("value", .i64 a)],
      .instance "androidx/compose/ui/graphics/Color" [("value", .i64 b)]
    ] }

/-- Heap containing a boxed `Color` at address `0` and a plain `java/lang/Object` at address `1`. -/
def colorExtColorAndObjHeap (v : UInt64) : JvmHeap ColorExt :=
  { objects := #[
      .instance "androidx/compose/ui/graphics/Color" [("value", .i64 v)],
      .instance "java/lang/Object" []
    ] }

/-- Heap containing a single plain `java/lang/Object` at address `0`. -/
def colorExtPlainObjHeap : JvmHeap ColorExt :=
  { objects := #[.instance "java/lang/Object" []] }

/-- Read the `value : J` field from a heap-allocated `androidx/compose/ui/graphics/Color`. -/
def colorExtReadColorValue? (jh : JvmHeap ColorExt) (v : ColorExtVal) : Option UInt64 :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/graphics/Color" fields) =>
      match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
      | some (.i64 p) => some p
      | _ => none
    | _ => none
  | _ => none

/-- 64-entry `ColorSpaces.ColorSpacesArray` built from `spaceById`. -/
def colorExtSpacesArray (spaceById : Nat → ColorExtSpace) : Array ColorExtVal :=
  Array.ofFn (n := 64) (fun i => .ext (.colorSpace (spaceById i.val)))

theorem colorExtSpacesArray_size (spaceById : Nat → ColorExtSpace) :
    (colorExtSpacesArray spaceById).size = 64 :=
  Array.size_ofFn

theorem colorExtSpacesArray_getElem (spaceById : Nat → ColorExtSpace) (i : Nat) (hi : i < 64) :
    (colorExtSpacesArray spaceById)[i]'(by rw [colorExtSpacesArray_size]; exact hi) =
      .ext (.colorSpace (spaceById i)) := by
  simp [colorExtSpacesArray]

/-! ### Pure Mathematical Specifications for `Color` and `ColorKt` -/

/-- Signed right shift on 32-bit JVM `int` (`ishr`). -/
def colorExtIshr (a b : UInt32) : UInt32 :=
  UInt32.ofBitVec (a.toBitVec.sshiftRight (b &&& 31).toNat)

/-- Signed 16-bit narrowing on 32-bit JVM `int` (`i2s`). -/
def colorExtI2S (v : UInt32) : UInt32 :=
  UInt32.ofBitVec ((v.toBitVec.setWidth 16).signExtend 32)

/-- Exact model of `kotlin.UnsignedKt.ulongToDouble(long)`. -/
def colorExtUlongToDouble (v : UInt64) : Float :=
  Float.ofNat v.toNat

/-- Exact model of Compose's `MathHelpersKt.lerp(Float, Float, Float)`. -/
def colorExtFloatLerp (start stop fraction : Float32) : Float32 :=
  (colorExtOneF32 - fraction) * start + fraction * stop

/-- Exact model of `java.lang.Math.min(float, float)`. -/
def colorExtMathMinF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if a == 0.0 && b == 0.0 && b.toBits == 0x80000000 then b
  else if a ≤ b then a else b

/-- Exact model of `java.lang.Math.max(float, float)`. -/
def colorExtMathMaxF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if a == 0.0 && b == 0.0 && a.toBits == 0x80000000 then b
  else if a ≥ b then a else b

/-- Exact inline `fastCoerceIn(lo, hi)` semantics compiled by Compose (`fcmpg; ifge` then `fcmpl; ifle`). -/
def colorExtClampF32 (x lo hi : Float32) : Float32 :=
  let y := if x < lo then lo else x
  if hi < y then hi else y

/-- Exact IEEE-754 half-precision (`Float16`) to binary32 (`Float32`) decoding in `Color.get{Red,Green,Blue}`. -/
def colorExtFloat16ToFloat32 (bits : UInt32) : Float32 :=
  let b := bits &&& 65535
  let s := b &&& 32768
  let e := (b >>> 10) &&& 31
  let m := b &&& 1023
  if e == 0 then
    if m == 0 then
      Float32.ofBits (((s <<< 16) ||| ((0 : UInt32) <<< 23)) ||| 0)
    else
      let f := Float32.ofBits (1056964608 + m) - colorExtHalfF32
      if s == 0 then f else -f
  else
    let outM0 := m <<< 13
    if e == 31 then
      let outM := if outM0 == 0 then outM0 else outM0 ||| 4194304
      Float32.ofBits (((s <<< 16) ||| ((255 : UInt32) <<< 23)) ||| outM)
    else
      let outE := e - 15 + 127
      Float32.ofBits (((s <<< 16) ||| (outE <<< 23)) ||| outM0)

/-- Exact IEEE-754 binary32 (`Float32`) to half-precision (`Float16` signed short) encoding in `ColorKt`. -/
def colorExtFloat32ToFloat16 (f : Float32) : UInt32 :=
  let bits := f.toBits
  let s := bits >>> 31
  let e := (bits >>> 23) &&& 255
  let m := bits &&& 8388607
  if e == 255 then
    let outE : UInt32 := 31
    let outM : UInt32 := if m == 0 then 0 else 512
    colorExtI2S (((s <<< 15) ||| (outE <<< 10)) ||| outM)
  else
    let e' := e - 127 + 15
    if !e'.toBitVec.slt 31#32 then
      colorExtI2S (((s <<< 15) ||| ((49 : UInt32) <<< 10)) ||| 0)
    else if !(0#32).slt e'.toBitVec then
      if e'.toBitVec.slt (4294967286 : UInt32).toBitVec then
        colorExtI2S (((s <<< 15) ||| ((0 : UInt32) <<< 10)) ||| 0)
      else
        let m1 := colorExtIshr (m ||| 8388608) (1 - e')
        let m2 := if (m1 &&& 4096) == 0 then m1 else m1 + 8192
        let outM := colorExtIshr m2 13
        colorExtI2S (((s <<< 15) ||| ((0 : UInt32) <<< 10)) ||| outM)
    else
      let outE := e'
      let outM := colorExtIshr m 13
      if (m &&& 4096) == 0 then
        colorExtI2S (((s <<< 15) ||| (outE <<< 10)) ||| outM)
      else
        let tmp := ((outE <<< 10) ||| outM) + 1
        colorExtI2S (tmp ||| (s <<< 15))

/-- Pure `Color.getColorSpace-impl`. -/
def colorExtGetColorSpace (env : ColorExtEnv) (packed : UInt64) : ColorExtSpace :=
  env.spaceById (packed &&& 63).toNat

/-- Pure `Color.convert-vNxB06k` (identity when source and destination share the same color space ID). -/
def colorExtConvert (env : ColorExtEnv) (packed : UInt64) (dst : ColorExtSpace) : UInt64 :=
  let src := colorExtGetColorSpace env packed
  if src.id == dst.id then packed else env.convertColor src dst packed

/-- Pure `Color.getRed-impl`. -/
def colorExtGetRed (packed : UInt64) : Float32 :=
  if (packed &&& 63) == 0 then
    (colorExtUlongToDouble ((packed >>> 48) &&& 255)).toFloat32 / colorExt255F32
  else
    colorExtFloat16ToFloat32 ((packed >>> 48) &&& 65535).toUInt32

/-- Pure `Color.getGreen-impl`. -/
def colorExtGetGreen (packed : UInt64) : Float32 :=
  if (packed &&& 63) == 0 then
    (colorExtUlongToDouble ((packed >>> 40) &&& 255)).toFloat32 / colorExt255F32
  else
    colorExtFloat16ToFloat32 ((packed >>> 32) &&& 65535).toUInt32

/-- Pure `Color.getBlue-impl`. -/
def colorExtGetBlue (packed : UInt64) : Float32 :=
  if (packed &&& 63) == 0 then
    (colorExtUlongToDouble ((packed >>> 32) &&& 255)).toFloat32 / colorExt255F32
  else
    colorExtFloat16ToFloat32 ((packed >>> 16) &&& 65535).toUInt32

/-- Pure `Color.getAlpha-impl`. -/
def colorExtGetAlpha (packed : UInt64) : Float32 :=
  if (packed &&& 63) == 0 then
    (colorExtUlongToDouble ((packed >>> 56) &&& 255)).toFloat32 / colorExt255F32
  else
    (colorExtUlongToDouble ((packed >>> 6) &&& 1023)).toFloat32 / colorExt1023F32

/-- Pure `ColorKt.Color(Float, Float, Float, Float, ColorSpace)` sRGB path. -/
def colorExtColorSrgb (r g b a : Float32) : UInt64 :=
  let ia := float32ToI32 (colorExtClampF32 a colorExtZeroF32 colorExtOneF32 * colorExt255F32 + colorExtHalfF32)
  let ir := float32ToI32 (colorExtClampF32 r colorExtZeroF32 colorExtOneF32 * colorExt255F32 + colorExtHalfF32)
  let ig := float32ToI32 (colorExtClampF32 g colorExtZeroF32 colorExtOneF32 * colorExt255F32 + colorExtHalfF32)
  let ib := float32ToI32 (colorExtClampF32 b colorExtZeroF32 colorExtOneF32 * colorExt255F32 + colorExtHalfF32)
  let argb : UInt32 := (((ia <<< 24) ||| (ir <<< 16)) ||| (ig <<< 8)) ||| ib
  argb.toUInt64 <<< 32

/-- Pure `ColorKt.Color(Float, Float, Float, Float, ColorSpace)` non-sRGB path. -/
def colorExtColorNonSrgb (r g b a : Float32) (cs : ColorExtSpace) : UInt64 :=
  let r16 := colorExtFloat32ToFloat16 (colorExtClampF32 r cs.min0 cs.max0)
  let g16 := colorExtFloat32ToFloat16 (colorExtClampF32 g cs.min1 cs.max1)
  let b16 := colorExtFloat32ToFloat16 (colorExtClampF32 b cs.min2 cs.max2)
  let a10 := float32ToI32 (colorExtClampF32 a colorExtZeroF32 colorExtOneF32 * colorExt1023F32 + colorExtHalfF32)
  (((((r16.toUInt64 &&& 65535) <<< 48) ||| ((g16.toUInt64 &&& 65535) <<< 32)) |||
      ((b16.toUInt64 &&& 65535) <<< 16)) ||| ((a10.toUInt64 &&& 1023) <<< 6)) |||
    (cs.id.toUInt64 &&& 63)

/-- Pure `ColorKt.Color(Float, Float, Float, Float, ColorSpace)` combined spec. -/
def colorExtColor (r g b a : Float32) (cs : ColorExtSpace) : UInt64 :=
  if cs.isSrgb then colorExtColorSrgb r g b a else colorExtColorNonSrgb r g b a cs

/-- Pure `ColorKt.UncheckedColor(Float, Float, Float, Float, ColorSpace)` sRGB path. -/
def colorExtUncheckedColorSrgb (r g b a : Float32) : UInt64 :=
  let ia := float32ToI32 (a * colorExt255F32 + colorExtHalfF32)
  let ir := float32ToI32 (r * colorExt255F32 + colorExtHalfF32)
  let ig := float32ToI32 (g * colorExt255F32 + colorExtHalfF32)
  let ib := float32ToI32 (b * colorExt255F32 + colorExtHalfF32)
  let argb : UInt32 := (((ia <<< 24) ||| (ir <<< 16)) ||| (ig <<< 8)) ||| ib
  argb.toUInt64 <<< 32

/-- Pure `ColorKt.UncheckedColor(Float, Float, Float, Float, ColorSpace)` non-sRGB path. -/
def colorExtUncheckedColorNonSrgb (r g b a : Float32) (cs : ColorExtSpace) : UInt64 :=
  let r16 := colorExtFloat32ToFloat16 r
  let g16 := colorExtFloat32ToFloat16 g
  let b16 := colorExtFloat32ToFloat16 b
  let aClamped := colorExtMathMaxF32 colorExtZeroF32 (colorExtMathMinF32 a colorExtOneF32)
  let a10 := float32ToI32 (aClamped * colorExt1023F32 + colorExtHalfF32)
  (((((r16.toUInt64 &&& 65535) <<< 48) ||| ((g16.toUInt64 &&& 65535) <<< 32)) |||
      ((b16.toUInt64 &&& 65535) <<< 16)) ||| ((a10.toUInt64 &&& 1023) <<< 6)) |||
    (cs.id.toUInt64 &&& 63)

/-- Pure `ColorKt.UncheckedColor(Float, Float, Float, Float, ColorSpace)` combined spec. -/
def colorExtUncheckedColor (r g b a : Float32) (cs : ColorExtSpace) : UInt64 :=
  if cs.isSrgb then colorExtUncheckedColorSrgb r g b a else colorExtUncheckedColorNonSrgb r g b a cs

/-- Pure `ColorKt.Color(Int, Int, Int, Int)` ARGB packing. -/
def colorExtPackRgba32 (r g b a : UInt32) : UInt32 :=
  (((((a &&& 255) <<< 24) ||| ((r &&& 255) <<< 16)) ||| ((g &&& 255) <<< 8)) ||| (b &&& 255))

/-- Pure `Color.toString-impl`. -/
def colorExtToString (env : ColorExtEnv) (packed : UInt64) : String :=
  "Color(" ++ env.formatF32 (colorExtGetRed packed) ++ ", " ++
    env.formatF32 (colorExtGetGreen packed) ++ ", " ++
    env.formatF32 (colorExtGetBlue packed) ++ ", " ++
    env.formatF32 (colorExtGetAlpha packed) ++ ", " ++
    (colorExtGetColorSpace env packed).name ++ ")"

/-- Pure `Color.hashCode-impl` (`ULong.hashCode-impl`). -/
def colorExtHashCode (packed : UInt64) : UInt32 :=
  (packed ^^^ (packed >>> 32)).toUInt32

/-- Pure `ColorKt.compositeComponent`. -/
def colorExtCompositeComponent (fgC bgC fgA bgA a : Float32) : Float32 :=
  if a == colorExtZeroF32 then colorExtZeroF32
  else (fgC * fgA + bgC * bgA * (colorExtOneF32 - fgA)) / a

/-- Pure `ColorKt.compositeOver`. -/
def colorExtCompositeOver (env : ColorExtEnv) (fg bg : UInt64) : UInt64 :=
  let bgCs := colorExtGetColorSpace env bg
  let fg' := colorExtConvert env fg bgCs
  let bgA := colorExtGetAlpha bg
  let fgA := colorExtGetAlpha fg'
  let a := fgA + bgA * (colorExtOneF32 - fgA)
  let r := colorExtCompositeComponent (colorExtGetRed fg') (colorExtGetRed bg) fgA bgA a
  let g := colorExtCompositeComponent (colorExtGetGreen fg') (colorExtGetGreen bg) fgA bgA a
  let b := colorExtCompositeComponent (colorExtGetBlue fg') (colorExtGetBlue bg) fgA bgA a
  colorExtUncheckedColor r g b a bgCs

/-- Pure `ColorKt.lerp`. -/
def colorExtLerp (env : ColorExtEnv) (start stop : UInt64) (fraction : Float32) : UInt64 :=
  let oklab := colorExtOklabSpace
  let startColor := colorExtConvert env start oklab
  let endColor := colorExtConvert env stop oklab
  let startAlpha := colorExtGetAlpha startColor
  let startL := colorExtGetRed startColor
  let startA := colorExtGetGreen startColor
  let startB := colorExtGetBlue startColor
  let endAlpha := colorExtGetAlpha endColor
  let endL := colorExtGetRed endColor
  let endA := colorExtGetGreen endColor
  let endB := colorExtGetBlue endColor
  let t := colorExtClampF32 fraction colorExtZeroF32 colorExtOneF32
  let interpolated :=
    colorExtUncheckedColor
      (colorExtFloatLerp startL endL t)
      (colorExtFloatLerp startA endA t)
      (colorExtFloatLerp startB endB t)
      (colorExtFloatLerp startAlpha endAlpha t)
      oklab
  colorExtConvert env interpolated (colorExtGetColorSpace env stop)

/-- Pure `ColorKt.luminance`. -/
def colorExtLuminance (env : ColorExtEnv) (packed : UInt64) : Float32 :=
  let cs := colorExtGetColorSpace env packed
  let r := env.eotf cs.eotfId (colorExtGetRed packed).toFloat
  let g := env.eotf cs.eotfId (colorExtGetGreen packed).toFloat
  let b := env.eotf cs.eotfId (colorExtGetBlue packed).toFloat
  let raw := (colorExtLumRF64 * r + colorExtLumGF64 * g + colorExtLumBF64 * b).toFloat32
  colorExtClampF32 raw colorExtZeroF32 colorExtOneF32

/-- Pure `ColorKt.toArgb`. -/
def colorExtToArgb (env : ColorExtEnv) (packed : UInt64) : UInt32 :=
  (colorExtConvert env packed colorExtSrgbSpace >>> 32).toUInt32

/-! ### Self-Contained JVM Hooks for `Color` and `ColorKt` -/

def colorExtHooks : JvmHooks ColorExt ColorExtEnv where
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "androidx/compose/ui/graphics/colorspace/Rgb",
        "androidx/compose/ui/graphics/colorspace/ColorSpace" => true
    | _, _ => defaultIsSubtypeOf subCls supCls
  checkCast := defaultCheckCast fun cls e =>
    match cls, e with
    | "java/lang/Object", _ => some (.ext e)
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", .colorSpace cs =>
      some (.ext (.colorSpace cs))
    | "androidx/compose/ui/graphics/colorspace/Rgb", .colorSpace cs =>
      if cs.isRgb then some (.ext (.colorSpace cs)) else none
    | _, _ => none
  resolveStatic _st cls field desc :=
    match cls, field, desc with
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "INSTANCE",
        "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;" =>
      some (.ext .colorSpacesInstance)
    | "androidx/compose/ui/graphics/colorspace/ColorModel", "Companion",
        "Landroidx/compose/ui/graphics/colorspace/ColorModel$Companion;" =>
      some (.ext .colorModelCompanion)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/ui/graphics/Color" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "androidx/compose/ui/graphics/Color" [("value", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/graphics/Color$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "androidx/compose/ui/graphics/Color$Companion" [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/graphics/Color", "<init>", "(J)V", v :: .heapRef addr :: rest =>
      match v.asI64? with
      | some p =>
        let h' := st.jvmHeap.writeField addr "value" (.i64 p)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/graphics/Color", "unbox-impl", "()J", obj :: rest =>
      match colorExtReadColorValue? st.jvmHeap obj with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces",
        "getColorSpacesArray$org_jetbrains_compose_ui_ui_graphics",
        "()[Landroidx/compose/ui/graphics/colorspace/ColorSpace;",
        .ext .colorSpacesInstance :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.objArray "androidx/compose/ui/graphics/colorspace/ColorSpace"
          (colorExtSpacesArray st.heap.spaceById))
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "getSrgb",
        "()Landroidx/compose/ui/graphics/colorspace/Rgb;",
        .ext .colorSpacesInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.colorSpace colorExtSrgbSpace) :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "getOklab",
        "()Landroidx/compose/ui/graphics/colorspace/ColorSpace;",
        .ext .colorSpacesInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.colorSpace colorExtOklabSpace) :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", "isSrgb", "()Z",
        .ext (.colorSpace cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if cs.isSrgb then 1 else 0) :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", "getComponentCount", "()I",
        .ext (.colorSpace cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 cs.componentCount :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpace",
        "getId$org_jetbrains_compose_ui_ui_graphics", "()I",
        .ext (.colorSpace cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 cs.id :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", "getMinValue", "(I)F",
        idxVal :: .ext (.colorSpace cs) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (cs.getMinValue idx) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", "getMaxValue", "(I)F",
        idxVal :: .ext (.colorSpace cs) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (cs.getMaxValue idx) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", "getModel-xdoWZVw", "()J",
        .ext (.colorSpace cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 cs.model :: rest })
    | "androidx/compose/ui/graphics/colorspace/ColorSpace", "getName", "()Ljava/lang/String;",
        .ext (.colorSpace cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str cs.name :: rest })
    | "androidx/compose/ui/graphics/colorspace/Rgb",
        "getEotfFunc$org_jetbrains_compose_ui_ui_graphics",
        "()Landroidx/compose/ui/graphics/colorspace/DoubleFunction;",
        .ext (.colorSpace cs) :: rest =>
      if cs.isRgb then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.doubleFn cs.eotfId) :: rest })
      else .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorModel$Companion", "getRgb-xdoWZVw", "()J",
        .ext .colorModelCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 colorExtModelRgb :: rest })
    | "androidx/compose/ui/graphics/colorspace/Connector",
        "transformToColor-l2rxGTc$org_jetbrains_compose_ui_ui_graphics", "(J)J",
        packedVal :: .ext (.connector src dst) :: rest =>
      match packedVal.asI64? with
      | some p =>
        let out := if src.id == dst.id then p else st.heap.convertColor src dst p
        .inl (some { st with pc := st.pc + 1, stack := .i64 out :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/graphics/colorspace/DoubleFunction", "invoke", "(D)D",
        dVal :: .ext (.doubleFn fnId) :: rest =>
      match dVal.asF64? with
      | some d =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (st.heap.eotf fnId d) :: rest })
      | none => .inr none
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.fn0 fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.fn0Eval fnId :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/UnsignedKt", "ulongToDouble", "(J)D", v :: rest =>
      match v.asI64? with
      | some x =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (colorExtUlongToDouble x) :: rest })
      | none => .inr none
    | "kotlin/ULong", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some x =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (colorExtHashCode x) :: rest })
      | none => .inr none
    | "kotlin/ULong", "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if va == vb then 1 else 0) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/Float16Kt", "access$getFp32DenormalFloat$p", "()F", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 colorExtHalfF32 :: rest })
    | "androidx/compose/ui/graphics/InlineClassHelperKt",
        "throwIllegalArgumentException", "(Ljava/lang/String;)V", _msg :: _rest =>
      .inr none
    | "androidx/compose/ui/util/MathHelpersKt", "lerp", "(FFF)F", f :: b :: a :: rest =>
      match a.asF32?, b.asF32?, f.asF32? with
      | some va, some vb, some vf =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtFloatLerp va vb vf) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Math", "min", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtMathMinF32 va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "max", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtMathMaxF32 va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorModel", "equals-impl0", "(JJ)Z",
        b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if va == vb then 1 else 0) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorModel", "toString-impl",
        "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some m =>
        .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.formatColorModel m) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/colorspace/ColorSpaceKt", "connect-YBCOT_4$default",
        "(Landroidx/compose/ui/graphics/colorspace/ColorSpace;Landroidx/compose/ui/graphics/colorspace/ColorSpace;IILjava/lang/Object;)Landroidx/compose/ui/graphics/colorspace/Connector;",
        _marker :: _mask :: _intent :: .ext (.colorSpace dst) :: .ext (.colorSpace src) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.connector src dst) :: rest })
    | "androidx/compose/ui/graphics/Color", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "getColorSpace-impl",
        "(J)Landroidx/compose/ui/graphics/colorspace/ColorSpace;", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.colorSpace (colorExtGetColorSpace st.heap p)) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "convert-vNxB06k",
        "(JLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
        .ext (.colorSpace dst) :: v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (colorExtConvert st.heap p dst) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "getRed-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtGetRed p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "getGreen-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtGetGreen p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "getBlue-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtGetBlue p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "getAlpha-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (colorExtGetAlpha p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "copy-wmQWz5c", "(JFFFF)J",
        b :: g :: r :: a :: v :: rest =>
      match v.asI64?, a.asF32?, r.asF32?, g.asF32?, b.asF32? with
      | some p, some va, some vr, some vg, some vb =>
        let cs := colorExtGetColorSpace st.heap p
        .inl (some { st with pc := st.pc + 1, stack := .i64 (colorExtColor vr vg vb va cs) :: rest })
      | _, _, _, _, _ => .inr none
    | "androidx/compose/ui/graphics/Color", "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .str (colorExtToString st.heap p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (colorExtHashCode p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/Color", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: v :: rest =>
      match v.asI64? with
      | some p =>
        let eq := match colorExtReadColorValue? st.jvmHeap other with
          | some q => p == q
          | none => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "Color",
        "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
        .ext (.colorSpace cs) :: a :: b :: g :: r :: rest =>
      match r.asF32?, g.asF32?, b.asF32?, a.asF32? with
      | some vr, some vg, some vb, some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (colorExtColor vr vg vb va cs) :: rest })
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "UncheckedColor",
        "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
        .ext (.colorSpace cs) :: a :: b :: g :: r :: rest =>
      match r.asF32?, g.asF32?, b.asF32?, a.asF32? with
      | some vr, some vg, some vb, some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (colorExtUncheckedColor vr vg vb va cs) :: rest })
      | _, _, _, _ => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "Color", "(I)J", a :: rest =>
      match a.asI32? with
      | some argb =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (argb.toUInt64 <<< 32) :: rest })
      | none => .inr none
    | "androidx/compose/ui/graphics/ColorKt", "Color", "(IIII)J",
        a :: b :: g :: r :: rest =>
      match r.asI32?, g.asI32?, b.asI32?, a.asI32? with
      | some vr, some vg, some vb, some va =>
        let packed := (colorExtPackRgba32 vr vg vb va).toUInt64 <<< 32
        .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  formatConcatArgExt _ env v :=
    match v with
    | .f32 f => some (env.formatF32 f)
    | _ => none

local instance : HasDefaultIsZero colorExtHooks := ⟨rfl⟩

/-! ### Bit-Vector, IEEE-754 Comparison, and Branch Helper Lemmas -/

private theorem colorExt_and63_toNat_lt (p : UInt64) : (p &&& 63).toNat < 64 := by
  have h : (p &&& 63).toNat = p.toNat &&& 63 := rfl
  rw [h]
  exact Nat.and_lt_two_pow p.toNat (n := 6) (by decide)

private theorem colorExt_and63_toUInt32_toNat (p : UInt64) :
    ((p &&& 63).toUInt32).toNat = (p &&& 63).toNat := by
  have hlt : (p &&& 63).toNat < 64 := colorExt_and63_toNat_lt p
  change (p &&& 63).toNat % 2 ^ 32 = (p &&& 63).toNat
  omega

private theorem colorExt_and63_not_slt0 (p : UInt64) :
    ((p &&& 63).toUInt32).toBitVec.slt 0#32 = false := by
  have hnat : ((p &&& 63).toUInt32).toNat < 64 := by
    rw [colorExt_and63_toUInt32_toNat]; exact colorExt_and63_toNat_lt p
  rw [BitVec.slt_eq_decide]
  apply decide_eq_false
  have hlt2 : 2 * ((p &&& 63).toUInt32).toBitVec.toNat < 2 ^ 32 := by
    change 2 * ((p &&& 63).toUInt32).toNat < 2 ^ 32; omega
  have htoInt : ((p &&& 63).toUInt32).toBitVec.toInt = ((p &&& 63).toUInt32).toBitVec.toNat :=
    BitVec.toInt_eq_toNat_of_lt hlt2
  rw [htoInt]
  have hz : (0#32).toInt = 0 := rfl
  rw [hz]
  omega

private theorem colorExt_signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<<
          ((32 : UInt32) &&& 63).toUInt64).toBitVec =
        BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem colorExt_signExtend16_and_ffff (x : UInt32) :
    UInt32.ofBitVec ((x.toBitVec.setWidth 16).signExtend 32) &&& 65535 = x &&& 65535 := by
  apply UInt32.eq_of_toBitVec_eq
  have h1 :
      (UInt32.ofBitVec ((x.toBitVec.setWidth 16).signExtend 32) &&& 65535).toBitVec =
        (x.toBitVec.setWidth 16).signExtend 32 &&& 65535#32 := rfl
  have h2 : (x &&& 65535).toBitVec = x.toBitVec &&& 65535#32 := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 16
  · simp [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hi, hlt]
  · have hmask : (65535#32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 16 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]
      simp [hlt]
    simp only [BitVec.getElem_and, hmask, Bool.and_false]

private theorem colorExt_sext_i2l_and_u64 (x : UInt32) (m : UInt64) (hm : m.toNat < 2 ^ 32) :
    UInt64.ofBitVec (BitVec.signExtend 64 x.toBitVec) &&& m = x.toUInt64 &&& m := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 x.toBitVec) &&& m).toBitVec =
        BitVec.signExtend 64 x.toBitVec &&& m.toBitVec := rfl
  have h2 : (x.toUInt64 &&& m).toBitVec = BitVec.setWidth 64 x.toBitVec &&& m.toBitVec := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt]
  · have hmask : m.toBitVec[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        change m.toNat < 2 ^ i
        omega)
    simp only [BitVec.getElem_and, hmask, Bool.and_false]

private theorem colorExt_lcmp_eq0 (a b : UInt64) :
    ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) == 0) =
      (a == b) := by
  cases h : (a == b) <;> simp
  cases a.toBitVec.slt b.toBitVec <;> decide

private theorem colorExt_fcmpg_sge0 (a b : Float32) :
    (0#32).sle (if a < b then (4294967295 : UInt32) else if a == b then 0 else 1).toBitVec =
      !decide (a < b) := by
  by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem colorExt_fcmpl_sle0 (a b : Float32) :
    (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 =
      !decide (b < a) := by
  by_cases hlt : b < a <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem colorExt_fcmpg_eq0 (a b : Float32) :
    ((if a < b then (4294967295 : UInt32) else if a == b then 0 else 1) == 0) = (a == b) := by
  have hlt : decide (a < b) = (a.toModel.unpack.compare b.toModel.unpack == some .lt) := by
    cases hb : a.toModel.lt b.toModel with
    | true =>
      have : decide (a < b) = true := decide_eq_true (show a.lt b = true from decide_eq_true hb)
      rw [this]; exact hb.symm
    | false =>
      have : decide (a < b) = false := by
        apply decide_eq_false; intro h
        have h' : decide (a.toModel.lt b.toModel = true) = true := h
        rw [hb] at h'; contradiction
      rw [this]; exact hb.symm
  have heq : (a == b) = (a.toModel.unpack.compare b.toModel.unpack == some .eq) := rfl
  by_cases h1 : a < b
  · have hc : (a.toModel.unpack.compare b.toModel.unpack == some .lt) = true := by
      rw [← hlt, decide_eq_true h1]
    have hneq : (a == b) = false := by
      rw [heq]
      cases hcmp : a.toModel.unpack.compare b.toModel.unpack with
      | none => rw [hcmp] at hc; contradiction
      | some o => cases o <;> simp_all
    simp [h1, hneq]
  · by_cases h2 : (a == b) = true <;> simp [h1, h2]

private theorem colorExt_runRes_ifge_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (h : (0#32).sle x.toBitVec = true) :
    runJvmResFast colorExtHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f1 prog target (prog.drop target)
        ⟨target, srest, locs, jh, env⟩ := by
  rw [runJvmResFast_at_branch_cons colorExtHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem colorExt_runRes_ifge_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (h : (0#32).sle x.toBitVec = false) :
    runJvmResFast colorExtHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f1 prog (pc + 1) rest
        ⟨pc + 1, srest, locs, jh, env⟩ := by
  rw [runJvmResFast_at_branch_cons colorExtHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem colorExt_runRes_ifgt_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (h : (0#32).slt x.toBitVec = true) :
    runJvmResFast colorExtHooks (f1 + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f1 prog target (prog.drop target)
        ⟨target, srest, locs, jh, env⟩ := by
  rw [runJvmResFast_at_branch_cons colorExtHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem colorExt_runRes_ifgt_fallthrough {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (h : (0#32).slt x.toBitVec = false) :
    runJvmResFast colorExtHooks (f1 + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f1 prog (pc + 1) rest
        ⟨pc + 1, srest, locs, jh, env⟩ := by
  rw [runJvmResFast_at_branch_cons colorExtHooks (hbr := rfl)]
  simp [evalResBranchInstrCons, isBranchInstr, dispatchBranch, h]

private theorem colorExt_runRes_return_f32 {f pc : Nat} {prog rest : List JvmInstr}
    {v : Float32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hf : f ≥ 1) :
    ∃ endSt,
      runJvmResFast colorExtHooks f prog pc (.freturn :: rest)
        ⟨pc, .f32 v :: srest, locs, jh, env⟩ = some (.f32 v, endSt) := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  exact ⟨⟨pc, .f32 v :: srest, locs, jh, env⟩, rfl⟩

private theorem colorExt_runRes_return_i64 {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hf : f ≥ 1) :
    ∃ endSt,
      runJvmResFast colorExtHooks f prog pc (.lreturn :: rest)
        ⟨pc, .i64 v :: srest, locs, jh, env⟩ = some (.i64 v, endSt) := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  exact ⟨⟨pc, .i64 v :: srest, locs, jh, env⟩, rfl⟩

private theorem colorExt_step_single {f pc : Nat} {prog : List JvmInstr}
    {instr : JvmInstr} {rest : List JvmInstr} {st st' : ColorExtState}
    (hbr : isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hs : stepInstr colorExtHooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    runJvmResFast colorExtHooks (f + 1) prog pc (instr :: rest) st =
      runJvmResFast colorExtHooks f prog (pc + 1) rest st' :=
  runJvmResFast_step_of_stepInstr colorExtHooks hbr hno hs hpc


private theorem colorExt_step_nop {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.nop :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_iconst {f pc : Nat} {v : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.iconst v :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 v :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lconst {f pc : Nat} {v : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lconst v :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 v :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fconst {f pc : Nat} {bits : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fconst bits :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (Float32.ofBits bits) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_dconst {f pc : Nat} {bits : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.dconst bits :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f64 (Float.ofBits bits) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_iload {f pc idx : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.iload idx :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fload {f pc idx : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fload idx :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lload {f pc idx : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lload idx :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_aload {f pc idx : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.aload idx :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_dload {f pc idx : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.dload idx :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_istore {f pc idx : Nat} {v : ColorExtVal} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.istore idx :: rest) ⟨pc, v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fstore {f pc idx : Nat} {v : ColorExtVal} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fstore idx :: rest) ⟨pc, v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lstore {f pc idx : Nat} {v : ColorExtVal} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lstore idx :: rest) ⟨pc, v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_astore {f pc idx : Nat} {v : ColorExtVal} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.astore idx :: rest) ⟨pc, v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_dstore {f pc idx : Nat} {v : ColorExtVal} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.dstore idx :: rest) ⟨pc, v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_iadd {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.iadd :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_isub {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.isub :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a - b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_iand {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.iand :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a &&& b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_ior {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.ior :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a ||| b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_ishl {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.ishl :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a <<< (b &&& 31)) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_ishr {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.ishr :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (colorExtIshr a b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_iushr {f pc : Nat} {a b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.iushr :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a >>> (b &&& 31)) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_iinc {f pc idx : Nat} {delta : Int32} {cur : UInt32}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hv : locs idx = .i32 cur) :
    runJvmResFast colorExtHooks (f + 1) prog pc (.iinc idx delta :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, stk, setLocal locs idx (.i32 (cur + delta.toUInt32)), jh, env⟩ :=
  colorExt_step_single rfl (by simp) (by unfold stepInstr; dsimp only; rw [hv]; rfl) rfl

private theorem colorExt_step_i2s {f pc : Nat} {v : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.i2s :: rest) ⟨pc, .i32 v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (colorExtI2S v) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_l2i {f pc : Nat} {v : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.l2i :: rest) ⟨pc, .i64 v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 v.toUInt32 :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_i2l {f pc : Nat} {v : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (hno : ¬∃ r', rest = .lconst 4294967295 :: .land :: r') :
    runJvmResFast colorExtHooks (f + 1) prog pc (.i2l :: rest) ⟨pc, .i32 v :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (UInt64.ofBitVec (v.toBitVec.signExtend 64)) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp [hno]) rfl rfl

private theorem colorExt_step_land {f pc : Nat} {a b : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.land :: rest) ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 (a &&& b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lor {f pc : Nat} {a b : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lor :: rest) ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 (a ||| b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lshl {f pc : Nat} {a : UInt64} {b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lshl :: rest) ⟨pc, .i32 b :: .i64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 (a <<< (b &&& 63).toUInt64) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fadd {f pc : Nat} {a b : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fadd :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (a + b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fsub {f pc : Nat} {a b : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fsub :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (a - b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fmul {f pc : Nat} {a b : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fmul :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (a * b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fneg {f pc : Nat} {a : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fneg :: rest) ⟨pc, .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (-a) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_f2i {f pc : Nat} {a : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.f2i :: rest) ⟨pc, .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (float32ToI32 a) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fcmpg {f pc : Nat} {a b : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fcmpg :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if a < b then 4294967295 else if a == b then 0 else 1) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fcmpl {f pc : Nat} {a b : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fcmpl :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if b < a then 1 else if a == b then 0 else 4294967295) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_floatToRawIntBits {f pc : Nat} {x : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "java/lang/Float" "floatToRawIntBits" "(F)I" :: rest)
        ⟨pc, .f32 x :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i32 x.toBits :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_intBitsToFloat {f pc : Nat} {x : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "java/lang/Float" "intBitsToFloat" "(I)F" :: rest)
        ⟨pc, .i32 x :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (Float32.ofBits x) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fp32Denormal {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Float16Kt" "access$getFp32DenormalFloat$p" "()F" :: rest)
        ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 colorExtHalfF32 :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_ulongCtor {f pc : Nat} {x : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: rest)
        ⟨pc, .i64 x :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 x :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_colorCtor {f pc : Nat} {x : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "constructor-impl" "(J)J" :: rest)
        ⟨pc, .i64 x :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 x :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getMinValue {f pc : Nat} {cs : ColorExtSpace} {idx : UInt32}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMinValue" "(I)F" :: rest)
        ⟨pc, .i32 idx :: .ext (.colorSpace cs) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (cs.getMinValue idx) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getMaxValue {f pc : Nat} {cs : ColorExtSpace} {idx : UInt32}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMaxValue" "(I)F" :: rest)
        ⟨pc, .i32 idx :: .ext (.colorSpace cs) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (cs.getMaxValue idx) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getId {f pc : Nat} {cs : ColorExtSpace}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace"
          "getId$org_jetbrains_compose_ui_ui_graphics" "()I" :: rest)
        ⟨pc, .ext (.colorSpace cs) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 cs.id :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_mathMin {f pc : Nat} {a b : Float32}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "java/lang/Math" "min" "(FF)F" :: rest)
        ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtMathMinF32 a b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_mathMax {f pc : Nat} {a b : Float32}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "java/lang/Math" "max" "(FF)F" :: rest)
        ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtMathMaxF32 a b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

/-! ### Reusable Compositional Block Lemmas (Clamp, Float32↔Float16) -/

/-- Exact 26-instruction inline `fastCoerceIn(lo, hi)` sequence emitted across `ColorKt`. -/
def colorExtClampInstrs (pc base : Nat) : List JvmInstr :=
  [ .fload base, .fstore (base + 4), .fload (base + 1), .fstore (base + 5),
    .iconst 0, .istore (base + 6), .fload (base + 4), .fload (base + 5),
    .fcmpg, .ifge (pc + 12), .fload (base + 5), .goto (pc + 13), .fload (base + 4),
    .fstore (base + 4), .fload (base + 2), .fstore (base + 5),
    .iconst 0, .istore (base + 6), .fload (base + 4), .fload (base + 5),
    .fcmpl, .ifle (pc + 24), .fload (base + 5), .goto (pc + 25), .fload (base + 4),
    .nop ]

/-- Compositional continuation lemma for all 10 inline `fastCoerceIn` blocks in `ColorKt`.
Preserves all local slots `< base + 4` and pushes `colorExtClampF32 x lo hi` onto the stack. -/
private theorem colorExt_clamp_block_cont
    {prog rest : List JvmInstr} {pc base f : Nat}
    {x lo hi : Float32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} {retVal : ColorExtVal}
    (hdrop0 : prog.drop pc = colorExtClampInstrs pc base ++ rest)
    (hdrop12 : prog.drop (pc + 12) = (colorExtClampInstrs pc base).drop 12 ++ rest)
    (hdrop13 : prog.drop (pc + 13) = (colorExtClampInstrs pc base).drop 13 ++ rest)
    (hdrop24 : prog.drop (pc + 24) = (colorExtClampInstrs pc base).drop 24 ++ rest)
    (hdrop25 : prog.drop (pc + 25) = (colorExtClampInstrs pc base).drop 25 ++ rest)
    (hx : locs base = .f32 x)
    (hlo : locs (base + 1) = .f32 lo)
    (hhi : locs (base + 2) = .f32 hi)
    (hcont : ∀ (locs' : Nat → ColorExtVal),
      (∀ k, k < base + 4 → locs' k = locs k) →
      ∀ f' ≥ f, ∃ endSt,
        runJvmResFast colorExtHooks f' prog (pc + 26) rest
          ⟨pc + 26, .f32 (colorExtClampF32 x lo hi) :: srest, locs', jh, env⟩ =
          some (retVal, endSt)) :
    ∀ f' ≥ f + 26, ∃ endSt,
      runJvmResFast colorExtHooks f' prog pc (prog.drop pc)
        ⟨pc, srest, locs, jh, env⟩ = some (retVal, endSt) := by
  intro f' hf'
  obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' (show f + 26 ≤ f' from hf')
  rw [hdrop0]
  dsimp only [colorExtClampInstrs, List.cons_append, List.nil_append]
  rw [show f1 + (f + 26) = (f1 + f + 17) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fload, hx, colorExt_step_fstore, colorExt_step_fload]
  simp only [setLocal, show base + 1 ≠ base + 4 by omega, ↓reduceIte, hlo]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_fload, colorExt_step_fload]
  simp only [setLocal, show base + 4 ≠ base + 6 by omega, show base + 4 ≠ base + 5 by omega,
    show base + 5 ≠ base + 6 by omega, ↓reduceIte]
  rw [colorExt_step_fcmpg]
  let locs1 := setLocal (setLocal (setLocal locs (base + 4) (.f32 x)) (base + 5) (.f32 lo)) (base + 6) (.i32 0)
  have hlocs1_hi : locs1 (base + 2) = .f32 hi := by simp [locs1, setLocal, hhi]
  have hmid : ∀ (f2 : Nat) (y : Float32), f2 ≥ f + 13 → y = (if x < lo then lo else x) →
      ∃ endSt,
        runJvmResFast colorExtHooks f2 prog (pc + 13)
          ((colorExtClampInstrs pc base).drop 13 ++ rest)
          ⟨pc + 13, .f32 y :: srest, locs1, jh, env⟩ = some (retVal, endSt) := by
    intro f2 y hf2 hy
    obtain ⟨f3, rfl⟩ := Nat.exists_eq_add_of_le' hf2
    dsimp only [colorExtClampInstrs, List.drop, List.cons_append, List.nil_append]
    rw [show f3 + (f + 13) = (f3 + f + 5) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [colorExt_step_fstore, colorExt_step_fload]
    simp only [setLocal, show base + 2 ≠ base + 4 by omega, ↓reduceIte, hlocs1_hi]
    rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore,
      colorExt_step_fload, colorExt_step_fload]
    simp only [setLocal, show base + 4 ≠ base + 6 by omega, show base + 4 ≠ base + 5 by omega,
      show base + 5 ≠ base + 6 by omega, ↓reduceIte]
    rw [colorExt_step_fcmpl]
    let locs2 := setLocal (setLocal (setLocal locs1 (base + 4) (.f32 y)) (base + 5) (.f32 hi)) (base + 6) (.i32 0)
    have hpres : ∀ k, k < base + 4 → locs2 k = locs k := by
      intro k hk
      simp [locs2, locs1, setLocal, show k ≠ base + 6 by omega, show k ≠ base + 5 by omega,
        show k ≠ base + 4 by omega]
    by_cases hgt : hi < y
    · have hbr : (if hi < y then (1 : UInt32) else if y == hi then 0 else 4294967295).toBitVec.sle 0#32 = false := by
        rw [colorExt_fcmpl_sle0]; simp [hgt]
      rw [show f3 + f + 5 = (f3 + f + 1) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifle_fallthrough colorExtHooks hbr, colorExt_step_fload]
      simp only [setLocal, show base + 5 ≠ base + 6 by omega, ↓reduceIte]
      rw [runJvmResFast_goto colorExtHooks, hdrop25]
      dsimp only [colorExtClampInstrs, List.drop, List.cons_append, List.nil_append]
      rw [colorExt_step_nop]
      have hval : colorExtClampF32 x lo hi = hi := by simp [colorExtClampF32, ← hy, hgt]
      rw [show pc + 25 + 1 = pc + 26 by omega]
      simpa [locs2, hval] using hcont locs2 hpres (f3 + f + 1) (by omega)
    · have hbr : (if hi < y then (1 : UInt32) else if y == hi then 0 else 4294967295).toBitVec.sle 0#32 = true := by
        rw [colorExt_fcmpl_sle0]; simp [hgt]
      rw [show f3 + f + 5 = (f3 + f + 2) + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifle_branch colorExtHooks hbr, hdrop24]
      dsimp only [colorExtClampInstrs, List.drop, List.cons_append, List.nil_append]
      rw [colorExt_step_fload]
      simp only [setLocal, show base + 4 ≠ base + 6 by omega, show base + 4 ≠ base + 5 by omega, ↓reduceIte]
      rw [colorExt_step_nop]
      have hval : colorExtClampF32 x lo hi = y := by simp [colorExtClampF32, ← hy, hgt]
      rw [show pc + 24 + 1 + 1 = pc + 26 by omega]
      simpa [locs2, hval] using hcont locs2 hpres (f3 + f + 2) (by omega)
  by_cases hlt : x < lo
  · have hbr : (0#32).sle (if x < lo then (4294967295 : UInt32) else if x == lo then 0 else 1).toBitVec = false := by
      rw [colorExt_fcmpg_sge0]; simp [hlt]
    rw [show f1 + f + 17 = (f1 + f + 14) + 1 + 1 + 1 by omega]
    rw [colorExt_runRes_ifge_fallthrough hbr, colorExt_step_fload]
    simp only [setLocal, show base + 5 ≠ base + 6 by omega, ↓reduceIte]
    rw [runJvmResFast_goto colorExtHooks, hdrop13]
    exact hmid (f1 + f + 14) lo (by omega) (by simp [hlt])
  · have hbr : (0#32).sle (if x < lo then (4294967295 : UInt32) else if x == lo then 0 else 1).toBitVec = true := by
      rw [colorExt_fcmpg_sge0]; simp [hlt]
    rw [show f1 + f + 17 = (f1 + f + 15) + 1 + 1 by omega]
    rw [colorExt_runRes_ifge_branch hbr, hdrop12]
    dsimp only [colorExtClampInstrs, List.drop, List.cons_append, List.nil_append]
    rw [colorExt_step_fload]
    simp only [setLocal, show base + 4 ≠ base + 6 by omega, show base + 4 ≠ base + 5 by omega, ↓reduceIte]
    exact hmid (f1 + f + 15) x (by omega) (by simp [hlt])

/-- Exact 104-instruction inline `Float32 -> Float16` conversion block shared by all 6 channels
in `ColorKt_Color_prog` and `ColorKt_UncheckedColor_prog`. -/
def colorExtF32ToF16Instrs (pc b : Nat) : List JvmInstr :=
  [ .invokestatic "java/lang/Float" "floatToRawIntBits" "(F)I",
    .istore b, .iload b, .iconst 31, .iushr, .istore (b + 1),
    .iload b, .iconst 23, .iushr, .iconst 255, .iand, .istore (b + 2),
    .iload b, .iconst 8388607, .iand, .istore (b + 3),
    .iconst 0, .istore (b + 4), .iconst 0, .istore (b + 5),
    .iload (b + 2), .iconst 255, .if_icmpne (pc + 32),
    .iconst 31, .istore (b + 4), .iload (b + 3), .ifeq (pc + 29),
    .iconst 512, .goto (pc + 30), .iconst 0, .istore (b + 5), .goto (pc + 94),
    .iload (b + 2), .iconst 127, .isub, .iconst 15, .iadd, .istore (b + 2),
    .iload (b + 2), .iconst 31, .if_icmplt (pc + 44),
    .iconst 49, .istore (b + 4), .goto (pc + 94),
    .iload (b + 2), .ifgt (pc + 70),
    .iload (b + 2), .iconst 4294967286, .if_icmplt (pc + 94),
    .iload (b + 3), .iconst 8388608, .ior, .iconst 1, .iload (b + 2), .isub, .ishr, .istore (b + 3),
    .iload (b + 3), .iconst 4096, .iand, .ifeq (pc + 65),
    .iload (b + 3), .iconst 8192, .iadd, .istore (b + 3),
    .iload (b + 3), .iconst 13, .ishr, .istore (b + 5), .goto (pc + 94),
    .iload (b + 2), .istore (b + 4), .iload (b + 3), .iconst 13, .ishr, .istore (b + 5),
    .iload (b + 3), .iconst 4096, .iand, .ifeq (pc + 94),
    .iload (b + 4), .iconst 10, .ishl, .iload (b + 5), .ior, .istore (b + 6),
    .iinc (b + 6) 1, .iload (b + 6), .iload (b + 1), .iconst 15, .ishl, .ior, .i2s, .goto (pc + 104),
    .iload (b + 1), .iconst 15, .ishl, .iload (b + 4), .iconst 10, .ishl, .ior, .iload (b + 5), .ior, .i2s ]

/-- Compositional continuation lemma for all 6 inline `Float32 -> Float16` blocks.
Preserves all local slots `< b` and pushes `colorExtFloat32ToFloat16 x` onto the stack. -/
private theorem colorExt_float32ToFloat16_cont
    {prog rest : List JvmInstr} {pc b f : Nat}
    {x : Float32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} {retVal : ColorExtVal}
    (hdrop0 : prog.drop pc = colorExtF32ToF16Instrs pc b ++ rest)
    (hdrop29 : prog.drop (pc + 29) = (colorExtF32ToF16Instrs pc b).drop 29 ++ rest)
    (hdrop30 : prog.drop (pc + 30) = (colorExtF32ToF16Instrs pc b).drop 30 ++ rest)
    (hdrop32 : prog.drop (pc + 32) = (colorExtF32ToF16Instrs pc b).drop 32 ++ rest)
    (hdrop44 : prog.drop (pc + 44) = (colorExtF32ToF16Instrs pc b).drop 44 ++ rest)
    (hdrop65 : prog.drop (pc + 65) = (colorExtF32ToF16Instrs pc b).drop 65 ++ rest)
    (hdrop70 : prog.drop (pc + 70) = (colorExtF32ToF16Instrs pc b).drop 70 ++ rest)
    (hdrop94 : prog.drop (pc + 94) = (colorExtF32ToF16Instrs pc b).drop 94 ++ rest)
    (hdrop104 : prog.drop (pc + 104) = rest)
    (hcont : ∀ (locs' : Nat → ColorExtVal),
      (∀ k, k < b → locs' k = locs k) →
      ∀ f' ≥ f, ∃ endSt,
        runJvmResFast colorExtHooks f' prog (pc + 104) rest
          ⟨pc + 104, .i32 (colorExtFloat32ToFloat16 x) :: srest, locs', jh, env⟩ =
          some (retVal, endSt)) :
    ∀ f' ≥ f + 80, ∃ endSt,
      runJvmResFast colorExtHooks f' prog pc (prog.drop pc)
        ⟨pc, .f32 x :: srest, locs, jh, env⟩ = some (retVal, endSt) := by
  intro f' hf'
  obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' (show f + 80 ≤ f' from hf')
  rw [hdrop0]
  dsimp only [colorExtF32ToF16Instrs, List.cons_append, List.nil_append]
  let bits := x.toBits
  let s := bits >>> 31
  let e := (bits >>> 23) &&& 255
  let m := bits &&& 8388607
  let locs0 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs b (.i32 bits))
      (b + 1) (.i32 s)) (b + 2) (.i32 e)) (b + 3) (.i32 m)) (b + 4) (.i32 0)) (b + 5) (.i32 0)
  have hsh31 : (31 : UInt32) &&& 31 = 31 := rfl
  have hsh23 : (23 : UInt32) &&& 31 = 23 := rfl
  have hsh15 : (15 : UInt32) &&& 31 = 15 := rfl
  have hsh10 : (10 : UInt32) &&& 31 = 10 := rfl
  rw [show f1 + (f + 80) = (f1 + f + 58) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_floatToRawIntBits, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iushr, hsh31, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show b ≠ b + 1 by omega, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iushr, hsh23, colorExt_step_iconst, colorExt_step_iand,
    colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show b ≠ b + 2 by omega, show b ≠ b + 1 by omega, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand, colorExt_step_istore,
    colorExt_step_iconst, colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_iload]
  simp only [setLocal, show b + 2 ≠ b + 5 by omega, show b + 2 ≠ b + 4 by omega,
    show b + 2 ≠ b + 3 by omega, ↓reduceIte]
  rw [colorExt_step_iconst]
  have hpack : ∀ (fEnd : Nat) (locsP : Nat → ColorExtVal) (outE outM : UInt32),
      fEnd ≥ f + 10 →
      (∀ k, k < b → locsP k = locs k) →
      locsP (b + 1) = .i32 s →
      locsP (b + 4) = .i32 outE →
      locsP (b + 5) = .i32 outM →
      colorExtI2S (((s <<< 15) ||| (outE <<< 10)) ||| outM) = colorExtFloat32ToFloat16 x →
      ∃ endSt,
        runJvmResFast colorExtHooks fEnd prog (pc + 94) (prog.drop (pc + 94))
          ⟨pc + 94, srest, locsP, jh, env⟩ = some (retVal, endSt) := by
    intro fEnd locsP outE outM hfEnd hpres hsP heP hmP hres
    obtain ⟨fRem, rfl⟩ := Nat.exists_eq_add_of_le' hfEnd
    rw [hdrop94]
    dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
    rw [show fRem + (f + 10) = (fRem + f) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, hsP, colorExt_step_iconst, colorExt_step_ishl, hsh15,
      colorExt_step_iload, heP, colorExt_step_iconst, colorExt_step_ishl, hsh10, colorExt_step_ior,
      colorExt_step_iload, hmP, colorExt_step_ior, colorExt_step_i2s, hres]
    exact hcont locsP hpres (fRem + f) (by omega)
  have hpres0 : ∀ k, k < b → locs0 k = locs k := by
    intro k hk; simp [locs0, setLocal, show k ≠ b + 5 by omega, show k ≠ b + 4 by omega,
      show k ≠ b + 3 by omega, show k ≠ b + 2 by omega, show k ≠ b + 1 by omega, show k ≠ b by omega]
  have hs0 : locs0 (b + 1) = .i32 s := by simp [locs0, setLocal]
  have hm0 : locs0 (b + 3) = .i32 m := by simp [locs0, setLocal]
  have houtE0 : locs0 (b + 4) = .i32 0 := by simp [locs0, setLocal]
  have houtM0 : locs0 (b + 5) = .i32 0 := by simp [locs0, setLocal]
  by_cases he255 : e = 255
  · rw [show f1 + f + 58 = (f1 + f + 54) + 1 + 1 + 1 + 1 by omega]
    rw [runJvmResFast_if_icmpne_fallthrough colorExtHooks he255,
      colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
    simp only [setLocal, show b + 3 ≠ b + 4 by omega, show b + 3 ≠ b + 5 by omega, ↓reduceIte]
    let locsA := setLocal locs0 (b + 4) (.i32 31)
    by_cases hmZero : m = 0
    · rw [show f1 + f + 54 = (f1 + f + 50) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_branch colorExtHooks hmZero, hdrop29]
      dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
      rw [colorExt_step_iconst, colorExt_step_istore, runJvmResFast_goto colorExtHooks]
      apply hpack (f1 + f + 50) (setLocal locsA (b + 5) (.i32 0)) 31 0 (by omega)
      · intro k hk; simp [locsA, setLocal, show k ≠ b + 5 by omega, show k ≠ b + 4 by omega, hpres0 k hk]
      · simp [locsA, setLocal, hs0]
      · simp [locsA, setLocal]
      · simp [setLocal]
      · simp [colorExtFloat32ToFloat16, bits, s, e, m, he255, hmZero]
    · have hmNe : (m == 0) = false := beq_false_of_ne hmZero
      rw [show f1 + f + 54 = (f1 + f + 49) + 1 + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hmNe,
        colorExt_step_iconst, runJvmResFast_goto colorExtHooks, hdrop30]
      dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
      rw [colorExt_step_istore, runJvmResFast_goto colorExtHooks]
      apply hpack (f1 + f + 49) (setLocal locsA (b + 5) (.i32 512)) 31 512 (by omega)
      · intro k hk; simp [locsA, setLocal, show k ≠ b + 5 by omega, show k ≠ b + 4 by omega, hpres0 k hk]
      · simp [locsA, setLocal, hs0]
      · simp [locsA, setLocal]
      · simp [setLocal]
      · simp [colorExtFloat32ToFloat16, bits, s, e, m, he255, hmNe]
  · have heNe255 : (e == 255) = false := beq_false_of_ne he255
    rw [show f1 + f + 58 = (f1 + f + 49) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [runJvmResFast_if_icmpne_branch colorExtHooks he255, hdrop32]
    dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
    rw [colorExt_step_iload]
    simp only [setLocal, show b + 2 ≠ b + 5 by omega, show b + 2 ≠ b + 4 by omega,
      show b + 2 ≠ b + 3 by omega, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_isub,
      colorExt_step_iconst, colorExt_step_iadd, colorExt_step_istore, colorExt_step_iload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst]
    let e' : UInt32 := e - 127 + 15
    let locs1 := setLocal locs0 (b + 2) (.i32 e')
    have hpres1 : ∀ k, k < b → locs1 k = locs k := by
      intro k hk; simp [locs1, setLocal, show k ≠ b + 2 by omega, hpres0 k hk]
    have hs1 : locs1 (b + 1) = .i32 s := by simp [locs1, setLocal, hs0]
    have houtE1 : locs1 (b + 4) = .i32 0 := by simp [locs1, setLocal, houtE0]
    have houtM1 : locs1 (b + 5) = .i32 0 := by simp [locs1, setLocal, houtM0]
    cases hlt31 : e'.toBitVec.slt (31 : UInt32).toBitVec
    · rw [show f1 + f + 49 = (f1 + f + 45) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_if_icmplt_fallthrough colorExtHooks hlt31,
        colorExt_step_iconst, colorExt_step_istore, runJvmResFast_goto colorExtHooks]
      apply hpack (f1 + f + 45) (setLocal locs1 (b + 4) (.i32 49)) 49 0 (by omega)
      · intro k hk; simp [setLocal, show k ≠ b + 4 by omega, hpres1 k hk]
      · simp [setLocal, hs1]
      · simp [setLocal]
      · simp [setLocal, houtM1]
      · unfold colorExtFloat32ToFloat16
        dsimp only
        rw [show (x.toBits >>> 23 &&& 255 == 255) = false from heNe255]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt 31#32 = false from hlt31]
        rfl
    · rw [show f1 + f + 49 = (f1 + f + 47) + 1 + 1 by omega]
      rw [runJvmResFast_if_icmplt_branch colorExtHooks hlt31, hdrop44]
      dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
      rw [colorExt_step_iload]
      simp only [setLocal, ↓reduceIte]
      have hlt31' : e'.toBitVec.slt 31#32 = true := hlt31
      cases hgt0 : (0#32).slt e'.toBitVec
      · rw [show f1 + f + 47 = (f1 + f + 44) + 1 + 1 + 1 by omega]
        rw [colorExt_runRes_ifgt_fallthrough hgt0, colorExt_step_iload]
        simp only [setLocal, ↓reduceIte]
        rw [colorExt_step_iconst]
        cases hltm10 : e'.toBitVec.slt (4294967286 : UInt32).toBitVec
        · rw [show f1 + f + 44 = (f1 + f + 32) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
          rw [runJvmResFast_if_icmplt_fallthrough colorExtHooks hltm10, colorExt_step_iload]
          simp only [setLocal, show b + 3 ≠ b + 2 by omega, show b + 3 ≠ b + 5 by omega,
            show b + 3 ≠ b + 4 by omega, ↓reduceIte]
          rw [colorExt_step_iconst, colorExt_step_ior, colorExt_step_iconst, colorExt_step_iload]
          simp only [setLocal, ↓reduceIte]
          rw [colorExt_step_isub, colorExt_step_ishr, colorExt_step_istore, colorExt_step_iload]
          simp only [setLocal, ↓reduceIte]
          rw [colorExt_step_iconst, colorExt_step_iand]
          let m1 := colorExtIshr (m ||| 8388608) (1 - e')
          let locs2 := setLocal locs1 (b + 3) (.i32 m1)
          have hsubEnd : ∀ (fSub : Nat) (m2 : UInt32),
              fSub ≥ f + 15 →
              m2 = (if (m1 &&& 4096) == 0 then m1 else m1 + 8192) →
              ∃ endSt,
                runJvmResFast colorExtHooks fSub prog (pc + 65) (prog.drop (pc + 65))
                  ⟨pc + 65, srest, setLocal locs1 (b + 3) (.i32 m2), jh, env⟩ =
                  some (retVal, endSt) := by
            intro fSub m2 hfSub hm2
            obtain ⟨fSubR, rfl⟩ := Nat.exists_eq_add_of_le' hfSub
            rw [hdrop65]
            dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
            rw [show fSubR + (f + 15) = (fSubR + f + 10) + 1 + 1 + 1 + 1 + 1 by omega]
            rw [colorExt_step_iload]
            simp only [setLocal, ↓reduceIte]
            rw [colorExt_step_iconst, colorExt_step_ishr, colorExt_step_istore,
              runJvmResFast_goto colorExtHooks]
            apply hpack (fSubR + f + 10)
              (setLocal (setLocal locs1 (b + 3) (.i32 m2)) (b + 5) (.i32 (colorExtIshr m2 13)))
              0 (colorExtIshr m2 13) (by omega)
            · intro k hk; simp [setLocal, show k ≠ b + 5 by omega, show k ≠ b + 3 by omega, hpres1 k hk]
            · simp [setLocal, hs1]
            · simp [setLocal, houtE1]
            · simp [setLocal]
            · unfold colorExtFloat32ToFloat16
              dsimp only
              rw [show (x.toBits >>> 23 &&& 255 == 255) = false from heNe255]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt 31#32 = true from hlt31']
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [show (0#32).slt ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec = false from hgt0]
              simp only [Bool.not_false, ↓reduceIte]
              rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt (4294967286 : UInt32).toBitVec = false from hltm10]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← hm2]
          by_cases hround : m1 &&& 4096 = 0
          · rw [show f1 + f + 32 = (f1 + f + 31) + 1 by omega,
              runJvmResFast_ifeq_branch colorExtHooks hround]
            exact hsubEnd (f1 + f + 31) m1 (by omega) (by simp [hround])
          · have hroundNe : ((m1 &&& 4096) == 0) = false := beq_false_of_ne hround
            rw [show f1 + f + 32 = (f1 + f + 27) + 1 + 1 + 1 + 1 + 1 by omega]
            rw [runJvmResFast_ifeq_fallthrough colorExtHooks hroundNe, colorExt_step_iload]
            simp only [setLocal, ↓reduceIte]
            rw [colorExt_step_iconst, colorExt_step_iadd, colorExt_step_istore]
            have hlocsEq : setLocal locs2 (b + 3) (.i32 (m1 + 8192)) =
                setLocal locs1 (b + 3) (.i32 (m1 + 8192)) := by
              funext k; simp only [locs2, setLocal]; split <;> rfl
            have hpc65 : pc + 44 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = pc + 65 := by omega
            rw [hlocsEq, hpc65]
            change ∃ endSt, runJvmResFast colorExtHooks (f1 + f + 27) prog (pc + 65)
                ((colorExtF32ToF16Instrs pc b).drop 65 ++ rest)
                ⟨pc + 65, srest, setLocal locs1 (b + 3) (.i32 (m1 + 8192)), jh, env⟩ =
                some (retVal, endSt)
            rw [← hdrop65]
            exact hsubEnd (f1 + f + 27) (m1 + 8192) (by omega) (by simp [hroundNe])
        · rw [show f1 + f + 44 = (f1 + f + 43) + 1 by omega,
            runJvmResFast_if_icmplt_branch colorExtHooks hltm10]
          apply hpack (f1 + f + 43) locs1 0 0 (by omega) hpres1 hs1 houtE1 houtM1
          unfold colorExtFloat32ToFloat16
          dsimp only
          rw [show (x.toBits >>> 23 &&& 255 == 255) = false from heNe255]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt 31#32 = true from hlt31']
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [show (0#32).slt ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec = false from hgt0]
          simp only [Bool.not_false, ↓reduceIte]
          rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt (4294967286 : UInt32).toBitVec = true from hltm10]
          rfl
      · rw [show f1 + f + 47 = (f1 + f + 37) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        rw [colorExt_runRes_ifgt_branch hgt0, hdrop70]
        dsimp only [colorExtF32ToF16Instrs, List.drop, List.cons_append, List.nil_append]
        rw [colorExt_step_iload]
        simp only [setLocal, ↓reduceIte]
        rw [colorExt_step_istore, colorExt_step_iload]
        simp only [setLocal, show b + 3 ≠ b + 4 by omega, show b + 3 ≠ b + 2 by omega,
          show b + 3 ≠ b + 5 by omega, ↓reduceIte]
        rw [colorExt_step_iconst, colorExt_step_ishr, colorExt_step_istore, colorExt_step_iload]
        simp only [setLocal, show b + 3 ≠ b + 5 by omega, show b + 3 ≠ b + 4 by omega,
          show b + 3 ≠ b + 2 by omega, ↓reduceIte]
        rw [colorExt_step_iconst, colorExt_step_iand]
        let outM := colorExtIshr m 13
        let locs2 := setLocal (setLocal locs1 (b + 4) (.i32 e')) (b + 5) (.i32 outM)
        by_cases hround : m &&& 4096 = 0
        · rw [show f1 + f + 37 = (f1 + f + 36) + 1 by omega,
            runJvmResFast_ifeq_branch colorExtHooks hround]
          apply hpack (f1 + f + 36) locs2 e' outM (by omega)
          · intro k hk; simp [locs2, setLocal, show k ≠ b + 5 by omega, show k ≠ b + 4 by omega, hpres1 k hk]
          · simp [locs2, setLocal, hs1]
          · simp [locs2, setLocal]
          · simp [locs2, setLocal]
          · unfold colorExtFloat32ToFloat16
            dsimp only
            rw [show (x.toBits >>> 23 &&& 255 == 255) = false from heNe255]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt 31#32 = true from hlt31']
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show (0#32).slt ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec = true from hgt0]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show (x.toBits &&& 8388607 &&& 4096 == 0) = true from beq_iff_eq.mpr hround]
            rfl
        · have hroundNe : ((m &&& 4096) == 0) = false := beq_false_of_ne hround
          rw [show f1 + f + 37 = (f1 + f + 22) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
          rw [runJvmResFast_ifeq_fallthrough colorExtHooks hroundNe, colorExt_step_iload]
          simp only [setLocal, show b + 4 ≠ b + 5 by omega, ↓reduceIte]
          rw [colorExt_step_iconst, colorExt_step_ishl, hsh10, colorExt_step_iload]
          simp only [setLocal, ↓reduceIte]
          rw [colorExt_step_ior, colorExt_step_istore,
            colorExt_step_iinc (cur := (e' <<< 10) ||| outM) (by simp only [setLocal, ↓reduceIte]; rfl),
            colorExt_step_iload]
          simp only [setLocal, ↓reduceIte]
          rw [colorExt_step_iload]
          simp only [setLocal, show b + 1 ≠ b + 6 by omega, show b + 1 ≠ b + 5 by omega,
            show b + 1 ≠ b + 4 by omega, show b + 1 ≠ b + 2 by omega, show b + 1 ≠ b + 3 by omega, ↓reduceIte]
          rw [colorExt_step_iconst, colorExt_step_ishl, hsh15, colorExt_step_ior, colorExt_step_i2s,
            runJvmResFast_goto colorExtHooks, hdrop104]
          have hdelta1 : (1 : Int32).toUInt32 = (1 : UInt32) := rfl
          rw [hdelta1]
          have hval : colorExtI2S ((((e' <<< 10) ||| outM) + (1 : UInt32)) ||| (s <<< 15)) =
              colorExtFloat32ToFloat16 x := by
            unfold colorExtFloat32ToFloat16
            dsimp only
            rw [show (x.toBits >>> 23 &&& 255 == 255) = false from heNe255]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec.slt 31#32 = true from hlt31']
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show (0#32).slt ((x.toBits >>> 23 &&& 255) - 127 + 15).toBitVec = true from hgt0]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show (x.toBits &&& 8388607 &&& 4096 == 0) = false from hroundNe]
            rfl
          rw [hval]
          apply hcont _ (by
            intro k hk
            simp [setLocal, show k ≠ b + 6 by omega, show k ≠ b + 5 by omega,
              show k ≠ b + 4 by omega, show k ≠ b + 3 by omega, show k ≠ b + 2 by omega,
              show k ≠ b + 1 by omega, show k ≠ b by omega])
          omega

/-- Shared tail lemma for `Float16 -> Float32` decoding at `pc = 27..118` in
`Color_getRed_impl_prog`, `Color_getGreen_impl_prog`, and `Color_getBlue_impl_prog`. -/
private theorem colorExt_float16ToFloat32_tail
    {prog : List JvmInstr} {raw : UInt64} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (htail : prog.drop 27 = Color_getRed_impl_prog.drop 27)
    (h76 : prog.drop 76 = Color_getRed_impl_prog.drop 76)
    (h79 : prog.drop 79 = Color_getRed_impl_prog.drop 79)
    (h95 : prog.drop 95 = Color_getRed_impl_prog.drop 95)
    (h101 : prog.drop 101 = Color_getRed_impl_prog.drop 101)
    (h118 : prog.drop 118 = [.freturn]) :
    ∀ f ≥ 100, ∃ endSt,
      runJvmResFast colorExtHooks f prog 27 (prog.drop 27)
        ⟨27, [.i64 raw], locs, jh, env⟩ =
        some (.f32 (colorExtFloat16ToFloat32 raw.toUInt32), endSt) := by
  intro f hf
  obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [htail]
  dsimp only [Color_getRed_impl_prog, List.drop]
  let b0 := colorExtI2S raw.toUInt32
  let b := b0 &&& 65535
  have hbEq : b = raw.toUInt32 &&& 65535 := colorExt_signExtend16_and_ffff raw.toUInt32
  let s := b &&& 32768
  let e := (b >>> 10) &&& 31
  let m := b &&& 1023
  have hsh10 : (10 : UInt32) &&& 31 = 10 := rfl
  have hsh13 : (13 : UInt32) &&& 31 = 13 := rfl
  have hsh16 : (16 : UInt32) &&& 31 = 16 := rfl
  have hsh23 : (23 : UInt32) &&& 31 = 23 := rfl
  rw [show f1 + 100 = (f1 + 71) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_l2i, colorExt_step_i2s, colorExt_step_istore, colorExt_step_nop,
    colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show (2 : Nat) ≠ 3 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iushr, hsh10, colorExt_step_iconst, colorExt_step_iand,
    colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand, colorExt_step_istore,
    colorExt_step_iconst, colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_iload]
  simp only [setLocal, show (6 : Nat) ≠ 9 by decide, show (6 : Nat) ≠ 8 by decide,
    show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
  let locs0 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      locs 2 (.i32 b0)) 3 (.i32 0)) 4 (.i32 b)) 5 (.i32 s)) 6 (.i32 e)) 7 (.i32 m))
      8 (.i32 0)) 9 (.i32 0)
  have h101pack : ∀ (fEnd : Nat) (locsP : Nat → ColorExtVal) (outE outM : UInt32),
      fEnd ≥ 20 →
      locsP 5 = .i32 s →
      locsP 8 = .i32 outE →
      locsP 9 = .i32 outM →
      Float32.ofBits (((s <<< 16) ||| (outE <<< 23)) ||| outM) =
        colorExtFloat16ToFloat32 raw.toUInt32 →
      ∃ endSt,
        runJvmResFast colorExtHooks fEnd prog 101 (prog.drop 101)
          ⟨101, [], locsP, jh, env⟩ =
          some (.f32 (colorExtFloat16ToFloat32 raw.toUInt32), endSt) := by
    intro fEnd locsP outE outM hfEnd hsP heP hmP hres
    obtain ⟨fRem, rfl⟩ := Nat.exists_eq_add_of_le' hfEnd
    rw [h101]
    dsimp only [Color_getRed_impl_prog, List.drop]
    rw [show fRem + 20 = (fRem + 3) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, hsP, colorExt_step_iconst, colorExt_step_ishl, hsh16,
      colorExt_step_iload, heP, colorExt_step_iconst, colorExt_step_ishl, hsh23, colorExt_step_ior,
      colorExt_step_iload, hmP, colorExt_step_ior, colorExt_step_istore, colorExt_step_iload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
    simp only [setLocal, show (10 : Nat) ≠ 11 by decide, ↓reduceIte]
    rw [colorExt_step_intBitsToFloat, colorExt_step_nop, hres]
    exact colorExt_runRes_return_f32 (by omega)
  by_cases he0 : e = 0
  · rw [show f1 + 71 = (f1 + 69) + 1 + 1 by omega]
    rw [runJvmResFast_ifne_fallthrough colorExtHooks he0, colorExt_step_iload]
    simp only [setLocal, show (7 : Nat) ≠ 9 by decide, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
    by_cases hm0 : m = 0
    · rw [show f1 + 69 = (f1 + 68) + 1 by omega,
        runJvmResFast_ifeq_branch colorExtHooks hm0]
      apply h101pack (f1 + 68) locs0 0 0 (by omega)
      · simp [locs0, setLocal]
      · simp [locs0, setLocal]
      · simp [locs0, setLocal]
      · simp [colorExtFloat16ToFloat32, ← hbEq, s, e, m, he0, hm0]
    · have hmNe : (m == 0) = false := beq_false_of_ne hm0
      rw [show f1 + 69 = (f1 + 54) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hmNe, colorExt_step_iconst, colorExt_step_iload]
      simp only [setLocal, show (7 : Nat) ≠ 9 by decide, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
      rw [colorExt_step_iadd, colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore,
        colorExt_step_iload]
      simp only [setLocal, show (10 : Nat) ≠ 11 by decide, ↓reduceIte]
      rw [colorExt_step_intBitsToFloat, colorExt_step_fstore, colorExt_step_fload]
      simp only [setLocal, ↓reduceIte]
      rw [colorExt_step_fp32Denormal, colorExt_step_fsub, colorExt_step_fstore, colorExt_step_iload]
      simp only [setLocal, show (5 : Nat) ≠ 12 by decide, show (5 : Nat) ≠ 11 by decide,
        show (5 : Nat) ≠ 10 by decide, show (5 : Nat) ≠ 9 by decide, show (5 : Nat) ≠ 8 by decide,
        show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 6 by decide, ↓reduceIte]
      let fSub := Float32.ofBits (1056964608 + m) - colorExtHalfF32
      by_cases hs0 : s = 0
      · rw [show f1 + 54 = (f1 + 51) + 1 + 1 + 1 by omega]
        rw [runJvmResFast_ifne_fallthrough colorExtHooks hs0, colorExt_step_fload]
        simp only [setLocal, ↓reduceIte]
        rw [runJvmResFast_goto colorExtHooks, h118]
        have hres : Float32.ofBits (1056964608 + m) - colorExtHalfF32 = colorExtFloat16ToFloat32 raw.toUInt32 := by
          simp [colorExtFloat16ToFloat32, ← hbEq, s, e, m, he0, hmNe, hs0]
        rw [hres]
        exact colorExt_runRes_return_f32 (by omega)
      · have hsNe : (s == 0) = false := beq_false_of_ne hs0
        rw [show f1 + 54 = (f1 + 50) + 1 + 1 + 1 + 1 by omega]
        rw [runJvmResFast_ifne_branch colorExtHooks hsNe, h76]
        dsimp only [Color_getRed_impl_prog, List.drop]
        rw [colorExt_step_fload]
        simp only [setLocal, ↓reduceIte]
        rw [colorExt_step_fneg, runJvmResFast_goto colorExtHooks, h118]
        have hres : -(Float32.ofBits (1056964608 + m) - colorExtHalfF32) = colorExtFloat16ToFloat32 raw.toUInt32 := by
          simp [colorExtFloat16ToFloat32, ← hbEq, s, e, m, he0, hmNe, hsNe]
        rw [hres]
        exact colorExt_runRes_return_f32 (by omega)
  · have heNe : (e == 0) = false := beq_false_of_ne he0
    rw [show f1 + 71 = (f1 + 64) + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [runJvmResFast_ifne_branch colorExtHooks heNe, h79]
    dsimp only [Color_getRed_impl_prog, List.drop]
    rw [colorExt_step_iload]
    simp only [setLocal, show (7 : Nat) ≠ 9 by decide, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_ishl, hsh13, colorExt_step_istore, colorExt_step_iload]
    simp only [setLocal, show (6 : Nat) ≠ 9 by decide, show (6 : Nat) ≠ 8 by decide,
      show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
    rw [colorExt_step_iconst]
    let outM0 := m <<< 13
    let locs1 := setLocal locs0 9 (.i32 outM0)
    by_cases he31 : e = 31
    · rw [show f1 + 64 = (f1 + 60) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_if_icmpne_fallthrough colorExtHooks he31,
        colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
      simp only [setLocal, show (9 : Nat) ≠ 8 by decide, ↓reduceIte]
      let locs2 := setLocal locs1 8 (.i32 255)
      by_cases hm0 : outM0 = 0
      · rw [show f1 + 60 = (f1 + 59) + 1 by omega,
          runJvmResFast_ifeq_branch colorExtHooks hm0]
        apply h101pack (f1 + 59) locs2 255 outM0 (by omega)
        · simp [locs2, locs1, locs0, setLocal]
        · simp [locs2, setLocal]
        · simp [locs2, locs1, setLocal]
        · simp [colorExtFloat16ToFloat32, ← hbEq, s, e, m, he31, outM0, hm0]
      · have hmNe : (outM0 == 0) = false := beq_false_of_ne hm0
        rw [show f1 + 60 = (f1 + 54) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        rw [runJvmResFast_ifeq_fallthrough colorExtHooks hmNe, colorExt_step_iload]
        simp only [setLocal, show (9 : Nat) ≠ 8 by decide, ↓reduceIte]
        rw [colorExt_step_iconst, colorExt_step_ior, colorExt_step_istore,
          runJvmResFast_goto colorExtHooks]
        apply h101pack (f1 + 54) (setLocal locs2 9 (.i32 (outM0 ||| 4194304))) 255 (outM0 ||| 4194304) (by omega)
        · simp [locs2, locs1, locs0, setLocal]
        · simp [locs2, setLocal]
        · simp [setLocal]
        · simp [colorExtFloat16ToFloat32, ← hbEq, s, e, m, he31, outM0, hmNe]
    · have heNe31 : (e == 31) = false := beq_false_of_ne he31
      rw [show f1 + 64 = (f1 + 57) + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_if_icmpne_branch colorExtHooks he31, h95]
      dsimp only [Color_getRed_impl_prog, List.drop]
      rw [colorExt_step_iload]
      simp only [setLocal, show (6 : Nat) ≠ 9 by decide, show (6 : Nat) ≠ 8 by decide,
        show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
      rw [colorExt_step_iconst, colorExt_step_isub, colorExt_step_iconst, colorExt_step_iadd,
        colorExt_step_istore]
      have hpc101 : 95 + 1 + 1 + 1 + 1 + 1 + 1 = 101 := rfl
      rw [hpc101]
      change ∃ endSt, runJvmResFast colorExtHooks (f1 + 57) prog 101 (Color_getRed_impl_prog.drop 101)
          ⟨101, [], setLocal locs1 8 (.i32 (e - 15 + 127)), jh, env⟩ =
          some (.f32 (colorExtFloat16ToFloat32 raw.toUInt32), endSt)
      rw [← h101]
      apply h101pack (f1 + 57) (setLocal locs1 8 (.i32 (e - 15 + 127))) (e - 15 + 127) outM0 (by omega)
      · simp [locs1, locs0, setLocal]
      · simp [setLocal]
      · simp [locs1, setLocal]
      · simp [colorExtFloat16ToFloat32, ← hbEq, s, e, m, heNe, heNe31, outM0]

private theorem colorExt_runJvmRes_exists_of_fast_exists
    (fuel : Nat) (prog : List JvmInstr) (st : ColorExtState) (v : ColorExtVal)
    (hpc : st.pc = 0)
    (h : ∃ endSt, runJvmResFast colorExtHooks fuel prog 0 prog st = some (v, endSt)) :
    ∃ endSt, Jvm.runJvmRes colorExtHooks fuel prog st = some (v, endSt) := by
  obtain ⟨endSt, hfast⟩ := h
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 colorExtHooks fuel prog st (v, endSt) hpc hfast⟩

private theorem colorExt_lcmp_zero_eq0 (a : UInt64) :
    ((if a == 0 then (0 : UInt32) else if a.toBitVec.slt 0#64 then 4294967295 else 1) == 0) =
      (a == 0) :=
  colorExt_lcmp_eq0 a 0

private theorem colorExt_step_lushr {f pc : Nat} {a : UInt64} {b : UInt32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lushr :: rest) ⟨pc, .i32 b :: .i64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .i64 (a >>> (b &&& 63).toUInt64) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lcmp {f pc : Nat} {a b : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.lcmp :: rest) ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_ulongToDouble {f pc : Nat} {x : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "kotlin/UnsignedKt" "ulongToDouble" "(J)D" :: rest)
        ⟨pc, .i64 x :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f64 (colorExtUlongToDouble x) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_d2f {f pc : Nat} {a : Float} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.d2f :: rest) ⟨pc, .f64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 a.toFloat32 :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_f2d {f pc : Nat} {a : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.f2d :: rest) ⟨pc, .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f64 a.toFloat :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fdiv {f pc : Nat} {a b : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.fdiv :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f32 (a / b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_dmul {f pc : Nat} {a b : Float} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.dmul :: rest) ⟨pc, .f64 b :: .f64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f64 (a * b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_dadd {f pc : Nat} {a b : Float} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.dadd :: rest) ⟨pc, .f64 b :: .f64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .f64 (a + b) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_runRes_return_i32 {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hf : f ≥ 1) :
    ∃ endSt,
      runJvmResFast colorExtHooks f prog pc (.ireturn :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, env⟩ = some (.i32 v, endSt) := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  exact ⟨⟨pc, .i32 v :: srest, locs, jh, env⟩, rfl⟩

private theorem colorExt_runRes_return_str {f pc : Nat} {prog rest : List JvmInstr}
    {s : String} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hf : f ≥ 1) :
    ∃ endSt,
      runJvmResFast colorExtHooks f prog pc (.areturn :: rest)
        ⟨pc, .str s :: srest, locs, jh, env⟩ = some (.str s, endSt) := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  exact ⟨⟨pc, .str s :: srest, locs, jh, env⟩, rfl⟩

private theorem colorExt_start_fast {fuel : Nat} {prog instrs : List JvmInstr}
    {st : ColorExtState} {v : ColorExtVal}
    (hpc : st.pc = 0) (hinstrs : prog = instrs)
    (h : ∃ endSt, runJvmResFast colorExtHooks fuel prog 0 instrs st = some (v, endSt)) :
    ∃ endSt, Jvm.runJvmRes colorExtHooks fuel prog st = some (v, endSt) := by
  rw [← hinstrs] at h
  exact colorExt_runJvmRes_exists_of_fast_exists fuel prog st v hpc h

/-! ### `androidx.compose.ui.graphics.Color` (31 methods) -/

theorem color_getValue_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_getValue_prog
        (colorExtInitState [(0, .heapRef 0)] (colorExtColorHeap v) env) =
        some (.i64 v, endSt) := by
  jvm_prove

private theorem colorExt_runRes_return_ext {f pc : Nat} {prog rest : List JvmInstr}
    {e : ColorExt} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hf : f ≥ 1) :
    ∃ endSt,
      runJvmResFast colorExtHooks f prog pc (.areturn :: rest)
        ⟨pc, .ext e :: srest, locs, jh, env⟩ = some (.ext e, endSt) := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  exact ⟨⟨pc, .ext e :: srest, locs, jh, env⟩, rfl⟩

private theorem colorExt_step_getSpacesArray_empty {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpaces"
          "getColorSpacesArray$org_jetbrains_compose_ui_ui_graphics"
          "()[Landroidx/compose/ui/graphics/colorspace/ColorSpace;" :: rest)
        ⟨pc, .ext .colorSpacesInstance :: stk, locs, {}, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .heapRef 0 :: stk, locs,
          { objects := #[.objArray "androidx/compose/ui/graphics/colorspace/ColorSpace"
              (colorExtSpacesArray env.spaceById)] }, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

theorem color_getColorSpace_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 25 Color_getColorSpace_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.ext (.colorSpace (colorExtGetColorSpace env packed)), endSt) := by
  apply colorExt_start_fast (fuel := 25) (prog := Color_getColorSpace_impl_prog)
    (instrs := [.getstatic "androidx/compose/ui/graphics/colorspace/ColorSpaces" "INSTANCE"
        "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;",
      .astore 2, .lload 0, .lconst 63, .land,
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J", .l2i, .istore 3, .nop,
      .iconst 0, .istore 4, .aload 2,
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpaces"
        "getColorSpacesArray$org_jetbrains_compose_ui_ui_graphics"
        "()[Landroidx/compose/ui/graphics/colorspace/ColorSpace;",
      .iload 3, .aaload, .areturn]) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (25 : Nat) = 11 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_single (st' := ⟨0 + 1, [.ext .colorSpacesInstance],
      setLocal (fun _ => .i32 0) 0 (.i64 packed), {}, env⟩) rfl (by simp) rfl rfl]
  rw [colorExt_step_astore, colorExt_step_lload]
  simp only [setLocal, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor, colorExt_step_l2i,
    colorExt_step_istore, colorExt_step_nop, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_aload]
  simp only [setLocal, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 3 by decide, ↓reduceIte]
  rw [colorExt_step_getSpacesArray_empty, colorExt_step_iload]
  simp only [setLocal, show (3 : Nat) ≠ 4 by decide, ↓reduceIte]
  have hsize : (colorExtSpacesArray env.spaceById).size = 64 := colorExtSpacesArray_size env.spaceById
  have hgetFn : ∀ (i : Nat) (hi : i < 64),
      (colorExtSpacesArray env.spaceById)[i]'(by rw [hsize]; exact hi) =
        .ext (.colorSpace (env.spaceById i)) :=
    colorExtSpacesArray_getElem env.spaceById
  generalize colorExtSpacesArray env.spaceById = arr at hsize hgetFn ⊢
  have hidx : ((packed &&& 63).toUInt32).toNat = (packed &&& 63).toNat :=
    colorExt_and63_toUInt32_toNat packed
  have hlt64 : (packed &&& 63).toNat < 64 := colorExt_and63_toNat_lt packed
  have hlt : ((packed &&& 63).toUInt32).toNat < arr.size := by omega
  have hgetArr : ({ objects := #[.objArray "androidx/compose/ui/graphics/colorspace/ColorSpace" arr] } :
      JvmHeap ColorExt).get? 0 =
      some (.objArray "androidx/compose/ui/graphics/colorspace/ColorSpace" arr) := rfl
  rw [show (11 : Nat) = 10 + 1 by decide,
    runJvmResFast_aaload colorExtHooks hgetArr (colorExt_and63_not_slt0 packed) hlt]
  have hget : arr[((packed &&& 63).toUInt32).toNat]'hlt =
      .ext (.colorSpace (colorExtGetColorSpace env packed)) := by
    have hEq := hgetFn (packed &&& 63).toNat hlt64
    simp only [colorExtGetColorSpace]
    rw [← hEq]
    congr 1
  rw [hget]
  exact colorExt_runRes_return_ext (by decide)

theorem color_getColorSpace_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_getColorSpace_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_convert_equiv (packed : UInt64) (dst : ColorExtSpace) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 20 Color_convert_prog
        (colorExtInitState [(0, .i64 packed), (2, .ext (.colorSpace dst))] {} env) =
        some (.i64 (colorExtConvert env packed dst), endSt) := by
  jvm_prove

theorem color_getRed_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 150 Color_getRed_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetRed packed), endSt) := by
  apply colorExt_start_fast (fuel := 150) (prog := Color_getRed_impl_prog)
    (instrs := .lload 0 :: .lconst 63 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 0 :: .lcmp ::
      .ifne 19 :: .lload 0 :: .iconst 48 :: .lushr ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 255 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .invokestatic "kotlin/UnsignedKt" "ulongToDouble" "(J)D" :: .d2f :: .fconst 1132396544 ::
      .fdiv :: .goto 118 :: Color_getRed_impl_prog.drop 19) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (150 : Nat) = 144 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_lload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor, colorExt_step_lconst,
    colorExt_step_lcmp]
  by_cases hsrgb : packed &&& 63 = 0
  · have hcmp0 : (if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) = 0 := by
      simp [hsrgb]
    rw [show (144 : Nat) = 131 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_fallthrough colorExtHooks hcmp0, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor,
      colorExt_step_ulongToDouble, colorExt_step_d2f, colorExt_step_fconst, colorExt_step_fdiv,
      runJvmResFast_goto colorExtHooks]
    have hdrop118 : Color_getRed_impl_prog.drop 118 = [.freturn] := rfl
    rw [hdrop118]
    have hsrgbRes : (colorExtUlongToDouble ((packed >>> ((48 : UInt32) &&& 63).toUInt64) &&& 255)).toFloat32 /
        Float32.ofBits 1132396544 = colorExtGetRed packed := by
      simp [colorExtGetRed, hsrgb]; rfl
    rw [hsrgbRes]
    exact colorExt_runRes_return_f32 (by decide)
  · have hcmpNe : ((if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hsrgb
    rw [show (144 : Nat) = 135 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_branch colorExtHooks hcmpNe]
    have hdrop19 : Color_getRed_impl_prog.drop 19 =
        .nop :: .lload 0 :: .iconst 48 :: .lushr ::
        .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 65535 :: .land ::
        .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: Color_getRed_impl_prog.drop 27 := rfl
    rw [hdrop19, colorExt_step_nop, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor]
    have hnonSrgb : colorExtGetRed packed =
        colorExtFloat16ToFloat32 ((packed >>> ((48 : UInt32) &&& 63).toUInt64) &&& 65535).toUInt32 := by
      simp [colorExtGetRed, beq_false_of_ne hsrgb]; rfl
    rw [hnonSrgb]
    exact colorExt_float16ToFloat32_tail rfl rfl rfl rfl rfl rfl 135 (by decide)

theorem color_getRed_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_getRed_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_getGreen_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 150 Color_getGreen_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetGreen packed), endSt) := by
  apply colorExt_start_fast (fuel := 150) (prog := Color_getGreen_impl_prog)
    (instrs := .lload 0 :: .lconst 63 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 0 :: .lcmp ::
      .ifne 19 :: .lload 0 :: .iconst 40 :: .lushr ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 255 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .invokestatic "kotlin/UnsignedKt" "ulongToDouble" "(J)D" :: .d2f :: .fconst 1132396544 ::
      .fdiv :: .goto 118 :: Color_getGreen_impl_prog.drop 19) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (150 : Nat) = 144 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_lload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor, colorExt_step_lconst,
    colorExt_step_lcmp]
  by_cases hsrgb : packed &&& 63 = 0
  · have hcmp0 : (if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) = 0 := by
      simp [hsrgb]
    rw [show (144 : Nat) = 131 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_fallthrough colorExtHooks hcmp0, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor,
      colorExt_step_ulongToDouble, colorExt_step_d2f, colorExt_step_fconst, colorExt_step_fdiv,
      runJvmResFast_goto colorExtHooks]
    have hdrop118 : Color_getGreen_impl_prog.drop 118 = [.freturn] := rfl
    rw [hdrop118]
    have hsrgbRes : (colorExtUlongToDouble ((packed >>> ((40 : UInt32) &&& 63).toUInt64) &&& 255)).toFloat32 /
        Float32.ofBits 1132396544 = colorExtGetGreen packed := by
      simp [colorExtGetGreen, hsrgb]; rfl
    rw [hsrgbRes]
    exact colorExt_runRes_return_f32 (by decide)
  · have hcmpNe : ((if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hsrgb
    rw [show (144 : Nat) = 135 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_branch colorExtHooks hcmpNe]
    have hdrop19 : Color_getGreen_impl_prog.drop 19 =
        .nop :: .lload 0 :: .iconst 32 :: .lushr ::
        .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 65535 :: .land ::
        .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: Color_getGreen_impl_prog.drop 27 := rfl
    rw [hdrop19, colorExt_step_nop, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor]
    have hnonSrgb : colorExtGetGreen packed =
        colorExtFloat16ToFloat32 ((packed >>> ((32 : UInt32) &&& 63).toUInt64) &&& 65535).toUInt32 := by
      simp [colorExtGetGreen, beq_false_of_ne hsrgb]; rfl
    rw [hnonSrgb]
    exact colorExt_float16ToFloat32_tail
      (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) 135 (by decide)

theorem color_getGreen_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_getGreen_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_getBlue_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 150 Color_getBlue_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetBlue packed), endSt) := by
  apply colorExt_start_fast (fuel := 150) (prog := Color_getBlue_impl_prog)
    (instrs := .lload 0 :: .lconst 63 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 0 :: .lcmp ::
      .ifne 19 :: .lload 0 :: .iconst 32 :: .lushr ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 255 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .invokestatic "kotlin/UnsignedKt" "ulongToDouble" "(J)D" :: .d2f :: .fconst 1132396544 ::
      .fdiv :: .goto 118 :: Color_getBlue_impl_prog.drop 19) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (150 : Nat) = 144 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_lload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor, colorExt_step_lconst,
    colorExt_step_lcmp]
  by_cases hsrgb : packed &&& 63 = 0
  · have hcmp0 : (if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) = 0 := by
      simp [hsrgb]
    rw [show (144 : Nat) = 131 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_fallthrough colorExtHooks hcmp0, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor,
      colorExt_step_ulongToDouble, colorExt_step_d2f, colorExt_step_fconst, colorExt_step_fdiv,
      runJvmResFast_goto colorExtHooks]
    have hdrop118 : Color_getBlue_impl_prog.drop 118 = [.freturn] := rfl
    rw [hdrop118]
    have hsrgbRes : (colorExtUlongToDouble ((packed >>> ((32 : UInt32) &&& 63).toUInt64) &&& 255)).toFloat32 /
        Float32.ofBits 1132396544 = colorExtGetBlue packed := by
      simp [colorExtGetBlue, hsrgb]; rfl
    rw [hsrgbRes]
    exact colorExt_runRes_return_f32 (by decide)
  · have hcmpNe : ((if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hsrgb
    rw [show (144 : Nat) = 135 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_branch colorExtHooks hcmpNe]
    have hdrop19 : Color_getBlue_impl_prog.drop 19 =
        .nop :: .lload 0 :: .iconst 16 :: .lushr ::
        .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 65535 :: .land ::
        .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: Color_getBlue_impl_prog.drop 27 := rfl
    rw [hdrop19, colorExt_step_nop, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor]
    have hnonSrgb : colorExtGetBlue packed =
        colorExtFloat16ToFloat32 ((packed >>> ((16 : UInt32) &&& 63).toUInt64) &&& 65535).toUInt32 := by
      simp [colorExtGetBlue, beq_false_of_ne hsrgb]; rfl
    rw [hnonSrgb]
    exact colorExt_float16ToFloat32_tail
      (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) 135 (by decide)

theorem color_getBlue_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_getBlue_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_getAlpha_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 40 Color_getAlpha_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetAlpha packed), endSt) := by
  apply colorExt_start_fast (fuel := 40) (prog := Color_getAlpha_impl_prog)
    (instrs := .lload 0 :: .lconst 63 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 0 :: .lcmp ::
      .ifne 19 :: .lload 0 :: .iconst 56 :: .lushr ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .lconst 255 :: .land ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .invokestatic "kotlin/UnsignedKt" "ulongToDouble" "(J)D" :: .d2f :: .fconst 1132396544 ::
      .fdiv :: .goto 30 :: Color_getAlpha_impl_prog.drop 19) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (40 : Nat) = 34 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_lload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor, colorExt_step_lconst,
    colorExt_step_lcmp]
  by_cases hsrgb : packed &&& 63 = 0
  · have hcmp0 : (if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) = 0 := by
      simp [hsrgb]
    rw [show (34 : Nat) = 21 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_fallthrough colorExtHooks hcmp0, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor,
      colorExt_step_ulongToDouble, colorExt_step_d2f, colorExt_step_fconst, colorExt_step_fdiv,
      runJvmResFast_goto colorExtHooks]
    have hdrop30 : Color_getAlpha_impl_prog.drop 30 = [.freturn] := rfl
    rw [hdrop30]
    have hsrgbRes : (colorExtUlongToDouble ((packed >>> ((56 : UInt32) &&& 63).toUInt64) &&& 255)).toFloat32 /
        Float32.ofBits 1132396544 = colorExtGetAlpha packed := by
      simp [colorExtGetAlpha, hsrgb]; rfl
    rw [hsrgbRes]
    exact colorExt_runRes_return_f32 (by decide)
  · have hcmpNe : ((if (packed &&& 63) == 0 then (0 : UInt32)
        else if (packed &&& 63).toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hsrgb
    rw [show (34 : Nat) = 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifne_branch colorExtHooks hcmpNe]
    have hdrop19 : Color_getAlpha_impl_prog.drop 19 =
        [.lload 0, .iconst 6, .lushr, .invokestatic "kotlin/ULong" "constructor-impl" "(J)J",
         .lconst 1023, .land, .invokestatic "kotlin/ULong" "constructor-impl" "(J)J",
         .invokestatic "kotlin/UnsignedKt" "ulongToDouble" "(J)D", .d2f,
         .fconst 1149222912, .fdiv, .freturn] := rfl
    rw [hdrop19, colorExt_step_lload]
    simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iconst, colorExt_step_lushr, colorExt_step_ulongCtor,
      colorExt_step_lconst, colorExt_step_land, colorExt_step_ulongCtor,
      colorExt_step_ulongToDouble, colorExt_step_d2f, colorExt_step_fconst, colorExt_step_fdiv]
    have hnonSrgb : (colorExtUlongToDouble ((packed >>> ((6 : UInt32) &&& 63).toUInt64) &&& 1023)).toFloat32 /
        Float32.ofBits 1149222912 = colorExtGetAlpha packed := by
      simp [colorExtGetAlpha, beq_false_of_ne hsrgb]; rfl
    rw [hnonSrgb]
    exact colorExt_runRes_return_f32 (by decide)

theorem color_getAlpha_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_getAlpha_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem color_component1_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_component1_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetRed packed), endSt) := by
  jvm_prove

theorem color_component2_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_component2_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetGreen packed), endSt) := by
  jvm_prove

theorem color_component3_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_component3_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetBlue packed), endSt) := by
  jvm_prove

theorem color_component4_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_component4_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtGetAlpha packed), endSt) := by
  jvm_prove

theorem color_component5_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_component5_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.ext (.colorSpace (colorExtGetColorSpace env packed)), endSt) := by
  jvm_prove

theorem color_copy_equiv (packed : UInt64) (alpha red green blue : Float32) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 20 Color_copy_prog
        (colorExtInitState
          [(0, .i64 packed), (2, .f32 alpha), (3, .f32 red), (4, .f32 green), (5, .f32 blue)]
          {} env) =
        some (.i64 (colorExtColor red green blue alpha (colorExtGetColorSpace env packed)), endSt) := by
  jvm_prove

theorem color_copy_wmQWz5c_default_equiv
    (packed : UInt64) (alpha red green blue : Float32) (mask : UInt32) (env : ColorExtEnv) :
    let effA := if (mask &&& 1) != 0 then colorExtGetAlpha packed else alpha
    let effR := if (mask &&& 2) != 0 then colorExtGetRed packed else red
    let effG := if (mask &&& 4) != 0 then colorExtGetGreen packed else green
    let effB := if (mask &&& 8) != 0 then colorExtGetBlue packed else blue
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 50 Color_copy_wmQWz5c_default_prog
        (colorExtInitState
          [(0, .i64 packed), (2, .f32 alpha), (3, .f32 red), (4, .f32 green),
            (5, .f32 blue), (6, .i32 mask), (7, .null)]
          {} env) =
        some (.i64 (colorExtColor effR effG effB effA (colorExtGetColorSpace env packed)), endSt) := by
  intro effA effR effG effB
  apply colorExt_runJvmRes_exists_of_fast_exists 50 Color_copy_wmQWz5c_default_prog _ _ rfl
  let retVal : ColorExtVal := .i64 (colorExtColor effR effG effB effA (colorExtGetColorSpace env packed))
  have h28 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 10 →
      locs 0 = .i64 packed → locs 2 = .f32 effA → locs 3 = .f32 effR →
      locs 4 = .f32 effG → locs 5 = .f32 effB →
      ∃ endSt,
        runJvmResFast colorExtHooks f Color_copy_wmQWz5c_default_prog 28
          (Color_copy_wmQWz5c_default_prog.drop 28) ⟨28, [], locs, {}, env⟩ =
          some (retVal, endSt) := by
    intro f locs hf h0 h2 h3 h4 h5
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    dsimp only [Color_copy_wmQWz5c_default_prog, List.drop]
    rw [show fr + 10 = (fr + 4) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [colorExt_step_lload, h0, colorExt_step_fload, h2, colorExt_step_fload, h3,
      colorExt_step_fload, h4, colorExt_step_fload, h5]
    rw [colorExt_step_single rfl (by simp) rfl rfl]
    exact colorExt_runRes_return_i64 (by omega)
  have h21 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 18 →
      locs 0 = .i64 packed → locs 2 = .f32 effA → locs 3 = .f32 effR →
      locs 4 = .f32 effG → locs 5 = .f32 blue → locs 6 = .i32 mask →
      ∃ endSt,
        runJvmResFast colorExtHooks f Color_copy_wmQWz5c_default_prog 21
          (Color_copy_wmQWz5c_default_prog.drop 21) ⟨21, [], locs, {}, env⟩ =
          some (retVal, endSt) := by
    intro f locs hf h0 h2 h3 h4 h5 h6
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    dsimp only [Color_copy_wmQWz5c_default_prog, List.drop]
    rw [show fr + 18 = (fr + 15) + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, h6, colorExt_step_iconst, colorExt_step_iand]
    by_cases hb : mask &&& 8 = 0
    · rw [show fr + 15 = (fr + 14) + 1 by omega,
        runJvmResFast_ifeq_branch colorExtHooks hb]
      have hB : blue = effB := by simp [effB, hb]
      exact h28 (fr + 14) locs (by omega) h0 h2 h3 h4 (h5.trans (congrArg JvmVal.f32 hB))
    · have hbNe : ((mask &&& 8) == 0) = false := beq_false_of_ne hb
      rw [show fr + 15 = (fr + 11) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hbNe, colorExt_step_lload, h0,
        colorExt_step_single rfl (by simp) rfl rfl, colorExt_step_fstore]
      have hB : colorExtGetBlue packed = effB := by simp [effB, hb]
      exact h28 (fr + 11) _ (by omega) (by simp [setLocal, h0]) (by simp [setLocal, h2])
        (by simp [setLocal, h3]) (by simp [setLocal, h4]) (by simp [setLocal, hB])
  have h14 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 26 →
      locs 0 = .i64 packed → locs 2 = .f32 effA → locs 3 = .f32 effR →
      locs 4 = .f32 green → locs 5 = .f32 blue → locs 6 = .i32 mask →
      ∃ endSt,
        runJvmResFast colorExtHooks f Color_copy_wmQWz5c_default_prog 14
          (Color_copy_wmQWz5c_default_prog.drop 14) ⟨14, [], locs, {}, env⟩ =
          some (retVal, endSt) := by
    intro f locs hf h0 h2 h3 h4 h5 h6
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    dsimp only [Color_copy_wmQWz5c_default_prog, List.drop]
    rw [show fr + 26 = (fr + 23) + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, h6, colorExt_step_iconst, colorExt_step_iand]
    by_cases hg : mask &&& 4 = 0
    · rw [show fr + 23 = (fr + 22) + 1 by omega,
        runJvmResFast_ifeq_branch colorExtHooks hg]
      have hG : green = effG := by simp [effG, hg]
      exact h21 (fr + 22) locs (by omega) h0 h2 h3 (h4.trans (congrArg JvmVal.f32 hG)) h5 h6
    · have hgNe : ((mask &&& 4) == 0) = false := beq_false_of_ne hg
      rw [show fr + 23 = (fr + 19) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hgNe, colorExt_step_lload, h0,
        colorExt_step_single rfl (by simp) rfl rfl, colorExt_step_fstore]
      have hG : colorExtGetGreen packed = effG := by simp [effG, hg]
      exact h21 (fr + 19) _ (by omega) (by simp [setLocal, h0]) (by simp [setLocal, h2])
        (by simp [setLocal, h3]) (by simp [setLocal, hG]) (by simp [setLocal, h5])
        (by simp [setLocal, h6])
  have h7 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 34 →
      locs 0 = .i64 packed → locs 2 = .f32 effA → locs 3 = .f32 red →
      locs 4 = .f32 green → locs 5 = .f32 blue → locs 6 = .i32 mask →
      ∃ endSt,
        runJvmResFast colorExtHooks f Color_copy_wmQWz5c_default_prog 7
          (Color_copy_wmQWz5c_default_prog.drop 7) ⟨7, [], locs, {}, env⟩ =
          some (retVal, endSt) := by
    intro f locs hf h0 h2 h3 h4 h5 h6
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    dsimp only [Color_copy_wmQWz5c_default_prog, List.drop]
    rw [show fr + 34 = (fr + 31) + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, h6, colorExt_step_iconst, colorExt_step_iand]
    by_cases hr : mask &&& 2 = 0
    · rw [show fr + 31 = (fr + 30) + 1 by omega,
        runJvmResFast_ifeq_branch colorExtHooks hr]
      have hR : red = effR := by simp [effR, hr]
      exact h14 (fr + 30) locs (by omega) h0 h2 (h3.trans (congrArg JvmVal.f32 hR)) h4 h5 h6
    · have hrNe : ((mask &&& 2) == 0) = false := beq_false_of_ne hr
      rw [show fr + 31 = (fr + 27) + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hrNe, colorExt_step_lload, h0,
        colorExt_step_single rfl (by simp) rfl rfl, colorExt_step_fstore]
      have hR : colorExtGetRed packed = effR := by simp [effR, hr]
      exact h14 (fr + 27) _ (by omega) (by simp [setLocal, h0]) (by simp [setLocal, h2])
        (by simp [setLocal, hR]) (by simp [setLocal, h4]) (by simp [setLocal, h5])
        (by simp [setLocal, h6])
  dsimp only [Color_copy_wmQWz5c_default_prog, colorExtInitState, initJvmState, List.foldl]
  rw [show (50 : Nat) = 47 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iload]
  simp only [setLocal, show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand]
  by_cases ha : mask &&& 1 = 0
  · rw [show (47 : Nat) = 46 + 1 by decide, runJvmResFast_ifeq_branch colorExtHooks ha]
    have hA : alpha = effA := by simp [effA, ha]
    exact h7 46 _ (by decide) (by simp [setLocal]) (by simp [setLocal, hA])
      (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])
  · have haNe : ((mask &&& 1) == 0) = false := beq_false_of_ne ha
    rw [show (47 : Nat) = 43 + 1 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifeq_fallthrough colorExtHooks haNe, colorExt_step_lload]
    simp only [setLocal, show (0 : Nat) ≠ 7 by decide, show (0 : Nat) ≠ 6 by decide,
      show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide,
      show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
    rw [colorExt_step_single rfl (by simp) rfl rfl, colorExt_step_fstore]
    have hA : colorExtGetAlpha packed = effA := by simp [effA, ha]
    exact h7 43 _ (by decide) (by simp [setLocal]) (by simp [setLocal, hA])
      (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])

theorem color_toString_impl_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 30 Color_toString_impl_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.str (colorExtToString env packed), endSt) := by
  let rawStr :=
    String.singleton 'C' ++ (String.singleton 'o' ++ (String.singleton 'l' ++
    (String.singleton 'o' ++ (String.singleton 'r' ++ (String.singleton '(' ++
    (env.formatF32 (colorExtGetRed packed) ++ (String.singleton ',' ++ (String.singleton ' ' ++
    (env.formatF32 (colorExtGetGreen packed) ++ (String.singleton ',' ++ (String.singleton ' ' ++
    (env.formatF32 (colorExtGetBlue packed) ++ (String.singleton ',' ++ (String.singleton ' ' ++
    (env.formatF32 (colorExtGetAlpha packed) ++ (String.singleton ',' ++ (String.singleton ' ' ++
    ((colorExtGetColorSpace env packed).name ++ (String.singleton ')' ++ "")))))))))))))))))))
  have hstr : rawStr = colorExtToString env packed := by
    have h1 : String.singleton 'C' ++ String.singleton 'o' ++ String.singleton 'l' ++
        String.singleton 'o' ++ String.singleton 'r' ++ String.singleton '(' = "Color(" := by decide
    have h2 : String.singleton ',' ++ String.singleton ' ' = ", " := by decide
    have h3 : String.singleton ')' = ")" := by decide
    simp only [rawStr, colorExtToString, String.append_empty, ← String.append_assoc, h1, h3]
    simp only [String.append_assoc, h2]
  rw [← hstr]
  jvm_prove

theorem color_toString_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_toString_prog
        (colorExtInitState [(0, .heapRef 0)] (colorExtColorHeap v) env) =
        some (.str (colorExtToString env v), endSt) := by
  jvm_prove

theorem color_hashCode_impl_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_hashCode_impl_prog
        (colorExtInitState [(0, .i64 v)] {} env) =
        some (.i32 (colorExtHashCode v), endSt) := by
  jvm_prove

theorem color_hashCode_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_hashCode_prog
        (colorExtInitState [(0, .heapRef 0)] (colorExtColorHeap v) env) =
        some (.i32 (colorExtHashCode v), endSt) := by
  jvm_prove

theorem color_equals_impl_color_equiv (a b : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 25 Color_equals_impl_prog
        (colorExtInitState [(0, .i64 a), (2, .heapRef 0)] (colorExtColorHeap b) env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  apply colorExt_start_fast (fuel := 25) (prog := Color_equals_impl_prog)
    (instrs := .aload 2 :: .instanceof "androidx/compose/ui/graphics/Color" :: .ifne 5 ::
      Color_equals_impl_prog.drop 3) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (25 : Nat) = 23 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨0 + 1 + 1, [.i32 1],
      setLocal (setLocal (fun _ => .i32 0) 0 (.i64 a)) 2 (.heapRef 0),
      colorExtColorHeap b, env⟩) rfl (by simp) rfl rfl]
  rw [show (23 : Nat) = 22 + 1 by decide,
    runJvmResFast_ifne_branch colorExtHooks (by decide : ((1 : UInt32) == 0) = false)]
  have hdrop5 : Color_equals_impl_prog.drop 5 =
      [.aload 2, .checkcast "androidx/compose/ui/graphics/Color",
       .invokevirtual "androidx/compose/ui/graphics/Color" "unbox-impl" "()J",
       .lstore 3, .lload 0, .lload 3, .lcmp, .ifeq 15, .iconst 0, .ireturn, .iconst 1, .ireturn] := rfl
  rw [hdrop5, show (22 : Nat) = 15 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨5 + 1 + 1, [.heapRef 0],
      setLocal (setLocal (fun _ => .i32 0) 0 (.i64 a)) 2 (.heapRef 0),
      colorExtColorHeap b, env⟩) rfl (by simp) rfl rfl]
  rw [colorExt_step_single (st' := ⟨5 + 1 + 1 + 1, [.i64 b],
      setLocal (setLocal (fun _ => .i32 0) 0 (.i64 a)) 2 (.heapRef 0),
      colorExtColorHeap b, env⟩) rfl (by simp) rfl rfl]
  rw [colorExt_step_lstore, colorExt_step_lload]
  simp only [setLocal, show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_lload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lcmp]
  by_cases hab : a = b
  · have hcmp0 : (if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) = 0 := by
      simp [hab]
    rw [show (15 : Nat) = 13 + 1 + 1 by decide, runJvmResFast_ifeq_branch colorExtHooks hcmp0]
    have hdrop15 : Color_equals_impl_prog.drop 15 = [.iconst 1, .ireturn] := rfl
    rw [hdrop15, colorExt_step_iconst]
    simp only [hab, beq_self_eq_true, ↓reduceIte]
    exact colorExt_runRes_return_i32 (by decide)
  · have hcmpNe : ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hab
    rw [show (15 : Nat) = 13 + 1 + 1 by decide,
      runJvmResFast_ifeq_fallthrough colorExtHooks hcmpNe, colorExt_step_iconst]
    simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
    exact colorExt_runRes_return_i32 (by decide)

theorem color_equals_impl_nonColor_equiv (a : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_equals_impl_prog
        (colorExtInitState [(0, .i64 a), (2, .heapRef 0)] colorExtPlainObjHeap env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem color_equals_impl_null_equiv (a : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_equals_impl_prog
        (colorExtInitState [(0, .i64 a), (2, .null)] {} env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem color_equals_color_equiv (a b : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_equals_prog
        (colorExtInitState [(0, .heapRef 0), (1, .heapRef 1)] (colorExtTwoColorHeap a b) env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  jvm_prove

theorem color_equals_nonColor_equiv (a : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_equals_prog
        (colorExtInitState [(0, .heapRef 0), (1, .heapRef 1)] (colorExtColorAndObjHeap a) env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem color_equals_null_equiv (a : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_equals_prog
        (colorExtInitState [(0, .heapRef 0), (1, .null)] (colorExtColorHeap a) env) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem color_init_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_init_prog
        (colorExtInitState [(0, .heapRef 0), (1, .i64 v)] (colorExtColorHeap 0) env) =
        some (.unit, endSt) ∧
      colorExtReadColorValue? endSt.jvmHeap (.heapRef 0) = some v := by
  jvm_prove

theorem color_constructor_impl_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_constructor_impl_prog
        (colorExtInitState [(0, .i64 v)] {} env) =
        some (.i64 v, endSt) := by
  jvm_prove

theorem color_box_impl_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_box_impl_prog
        (colorExtInitState [(0, .i64 v)] {} env) =
        some (.heapRef 0, endSt) ∧
      colorExtReadColorValue? endSt.jvmHeap (.heapRef 0) = some v := by
  jvm_prove

theorem color_unbox_impl_equiv (v : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_unbox_impl_prog
        (colorExtInitState [(0, .heapRef 0)] (colorExtColorHeap v) env) =
        some (.i64 v, endSt) := by
  jvm_prove

theorem color_equals_impl0_equiv (a b : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 Color_equals_impl0_prog
        (colorExtInitState [(0, .i64 a), (2, .i64 b)] {} env) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  jvm_prove

theorem color_clinit_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 Color_clinit_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/graphics/Color" "Companion" =
        some (.heapRef 0) := by
  jvm_prove

/-! ### Reusable Helpers for `ColorKt` (Non-sRGB Pack Epilogue & Inline `compositeComponent`) -/

/-- Exact 35-instruction non-sRGB 64-bit color packing epilogue shared by
`ColorKt_Color_prog` and `ColorKt_UncheckedColor_prog`. -/
def colorExtNonSrgbPackInstrs (rSlot gSlot bSlot aSlot idSlot : Nat) : List JvmInstr :=
  [ .iload rSlot, .i2l, .lconst 65535, .land, .iconst 48, .lshl,
    .iload gSlot, .i2l, .lconst 65535, .land, .iconst 32, .lshl, .lor,
    .iload bSlot, .i2l, .lconst 65535, .land, .iconst 16, .lshl, .lor,
    .iload aSlot, .i2l, .lconst 1023, .land, .iconst 6, .lshl, .lor,
    .iload idSlot, .i2l, .lconst 63, .land, .lor,
    .invokestatic "kotlin/ULong" "constructor-impl" "(J)J",
    .invokestatic "androidx/compose/ui/graphics/Color" "constructor-impl" "(J)J",
    .lreturn ]

private theorem colorExt_nonSrgb_pack_epilogue
    {prog : List JvmInstr} {pc rSlot gSlot bSlot aSlot idSlot f : Nat}
    {r16 g16 b16 a10 csId : UInt32} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv}
    (hdrop : prog.drop pc = colorExtNonSrgbPackInstrs rSlot gSlot bSlot aSlot idSlot)
    (hr : locs rSlot = .i32 r16)
    (hg : locs gSlot = .i32 g16)
    (hb : locs bSlot = .i32 b16)
    (ha : locs aSlot = .i32 a10)
    (hid : locs idSlot = .i32 csId)
    (hf : f ≥ 36) :
    ∃ endSt,
      runJvmResFast colorExtHooks f prog pc (prog.drop pc) ⟨pc, [], locs, jh, env⟩ =
        some (.i64 ((((((r16.toUInt64 &&& 65535) <<< 48) ||| ((g16.toUInt64 &&& 65535) <<< 32)) |||
            ((b16.toUInt64 &&& 65535) <<< 16)) ||| ((a10.toUInt64 &&& 1023) <<< 6)) |||
          (csId.toUInt64 &&& 63)), endSt) := by
  obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [hdrop]
  dsimp only [colorExtNonSrgbPackInstrs]
  rw [show fr + 36 = (fr + 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_iload, hr, colorExt_step_i2l (by simp), colorExt_step_lconst, colorExt_step_land,
    colorExt_sext_i2l_and_u64 _ _ (by decide), colorExt_step_iconst, colorExt_step_lshl,
    colorExt_step_iload, hg, colorExt_step_i2l (by simp), colorExt_step_lconst, colorExt_step_land,
    colorExt_sext_i2l_and_u64 _ _ (by decide), colorExt_step_iconst, colorExt_step_lshl, colorExt_step_lor,
    colorExt_step_iload, hb, colorExt_step_i2l (by simp), colorExt_step_lconst, colorExt_step_land,
    colorExt_sext_i2l_and_u64 _ _ (by decide), colorExt_step_iconst, colorExt_step_lshl, colorExt_step_lor,
    colorExt_step_iload, ha, colorExt_step_i2l (by simp), colorExt_step_lconst, colorExt_step_land,
    colorExt_sext_i2l_and_u64 _ _ (by decide), colorExt_step_iconst, colorExt_step_lshl, colorExt_step_lor,
    colorExt_step_iload, hid, colorExt_step_i2l (by simp), colorExt_step_lconst, colorExt_step_land,
    colorExt_sext_i2l_and_u64 _ _ (by decide), colorExt_step_lor,
    colorExt_step_ulongCtor, colorExt_step_colorCtor]
  have hs48 : ((48 : UInt32) &&& 63).toUInt64 = 48 := rfl
  have hs32 : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
  have hs16 : ((16 : UInt32) &&& 63).toUInt64 = 16 := rfl
  have hs6 : ((6 : UInt32) &&& 63).toUInt64 = 6 := rfl
  rw [hs48, hs32, hs16, hs6]
  exact colorExt_runRes_return_i64 (by omega)

/-- Exact 23-instruction inline `compositeComponent` sequence shared by `ColorKt_compositeComponent_prog`
and all 3 channels of `ColorKt_compositeOver_prog`. -/
def colorExtCompCompInstrs (pc base : Nat) : List JvmInstr :=
  [ .fload (base + 4), .fconst 0, .fcmpg, .ifne (pc + 6), .iconst 1, .goto (pc + 7), .iconst 0,
    .ifeq (pc + 10), .fconst 0, .goto (pc + 23),
    .fload base, .fload (base + 2), .fmul, .fload (base + 1), .fload (base + 3), .fmul,
    .fconst 1065353216, .fload (base + 2), .fsub, .fmul, .fadd, .fload (base + 4), .fdiv ]

private theorem colorExt_compComp_block_cont
    {prog rest : List JvmInstr} {pc base f : Nat}
    {fgC bgC fgA bgA a : Float32} {srest : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} {retVal : ColorExtVal}
    (hdrop0 : prog.drop pc = colorExtCompCompInstrs pc base ++ rest)
    (hdrop6 : prog.drop (pc + 6) = (colorExtCompCompInstrs pc base).drop 6 ++ rest)
    (hdrop7 : prog.drop (pc + 7) = (colorExtCompCompInstrs pc base).drop 7 ++ rest)
    (hdrop10 : prog.drop (pc + 10) = (colorExtCompCompInstrs pc base).drop 10 ++ rest)
    (hdrop23 : prog.drop (pc + 23) = rest)
    (h0 : locs base = .f32 fgC) (h1 : locs (base + 1) = .f32 bgC)
    (h2 : locs (base + 2) = .f32 fgA) (h3 : locs (base + 3) = .f32 bgA)
    (h4 : locs (base + 4) = .f32 a)
    (hcont : ∀ f' ≥ f, ∃ endSt,
      runJvmResFast colorExtHooks f' prog (pc + 23) rest
        ⟨pc + 23, .f32 (colorExtCompositeComponent fgC bgC fgA bgA a) :: srest, locs, jh, env⟩ =
        some (retVal, endSt)) :
    ∀ f' ≥ f + 22, ∃ endSt,
      runJvmResFast colorExtHooks f' prog pc (prog.drop pc)
        ⟨pc, srest, locs, jh, env⟩ = some (retVal, endSt) := by
  intro f' hf'
  obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' (show f + 22 ≤ f' from hf')
  rw [hdrop0]
  dsimp only [colorExtCompCompInstrs, List.cons_append, List.nil_append]
  rw [show f1 + (f + 22) = (f1 + f + 19) + 1 + 1 + 1 by omega]
  rw [colorExt_step_fload, h4, colorExt_step_fconst, colorExt_step_fcmpg]
  by_cases ha0 : (a == Float32.ofBits 0) = true
  · have hcmp0 : (if a < Float32.ofBits 0 then (4294967295 : UInt32)
        else if a == Float32.ofBits 0 then 0 else 1) = 0 := by
      have heq := colorExt_fcmpg_eq0 a (Float32.ofBits 0)
      rw [heq] at *
      exact beq_iff_eq.mp (by rw [colorExt_fcmpg_eq0]; exact ha0)
    rw [show f1 + f + 19 = (f1 + f + 13) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [runJvmResFast_ifne_fallthrough colorExtHooks hcmp0, colorExt_step_iconst,
      runJvmResFast_goto colorExtHooks, hdrop7]
    dsimp only [colorExtCompCompInstrs, List.drop, List.cons_append, List.nil_append]
    rw [runJvmResFast_ifeq_fallthrough colorExtHooks (by decide : ((1 : UInt32) == 0) = false),
      colorExt_step_fconst, runJvmResFast_goto colorExtHooks, hdrop23]
    have hval : colorExtCompositeComponent fgC bgC fgA bgA a = Float32.ofBits 0 := by
      unfold colorExtCompositeComponent colorExtZeroF32
      simp only [ha0, ↓reduceIte]
    rw [← hval]
    exact hcont (f1 + f + 13) (by omega)
  · have ha0f : (a == Float32.ofBits 0) = false := Bool.eq_false_iff.mpr ha0
    have hcmpNe : ((if a < Float32.ofBits 0 then (4294967295 : UInt32)
        else if a == Float32.ofBits 0 then 0 else 1) == 0) = false := by
      rw [colorExt_fcmpg_eq0 a (Float32.ofBits 0)]; exact ha0f
    rw [show f1 + f + 19 = (f1 + f + 3) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [runJvmResFast_ifne_branch colorExtHooks hcmpNe, hdrop6]
    dsimp only [colorExtCompCompInstrs, List.drop, List.cons_append, List.nil_append]
    rw [colorExt_step_iconst, runJvmResFast_ifeq_branch colorExtHooks rfl, hdrop10]
    dsimp only [colorExtCompCompInstrs, List.drop, List.cons_append, List.nil_append]
    rw [colorExt_step_fload, h0, colorExt_step_fload, h2, colorExt_step_fmul,
      colorExt_step_fload, h1, colorExt_step_fload, h3, colorExt_step_fmul,
      colorExt_step_fconst, colorExt_step_fload, h2, colorExt_step_fsub,
      colorExt_step_fmul, colorExt_step_fadd, colorExt_step_fload, h4, colorExt_step_fdiv]
    have hval : colorExtCompositeComponent fgC bgC fgA bgA a =
        (fgC * fgA + bgC * bgA * (Float32.ofBits 1065353216 - fgA)) / a := by
      unfold colorExtCompositeComponent colorExtZeroF32 colorExtOneF32
      simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    rw [show pc + 10 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = pc + 23 by omega, ← hval]
    exact hcont (f1 + f + 3) (by omega)

private theorem colorExt_step_getstatic_cs {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.getstatic "androidx/compose/ui/graphics/colorspace/ColorSpaces" "INSTANCE"
          "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;" :: rest)
        ⟨pc, stk, locs, {}, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext .colorSpacesInstance :: stk, locs, {}, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getOklab {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpaces" "getOklab"
          "()Landroidx/compose/ui/graphics/colorspace/ColorSpace;" :: rest)
        ⟨pc, .ext .colorSpacesInstance :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext (.colorSpace colorExtOklabSpace) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getColorSpace {f pc : Nat} {p : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "getColorSpace-impl"
          "(J)Landroidx/compose/ui/graphics/colorspace/ColorSpace;" :: rest)
        ⟨pc, .i64 p :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext (.colorSpace (colorExtGetColorSpace env p)) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_convert {f pc : Nat} {p : UInt64} {dst : ColorExtSpace}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "convert-vNxB06k"
          "(JLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J" :: rest)
        ⟨pc, .ext (.colorSpace dst) :: .i64 p :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (colorExtConvert env p dst) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getRed {f pc : Nat} {p : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" :: rest)
        ⟨pc, .i64 p :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtGetRed p) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getGreen {f pc : Nat} {p : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" :: rest)
        ⟨pc, .i64 p :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtGetGreen p) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getBlue {f pc : Nat} {p : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" :: rest)
        ⟨pc, .i64 p :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtGetBlue p) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getAlpha {f pc : Nat} {p : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" :: rest)
        ⟨pc, .i64 p :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtGetAlpha p) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_lerp {f pc : Nat} {a b t : Float32} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/util/MathHelpersKt" "lerp" "(FFF)F" :: rest)
        ⟨pc, .f32 t :: .f32 b :: .f32 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f32 (colorExtFloatLerp a b t) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_uncheckedColor {f pc : Nat} {r g b a : Float32} {cs : ColorExtSpace}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/ColorKt" "UncheckedColor"
          "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J" :: rest)
        ⟨pc, .ext (.colorSpace cs) :: .f32 a :: .f32 b :: .f32 g :: .f32 r :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (colorExtUncheckedColor r g b a cs) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_ldcStr {f pc : Nat} {s : String} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc (.ldcStr s :: rest) ⟨pc, stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, .str s :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getModel {f pc : Nat} {cs : ColorExtSpace}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getModel-xdoWZVw" "()J" :: rest)
        ⟨pc, .ext (.colorSpace cs) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 cs.model :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getstatic_cm {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.getstatic "androidx/compose/ui/graphics/colorspace/ColorModel" "Companion"
          "Landroidx/compose/ui/graphics/colorspace/ColorModel$Companion;" :: rest)
        ⟨pc, stk, locs, {}, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext .colorModelCompanion :: stk, locs, {}, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_getRgbModel {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/ColorModel$Companion"
          "getRgb-xdoWZVw" "()J" :: rest)
        ⟨pc, .ext .colorModelCompanion :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 colorExtModelRgb :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_colorModelEq {f pc : Nat} {a b : UInt64} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/graphics/colorspace/ColorModel" "equals-impl0" "(JJ)Z" :: rest)
        ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if a == b then 1 else 0) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_checkNotNull_ext {f pc : Nat} {e : ColorExt} {msg : String}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull"
          "(Ljava/lang/Object;Ljava/lang/String;)V" :: rest)
        ⟨pc, .str msg :: .ext e :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_checkCast_rgb {f pc : Nat} {cs : ColorExtSpace}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hrgb : cs.isRgb = true) :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.checkcast "androidx/compose/ui/graphics/colorspace/Rgb" :: rest)
        ⟨pc, .ext (.colorSpace cs) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext (.colorSpace cs) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp)
    (by unfold stepInstr evalCheckCast colorExtHooks defaultCheckCast; simp [hrgb]) rfl

private theorem colorExt_step_getEotfFunc {f pc : Nat} {cs : ColorExtSpace}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} (hrgb : cs.isRgb = true) :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/colorspace/Rgb"
          "getEotfFunc$org_jetbrains_compose_ui_ui_graphics"
          "()Landroidx/compose/ui/graphics/colorspace/DoubleFunction;" :: rest)
        ⟨pc, .ext (.colorSpace cs) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext (.doubleFn cs.eotfId) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp)
    (by unfold stepInstr stepInvokeVirtualGeneric colorExtHooks; simp [hrgb]) rfl

private theorem colorExt_step_doubleFnInvoke {f pc fnId : Nat} {d : Float}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokeinterface "androidx/compose/ui/graphics/colorspace/DoubleFunction" "invoke" "(D)D" :: rest)
        ⟨pc, .f64 d :: .ext (.doubleFn fnId) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .f64 (env.eotf fnId d) :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_fn0Invoke {f pc fnId : Nat} {prog rest : List JvmInstr}
    {stk : List ColorExtVal} {locs : Nat → ColorExtVal} {jh : JvmHeap ColorExt} {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;" :: rest)
        ⟨pc, .ext (.fn0 fnId) :: stk, locs, jh, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, env.fn0Eval fnId :: stk, locs, jh, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_checkCast_colorHeap {f pc : Nat} {v : UInt64}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.checkcast "androidx/compose/ui/graphics/Color" :: rest)
        ⟨pc, .heapRef 0 :: stk, locs, colorExtColorHeap v, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .heapRef 0 :: stk, locs, colorExtColorHeap v, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

private theorem colorExt_step_unbox_colorHeap {f pc : Nat} {v : UInt64}
    {prog rest : List JvmInstr} {stk : List ColorExtVal} {locs : Nat → ColorExtVal}
    {env : ColorExtEnv} :
    runJvmResFast colorExtHooks (f + 1) prog pc
        (.invokevirtual "androidx/compose/ui/graphics/Color" "unbox-impl" "()J" :: rest)
        ⟨pc, .heapRef 0 :: stk, locs, colorExtColorHeap v, env⟩ =
      runJvmResFast colorExtHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 v :: stk, locs, colorExtColorHeap v, env⟩ :=
  colorExt_step_single rfl (by simp) rfl rfl

/-! ### `androidx.compose.ui.graphics.ColorKt` (20 methods) -/

theorem colorKt_getUnspecifiedColor_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 ColorKt_getUnspecifiedColor_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem colorKt_color_srgb_equiv (r g b a : Float32) (cs : ColorExtSpace) (env : ColorExtEnv)
    (hsrgb : cs.isSrgb = true) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 220 ColorKt_Color_prog
        (colorExtInitState
          [(0, .f32 r), (1, .f32 g), (2, .f32 b), (3, .f32 a), (4, .ext (.colorSpace cs))]
          {} env) =
        some (.i64 (colorExtColor r g b a cs), endSt) := by
  have hspec : colorExtColor r g b a cs = colorExtColorSrgb r g b a := by
    simp [colorExtColor, hsrgb]
  rw [hspec]
  apply colorExt_start_fast (fuel := 220) (prog := ColorKt_Color_prog)
    (instrs := .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "isSrgb" "()Z" ::
      .ifeq 177 :: .fload 3 :: .fstore 6 :: .fconst 0 :: .fstore 7 :: .fconst 1065353216 ::
      .fstore 8 :: .iconst 0 :: .istore 9 :: ColorKt_Color_prog.drop 11) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (220 : Nat) = 209 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨0 + 1 + 1, [.i32 (if cs.isSrgb then 1 else 0)],
      setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0) 0 (.f32 r)) 1 (.f32 g))
        2 (.f32 b)) 3 (.f32 a)) 4 (.ext (.colorSpace cs)), {}, env⟩) rfl (by simp) rfl rfl]
  simp only [hsrgb, ↓reduceIte]
  rw [runJvmResFast_ifeq_fallthrough colorExtHooks (by decide : ((1 : UInt32) == 0) = false)]
  rw [colorExt_step_fload]; simp only [setLocal, show (3 : Nat) ≠ 4 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst,
    colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Clamp 1 (alpha) at pc = 11, base = 6 -> pc = 37
  have hpc11 : 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 11 := rfl
  rw [hpc11]
  refine colorExt_clamp_block_cont (pc := 11) (base := 6) (f := 180)
    (rest := ColorKt_Color_prog.drop 37) (x := a) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ 209 (by decide)
  intro locs1 hpres1 f1 hf1
  obtain ⟨f1r, rfl⟩ := Nat.exists_eq_add_of_le' hf1
  have hdrop37 : ColorKt_Color_prog.drop 37 =
      .fconst 1132396544 :: .fmul :: .fconst 1056964608 :: .fadd :: .f2i :: .iconst 24 :: .ishl ::
      .fload 0 :: .fstore 6 :: .fconst 0 :: .fstore 7 :: .fconst 1065353216 :: .fstore 8 ::
      .iconst 0 :: .istore 9 :: ColorKt_Color_prog.drop 52 := by jvm_rfl
  rw [hdrop37, show f1r + 180 = (f1r + 165) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_iconst, colorExt_step_ishl, colorExt_step_fload]
  have hl1_0 : locs1 0 = .f32 r := by rw [hpres1 0 (by decide)]; simp [setLocal]
  rw [hl1_0, colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst,
    colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Clamp 2 (red) at pc = 52, base = 6 -> pc = 78
  refine colorExt_clamp_block_cont (pc := 52) (base := 6) (f := 135)
    (rest := ColorKt_Color_prog.drop 78) (x := r) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ (f1r + 165) (by omega)
  intro locs2 hpres2 f2 hf2
  obtain ⟨f2r, rfl⟩ := Nat.exists_eq_add_of_le' hf2
  have hdrop78 : ColorKt_Color_prog.drop 78 =
      .fconst 1132396544 :: .fmul :: .fconst 1056964608 :: .fadd :: .f2i :: .iconst 16 :: .ishl ::
      .ior :: .fload 1 :: .fstore 6 :: .fconst 0 :: .fstore 7 :: .fconst 1065353216 :: .fstore 8 ::
      .iconst 0 :: .istore 9 :: ColorKt_Color_prog.drop 94 := by jvm_rfl
  rw [hdrop78, show f2r + 135 = (f2r + 119) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_iconst, colorExt_step_ishl, colorExt_step_ior, colorExt_step_fload]
  have hl2_1 : locs2 1 = .f32 g := by
    rw [hpres2 1 (by decide)]; simp [setLocal, hpres1 1 (by decide)]
  rw [hl2_1, colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst,
    colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Clamp 3 (green) at pc = 94, base = 6 -> pc = 120
  refine colorExt_clamp_block_cont (pc := 94) (base := 6) (f := 90)
    (rest := ColorKt_Color_prog.drop 120) (x := g) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ (f2r + 119) (by omega)
  intro locs3 hpres3 f3 hf3
  obtain ⟨f3r, rfl⟩ := Nat.exists_eq_add_of_le' hf3
  have hdrop120 : ColorKt_Color_prog.drop 120 =
      .fconst 1132396544 :: .fmul :: .fconst 1056964608 :: .fadd :: .f2i :: .iconst 8 :: .ishl ::
      .ior :: .fload 2 :: .fstore 6 :: .fconst 0 :: .fstore 7 :: .fconst 1065353216 :: .fstore 8 ::
      .iconst 0 :: .istore 9 :: ColorKt_Color_prog.drop 136 := by jvm_rfl
  rw [hdrop120, show f3r + 90 = (f3r + 74) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_iconst, colorExt_step_ishl, colorExt_step_ior, colorExt_step_fload]
  have hl3_2 : locs3 2 = .f32 b := by
    rw [hpres3 2 (by decide)]; simp [setLocal, hpres2 2 (by decide), hpres1 2 (by decide)]
  rw [hl3_2, colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst,
    colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Clamp 4 (blue) at pc = 136, base = 6 -> pc = 162
  refine colorExt_clamp_block_cont (pc := 136) (base := 6) (f := 40)
    (rest := ColorKt_Color_prog.drop 162) (x := b) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ (f3r + 74) (by omega)
  intro locs4 _hpres4 f4 hf4
  obtain ⟨f4r, rfl⟩ := Nat.exists_eq_add_of_le' hf4
  have hdrop162 : ColorKt_Color_prog.drop 162 =
      [.fconst 1132396544, .fmul, .fconst 1056964608, .fadd, .f2i, .ior, .istore 5, .iload 5,
       .i2l, .invokestatic "kotlin/ULong" "constructor-impl" "(J)J", .iconst 32, .lshl,
       .invokestatic "kotlin/ULong" "constructor-impl" "(J)J",
       .invokestatic "androidx/compose/ui/graphics/Color" "constructor-impl" "(J)J",
       .lreturn] ++ ColorKt_Color_prog.drop 177 := by jvm_rfl
  rw [hdrop162]
  dsimp only [List.cons_append, List.nil_append]
  rw [show f4r + 40 = (f4r + 26) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_ior, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_i2l (by simp), colorExt_step_ulongCtor, colorExt_step_iconst,
    colorExt_step_lshl, colorExt_step_ulongCtor, colorExt_step_colorCtor,
    colorExt_signExtend_u32_shl32]
  have hs24 : (24 : UInt32) &&& 31 = 24 := rfl
  have hs16 : (16 : UInt32) &&& 31 = 16 := rfl
  have hs8 : (8 : UInt32) &&& 31 = 8 := rfl
  rw [hs24, hs16, hs8]
  exact colorExt_runRes_return_i64 (by omega)

theorem colorKt_color_nonSrgb_equiv (r g b a : Float32) (cs : ColorExtSpace) (env : ColorExtEnv)
    (hsrgb : cs.isSrgb = false) (hcomp : cs.componentCount = 3) (hid : cs.id ≠ 4294967295) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 600 ColorKt_Color_prog
        (colorExtInitState
          [(0, .f32 r), (1, .f32 g), (2, .f32 b), (3, .f32 a), (4, .ext (.colorSpace cs))]
          {} env) =
        some (.i64 (colorExtColor r g b a cs), endSt) := by
  have hspec : colorExtColor r g b a cs = colorExtColorNonSrgb r g b a cs := by
    simp [colorExtColor, hsrgb]
  rw [hspec]
  apply colorExt_start_fast (fuel := 600) (prog := ColorKt_Color_prog)
    (instrs := .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "isSrgb" "()Z" ::
      .ifeq 177 :: ColorKt_Color_prog.drop 3) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (600 : Nat) = 597 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨0 + 1 + 1, [.i32 (if cs.isSrgb then 1 else 0)],
      setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0) 0 (.f32 r)) 1 (.f32 g))
        2 (.f32 b)) 3 (.f32 a)) 4 (.ext (.colorSpace cs)), {}, env⟩) rfl (by simp) rfl rfl]
  simp only [hsrgb, Bool.false_eq_true, ↓reduceIte]
  rw [runJvmResFast_ifeq_branch colorExtHooks rfl]
  -- 177..182: getComponentCount == 3 -> goto 184
  have hdrop177 : ColorKt_Color_prog.drop 177 =
      .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getComponentCount" "()I" ::
      .iconst 3 :: .if_icmpne 183 :: .iconst 1 :: .goto 184 :: ColorKt_Color_prog.drop 183 := by jvm_rfl
  rw [hdrop177, show (597 : Nat) = 591 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨177 + 1 + 1, [.i32 cs.componentCount],
      setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0) 0 (.f32 r)) 1 (.f32 g))
        2 (.f32 b)) 3 (.f32 a)) 4 (.ext (.colorSpace cs)), {}, env⟩) rfl (by simp) rfl rfl]
  rw [colorExt_step_iconst, runJvmResFast_if_icmpne_fallthrough colorExtHooks hcomp,
    colorExt_step_iconst, runJvmResFast_goto colorExtHooks]
  -- 184..188: istore 5; iconst 0; istore 6; iload 5; ifne 193
  have hdrop184 : ColorKt_Color_prog.drop 184 =
      .istore 5 :: .iconst 0 :: .istore 6 :: .iload 5 :: .ifne 193 :: ColorKt_Color_prog.drop 189 := by jvm_rfl
  rw [hdrop184, show (591 : Nat) = 586 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show (5 : Nat) ≠ 6 by decide, ↓reduceIte]
  rw [runJvmResFast_ifne_branch colorExtHooks (by decide : ((1 : UInt32) == 0) = false)]
  -- 193..201: nop; aload 4; getId; istore 5; iload 5; iconst -1; if_icmpeq 202; iconst 1; goto 203
  have hdrop193 : ColorKt_Color_prog.drop 193 =
      .nop :: .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace"
        "getId$org_jetbrains_compose_ui_ui_graphics" "()I" ::
      .istore 5 :: .iload 5 :: .iconst 4294967295 :: .if_icmpeq 202 ::
      .iconst 1 :: .goto 203 :: ColorKt_Color_prog.drop 202 := by jvm_rfl
  rw [hdrop193, show (586 : Nat) = 577 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_nop, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_getId, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_iconst, runJvmResFast_if_icmpeq_fallthrough colorExtHooks hid,
    colorExt_step_iconst, runJvmResFast_goto colorExtHooks]
  -- 203..207: istore 6; iconst 0; istore 7; iload 6; ifne 212
  have hdrop203 : ColorKt_Color_prog.drop 203 =
      .istore 6 :: .iconst 0 :: .istore 7 :: .iload 6 :: .ifne 212 :: ColorKt_Color_prog.drop 208 := by jvm_rfl
  rw [hdrop203, show (577 : Nat) = 572 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
  rw [runJvmResFast_ifne_branch colorExtHooks (by decide : ((1 : UInt32) == 0) = false)]
  -- 212..224: prep clamp R (base = 7)
  have hdrop212 : ColorKt_Color_prog.drop 212 =
      .nop :: .fload 0 :: .fstore 7 :: .aload 4 :: .iconst 0 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMinValue" "(I)F" ::
      .fstore 8 :: .aload 4 :: .iconst 0 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMaxValue" "(I)F" ::
      .fstore 9 :: .iconst 0 :: .istore 10 :: ColorKt_Color_prog.drop 225 := by jvm_rfl
  rw [hdrop212, show (572 : Nat) = 559 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_nop, colorExt_step_fload]
  simp only [setLocal, show (0 : Nat) ≠ 7 by decide, show (0 : Nat) ≠ 6 by decide,
    show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 6 by decide,
    show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_getMinValue, colorExt_step_fstore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 8 by decide, show (4 : Nat) ≠ 7 by decide,
    show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_getMaxValue, colorExt_step_fstore, colorExt_step_iconst,
    colorExt_step_istore]
  -- Clamp R at pc = 225, base = 7 -> pc = 251
  refine colorExt_clamp_block_cont (pc := 225) (base := 7) (f := 530)
    (rest := ColorKt_Color_prog.drop 251) (x := r) (lo := cs.min0) (hi := cs.max0)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ 559 (by decide)
  intro locs1 hpres1 f1 hf1
  obtain ⟨f1r, rfl⟩ := Nat.exists_eq_add_of_le' hf1
  have hdrop251 : ColorKt_Color_prog.drop 251 =
      .fstore 7 :: .nop :: .iconst 0 :: .istore 8 :: .fload 7 :: ColorKt_Color_prog.drop 256 := by jvm_rfl
  rw [hdrop251, show f1r + 530 = (f1r + 525) + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fstore, colorExt_step_nop, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_fload]
  simp only [setLocal, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
  -- Float32 -> Float16 for R at pc = 256, b = 9 -> pc = 360
  refine colorExt_float32ToFloat16_cont (pc := 256) (b := 9) (f := 440)
    (rest := ColorKt_Color_prog.drop 360)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) ?_ (f1r + 525) (by omega)
  intro locs2 hpres2 f2 hf2
  obtain ⟨f2r, rfl⟩ := Nat.exists_eq_add_of_le' hf2
  have hl2_1 : locs2 1 = .f32 g := by
    rw [hpres2 1 (by decide)]; simp [setLocal, hpres1 1 (by decide)]
  have hl2_2 : locs2 2 = .f32 b := by
    rw [hpres2 2 (by decide)]; simp [setLocal, hpres1 2 (by decide)]
  have hl2_3 : locs2 3 = .f32 a := by
    rw [hpres2 3 (by decide)]; simp [setLocal, hpres1 3 (by decide)]
  have hl2_4 : locs2 4 = .ext (.colorSpace cs) := by
    rw [hpres2 4 (by decide)]; simp [setLocal, hpres1 4 (by decide)]
  have hl2_5 : locs2 5 = .i32 cs.id := by
    rw [hpres2 5 (by decide)]; simp [setLocal, hpres1 5 (by decide)]
  -- 360..372: istore 6 (r16); prep clamp G (base = 8)
  have hdrop360 : ColorKt_Color_prog.drop 360 =
      .istore 6 :: .fload 1 :: .fstore 8 :: .aload 4 :: .iconst 1 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMinValue" "(I)F" ::
      .fstore 9 :: .aload 4 :: .iconst 1 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMaxValue" "(I)F" ::
      .fstore 10 :: .iconst 0 :: .istore 11 :: ColorKt_Color_prog.drop 373 := by jvm_rfl
  rw [hdrop360, show f2r + 440 = (f2r + 427) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (1 : Nat) ≠ 6 by decide, ↓reduceIte, hl2_1]
  rw [colorExt_step_fstore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 8 by decide, show (4 : Nat) ≠ 6 by decide, ↓reduceIte, hl2_4]
  rw [colorExt_step_iconst, colorExt_step_getMinValue, colorExt_step_fstore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 9 by decide, show (4 : Nat) ≠ 8 by decide,
    show (4 : Nat) ≠ 6 by decide, ↓reduceIte, hl2_4]
  rw [colorExt_step_iconst, colorExt_step_getMaxValue, colorExt_step_fstore, colorExt_step_iconst,
    colorExt_step_istore]
  -- Clamp G at pc = 373, base = 8 -> pc = 399
  refine colorExt_clamp_block_cont (pc := 373) (base := 8) (f := 400)
    (rest := ColorKt_Color_prog.drop 399) (x := g) (lo := cs.min1) (hi := cs.max1)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ (f2r + 427) (by omega)
  intro locs3 hpres3 f3 hf3
  obtain ⟨f3r, rfl⟩ := Nat.exists_eq_add_of_le' hf3
  have hdrop399 : ColorKt_Color_prog.drop 399 =
      .fstore 8 :: .nop :: .iconst 0 :: .istore 9 :: .fload 8 :: ColorKt_Color_prog.drop 404 := by jvm_rfl
  rw [hdrop399, show f3r + 400 = (f3r + 395) + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fstore, colorExt_step_nop, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_fload]
  simp only [setLocal, show (8 : Nat) ≠ 9 by decide, ↓reduceIte]
  -- Float32 -> Float16 for G at pc = 404, b = 10 -> pc = 508
  refine colorExt_float32ToFloat16_cont (pc := 404) (b := 10) (f := 310)
    (rest := ColorKt_Color_prog.drop 508)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) ?_ (f3r + 395) (by omega)
  intro locs4 hpres4 f4 hf4
  obtain ⟨f4r, rfl⟩ := Nat.exists_eq_add_of_le' hf4
  have hl4_2 : locs4 2 = .f32 b := by
    rw [hpres4 2 (by decide)]; simp [setLocal, hpres3 2 (by decide), hl2_2]
  have hl4_3 : locs4 3 = .f32 a := by
    rw [hpres4 3 (by decide)]; simp [setLocal, hpres3 3 (by decide), hl2_3]
  have hl4_4 : locs4 4 = .ext (.colorSpace cs) := by
    rw [hpres4 4 (by decide)]; simp [setLocal, hpres3 4 (by decide), hl2_4]
  have hl4_5 : locs4 5 = .i32 cs.id := by
    rw [hpres4 5 (by decide)]; simp [setLocal, hpres3 5 (by decide), hl2_5]
  have hl4_6 : locs4 6 = .i32 (colorExtFloat32ToFloat16 (colorExtClampF32 r cs.min0 cs.max0)) := by
    rw [hpres4 6 (by decide)]; simp [setLocal, hpres3 6 (by decide)]
  -- 508..520: istore 7 (g16); prep clamp B (base = 9)
  have hdrop508 : ColorKt_Color_prog.drop 508 =
      .istore 7 :: .fload 2 :: .fstore 9 :: .aload 4 :: .iconst 2 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMinValue" "(I)F" ::
      .fstore 10 :: .aload 4 :: .iconst 2 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getMaxValue" "(I)F" ::
      .fstore 11 :: .iconst 0 :: .istore 12 :: ColorKt_Color_prog.drop 521 := by jvm_rfl
  rw [hdrop508, show f4r + 310 = (f4r + 297) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (2 : Nat) ≠ 7 by decide, ↓reduceIte, hl4_2]
  rw [colorExt_step_fstore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 9 by decide, show (4 : Nat) ≠ 7 by decide, ↓reduceIte, hl4_4]
  rw [colorExt_step_iconst, colorExt_step_getMinValue, colorExt_step_fstore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 10 by decide, show (4 : Nat) ≠ 9 by decide,
    show (4 : Nat) ≠ 7 by decide, ↓reduceIte, hl4_4]
  rw [colorExt_step_iconst, colorExt_step_getMaxValue, colorExt_step_fstore, colorExt_step_iconst,
    colorExt_step_istore]
  -- Clamp B at pc = 521, base = 9 -> pc = 547
  refine colorExt_clamp_block_cont (pc := 521) (base := 9) (f := 270)
    (rest := ColorKt_Color_prog.drop 547) (x := b) (lo := cs.min2) (hi := cs.max2)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ (f4r + 297) (by omega)
  intro locs5 hpres5 f5 hf5
  obtain ⟨f5r, rfl⟩ := Nat.exists_eq_add_of_le' hf5
  have hdrop547 : ColorKt_Color_prog.drop 547 =
      .fstore 9 :: .nop :: .iconst 0 :: .istore 10 :: .fload 9 :: ColorKt_Color_prog.drop 552 := by jvm_rfl
  rw [hdrop547, show f5r + 270 = (f5r + 265) + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fstore, colorExt_step_nop, colorExt_step_iconst, colorExt_step_istore,
    colorExt_step_fload]
  simp only [setLocal, show (9 : Nat) ≠ 10 by decide, ↓reduceIte]
  -- Float32 -> Float16 for B at pc = 552, b = 11 -> pc = 656
  refine colorExt_float32ToFloat16_cont (pc := 552) (b := 11) (f := 180)
    (rest := ColorKt_Color_prog.drop 656)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) ?_ (f5r + 265) (by omega)
  intro locs6 hpres6 f6 hf6
  obtain ⟨f6r, rfl⟩ := Nat.exists_eq_add_of_le' hf6
  have hl6_3 : locs6 3 = .f32 a := by
    rw [hpres6 3 (by decide)]; simp [setLocal, hpres5 3 (by decide), hl4_3]
  have hl6_5 : locs6 5 = .i32 cs.id := by
    rw [hpres6 5 (by decide)]; simp [setLocal, hpres5 5 (by decide), hl4_5]
  have hl6_6 : locs6 6 = .i32 (colorExtFloat32ToFloat16 (colorExtClampF32 r cs.min0 cs.max0)) := by
    rw [hpres6 6 (by decide)]; simp [setLocal, hpres5 6 (by decide), hl4_6]
  have hl6_7 : locs6 7 = .i32 (colorExtFloat32ToFloat16 (colorExtClampF32 g cs.min1 cs.max1)) := by
    rw [hpres6 7 (by decide)]; simp [setLocal, hpres5 7 (by decide)]
  -- 656..664: istore 8 (b16); prep clamp A (base = 10)
  have hdrop656 : ColorKt_Color_prog.drop 656 =
      .istore 8 :: .fload 3 :: .fstore 10 :: .fconst 0 :: .fstore 11 ::
      .fconst 1065353216 :: .fstore 12 :: .iconst 0 :: .istore 13 ::
      ColorKt_Color_prog.drop 665 := by jvm_rfl
  rw [hdrop656, show f6r + 180 = (f6r + 171) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (3 : Nat) ≠ 8 by decide, ↓reduceIte, hl6_3]
  rw [colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst,
    colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Clamp A at pc = 665, base = 10 -> pc = 691
  refine colorExt_clamp_block_cont (pc := 665) (base := 10) (f := 140)
    (rest := ColorKt_Color_prog.drop 691) (x := a) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ (f6r + 171) (by omega)
  intro locs7 hpres7 f7 hf7
  obtain ⟨f7r, rfl⟩ := Nat.exists_eq_add_of_le' hf7
  have hdrop691 : ColorKt_Color_prog.drop 691 =
      .fconst 1149222912 :: .fmul :: .fconst 1056964608 :: .fadd :: .f2i :: .istore 9 :: .nop ::
      ColorKt_Color_prog.drop 698 := by jvm_rfl
  rw [hdrop691, show f7r + 140 = (f7r + 133) + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_istore, colorExt_step_nop]
  exact colorExt_nonSrgb_pack_epilogue (pc := 698) (rSlot := 6) (gSlot := 7) (bSlot := 8)
    (aSlot := 9) (idSlot := 5) (by jvm_rfl)
    (by simp [setLocal, hpres7 6 (by decide), hl6_6])
    (by simp [setLocal, hpres7 7 (by decide), hl6_7])
    (by simp [setLocal, hpres7 8 (by decide)])
    (by simp [setLocal]; rfl)
    (by simp [setLocal, hpres7 5 (by decide), hl6_5])
    (by omega)

theorem colorKt_color_default_equiv
    (r g b a : Float32) (cs : ColorExtSpace) (mask : UInt32) (env : ColorExtEnv) :
    let effA := if (mask &&& 8) != 0 then colorExtOneF32 else a
    let effCs := if (mask &&& 16) != 0 then colorExtSrgbSpace else cs
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 30 ColorKt_Color_default_prog
        (colorExtInitState
          [(0, .f32 r), (1, .f32 g), (2, .f32 b), (3, .f32 a),
            (4, .ext (.colorSpace cs)), (5, .i32 mask), (6, .null)]
          {} env) =
        some (.i64 (colorExtColor r g b effA effCs), endSt) := by
  intro effA effCs
  apply colorExt_start_fast (fuel := 30) (prog := ColorKt_Color_default_prog)
    (instrs := .iload 5 :: .iconst 8 :: .iand :: .ifeq 6 :: .fconst 1065353216 :: .fstore 3 ::
      ColorKt_Color_default_prog.drop 6) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  let retVal : ColorExtVal := .i64 (colorExtColor r g b effA effCs)
  have h14 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 10 →
      locs 0 = .f32 r → locs 1 = .f32 g → locs 2 = .f32 b →
      locs 3 = .f32 effA → locs 4 = .ext (.colorSpace effCs) →
      ∃ endSt,
        runJvmResFast colorExtHooks f ColorKt_Color_default_prog 14
          (ColorKt_Color_default_prog.drop 14) ⟨14, [], locs, {}, env⟩ = some (retVal, endSt) := by
    intro f locs hf h0 h1 h2 h3 h4
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hdrop14 : ColorKt_Color_default_prog.drop 14 =
        [.fload 0, .fload 1, .fload 2, .fload 3, .aload 4,
         .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color"
           "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J", .lreturn] := rfl
    rw [hdrop14, show fr + 10 = (fr + 4) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [colorExt_step_fload, h0, colorExt_step_fload, h1, colorExt_step_fload, h2,
      colorExt_step_fload, h3, colorExt_step_aload, h4,
      colorExt_step_single (st' := ⟨14 + 1 + 1 + 1 + 1 + 1 + 1, [retVal], locs, {}, env⟩)
        rfl (by simp) rfl rfl]
    exact colorExt_runRes_return_i64 (by omega)
  have h6 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 20 →
      locs 0 = .f32 r → locs 1 = .f32 g → locs 2 = .f32 b →
      locs 3 = .f32 effA → locs 4 = .ext (.colorSpace cs) → locs 5 = .i32 mask →
      ∃ endSt,
        runJvmResFast colorExtHooks f ColorKt_Color_default_prog 6
          (ColorKt_Color_default_prog.drop 6) ⟨6, [], locs, {}, env⟩ = some (retVal, endSt) := by
    intro f locs hf h0 h1 h2 h3 h4 h5
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hdrop6 : ColorKt_Color_default_prog.drop 6 =
        .iload 5 :: .iconst 16 :: .iand :: .ifeq 14 ::
        .getstatic "androidx/compose/ui/graphics/colorspace/ColorSpaces" "INSTANCE"
          "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;" ::
        .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpaces" "getSrgb"
          "()Landroidx/compose/ui/graphics/colorspace/Rgb;" ::
        .checkcast "androidx/compose/ui/graphics/colorspace/ColorSpace" ::
        .astore 4 :: ColorKt_Color_default_prog.drop 14 := rfl
    rw [hdrop6, show fr + 20 = (fr + 17) + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, h5, colorExt_step_iconst, colorExt_step_iand]
    by_cases hcs : mask &&& 16 = 0
    · rw [show fr + 17 = (fr + 16) + 1 by omega, runJvmResFast_ifeq_branch colorExtHooks hcs]
      have hC : cs = effCs := by simp [effCs, hcs]
      exact h14 (fr + 16) locs (by omega) h0 h1 h2 h3 (by rw [h4, hC])
    · have hcsNe : ((mask &&& 16) == 0) = false := beq_false_of_ne hcs
      rw [show fr + 17 = (fr + 12) + 1 + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hcsNe,
        colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1, [.ext .colorSpacesInstance], locs, {}, env⟩)
          rfl (by simp) rfl rfl,
        colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1 + 1, [.ext (.colorSpace colorExtSrgbSpace)], locs, {}, env⟩)
          rfl (by simp) rfl rfl,
        colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1 + 1 + 1, [.ext (.colorSpace colorExtSrgbSpace)], locs, {}, env⟩)
          rfl (by simp) rfl rfl,
        colorExt_step_astore]
      have hC : colorExtSrgbSpace = effCs := by simp [effCs, hcs]
      exact h14 (fr + 12) _ (by omega) (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, h3]) (by simp [setLocal, hC])
  rw [show (30 : Nat) = 27 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iload]; simp only [setLocal, show (5 : Nat) ≠ 6 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand]
  by_cases ha : mask &&& 8 = 0
  · rw [show (27 : Nat) = 26 + 1 by decide, runJvmResFast_ifeq_branch colorExtHooks ha]
    have hA : a = effA := by simp [effA, ha]
    exact h6 26 _ (by decide) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])
      (by simp [setLocal, hA]) (by simp [setLocal]) (by simp [setLocal])
  · have haNe : ((mask &&& 8) == 0) = false := beq_false_of_ne ha
    rw [show (27 : Nat) = 24 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifeq_fallthrough colorExtHooks haNe, colorExt_step_fconst, colorExt_step_fstore]
    have hA : Float32.ofBits 1065353216 = effA := by simp [effA, ha, colorExtOneF32]
    exact h6 24 _ (by decide) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])
      (by simp [setLocal, hA]) (by simp [setLocal]) (by simp [setLocal])

theorem colorKt_uncheckedColor_srgb_equiv (r g b a : Float32) (cs : ColorExtSpace) (env : ColorExtEnv)
    (hsrgb : cs.isSrgb = true) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 60 ColorKt_UncheckedColor_prog
        (colorExtInitState
          [(0, .f32 r), (1, .f32 g), (2, .f32 b), (3, .f32 a), (4, .ext (.colorSpace cs))]
          {} env) =
        some (.i64 (colorExtUncheckedColor r g b a cs), endSt) := by
  have hspec : colorExtUncheckedColor r g b a cs = colorExtUncheckedColorSrgb r g b a := by
    simp [colorExtUncheckedColor, hsrgb]
  rw [hspec]
  apply colorExt_start_fast (fuel := 60) (prog := ColorKt_UncheckedColor_prog)
    (instrs := .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "isSrgb" "()Z" ::
      .ifeq 45 :: .fload 3 :: .fconst 1132396544 :: .fmul :: .fconst 1056964608 :: .fadd ::
      .f2i :: .iconst 24 :: .ishl :: .fload 0 :: .fconst 1132396544 :: .fmul ::
      .fconst 1056964608 :: .fadd :: .f2i :: .iconst 16 :: .ishl :: .ior ::
      .fload 1 :: .fconst 1132396544 :: .fmul :: .fconst 1056964608 :: .fadd ::
      .f2i :: .iconst 8 :: .ishl :: .ior :: .fload 2 :: .fconst 1132396544 :: .fmul ::
      .fconst 1056964608 :: .fadd :: .f2i :: .ior :: .istore 5 :: .iload 5 :: .i2l ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" :: .iconst 32 :: .lshl ::
      .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .invokestatic "androidx/compose/ui/graphics/Color" "constructor-impl" "(J)J" ::
      .lreturn :: ColorKt_UncheckedColor_prog.drop 45) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (60 : Nat) = 16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨0 + 1 + 1, [.i32 (if cs.isSrgb then 1 else 0)],
      setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0) 0 (.f32 r)) 1 (.f32 g))
        2 (.f32 b)) 3 (.f32 a)) 4 (.ext (.colorSpace cs)), {}, env⟩) rfl (by simp) rfl rfl]
  simp only [hsrgb, ↓reduceIte]
  rw [runJvmResFast_ifeq_fallthrough colorExtHooks (by decide : ((1 : UInt32) == 0) = false)]
  rw [colorExt_step_fload]; simp only [setLocal, show (3 : Nat) ≠ 4 by decide, ↓reduceIte]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_iconst, colorExt_step_ishl, colorExt_step_fload]
  simp only [setLocal, show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_iconst, colorExt_step_ishl, colorExt_step_ior, colorExt_step_fload]
  simp only [setLocal, show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 3 by decide,
    show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_iconst, colorExt_step_ishl, colorExt_step_ior, colorExt_step_fload]
  simp only [setLocal, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 3 by decide, ↓reduceIte]
  rw [colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_ior, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_i2l (by simp), colorExt_step_ulongCtor, colorExt_step_iconst,
    colorExt_step_lshl, colorExt_step_ulongCtor, colorExt_step_colorCtor,
    colorExt_signExtend_u32_shl32]
  have hs24 : (24 : UInt32) &&& 31 = 24 := rfl
  have hs16 : (16 : UInt32) &&& 31 = 16 := rfl
  have hs8 : (8 : UInt32) &&& 31 = 8 := rfl
  rw [hs24, hs16, hs8]
  exact colorExt_runRes_return_i64 (by decide)

theorem colorKt_uncheckedColor_nonSrgb_equiv (r g b a : Float32) (cs : ColorExtSpace) (env : ColorExtEnv)
    (hsrgb : cs.isSrgb = false) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 400 ColorKt_UncheckedColor_prog
        (colorExtInitState
          [(0, .f32 r), (1, .f32 g), (2, .f32 b), (3, .f32 a), (4, .ext (.colorSpace cs))]
          {} env) =
        some (.i64 (colorExtUncheckedColor r g b a cs), endSt) := by
  have hspec : colorExtUncheckedColor r g b a cs = colorExtUncheckedColorNonSrgb r g b a cs := by
    simp [colorExtUncheckedColor, hsrgb]
  rw [hspec]
  apply colorExt_start_fast (fuel := 400) (prog := ColorKt_UncheckedColor_prog)
    (instrs := .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "isSrgb" "()Z" ::
      .ifeq 45 :: ColorKt_UncheckedColor_prog.drop 3) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (400 : Nat) = 397 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_single (st' := ⟨0 + 1 + 1, [.i32 (if cs.isSrgb then 1 else 0)],
      setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0) 0 (.f32 r)) 1 (.f32 g))
        2 (.f32 b)) 3 (.f32 a)) 4 (.ext (.colorSpace cs)), {}, env⟩) rfl (by simp) rfl rfl]
  simp only [hsrgb, Bool.false_eq_true, ↓reduceIte]
  rw [runJvmResFast_ifeq_branch colorExtHooks rfl]
  have hdrop45 : ColorKt_UncheckedColor_prog.drop 45 =
      .fload 0 :: .fstore 6 :: .iconst 0 :: .istore 7 :: .fload 6 ::
      ColorKt_UncheckedColor_prog.drop 50 := by jvm_rfl
  rw [hdrop45, show (397 : Nat) = 392 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_fload]
  simp only [setLocal, show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
  -- Float32 -> Float16 for R at pc = 50, b = 8 -> pc = 154
  refine colorExt_float32ToFloat16_cont (pc := 50) (b := 8) (f := 310)
    (rest := ColorKt_UncheckedColor_prog.drop 154)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) ?_ 392 (by decide)
  intro locs1 hpres1 f1 hf1
  obtain ⟨f1r, rfl⟩ := Nat.exists_eq_add_of_le' hf1
  have hl1_1 : locs1 1 = .f32 g := by rw [hpres1 1 (by decide)]; simp [setLocal]
  have hl1_2 : locs1 2 = .f32 b := by rw [hpres1 2 (by decide)]; simp [setLocal]
  have hl1_3 : locs1 3 = .f32 a := by rw [hpres1 3 (by decide)]; simp [setLocal]
  have hl1_4 : locs1 4 = .ext (.colorSpace cs) := by rw [hpres1 4 (by decide)]; simp [setLocal]
  have hdrop154 : ColorKt_UncheckedColor_prog.drop 154 =
      .istore 5 :: .fload 1 :: .fstore 7 :: .iconst 0 :: .istore 8 :: .fload 7 ::
      ColorKt_UncheckedColor_prog.drop 160 := by jvm_rfl
  rw [hdrop154, show f1r + 310 = (f1r + 304) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (1 : Nat) ≠ 5 by decide, ↓reduceIte, hl1_1]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
  -- Float32 -> Float16 for G at pc = 160, b = 9 -> pc = 264
  refine colorExt_float32ToFloat16_cont (pc := 160) (b := 9) (f := 220)
    (rest := ColorKt_UncheckedColor_prog.drop 264)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) ?_ (f1r + 304) (by omega)
  intro locs2 hpres2 f2 hf2
  obtain ⟨f2r, rfl⟩ := Nat.exists_eq_add_of_le' hf2
  have hl2_2 : locs2 2 = .f32 b := by rw [hpres2 2 (by decide)]; simp [setLocal, hl1_2]
  have hl2_3 : locs2 3 = .f32 a := by rw [hpres2 3 (by decide)]; simp [setLocal, hl1_3]
  have hl2_4 : locs2 4 = .ext (.colorSpace cs) := by rw [hpres2 4 (by decide)]; simp [setLocal, hl1_4]
  have hl2_5 : locs2 5 = .i32 (colorExtFloat32ToFloat16 r) := by
    rw [hpres2 5 (by decide)]; simp [setLocal]
  have hdrop264 : ColorKt_UncheckedColor_prog.drop 264 =
      .istore 6 :: .fload 2 :: .fstore 8 :: .iconst 0 :: .istore 9 :: .fload 8 ::
      ColorKt_UncheckedColor_prog.drop 270 := by jvm_rfl
  rw [hdrop264, show f2r + 220 = (f2r + 214) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (2 : Nat) ≠ 6 by decide, ↓reduceIte, hl2_2]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_fload]
  simp only [setLocal, show (8 : Nat) ≠ 9 by decide, ↓reduceIte]
  -- Float32 -> Float16 for B at pc = 270, b = 10 -> pc = 374
  refine colorExt_float32ToFloat16_cont (pc := 270) (b := 10) (f := 120)
    (rest := ColorKt_UncheckedColor_prog.drop 374)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) ?_ (f2r + 214) (by omega)
  intro locs3 hpres3 f3 hf3
  obtain ⟨f3r, rfl⟩ := Nat.exists_eq_add_of_le' hf3
  have hl3_3 : locs3 3 = .f32 a := by rw [hpres3 3 (by decide)]; simp [setLocal, hl2_3]
  have hl3_4 : locs3 4 = .ext (.colorSpace cs) := by rw [hpres3 4 (by decide)]; simp [setLocal, hl2_4]
  have hl3_5 : locs3 5 = .i32 (colorExtFloat32ToFloat16 r) := by
    rw [hpres3 5 (by decide)]; simp [setLocal, hl2_5]
  have hl3_6 : locs3 6 = .i32 (colorExtFloat32ToFloat16 g) := by
    rw [hpres3 6 (by decide)]; simp [setLocal]
  have hdrop374 : ColorKt_UncheckedColor_prog.drop 374 =
      .istore 7 :: .fconst 0 :: .fload 3 :: .fconst 1065353216 ::
      .invokestatic "java/lang/Math" "min" "(FF)F" ::
      .invokestatic "java/lang/Math" "max" "(FF)F" ::
      .fconst 1149222912 :: .fmul :: .fconst 1056964608 :: .fadd :: .f2i :: .istore 8 ::
      .aload 4 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace"
        "getId$org_jetbrains_compose_ui_ui_graphics" "()I" ::
      .istore 9 :: .nop :: ColorKt_UncheckedColor_prog.drop 390 := by jvm_rfl
  rw [hdrop374, show f3r + 120 = (f3r + 104) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_istore, colorExt_step_fconst, colorExt_step_fload]
  simp only [setLocal, show (3 : Nat) ≠ 7 by decide, ↓reduceIte, hl3_3]
  rw [colorExt_step_fconst, colorExt_step_mathMin, colorExt_step_mathMax,
    colorExt_step_fconst, colorExt_step_fmul, colorExt_step_fconst, colorExt_step_fadd,
    colorExt_step_f2i, colorExt_step_istore, colorExt_step_aload]
  simp only [setLocal, show (4 : Nat) ≠ 8 by decide, show (4 : Nat) ≠ 7 by decide, ↓reduceIte, hl3_4]
  rw [colorExt_step_getId, colorExt_step_istore, colorExt_step_nop]
  exact colorExt_nonSrgb_pack_epilogue (pc := 390) (rSlot := 5) (gSlot := 6) (bSlot := 7)
    (aSlot := 8) (idSlot := 9) (by jvm_rfl)
    (by simp [setLocal, hl3_5])
    (by simp [setLocal, hl3_6])
    (by simp [setLocal])
    (by simp [setLocal]; rfl)
    (by simp [setLocal])
    (by omega)

theorem colorKt_uncheckedColor_default_equiv
    (r g b a : Float32) (cs : ColorExtSpace) (mask : UInt32) (env : ColorExtEnv) :
    let effA := if (mask &&& 8) != 0 then colorExtOneF32 else a
    let effCs := if (mask &&& 16) != 0 then colorExtSrgbSpace else cs
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 30 ColorKt_UncheckedColor_default_prog
        (colorExtInitState
          [(0, .f32 r), (1, .f32 g), (2, .f32 b), (3, .f32 a),
            (4, .ext (.colorSpace cs)), (5, .i32 mask), (6, .null)]
          {} env) =
        some (.i64 (colorExtUncheckedColor r g b effA effCs), endSt) := by
  intro effA effCs
  apply colorExt_start_fast (fuel := 30) (prog := ColorKt_UncheckedColor_default_prog)
    (instrs := .iload 5 :: .iconst 8 :: .iand :: .ifeq 6 :: .fconst 1065353216 :: .fstore 3 ::
      ColorKt_UncheckedColor_default_prog.drop 6) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  let retVal : ColorExtVal := .i64 (colorExtUncheckedColor r g b effA effCs)
  have h14 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 10 →
      locs 0 = .f32 r → locs 1 = .f32 g → locs 2 = .f32 b →
      locs 3 = .f32 effA → locs 4 = .ext (.colorSpace effCs) →
      ∃ endSt,
        runJvmResFast colorExtHooks f ColorKt_UncheckedColor_default_prog 14
          (ColorKt_UncheckedColor_default_prog.drop 14) ⟨14, [], locs, {}, env⟩ = some (retVal, endSt) := by
    intro f locs hf h0 h1 h2 h3 h4
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hdrop14 : ColorKt_UncheckedColor_default_prog.drop 14 =
        [.fload 0, .fload 1, .fload 2, .fload 3, .aload 4,
         .invokestatic "androidx/compose/ui/graphics/ColorKt" "UncheckedColor"
           "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J", .lreturn] := rfl
    rw [hdrop14, show fr + 10 = (fr + 4) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    rw [colorExt_step_fload, h0, colorExt_step_fload, h1, colorExt_step_fload, h2,
      colorExt_step_fload, h3, colorExt_step_aload, h4,
      colorExt_step_single (st' := ⟨14 + 1 + 1 + 1 + 1 + 1 + 1, [retVal], locs, {}, env⟩)
        rfl (by simp) rfl rfl]
    exact colorExt_runRes_return_i64 (by omega)
  have h6 : ∀ (f : Nat) (locs : Nat → ColorExtVal), f ≥ 20 →
      locs 0 = .f32 r → locs 1 = .f32 g → locs 2 = .f32 b →
      locs 3 = .f32 effA → locs 4 = .ext (.colorSpace cs) → locs 5 = .i32 mask →
      ∃ endSt,
        runJvmResFast colorExtHooks f ColorKt_UncheckedColor_default_prog 6
          (ColorKt_UncheckedColor_default_prog.drop 6) ⟨6, [], locs, {}, env⟩ = some (retVal, endSt) := by
    intro f locs hf h0 h1 h2 h3 h4 h5
    obtain ⟨fr, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hdrop6 : ColorKt_UncheckedColor_default_prog.drop 6 =
        .iload 5 :: .iconst 16 :: .iand :: .ifeq 14 ::
        .getstatic "androidx/compose/ui/graphics/colorspace/ColorSpaces" "INSTANCE"
          "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;" ::
        .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpaces" "getSrgb"
          "()Landroidx/compose/ui/graphics/colorspace/Rgb;" ::
        .checkcast "androidx/compose/ui/graphics/colorspace/ColorSpace" ::
        .astore 4 :: ColorKt_UncheckedColor_default_prog.drop 14 := rfl
    rw [hdrop6, show fr + 20 = (fr + 17) + 1 + 1 + 1 by omega]
    rw [colorExt_step_iload, h5, colorExt_step_iconst, colorExt_step_iand]
    by_cases hcs : mask &&& 16 = 0
    · rw [show fr + 17 = (fr + 16) + 1 by omega, runJvmResFast_ifeq_branch colorExtHooks hcs]
      have hC : cs = effCs := by simp [effCs, hcs]
      exact h14 (fr + 16) locs (by omega) h0 h1 h2 h3 (by rw [h4, hC])
    · have hcsNe : ((mask &&& 16) == 0) = false := beq_false_of_ne hcs
      rw [show fr + 17 = (fr + 12) + 1 + 1 + 1 + 1 + 1 by omega]
      rw [runJvmResFast_ifeq_fallthrough colorExtHooks hcsNe,
        colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1, [.ext .colorSpacesInstance], locs, {}, env⟩)
          rfl (by simp) rfl rfl,
        colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1 + 1, [.ext (.colorSpace colorExtSrgbSpace)], locs, {}, env⟩)
          rfl (by simp) rfl rfl,
        colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1 + 1 + 1, [.ext (.colorSpace colorExtSrgbSpace)], locs, {}, env⟩)
          rfl (by simp) rfl rfl,
        colorExt_step_astore]
      have hC : colorExtSrgbSpace = effCs := by simp [effCs, hcs]
      exact h14 (fr + 12) _ (by omega) (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, h3]) (by simp [setLocal, hC])
  rw [show (30 : Nat) = 27 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iload]; simp only [setLocal, show (5 : Nat) ≠ 6 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand]
  by_cases ha : mask &&& 8 = 0
  · rw [show (27 : Nat) = 26 + 1 by decide, runJvmResFast_ifeq_branch colorExtHooks ha]
    have hA : a = effA := by simp [effA, ha]
    exact h6 26 _ (by decide) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])
      (by simp [setLocal, hA]) (by simp [setLocal]) (by simp [setLocal])
  · have haNe : ((mask &&& 8) == 0) = false := beq_false_of_ne ha
    rw [show (27 : Nat) = 24 + 1 + 1 + 1 by decide]
    rw [runJvmResFast_ifeq_fallthrough colorExtHooks haNe, colorExt_step_fconst, colorExt_step_fstore]
    have hA : Float32.ofBits 1065353216 = effA := by simp [effA, ha, colorExtOneF32]
    exact h6 24 _ (by decide) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])
      (by simp [setLocal, hA]) (by simp [setLocal]) (by simp [setLocal])

theorem colorKt_color_1_equiv (argb : UInt32) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 ColorKt_Color_1_prog
        (colorExtInitState [(0, .i32 argb)] {} env) =
        some (.i64 (argb.toUInt64 <<< 32), endSt) := by
  rw [← colorExt_signExtend_u32_shl32 argb]
  jvm_prove

theorem colorKt_color_2_equiv (argb : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 15 ColorKt_Color_2_prog
        (colorExtInitState [(0, .i64 argb)] {} env) =
        some (.i64 (argb <<< 32), endSt) := by
  jvm_prove

theorem colorKt_color_3_equiv (r g b a : UInt32) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 30 ColorKt_Color_3_prog
        (colorExtInitState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a)] {} env) =
        some (.i64 ((colorExtPackRgba32 r g b a).toUInt64 <<< 32), endSt) := by
  jvm_prove

theorem colorKt_color_default_1_equiv (r g b a mask : UInt32) (env : ColorExtEnv) :
    let effA := if (mask &&& 8) != 0 then 255 else a
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 20 ColorKt_Color_default_1_prog
        (colorExtInitState
          [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a), (4, .i32 mask), (5, .null)]
          {} env) =
        some (.i64 ((colorExtPackRgba32 r g b effA).toUInt64 <<< 32), endSt) := by
  intro effA
  apply colorExt_start_fast (fuel := 20) (prog := ColorKt_Color_default_1_prog)
    (instrs := [.iload 4, .iconst 8, .iand, .ifeq 6, .iconst 255, .istore 3,
      .iload 0, .iload 1, .iload 2, .iload 3,
      .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color" "(IIII)J", .lreturn]) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (20 : Nat) = 17 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iload]; simp only [setLocal, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_iconst, colorExt_step_iand]
  by_cases ha : mask &&& 8 = 0
  · rw [show (17 : Nat) = 11 + 1 + 1 + 1 + 1 + 1 + 1 by decide,
      runJvmResFast_ifeq_branch colorExtHooks ha]
    have hdrop6 : ColorKt_Color_default_1_prog.drop 6 =
        [.iload 0, .iload 1, .iload 2, .iload 3,
         .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color" "(IIII)J", .lreturn] := rfl
    rw [hdrop6, colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_single (st' := ⟨6 + 1 + 1 + 1 + 1 + 1,
        [.i64 ((colorExtPackRgba32 r g b a).toUInt64 <<< 32)],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0)
          0 (.i32 r)) 1 (.i32 g)) 2 (.i32 b)) 3 (.i32 a)) 4 (.i32 mask)) 5 .null, {}, env⟩)
        rfl (by simp) rfl rfl]
    have hA : a = effA := by simp [effA, ha]
    rw [hA]
    exact colorExt_runRes_return_i64 (by decide)
  · have haNe : ((mask &&& 8) == 0) = false := beq_false_of_ne ha
    rw [show (17 : Nat) = 9 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide,
      runJvmResFast_ifeq_fallthrough colorExtHooks haNe, colorExt_step_iconst, colorExt_step_istore]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_iload]; simp only [setLocal, ↓reduceIte]
    rw [colorExt_step_single (st' := ⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
        [.i64 ((colorExtPackRgba32 r g b 255).toUInt64 <<< 32)],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (fun _ => .i32 0)
          0 (.i32 r)) 1 (.i32 g)) 2 (.i32 b)) 3 (.i32 a)) 4 (.i32 mask)) 5 .null) 3 (.i32 255),
        {}, env⟩) rfl (by simp) rfl rfl]
    have hA : (255 : UInt32) = effA := by simp [effA, ha]
    rw [hA]
    exact colorExt_runRes_return_i64 (by decide)

theorem colorKt_lerp_equiv (start stop : UInt64) (fraction : Float32) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 120 ColorKt_lerp_prog
        (colorExtInitState [(0, .i64 start), (2, .i64 stop), (4, .f32 fraction)] {} env) =
        some (.i64 (colorExtLerp env start stop fraction), endSt) := by
  apply colorExt_start_fast (fuel := 120) (prog := ColorKt_lerp_prog)
    (instrs := .getstatic "androidx/compose/ui/graphics/colorspace/ColorSpaces" "INSTANCE"
        "Landroidx/compose/ui/graphics/colorspace/ColorSpaces;" ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpaces" "getOklab"
        "()Landroidx/compose/ui/graphics/colorspace/ColorSpace;" ::
      .astore 5 :: .lload 0 :: .aload 5 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "convert-vNxB06k"
        "(JLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J" ::
      .lstore 6 :: .lload 2 :: .aload 5 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "convert-vNxB06k"
        "(JLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J" ::
      .lstore 8 :: .lload 6 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" :: .fstore 10 ::
      .lload 6 :: .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" :: .fstore 11 ::
      .lload 6 :: .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" :: .fstore 12 ::
      .lload 6 :: .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" :: .fstore 13 ::
      .lload 8 :: .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" :: .fstore 14 ::
      .lload 8 :: .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" :: .fstore 15 ::
      .lload 8 :: .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" :: .fstore 16 ::
      .lload 8 :: .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" :: .fstore 17 ::
      .fload 4 :: .fstore 19 :: .fconst 0 :: .fstore 20 :: .fconst 1065353216 :: .fstore 21 ::
      .iconst 0 :: .istore 22 :: ColorKt_lerp_prog.drop 43) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  let sc := colorExtConvert env start colorExtOklabSpace
  let ec := colorExtConvert env stop colorExtOklabSpace
  rw [show (120 : Nat) = 77 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_getstatic_cs, colorExt_step_getOklab, colorExt_step_astore, colorExt_step_lload]
  simp only [setLocal, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_convert, colorExt_step_lstore, colorExt_step_lload]
  simp only [setLocal, show (2 : Nat) ≠ 6 by decide, show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 4 by decide, ↓reduceIte]
  rw [colorExt_step_aload]; simp only [setLocal, show (5 : Nat) ≠ 6 by decide, ↓reduceIte]
  rw [colorExt_step_convert, colorExt_step_lstore, colorExt_step_lload]
  simp only [setLocal, show (6 : Nat) ≠ 8 by decide, ↓reduceIte]
  rw [colorExt_step_getAlpha, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (6 : Nat) ≠ 10 by decide, show (6 : Nat) ≠ 8 by decide, ↓reduceIte]
  rw [colorExt_step_getRed, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (6 : Nat) ≠ 11 by decide, show (6 : Nat) ≠ 10 by decide, show (6 : Nat) ≠ 8 by decide, ↓reduceIte]
  rw [colorExt_step_getGreen, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (6 : Nat) ≠ 12 by decide, show (6 : Nat) ≠ 11 by decide, show (6 : Nat) ≠ 10 by decide, show (6 : Nat) ≠ 8 by decide, ↓reduceIte]
  rw [colorExt_step_getBlue, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (8 : Nat) ≠ 13 by decide, show (8 : Nat) ≠ 12 by decide, show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 10 by decide, ↓reduceIte]
  rw [colorExt_step_getAlpha, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (8 : Nat) ≠ 14 by decide, show (8 : Nat) ≠ 13 by decide, show (8 : Nat) ≠ 12 by decide, show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 10 by decide, ↓reduceIte]
  rw [colorExt_step_getRed, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (8 : Nat) ≠ 15 by decide, show (8 : Nat) ≠ 14 by decide, show (8 : Nat) ≠ 13 by decide, show (8 : Nat) ≠ 12 by decide, show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 10 by decide, ↓reduceIte]
  rw [colorExt_step_getGreen, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (8 : Nat) ≠ 16 by decide, show (8 : Nat) ≠ 15 by decide, show (8 : Nat) ≠ 14 by decide, show (8 : Nat) ≠ 13 by decide, show (8 : Nat) ≠ 12 by decide, show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 10 by decide, ↓reduceIte]
  rw [colorExt_step_getBlue, colorExt_step_fstore, colorExt_step_fload]
  simp only [setLocal, show (4 : Nat) ≠ 17 by decide, show (4 : Nat) ≠ 16 by decide, show (4 : Nat) ≠ 15 by decide, show (4 : Nat) ≠ 14 by decide, show (4 : Nat) ≠ 13 by decide, show (4 : Nat) ≠ 12 by decide, show (4 : Nat) ≠ 11 by decide, show (4 : Nat) ≠ 10 by decide, show (4 : Nat) ≠ 8 by decide, show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst,
    colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Clamp fraction at pc = 43, base = 19 -> pc = 69
  refine colorExt_clamp_block_cont (pc := 43) (base := 19) (f := 45)
    (rest := ColorKt_lerp_prog.drop 69) (x := fraction) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ 77 (by decide)
  intro locs1 hpres1 f1 hf1
  obtain ⟨f1r, rfl⟩ := Nat.exists_eq_add_of_le' hf1
  have hdrop69 : ColorKt_lerp_prog.drop 69 =
      [.fstore 18, .fload 11, .fload 15, .fload 18,
       .invokestatic "androidx/compose/ui/util/MathHelpersKt" "lerp" "(FFF)F",
       .fload 12, .fload 16, .fload 18,
       .invokestatic "androidx/compose/ui/util/MathHelpersKt" "lerp" "(FFF)F",
       .fload 13, .fload 17, .fload 18,
       .invokestatic "androidx/compose/ui/util/MathHelpersKt" "lerp" "(FFF)F",
       .fload 10, .fload 14, .fload 18,
       .invokestatic "androidx/compose/ui/util/MathHelpersKt" "lerp" "(FFF)F",
       .aload 5,
       .invokestatic "androidx/compose/ui/graphics/ColorKt" "UncheckedColor"
         "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
       .lstore 19, .lload 19, .lload 2,
       .invokestatic "androidx/compose/ui/graphics/Color" "getColorSpace-impl"
         "(J)Landroidx/compose/ui/graphics/colorspace/ColorSpace;",
       .invokestatic "androidx/compose/ui/graphics/Color" "convert-vNxB06k"
         "(JLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
       .lreturn] := by jvm_rfl
  rw [hdrop69, show f1r + 45 = (f1r + 21) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  have hl2 : locs1 2 = .i64 stop := by rw [hpres1 2 (by decide)]; simp [setLocal]
  have hl5 : locs1 5 = .ext (.colorSpace colorExtOklabSpace) := by rw [hpres1 5 (by decide)]; simp [setLocal]
  have hl10 : locs1 10 = .f32 (colorExtGetAlpha sc) := by rw [hpres1 10 (by decide)]; simp [setLocal, sc]
  have hl11 : locs1 11 = .f32 (colorExtGetRed sc) := by rw [hpres1 11 (by decide)]; simp [setLocal, sc]
  have hl12 : locs1 12 = .f32 (colorExtGetGreen sc) := by rw [hpres1 12 (by decide)]; simp [setLocal, sc]
  have hl13 : locs1 13 = .f32 (colorExtGetBlue sc) := by rw [hpres1 13 (by decide)]; simp [setLocal, sc]
  have hl14 : locs1 14 = .f32 (colorExtGetAlpha ec) := by rw [hpres1 14 (by decide)]; simp [setLocal, ec]
  have hl15 : locs1 15 = .f32 (colorExtGetRed ec) := by rw [hpres1 15 (by decide)]; simp [setLocal, ec]
  have hl16 : locs1 16 = .f32 (colorExtGetGreen ec) := by rw [hpres1 16 (by decide)]; simp [setLocal, ec]
  have hl17 : locs1 17 = .f32 (colorExtGetBlue ec) := by rw [hpres1 17 (by decide)]; simp [setLocal, ec]
  rw [colorExt_step_fstore, colorExt_step_fload]; simp only [setLocal, show (11 : Nat) ≠ 18 by decide, ↓reduceIte, hl11]
  rw [colorExt_step_fload]; simp only [setLocal, show (15 : Nat) ≠ 18 by decide, ↓reduceIte, hl15]
  rw [colorExt_step_fload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lerp, colorExt_step_fload]; simp only [setLocal, show (12 : Nat) ≠ 18 by decide, ↓reduceIte, hl12]
  rw [colorExt_step_fload]; simp only [setLocal, show (16 : Nat) ≠ 18 by decide, ↓reduceIte, hl16]
  rw [colorExt_step_fload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lerp, colorExt_step_fload]; simp only [setLocal, show (13 : Nat) ≠ 18 by decide, ↓reduceIte, hl13]
  rw [colorExt_step_fload]; simp only [setLocal, show (17 : Nat) ≠ 18 by decide, ↓reduceIte, hl17]
  rw [colorExt_step_fload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lerp, colorExt_step_fload]; simp only [setLocal, show (10 : Nat) ≠ 18 by decide, ↓reduceIte, hl10]
  rw [colorExt_step_fload]; simp only [setLocal, show (14 : Nat) ≠ 18 by decide, ↓reduceIte, hl14]
  rw [colorExt_step_fload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lerp, colorExt_step_aload]; simp only [setLocal, show (5 : Nat) ≠ 18 by decide, ↓reduceIte, hl5]
  rw [colorExt_step_uncheckedColor, colorExt_step_lstore, colorExt_step_lload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_lload]; simp only [setLocal, show (2 : Nat) ≠ 19 by decide, show (2 : Nat) ≠ 18 by decide, ↓reduceIte, hl2]
  rw [colorExt_step_getColorSpace, colorExt_step_convert]
  exact colorExt_runRes_return_i64 (by omega)

theorem colorKt_compositeOver_equiv (fg bg : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 170 ColorKt_compositeOver_prog
        (colorExtInitState [(0, .i64 fg), (2, .i64 bg)] {} env) =
        some (.i64 (colorExtCompositeOver env fg bg), endSt) := by
  apply colorExt_start_fast (fuel := 170) (prog := ColorKt_compositeOver_prog)
    (instrs := .lload 0 :: .lload 2 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getColorSpace-impl"
        "(J)Landroidx/compose/ui/graphics/colorspace/ColorSpace;" ::
      .invokestatic "androidx/compose/ui/graphics/Color" "convert-vNxB06k"
        "(JLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J" ::
      .lstore 4 :: .lload 2 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" :: .fstore 6 ::
      .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" :: .fstore 7 ::
      .fload 7 :: .fload 6 :: .fconst 1065353216 :: .fload 7 :: .fsub :: .fmul :: .fadd :: .fstore 8 ::
      .lload 4 :: .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" :: .fstore 10 ::
      .lload 2 :: .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" :: .fstore 11 ::
      .fload 7 :: .fstore 12 :: .fload 6 :: .fstore 13 :: .fload 8 :: .fstore 14 ::
      .iconst 0 :: .istore 15 :: ColorKt_compositeOver_prog.drop 33) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  let bgCs := colorExtGetColorSpace env bg
  let fg' := colorExtConvert env fg bgCs
  let bgA := colorExtGetAlpha bg
  let fgA := colorExtGetAlpha fg'
  let a := fgA + bgA * (colorExtOneF32 - fgA)
  rw [show (170 : Nat) = 137 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_lload]; simp only [setLocal, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_lload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_getColorSpace, colorExt_step_convert, colorExt_step_lstore, colorExt_step_lload]
  simp only [setLocal, show (2 : Nat) ≠ 4 by decide, ↓reduceIte]
  rw [colorExt_step_getAlpha, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (4 : Nat) ≠ 6 by decide, ↓reduceIte]
  rw [colorExt_step_getAlpha, colorExt_step_fstore, colorExt_step_fload]
  simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_fload]; simp only [setLocal, show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
  rw [colorExt_step_fconst, colorExt_step_fload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_fsub, colorExt_step_fmul, colorExt_step_fadd, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (4 : Nat) ≠ 8 by decide, show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 6 by decide, ↓reduceIte]
  rw [colorExt_step_getRed, colorExt_step_fstore, colorExt_step_lload]
  simp only [setLocal, show (2 : Nat) ≠ 10 by decide, show (2 : Nat) ≠ 8 by decide, show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 6 by decide, show (2 : Nat) ≠ 4 by decide, ↓reduceIte]
  rw [colorExt_step_getRed, colorExt_step_fstore, colorExt_step_fload]
  simp only [setLocal, show (7 : Nat) ≠ 11 by decide, show (7 : Nat) ≠ 10 by decide, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_fload]
  simp only [setLocal, show (6 : Nat) ≠ 12 by decide, show (6 : Nat) ≠ 11 by decide, show (6 : Nat) ≠ 10 by decide, show (6 : Nat) ≠ 8 by decide, show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_fload]
  simp only [setLocal, show (8 : Nat) ≠ 13 by decide, show (8 : Nat) ≠ 12 by decide, show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 10 by decide, ↓reduceIte]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Composite R at pc = 33, base = 10 -> pc = 56
  refine colorExt_compComp_block_cont (pc := 33) (base := 10) (f := 110)
    (rest := ColorKt_compositeOver_prog.drop 56)
    (fgC := colorExtGetRed fg') (bgC := colorExtGetRed bg) (fgA := fgA) (bgA := bgA) (a := a)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal, fg', bgCs]) (by simp [setLocal]) (by simp [setLocal, fgA, fg', bgCs])
    (by simp [setLocal, bgA]) (by simp [setLocal, a, fgA, bgA, fg', bgCs, colorExtOneF32])
    ?_ 137 (by decide)
  intro f1 hf1
  obtain ⟨f1r, rfl⟩ := Nat.exists_eq_add_of_le' hf1
  have hdrop56 : ColorKt_compositeOver_prog.drop 56 =
      .fstore 9 :: .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" :: .fstore 11 ::
      .lload 2 :: .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" :: .fstore 12 ::
      .fload 7 :: .fstore 13 :: .fload 6 :: .fstore 14 :: .fload 8 :: .fstore 15 ::
      .iconst 0 :: .istore 16 :: ColorKt_compositeOver_prog.drop 71 := by jvm_rfl
  rw [hdrop56, show f1r + 110 = (f1r + 95) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fstore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getGreen, colorExt_step_fstore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getGreen, colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Composite G at pc = 71, base = 11 -> pc = 94
  refine colorExt_compComp_block_cont (pc := 71) (base := 11) (f := 70)
    (rest := ColorKt_compositeOver_prog.drop 94)
    (fgC := colorExtGetGreen fg') (bgC := colorExtGetGreen bg) (fgA := fgA) (bgA := bgA) (a := a)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal, fg', bgCs]) (by simp [setLocal]) (by simp [setLocal, fgA, fg', bgCs])
    (by simp [setLocal, bgA]) (by simp [setLocal, a, fgA, bgA, fg', bgCs, colorExtOneF32])
    ?_ (f1r + 95) (by omega)
  intro f2 hf2
  obtain ⟨f2r, rfl⟩ := Nat.exists_eq_add_of_le' hf2
  have hdrop94 : ColorKt_compositeOver_prog.drop 94 =
      .fstore 10 :: .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" :: .fstore 12 ::
      .lload 2 :: .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" :: .fstore 13 ::
      .fload 7 :: .fstore 14 :: .fload 6 :: .fstore 15 :: .fload 8 :: .fstore 16 ::
      .iconst 0 :: .istore 17 :: ColorKt_compositeOver_prog.drop 109 := by jvm_rfl
  rw [hdrop94, show f2r + 70 = (f2r + 55) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fstore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getBlue, colorExt_step_fstore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getBlue, colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fstore, colorExt_step_iconst, colorExt_step_istore]
  -- Composite B at pc = 109, base = 12 -> pc = 132
  refine colorExt_compComp_block_cont (pc := 109) (base := 12) (f := 20)
    (rest := ColorKt_compositeOver_prog.drop 132)
    (fgC := colorExtGetBlue fg') (bgC := colorExtGetBlue bg) (fgA := fgA) (bgA := bgA) (a := a)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal, fg', bgCs]) (by simp [setLocal]) (by simp [setLocal, fgA, fg', bgCs])
    (by simp [setLocal, bgA]) (by simp [setLocal, a, fgA, bgA, fg', bgCs, colorExtOneF32])
    ?_ (f2r + 55) (by omega)
  intro f3 hf3
  obtain ⟨f3r, rfl⟩ := Nat.exists_eq_add_of_le' hf3
  have hdrop132 : ColorKt_compositeOver_prog.drop 132 =
      [.fstore 11, .fload 9, .fload 10, .fload 11, .fload 8, .lload 2,
       .invokestatic "androidx/compose/ui/graphics/Color" "getColorSpace-impl"
         "(J)Landroidx/compose/ui/graphics/colorspace/ColorSpace;",
       .invokestatic "androidx/compose/ui/graphics/ColorKt" "UncheckedColor"
         "(FFFFLandroidx/compose/ui/graphics/colorspace/ColorSpace;)J",
       .lreturn] := by jvm_rfl
  rw [hdrop132, show f3r + 20 = (f3r + 12) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  rw [colorExt_step_fstore, colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_fload]; simp [setLocal]
  rw [colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getColorSpace, colorExt_step_uncheckedColor]
  exact colorExt_runRes_return_i64 (by omega)

theorem colorKt_compositeComponent_equiv (fgC bgC fgA bgA a : Float32) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 35 ColorKt_compositeComponent_prog
        (colorExtInitState
          [(0, .f32 fgC), (1, .f32 bgC), (2, .f32 fgA), (3, .f32 bgA), (4, .f32 a)]
          {} env) =
        some (.f32 (colorExtCompositeComponent fgC bgC fgA bgA a), endSt) := by
  apply colorExt_start_fast (fuel := 35) (prog := ColorKt_compositeComponent_prog)
    (instrs := .iconst 0 :: .istore 5 :: ColorKt_compositeComponent_prog.drop 2) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (35 : Nat) = 33 + 1 + 1 by decide]
  rw [colorExt_step_iconst, colorExt_step_istore]
  refine colorExt_compComp_block_cont (pc := 2) (base := 0) (f := 5)
    (rest := ColorKt_compositeComponent_prog.drop 25)
    (fgC := fgC) (bgC := bgC) (fgA := fgA) (bgA := bgA) (a := a)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal]) (by simp [setLocal])
    ?_ 33 (by decide)
  intro f1 hf1
  exact colorExt_runRes_return_f32 (by omega)

theorem colorKt_getComponents_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 35 ColorKt_getComponents_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.floatArray #[colorExtGetRed packed, colorExtGetGreen packed,
          colorExtGetBlue packed, colorExtGetAlpha packed]) := by
  jvm_prove

theorem colorKt_luminance_equiv (packed : UInt64) (env : ColorExtEnv)
    (hmodel : (colorExtGetColorSpace env packed).model = colorExtModelRgb)
    (hrgb : (colorExtGetColorSpace env packed).isRgb = true) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 120 ColorKt_luminance_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.f32 (colorExtLuminance env packed), endSt) := by
  apply colorExt_start_fast (fuel := 120) (prog := ColorKt_luminance_prog)
    (instrs := .lload 0 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getColorSpace-impl"
        "(J)Landroidx/compose/ui/graphics/colorspace/ColorSpace;" ::
      .astore 2 :: .aload 2 ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorSpace" "getModel-xdoWZVw" "()J" ::
      .getstatic "androidx/compose/ui/graphics/colorspace/ColorModel" "Companion"
        "Landroidx/compose/ui/graphics/colorspace/ColorModel$Companion;" ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/ColorModel$Companion" "getRgb-xdoWZVw" "()J" ::
      .invokestatic "androidx/compose/ui/graphics/colorspace/ColorModel" "equals-impl0" "(JJ)Z" ::
      .istore 3 :: .iconst 0 :: .istore 4 :: .iload 3 :: .ifne 21 ::
      ColorKt_luminance_prog.drop 13) rfl (by jvm_rfl)
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (120 : Nat) = 107 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_lload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_getColorSpace, colorExt_step_astore, colorExt_step_aload]; simp only [setLocal, ↓reduceIte]
  rw [colorExt_step_getModel, colorExt_step_getstatic_cm, colorExt_step_getRgbModel,
    colorExt_step_colorModelEq]
  simp only [hmodel, beq_self_eq_true, ↓reduceIte]
  rw [colorExt_step_istore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_iload]
  simp only [setLocal, show (3 : Nat) ≠ 4 by decide, ↓reduceIte]
  rw [runJvmResFast_ifne_branch colorExtHooks (by decide : ((1 : UInt32) == 0) = false)]
  have hdrop21 : ColorKt_luminance_prog.drop 21 =
      .nop :: .aload 2 ::
      .ldcStr "null cannot be cast to non-null type androidx.compose.ui.graphics.colorspace.Rgb" ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull" "(Ljava/lang/Object;Ljava/lang/String;)V" ::
      .aload 2 :: .checkcast "androidx/compose/ui/graphics/colorspace/Rgb" ::
      .invokevirtual "androidx/compose/ui/graphics/colorspace/Rgb"
        "getEotfFunc$org_jetbrains_compose_ui_ui_graphics"
        "()Landroidx/compose/ui/graphics/colorspace/DoubleFunction;" ::
      .astore 3 :: .aload 3 :: .lload 0 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" :: .f2d ::
      .invokeinterface "androidx/compose/ui/graphics/colorspace/DoubleFunction" "invoke" "(D)D" :: .dstore 4 ::
      .aload 3 :: .lload 0 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" :: .f2d ::
      .invokeinterface "androidx/compose/ui/graphics/colorspace/DoubleFunction" "invoke" "(D)D" :: .dstore 6 ::
      .aload 3 :: .lload 0 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" :: .f2d ::
      .invokeinterface "androidx/compose/ui/graphics/colorspace/DoubleFunction" "invoke" "(D)D" :: .dstore 8 ::
      .dconst 4596827742536767164 :: .dload 4 :: .dmul ::
      .dconst 4604617168452267173 :: .dload 6 :: .dmul :: .dadd ::
      .dconst 4589866978952703325 :: .dload 8 :: .dmul :: .dadd :: .d2f :: .fstore 10 ::
      .fconst 0 :: .fstore 11 :: .fconst 1065353216 :: .fstore 12 :: .iconst 0 :: .istore 13 ::
      ColorKt_luminance_prog.drop 66 := by jvm_rfl
  rw [hdrop21, show (107 : Nat) = 62 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_nop, colorExt_step_aload]; simp [setLocal]
  rw [colorExt_step_ldcStr, colorExt_step_checkNotNull_ext, colorExt_step_aload]; simp [setLocal]
  rw [colorExt_step_checkCast_rgb hrgb, colorExt_step_getEotfFunc hrgb, colorExt_step_astore,
    colorExt_step_aload]; simp [setLocal]
  rw [colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getRed, colorExt_step_f2d, colorExt_step_doubleFnInvoke, colorExt_step_dstore,
    colorExt_step_aload]; simp [setLocal]
  rw [colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getGreen, colorExt_step_f2d, colorExt_step_doubleFnInvoke, colorExt_step_dstore,
    colorExt_step_aload]; simp [setLocal]
  rw [colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_getBlue, colorExt_step_f2d, colorExt_step_doubleFnInvoke, colorExt_step_dstore,
    colorExt_step_dconst, colorExt_step_dload]; simp [setLocal]
  rw [colorExt_step_dmul, colorExt_step_dconst, colorExt_step_dload]; simp [setLocal]
  rw [colorExt_step_dmul, colorExt_step_dadd, colorExt_step_dconst, colorExt_step_dload]; simp [setLocal]
  rw [colorExt_step_dmul, colorExt_step_dadd, colorExt_step_d2f, colorExt_step_fstore,
    colorExt_step_fconst, colorExt_step_fstore, colorExt_step_fconst, colorExt_step_fstore,
    colorExt_step_iconst, colorExt_step_istore]
  -- Clamp raw luminance at pc = 66, base = 10 -> pc = 92
  let cs := colorExtGetColorSpace env packed
  let rawLum := (colorExtLumRF64 * env.eotf cs.eotfId (colorExtGetRed packed).toFloat +
    colorExtLumGF64 * env.eotf cs.eotfId (colorExtGetGreen packed).toFloat +
    colorExtLumBF64 * env.eotf cs.eotfId (colorExtGetBlue packed).toFloat).toFloat32
  refine colorExt_clamp_block_cont (pc := 66) (base := 10) (f := 10)
    (rest := ColorKt_luminance_prog.drop 92) (x := rawLum) (lo := colorExtZeroF32) (hi := colorExtOneF32)
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) (by simp [setLocal]; rfl) ?_ 62 (by decide)
  intro locs1 _hpres1 f1 hf1
  exact colorExt_runRes_return_f32 (by omega)

theorem colorKt_toArgb_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 20 ColorKt_toArgb_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.i32 (colorExtToArgb env packed), endSt) := by
  jvm_prove

theorem colorKt_isSpecified_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 20 ColorKt_isSpecified_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.i32 (if packed == colorExtUnspecifiedBits then 0 else 1), endSt) := by
  apply colorExt_start_fast (fuel := 20) (prog := ColorKt_isSpecified_prog)
    (instrs := [.iconst 0, .istore 2, .lload 0, .lconst 16, .lcmp, .ifeq 8,
      .iconst 1, .goto 9, .iconst 0, .ireturn]) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (20 : Nat) = 15 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iconst, colorExt_step_istore, colorExt_step_lload]
  simp only [setLocal, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_lcmp]
  by_cases hu : packed = 16
  · have hcmp0 : (if packed == 16 then (0 : UInt32)
        else if packed.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1) = 0 := by simp [hu]
    rw [show (15 : Nat) = 13 + 1 + 1 by decide, runJvmResFast_ifeq_branch colorExtHooks hcmp0]
    have hdrop8 : ColorKt_isSpecified_prog.drop 8 = [.iconst 0, .ireturn] := rfl
    rw [hdrop8, colorExt_step_iconst]
    simp only [colorExtUnspecifiedBits, hu, beq_self_eq_true, ↓reduceIte]
    exact colorExt_runRes_return_i32 (by decide)
  · have hcmpNe : ((if packed == 16 then (0 : UInt32)
        else if packed.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hu
    rw [show (15 : Nat) = 12 + 1 + 1 + 1 by decide,
      runJvmResFast_ifeq_fallthrough colorExtHooks hcmpNe, colorExt_step_iconst,
      runJvmResFast_goto colorExtHooks]
    have hdrop9 : ColorKt_isSpecified_prog.drop 9 = [.ireturn] := rfl
    rw [hdrop9]
    simp only [colorExtUnspecifiedBits, beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
    exact colorExt_runRes_return_i32 (by decide)

theorem colorKt_isSpecified_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 ColorKt_isSpecified_8_81llA_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem colorKt_isUnspecified_equiv (packed : UInt64) (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 20 ColorKt_isUnspecified_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.i32 (if packed == colorExtUnspecifiedBits then 1 else 0), endSt) := by
  apply colorExt_start_fast (fuel := 20) (prog := ColorKt_isUnspecified_prog)
    (instrs := [.iconst 0, .istore 2, .lload 0, .lconst 16, .lcmp, .ifne 8,
      .iconst 1, .goto 9, .iconst 0, .ireturn]) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (20 : Nat) = 15 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iconst, colorExt_step_istore, colorExt_step_lload]
  simp only [setLocal, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  rw [colorExt_step_lconst, colorExt_step_lcmp]
  by_cases hu : packed = 16
  · have hcmp0 : (if packed == 16 then (0 : UInt32)
        else if packed.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1) = 0 := by simp [hu]
    rw [show (15 : Nat) = 12 + 1 + 1 + 1 by decide,
      runJvmResFast_ifne_fallthrough colorExtHooks hcmp0, colorExt_step_iconst,
      runJvmResFast_goto colorExtHooks]
    have hdrop9 : ColorKt_isUnspecified_prog.drop 9 = [.ireturn] := rfl
    rw [hdrop9]
    simp only [colorExtUnspecifiedBits, hu, beq_self_eq_true, ↓reduceIte]
    exact colorExt_runRes_return_i32 (by decide)
  · have hcmpNe : ((if packed == 16 then (0 : UInt32)
        else if packed.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
      rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hu
    rw [show (15 : Nat) = 13 + 1 + 1 by decide, runJvmResFast_ifne_branch colorExtHooks hcmpNe]
    have hdrop8 : ColorKt_isUnspecified_prog.drop 8 = [.iconst 0, .ireturn] := rfl
    rw [hdrop8, colorExt_step_iconst]
    simp only [colorExtUnspecifiedBits, beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
    exact colorExt_runRes_return_i32 (by decide)

theorem colorKt_isUnspecified_annotations_equiv (env : ColorExtEnv) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 10 ColorKt_isUnspecified_8_81llA_annotations_prog
        (colorExtInitState [] {} env) =
        some (.unit, endSt) := by
  jvm_prove

theorem colorKt_takeOrElse_specified_equiv (packed : UInt64) (fnId : Nat) (env : ColorExtEnv)
    (hspec : packed ≠ colorExtUnspecifiedBits) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 30 ColorKt_takeOrElse_prog
        (colorExtInitState [(0, .i64 packed), (2, .ext (.fn0 fnId))] {} env) =
        some (.i64 packed, endSt) := by
  apply colorExt_start_fast (fuel := 30) (prog := ColorKt_takeOrElse_prog)
    (instrs := [.iconst 0, .istore 3, .lload 0, .lstore 4, .iconst 0, .istore 6,
      .lload 4, .lconst 16, .lcmp, .ifeq 12, .iconst 1, .goto 13, .iconst 0, .ifeq 16,
      .lload 0, .goto 20, .aload 2,
      .invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;",
      .checkcast "androidx/compose/ui/graphics/Color",
      .invokevirtual "androidx/compose/ui/graphics/Color" "unbox-impl" "()J", .lreturn]) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (30 : Nat) = 21 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iconst, colorExt_step_istore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_lstore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_lconst, colorExt_step_lcmp]
  have hcmpNe : ((if packed == 16 then (0 : UInt32)
      else if packed.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1) == 0) = false := by
    rw [colorExt_lcmp_eq0]; exact beq_false_of_ne hspec
  rw [show (21 : Nat) = 15 + 1 + 1 + 1 + 1 + 1 + 1 by decide,
    runJvmResFast_ifeq_fallthrough colorExtHooks hcmpNe, colorExt_step_iconst,
    runJvmResFast_goto colorExtHooks]
  have hdrop13 : ColorKt_takeOrElse_prog.drop 13 =
      .ifeq 16 :: .lload 0 :: .goto 20 :: ColorKt_takeOrElse_prog.drop 16 := rfl
  rw [hdrop13, runJvmResFast_ifeq_fallthrough colorExtHooks (by decide : ((1 : UInt32) == 0) = false),
    colorExt_step_lload]; simp [setLocal]
  rw [runJvmResFast_goto colorExtHooks]
  have hdrop20 : ColorKt_takeOrElse_prog.drop 20 = [.lreturn] := rfl
  rw [hdrop20]
  exact colorExt_runRes_return_i64 (by decide)

theorem colorKt_takeOrElse_unspecified_equiv (fallback : UInt64) (fnId : Nat) (env : ColorExtEnv)
    (hcb : env.fn0Eval fnId = .heapRef 0) :
    ∃ endSt,
      Jvm.runJvmRes colorExtHooks 30 ColorKt_takeOrElse_prog
        (colorExtInitState [(0, .i64 colorExtUnspecifiedBits), (2, .ext (.fn0 fnId))]
          (colorExtColorHeap fallback) env) =
        some (.i64 fallback, endSt) := by
  apply colorExt_start_fast (fuel := 30) (prog := ColorKt_takeOrElse_prog)
    (instrs := [.iconst 0, .istore 3, .lload 0, .lstore 4, .iconst 0, .istore 6,
      .lload 4, .lconst 16, .lcmp, .ifeq 12, .iconst 1, .goto 13, .iconst 0, .ifeq 16,
      .lload 0, .goto 20, .aload 2,
      .invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;",
      .checkcast "androidx/compose/ui/graphics/Color",
      .invokevirtual "androidx/compose/ui/graphics/Color" "unbox-impl" "()J", .lreturn]) rfl rfl
  dsimp only [colorExtInitState, initJvmState, List.foldl]
  rw [show (30 : Nat) = 21 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_iconst, colorExt_step_istore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_lstore, colorExt_step_iconst, colorExt_step_istore, colorExt_step_lload]; simp [setLocal]
  rw [colorExt_step_lconst, colorExt_step_lcmp]
  have hcmp0 : (if colorExtUnspecifiedBits == 16 then (0 : UInt32)
      else if colorExtUnspecifiedBits.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1) = 0 := by
    decide
  rw [show (21 : Nat) = 18 + 1 + 1 + 1 by decide, runJvmResFast_ifeq_branch colorExtHooks hcmp0]
  have hdrop12 : ColorKt_takeOrElse_prog.drop 12 =
      .iconst 0 :: .ifeq 16 :: ColorKt_takeOrElse_prog.drop 14 := rfl
  rw [hdrop12, colorExt_step_iconst, runJvmResFast_ifeq_branch colorExtHooks rfl]
  have hdrop16 : ColorKt_takeOrElse_prog.drop 16 =
      [.aload 2,
       .invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;",
       .checkcast "androidx/compose/ui/graphics/Color",
       .invokevirtual "androidx/compose/ui/graphics/Color" "unbox-impl" "()J", .lreturn] := rfl
  rw [hdrop16, show (18 : Nat) = 14 + 1 + 1 + 1 + 1 by decide]
  rw [colorExt_step_aload]; simp [setLocal]
  rw [colorExt_step_fn0Invoke, hcb, colorExt_step_checkCast_colorHeap, colorExt_step_unbox_colorHeap]
  exact colorExt_runRes_return_i64 (by decide)

/-! ### Bridge Theorems: Compose `ColorKt` ↔ `ComposeJvm.Display.RGBA` Exact ARGB Round-Trips -/

private theorem colorExt_mask255_getElem (i : Nat) (hi : i < 32) :
    (255#32)[i] = decide (i < 8) := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change Nat.testBit (2 ^ 8 - 1) i = decide (i < 8)
  rw [Nat.testBit_two_pow_sub_one]

private theorem colorExt_mask255_8_getElem (i : Nat) (hi : i < 8) :
    (255#8)[i] = true := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change Nat.testBit (2 ^ 8 - 1) i = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]

private theorem colorExt_umod256_getElem (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (x % 256#32)[i] = (decide (i < 8) && x[i]) := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  change Nat.testBit (x.toNat % 2 ^ 8) i = (decide (i < 8) && x.toNat.testBit i)
  rw [Nat.testBit_mod_two_pow]

private theorem colorExt_shl32_ushr32_toUInt32 (argb : UInt32) :
    ((argb.toUInt64 <<< 32) >>> 32).toUInt32 = argb := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((BitVec.setWidth 64 argb.toBitVec <<< (32 : Nat)) >>> (32 : Nat)).setWidth 32).getLsbD i =
    argb.toBitVec.getLsbD i
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    hi, hadd, decide_true, Bool.true_and]
  have hge : ¬(32 + i < 32) := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp only [hge, decide_false, Bool.not_false, Bool.true_and, hsub,
    show i < 64 by omega, decide_true]

private theorem colorExt_shl32_and63 (argb : UInt32) :
    (argb.toUInt64 <<< 32) &&& 63 = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change ((BitVec.setWidth 64 argb.toBitVec <<< (32 : Nat)) &&& 63#64)[i] = (0#64)[i]
  by_cases hlt : i < 32
  · simp [BitVec.getElem_and, BitVec.getElem_shiftLeft, hlt]
  · have hmask : (63#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        change 63 < 2 ^ i
        omega)
    simp [BitVec.getElem_and, hmask]

theorem colorExt_rgba_fromArgb_toArgb (c : ComposeJvm.Display.RGBA) :
    ComposeJvm.Display.RGBA.fromArgb c.toArgb = c := by
  cases c with
  | mk r g b a =>
    simp only [ComposeJvm.Display.RGBA.fromArgb, ComposeJvm.Display.RGBA.toArgb]
    congr 1
    · apply UInt8.eq_of_toBitVec_eq; ext i hi
      simp [colorExt_mask255_8_getElem, hi, show 16 + i < 32 by omega,
        show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega,
        show 16 + i < 24 by omega, show 16 + i - 16 = i by omega,
        BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ 16 + i),
        BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ 16 + i - 8)]
    · apply UInt8.eq_of_toBitVec_eq; ext i hi
      simp [colorExt_mask255_8_getElem, hi, show 8 + i < 32 by omega,
        show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega,
        show 8 + i < 24 by omega, show 8 + i - 8 = i by omega]
    · apply UInt8.eq_of_toBitVec_eq; ext i hi
      simp [colorExt_mask255_8_getElem]
    · apply UInt8.eq_of_toBitVec_eq; ext i hi
      simp [colorExt_mask255_8_getElem, hi, show 24 + i < 32 by omega,
        show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
        show ¬(24 + i < 24) by omega, show 24 + i - 24 = i by omega,
        BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ 24 + i),
        BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ 24 + i - 8),
        BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ 24 + i - 16)]

theorem colorExt_rgba_toArgb_fromArgb (argb : UInt32) :
    (ComposeJvm.Display.RGBA.fromArgb argb).toArgb = argb := by
  simp only [ComposeJvm.Display.RGBA.fromArgb, ComposeJvm.Display.RGBA.toArgb]
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  by_cases h8 : i < 8
  · simp [colorExt_umod256_getElem, colorExt_mask255_getElem, h8,
      show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · have hi8 : i - 8 < 8 := by omega
      simp [colorExt_umod256_getElem, colorExt_mask255_getElem, h8, h16,
        show i < 24 by omega, hi8, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
    · by_cases h24 : i < 24
      · have hi16 : i - 16 < 8 := by omega
        simp [colorExt_umod256_getElem, colorExt_mask255_getElem, h8, h16, h24, hi16,
          show ¬(i - 8 < 8) by omega, show 16 + (i - 16) = i by omega,
          BitVec.getLsbD_eq_getElem hi]
      · have hi24 : i - 24 < 8 := by omega
        simp [colorExt_umod256_getElem, colorExt_mask255_getElem, h8, h16, h24, hi24,
          show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem colorExt_packRgba32_eq_rgba_toArgb (c : ComposeJvm.Display.RGBA) :
    colorExtPackRgba32 c.r.toUInt32 c.g.toUInt32 c.b.toUInt32 c.a.toUInt32 = c.toArgb := by
  have hmask : ∀ (u : UInt8), u.toUInt32 &&& 255 = u.toUInt32 := by
    intro u
    apply UInt32.eq_of_toBitVec_eq
    ext i hi
    by_cases h8 : i < 8
    · simp [BitVec.getElem_and, BitVec.getElem_setWidth, colorExt_mask255_getElem, h8]
    · simp [BitVec.getElem_and, BitVec.getElem_setWidth, colorExt_mask255_getElem, h8,
        BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ i)]
  simp only [colorExtPackRgba32, ComposeJvm.Display.RGBA.toArgb, hmask]

/-- End-to-end JVM bytecode round-trip: `ColorKt.Color(Int)` followed by `ColorKt.toArgb()`
preserves any 32-bit ARGB word identically (whenever color space ID `0` is sRGB). -/
theorem colorKt_color1_toArgb_roundtrip_equiv (argb : UInt32) (env : ColorExtEnv)
    (hsrgb0 : (env.spaceById 0).id = 0) :
    ∃ packed endSt1 endSt2,
      Jvm.runJvmRes colorExtHooks 15 ColorKt_Color_1_prog
        (colorExtInitState [(0, .i32 argb)] {} env) =
        some (.i64 packed, endSt1) ∧
      Jvm.runJvmRes colorExtHooks 20 ColorKt_toArgb_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.i32 argb, endSt2) := by
  obtain ⟨endSt1, h1⟩ := colorKt_color_1_equiv argb env
  obtain ⟨endSt2, h2⟩ := colorKt_toArgb_equiv (argb.toUInt64 <<< 32) env
  have htoArgb : colorExtToArgb env (argb.toUInt64 <<< 32) = argb := by
    simp only [colorExtToArgb, colorExtConvert, colorExtGetColorSpace,
      colorExt_shl32_and63, UInt64.toNat_zero, hsrgb0, colorExtSrgbSpace,
      beq_self_eq_true, ↓reduceIte]
    exact colorExt_shl32_ushr32_toUInt32 argb
  rw [htoArgb] at h2
  exact ⟨argb.toUInt64 <<< 32, endSt1, endSt2, h1, h2⟩

/-- End-to-end `LeanDisplay` RGBA round-trip through `ColorKt.Color(Int)` and `ColorKt.toArgb()`:
converting any `ComposeJvm.Display.RGBA` pixel via `RGBA.toArgb`, packing with `ColorKt_Color_1_prog`,
unpacking with `ColorKt_toArgb_prog`, and decoding via `RGBA.fromArgb` recovers the exact `RGBA`. -/
theorem colorKt_rgba_color1_toArgb_roundtrip_equiv (c : ComposeJvm.Display.RGBA) (env : ColorExtEnv)
    (hsrgb0 : (env.spaceById 0).id = 0) :
    ∃ packed argbOut endSt1 endSt2,
      Jvm.runJvmRes colorExtHooks 15 ColorKt_Color_1_prog
        (colorExtInitState [(0, .i32 c.toArgb)] {} env) =
        some (.i64 packed, endSt1) ∧
      Jvm.runJvmRes colorExtHooks 20 ColorKt_toArgb_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.i32 argbOut, endSt2) ∧
      ComposeJvm.Display.RGBA.fromArgb argbOut = c := by
  obtain ⟨packed, endSt1, endSt2, h1, h2⟩ := colorKt_color1_toArgb_roundtrip_equiv c.toArgb env hsrgb0
  exact ⟨packed, c.toArgb, endSt1, endSt2, h1, h2, colorExt_rgba_fromArgb_toArgb c⟩

/-- End-to-end `LeanDisplay` RGBA round-trip through 4-channel `ColorKt.Color(Int, Int, Int, Int)`
and `ColorKt.toArgb()`: matches `RGBA.toArgb` and `RGBA.fromArgb` bit-for-bit. -/
theorem colorKt_rgba_color3_toArgb_roundtrip_equiv (c : ComposeJvm.Display.RGBA) (env : ColorExtEnv)
    (hsrgb0 : (env.spaceById 0).id = 0) :
    ∃ packed argbOut endSt1 endSt2,
      Jvm.runJvmRes colorExtHooks 30 ColorKt_Color_3_prog
        (colorExtInitState
          [(0, .i32 c.r.toUInt32), (1, .i32 c.g.toUInt32),
            (2, .i32 c.b.toUInt32), (3, .i32 c.a.toUInt32)] {} env) =
        some (.i64 packed, endSt1) ∧
      Jvm.runJvmRes colorExtHooks 20 ColorKt_toArgb_prog
        (colorExtInitState [(0, .i64 packed)] {} env) =
        some (.i32 argbOut, endSt2) ∧
      argbOut = c.toArgb ∧
      ComposeJvm.Display.RGBA.fromArgb argbOut = c := by
  obtain ⟨endSt1, h1⟩ :=
    colorKt_color_3_equiv c.r.toUInt32 c.g.toUInt32 c.b.toUInt32 c.a.toUInt32 env
  rw [colorExt_packRgba32_eq_rgba_toArgb] at h1
  obtain ⟨endSt2, h2⟩ := colorKt_toArgb_equiv (c.toArgb.toUInt64 <<< 32) env
  have htoArgb : colorExtToArgb env (c.toArgb.toUInt64 <<< 32) = c.toArgb := by
    simp only [colorExtToArgb, colorExtConvert, colorExtGetColorSpace,
      colorExt_shl32_and63, UInt64.toNat_zero, hsrgb0, colorExtSrgbSpace,
      beq_self_eq_true, ↓reduceIte]
    exact colorExt_shl32_ushr32_toUInt32 c.toArgb
  rw [htoArgb] at h2
  exact ⟨c.toArgb.toUInt64 <<< 32, c.toArgb, endSt1, endSt2, h1, h2, rfl,
    colorExt_rgba_fromArgb_toArgb c⟩

end ExternalDeps.KotlinJvmVerification
