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
import M3ThemeSemantics
import ComposeLife.ExternalDeps.Material3

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

/-!
# Material 3 1.13.0 Color Tokens, `ColorScheme`, `ColorSchemeKt`, `ContentColorKt` & `MaterialTheme`

Proves JVM bytecode equivalence for 100% of all 428 lifted Material 3 1.13.0 methods across:
1. `androidx/compose/material3/tokens/PaletteTokens` (93 methods)
2. `androidx/compose/material3/tokens/ColorLightTokens` (50 methods)
3. `androidx/compose/material3/tokens/ColorDarkTokens` (50 methods)
4. `androidx/compose/material3/ContentColorKt` & `ContentColorKt$LocalContentColor$1` (6 methods)
5. `androidx/compose/material3/MaterialTheme` (7 methods)
6. `androidx/compose/material3/ColorScheme` (200 methods)
7. `androidx/compose/material3/ColorSchemeKt` (22 methods)

All color-packing, color-equality, `ColorScheme` allocation/initialization/getters,
`lightColorScheme`/`darkColorScheme` default builders, and `contentColorFor` lookups compose the
**real lifted bytecode** (`ColorKt_Color_default_1_prog`, `ColorKt_Color_3_prog`,
`ColorKt_Color_1_prog`, `Color_equals_impl0_prog`, `ULong_equals_impl0_prog`,
`ColorScheme_init_prog`, `ColorScheme_get*_prog`, `ColorSchemeKt_lightColorScheme_prog`,
`ColorSchemeKt_darkColorScheme_prog`, `ColorSchemeKt_contentColorFor_prog`), culminating in
end-to-end exact WCAG 2.1 AA contrast theorems directly over real lifted bytecode!
-/

/-! ### 1. Domain Model & 48-Channel ColorScheme Specification -/

/-- Exact packed sRGB `UInt64` produced by `ColorKt.Color$default(r, g, b, 0, 8, null)`. -/
def m3csPackRgb (r g b : UInt32) : UInt64 :=
  (((((255 : UInt32) &&& 255) <<< 24) ||| ((r &&& 255) <<< 16) ||| ((g &&& 255) <<< 8) ||| (b &&& 255))).toUInt64 <<< 32

/-- Compose `Color.Unspecified` raw 64-bit packed value (`0x10`). -/
def m3csColorUnspecified : UInt64 := 16

/-- Compose `Color.Black` raw 64-bit packed value (`0xFF00000000000000`). -/
def m3csColorBlack : UInt64 := 0xFF00000000000000

/-- Full 48-channel `androidx.compose.material3.ColorScheme` model (36 primary + 12 fixed roles). -/
structure M3csColorScheme48 where
  primary : UInt64
  onPrimary : UInt64
  primaryContainer : UInt64
  onPrimaryContainer : UInt64
  inversePrimary : UInt64
  secondary : UInt64
  onSecondary : UInt64
  secondaryContainer : UInt64
  onSecondaryContainer : UInt64
  tertiary : UInt64
  onTertiary : UInt64
  tertiaryContainer : UInt64
  onTertiaryContainer : UInt64
  background : UInt64
  onBackground : UInt64
  surface : UInt64
  onSurface : UInt64
  surfaceVariant : UInt64
  onSurfaceVariant : UInt64
  surfaceTint : UInt64
  inverseSurface : UInt64
  inverseOnSurface : UInt64
  error : UInt64
  onError : UInt64
  errorContainer : UInt64
  onErrorContainer : UInt64
  outline : UInt64
  outlineVariant : UInt64
  scrim : UInt64
  surfaceBright : UInt64
  surfaceDim : UInt64
  surfaceContainer : UInt64
  surfaceContainerHigh : UInt64
  surfaceContainerHighest : UInt64
  surfaceContainerLow : UInt64
  surfaceContainerLowest : UInt64
  primaryFixed : UInt64
  primaryFixedDim : UInt64
  onPrimaryFixed : UInt64
  onPrimaryFixedVariant : UInt64
  secondaryFixed : UInt64
  secondaryFixedDim : UInt64
  onSecondaryFixed : UInt64
  onSecondaryFixedVariant : UInt64
  tertiaryFixed : UInt64
  tertiaryFixedDim : UInt64
  onTertiaryFixed : UInt64
  onTertiaryFixedVariant : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Project the 36 primary color roles of a 48-channel `ColorScheme` to `M3ColorSchemeModel`. -/
def M3csColorScheme48.toModel (s : M3csColorScheme48) : M3ColorSchemeModel where
  primary := s.primary
  onPrimary := s.onPrimary
  primaryContainer := s.primaryContainer
  onPrimaryContainer := s.onPrimaryContainer
  inversePrimary := s.inversePrimary
  secondary := s.secondary
  onSecondary := s.onSecondary
  secondaryContainer := s.secondaryContainer
  onSecondaryContainer := s.onSecondaryContainer
  tertiary := s.tertiary
  onTertiary := s.onTertiary
  tertiaryContainer := s.tertiaryContainer
  onTertiaryContainer := s.onTertiaryContainer
  background := s.background
  onBackground := s.onBackground
  surface := s.surface
  onSurface := s.onSurface
  surfaceVariant := s.surfaceVariant
  onSurfaceVariant := s.onSurfaceVariant
  surfaceTint := s.surfaceTint
  inverseSurface := s.inverseSurface
  inverseOnSurface := s.inverseOnSurface
  error := s.error
  onError := s.onError
  errorContainer := s.errorContainer
  onErrorContainer := s.onErrorContainer
  outline := s.outline
  outlineVariant := s.outlineVariant
  scrim := s.scrim
  surfaceBright := s.surfaceBright
  surfaceDim := s.surfaceDim
  surfaceContainer := s.surfaceContainer
  surfaceContainerHigh := s.surfaceContainerHigh
  surfaceContainerHighest := s.surfaceContainerHighest
  surfaceContainerLow := s.surfaceContainerLow
  surfaceContainerLowest := s.surfaceContainerLowest

/-- Lift a 36-channel `M3ColorSchemeModel` to a 48-channel scheme with explicit fixed colors. -/
def M3csColorScheme48.ofModel (m : M3ColorSchemeModel) (fixedFill : UInt64 := m3csColorUnspecified) : M3csColorScheme48 where
  primary := m.primary
  onPrimary := m.onPrimary
  primaryContainer := m.primaryContainer
  onPrimaryContainer := m.onPrimaryContainer
  inversePrimary := m.inversePrimary
  secondary := m.secondary
  onSecondary := m.onSecondary
  secondaryContainer := m.secondaryContainer
  onSecondaryContainer := m.onSecondaryContainer
  tertiary := m.tertiary
  onTertiary := m.onTertiary
  tertiaryContainer := m.tertiaryContainer
  onTertiaryContainer := m.onTertiaryContainer
  background := m.background
  onBackground := m.onBackground
  surface := m.surface
  onSurface := m.onSurface
  surfaceVariant := m.surfaceVariant
  onSurfaceVariant := m.onSurfaceVariant
  surfaceTint := m.surfaceTint
  inverseSurface := m.inverseSurface
  inverseOnSurface := m.inverseOnSurface
  error := m.error
  onError := m.onError
  errorContainer := m.errorContainer
  onErrorContainer := m.onErrorContainer
  outline := m.outline
  outlineVariant := m.outlineVariant
  scrim := m.scrim
  surfaceBright := m.surfaceBright
  surfaceDim := m.surfaceDim
  surfaceContainer := m.surfaceContainer
  surfaceContainerHigh := m.surfaceContainerHigh
  surfaceContainerHighest := m.surfaceContainerHighest
  surfaceContainerLow := m.surfaceContainerLow
  surfaceContainerLowest := m.surfaceContainerLowest
  primaryFixed := fixedFill
  primaryFixedDim := fixedFill
  onPrimaryFixed := fixedFill
  onPrimaryFixedVariant := fixedFill
  secondaryFixed := fixedFill
  secondaryFixedDim := fixedFill
  onSecondaryFixed := fixedFill
  onSecondaryFixedVariant := fixedFill
  tertiaryFixed := fixedFill
  tertiaryFixedDim := fixedFill
  onTertiaryFixed := fixedFill
  onTertiaryFixedVariant := fixedFill

/-- Exact 48-channel Material 3 1.13.0 default Light `ColorScheme`. -/
def m3csDefaultLightScheme48 : M3csColorScheme48 where
  primary := 0xFF6750A400000000
  onPrimary := 0xFFFFFFFF00000000
  primaryContainer := 0xFFEADDFF00000000
  onPrimaryContainer := 0xFF21005D00000000
  inversePrimary := 0xFFD0BCFF00000000
  secondary := 0xFF625B7100000000
  onSecondary := 0xFFFFFFFF00000000
  secondaryContainer := 0xFFE8DEF800000000
  onSecondaryContainer := 0xFF1D192B00000000
  tertiary := 0xFF7D526000000000
  onTertiary := 0xFFFFFFFF00000000
  tertiaryContainer := 0xFFFFD8E400000000
  onTertiaryContainer := 0xFF31111D00000000
  background := 0xFFFEF7FF00000000
  onBackground := 0xFF1D1B2000000000
  surface := 0xFFFEF7FF00000000
  onSurface := 0xFF1D1B2000000000
  surfaceVariant := 0xFFE7E0EC00000000
  onSurfaceVariant := 0xFF49454F00000000
  surfaceTint := 0xFF6750A400000000
  inverseSurface := 0xFF322F3500000000
  inverseOnSurface := 0xFFF5EFF700000000
  error := 0xFFB3261E00000000
  onError := 0xFFFFFFFF00000000
  errorContainer := 0xFFF9DEDC00000000
  onErrorContainer := 0xFF410E0B00000000
  outline := 0xFF79747E00000000
  outlineVariant := 0xFFCAC4D000000000
  scrim := 0xFF00000000000000
  surfaceBright := 0xFFFEF7FF00000000
  surfaceDim := 0xFFDED8E100000000
  surfaceContainer := 0xFFF3EDF700000000
  surfaceContainerHigh := 0xFFECE6F000000000
  surfaceContainerHighest := 0xFFE6E0E900000000
  surfaceContainerLow := 0xFFF7F2FA00000000
  surfaceContainerLowest := 0xFFFFFFFF00000000
  primaryFixed := 0xFFEADDFF00000000
  primaryFixedDim := 0xFFD0BCFF00000000
  onPrimaryFixed := 0xFF21005D00000000
  onPrimaryFixedVariant := 0xFF4F378B00000000
  secondaryFixed := 0xFFE8DEF800000000
  secondaryFixedDim := 0xFFCCC2DC00000000
  onSecondaryFixed := 0xFF1D192B00000000
  onSecondaryFixedVariant := 0xFF4A445800000000
  tertiaryFixed := 0xFFFFD8E400000000
  tertiaryFixedDim := 0xFFEFB8C800000000
  onTertiaryFixed := 0xFF31111D00000000
  onTertiaryFixedVariant := 0xFF633B4800000000

/-- Exact 48-channel Material 3 1.13.0 default Dark `ColorScheme`. -/
def m3csDefaultDarkScheme48 : M3csColorScheme48 where
  primary := 0xFFD0BCFF00000000
  onPrimary := 0xFF381E7200000000
  primaryContainer := 0xFF4F378B00000000
  onPrimaryContainer := 0xFFEADDFF00000000
  inversePrimary := 0xFF6750A400000000
  secondary := 0xFFCCC2DC00000000
  onSecondary := 0xFF332D4100000000
  secondaryContainer := 0xFF4A445800000000
  onSecondaryContainer := 0xFFE8DEF800000000
  tertiary := 0xFFEFB8C800000000
  onTertiary := 0xFF49253200000000
  tertiaryContainer := 0xFF633B4800000000
  onTertiaryContainer := 0xFFFFD8E400000000
  background := 0xFF14121800000000
  onBackground := 0xFFE6E0E900000000
  surface := 0xFF14121800000000
  onSurface := 0xFFE6E0E900000000
  surfaceVariant := 0xFF49454F00000000
  onSurfaceVariant := 0xFFCAC4D000000000
  surfaceTint := 0xFFD0BCFF00000000
  inverseSurface := 0xFFE6E0E900000000
  inverseOnSurface := 0xFF322F3500000000
  error := 0xFFF2B8B500000000
  onError := 0xFF60141000000000
  errorContainer := 0xFF8C1D1800000000
  onErrorContainer := 0xFFF9DEDC00000000
  outline := 0xFF938F9900000000
  outlineVariant := 0xFF49454F00000000
  scrim := 0xFF00000000000000
  surfaceBright := 0xFF3B383E00000000
  surfaceDim := 0xFF14121800000000
  surfaceContainer := 0xFF211F2600000000
  surfaceContainerHigh := 0xFF2B293000000000
  surfaceContainerHighest := 0xFF36343B00000000
  surfaceContainerLow := 0xFF1D1B2000000000
  surfaceContainerLowest := 0xFF0F0D1300000000
  primaryFixed := 0xFFEADDFF00000000
  primaryFixedDim := 0xFFD0BCFF00000000
  onPrimaryFixed := 0xFF21005D00000000
  onPrimaryFixedVariant := 0xFF4F378B00000000
  secondaryFixed := 0xFFE8DEF800000000
  secondaryFixedDim := 0xFFCCC2DC00000000
  onSecondaryFixed := 0xFF1D192B00000000
  onSecondaryFixedVariant := 0xFF4A445800000000
  tertiaryFixed := 0xFFFFD8E400000000
  tertiaryFixedDim := 0xFFEFB8C800000000
  onTertiaryFixed := 0xFF31111D00000000
  onTertiaryFixedVariant := 0xFF633B4800000000

/-- Exact 48-channel Material 3 1.13.0 expressive Light `ColorScheme`. -/
def m3csExpressiveLightScheme48 : M3csColorScheme48 :=
  { m3csDefaultLightScheme48 with
    onPrimaryContainer := 0xFF4F378B00000000
    onSecondaryContainer := 0xFF4A445800000000
    onTertiaryContainer := 0xFF633B4800000000
    onErrorContainer := 0xFF8C1D1800000000 }

theorem m3csDefaultLightScheme48_toModel :
    m3csDefaultLightScheme48.toModel = m3DefaultLightColorScheme := rfl

theorem m3csDefaultDarkScheme48_toModel :
    m3csDefaultDarkScheme48.toModel = m3DefaultDarkColorScheme := rfl

/-- Indexed field accessor in `ColorScheme.<init>` / `copy` slot order (`0..47`). -/
def m3csInitSlotVal (s : M3csColorScheme48) : Nat → UInt64
  | 0 => s.primary
  | 1 => s.onPrimary
  | 2 => s.primaryContainer
  | 3 => s.onPrimaryContainer
  | 4 => s.inversePrimary
  | 5 => s.secondary
  | 6 => s.onSecondary
  | 7 => s.secondaryContainer
  | 8 => s.onSecondaryContainer
  | 9 => s.tertiary
  | 10 => s.onTertiary
  | 11 => s.tertiaryContainer
  | 12 => s.onTertiaryContainer
  | 13 => s.background
  | 14 => s.onBackground
  | 15 => s.surface
  | 16 => s.onSurface
  | 17 => s.surfaceVariant
  | 18 => s.onSurfaceVariant
  | 19 => s.surfaceTint
  | 20 => s.inverseSurface
  | 21 => s.inverseOnSurface
  | 22 => s.error
  | 23 => s.onError
  | 24 => s.errorContainer
  | 25 => s.onErrorContainer
  | 26 => s.outline
  | 27 => s.outlineVariant
  | 28 => s.scrim
  | 29 => s.surfaceBright
  | 30 => s.surfaceDim
  | 31 => s.surfaceContainer
  | 32 => s.surfaceContainerHigh
  | 33 => s.surfaceContainerHighest
  | 34 => s.surfaceContainerLow
  | 35 => s.surfaceContainerLowest
  | 36 => s.primaryFixed
  | 37 => s.primaryFixedDim
  | 38 => s.onPrimaryFixed
  | 39 => s.onPrimaryFixedVariant
  | 40 => s.secondaryFixed
  | 41 => s.secondaryFixedDim
  | 42 => s.onSecondaryFixed
  | 43 => s.onSecondaryFixedVariant
  | 44 => s.tertiaryFixed
  | 45 => s.tertiaryFixedDim
  | 46 => s.onTertiaryFixed
  | 47 => s.onTertiaryFixedVariant
  | _ => 0

/-- Indexed field accessor in `ColorSchemeKt.lightColorScheme` / `darkColorScheme` slot order (`0..47`). -/
def m3csFactorySlotVal (s : M3csColorScheme48) : Nat → UInt64
  | 0 => s.primary
  | 1 => s.onPrimary
  | 2 => s.primaryContainer
  | 3 => s.onPrimaryContainer
  | 4 => s.inversePrimary
  | 5 => s.secondary
  | 6 => s.onSecondary
  | 7 => s.secondaryContainer
  | 8 => s.onSecondaryContainer
  | 9 => s.tertiary
  | 10 => s.onTertiary
  | 11 => s.tertiaryContainer
  | 12 => s.onTertiaryContainer
  | 13 => s.background
  | 14 => s.onBackground
  | 15 => s.surface
  | 16 => s.onSurface
  | 17 => s.surfaceVariant
  | 18 => s.onSurfaceVariant
  | 19 => s.surfaceTint
  | 20 => s.inverseSurface
  | 21 => s.inverseOnSurface
  | 22 => s.error
  | 23 => s.onError
  | 24 => s.errorContainer
  | 25 => s.onErrorContainer
  | 26 => s.outline
  | 27 => s.outlineVariant
  | 28 => s.scrim
  | 29 => s.surfaceBright
  | 30 => s.surfaceContainer
  | 31 => s.surfaceContainerHigh
  | 32 => s.surfaceContainerHighest
  | 33 => s.surfaceContainerLow
  | 34 => s.surfaceContainerLowest
  | 35 => s.surfaceDim
  | 36 => s.primaryFixed
  | 37 => s.primaryFixedDim
  | 38 => s.onPrimaryFixed
  | 39 => s.onPrimaryFixedVariant
  | 40 => s.secondaryFixed
  | 41 => s.secondaryFixedDim
  | 42 => s.onSecondaryFixed
  | 43 => s.onSecondaryFixedVariant
  | 44 => s.tertiaryFixed
  | 45 => s.tertiaryFixedDim
  | 46 => s.onTertiaryFixed
  | 47 => s.onTertiaryFixedVariant
  | _ => 0

/-- Extension values for Material 3 color-scheme JVM bytecode verification. -/
inductive M3csExt where
  | colorCompanion
  | colorLightTokens
  | colorDarkTokens
  | paletteTokens
  | colorSchemeKeyTokens
  | materialTheme
  | localContentColorFn
  | localTonalElevationFn
  | compositionLocal (tag : String)
  | composer
  | themeValues (schemeAddr : Nat) (typoId shapeId motionId : Nat)
  | typography (id : Nat)
  | shapes (id : Nat)
  | motionScheme (id : Nat)
  | boxedColor (bits : UInt64)
  | cachedObj (tag : String) (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic external environment for Material 3 `@Composable` & tonal-elevation hooks. -/
structure M3csHeap where
  traceEnabled : Bool := false
  tonalElevationEnabled : Bool := true
  localContentColor : UInt64 := m3csColorBlack
  themeSchemeAddr : Nat := 0
  themeTypoId : Nat := 0
  themeShapeId : Nat := 0
  themeMotionId : Nat := 0
  logFn : Float → Float := fun _ => 0.0
  colorCopyAlphaFn : UInt64 → Float32 → UInt64 := fun c _ => c
  compositeOverFn : UInt64 → UInt64 → UInt64 := fun fg _ => fg
  colorToStringFn : UInt64 → String := fun c => "Color(" ++ toString c.toNat ++ ")"
  deriving Inhabited

/-- Exact 48-channel `ColorScheme` instance fields in reverse `<init>` store order. -/
def m3csColorSchemeFields (s : M3csColorScheme48) : List (String × JvmVal M3csExt) :=
  [
    ("onTertiaryFixedVariant", .i64 s.onTertiaryFixedVariant),
    ("onTertiaryFixed", .i64 s.onTertiaryFixed),
    ("tertiaryFixedDim", .i64 s.tertiaryFixedDim),
    ("tertiaryFixed", .i64 s.tertiaryFixed),
    ("onSecondaryFixedVariant", .i64 s.onSecondaryFixedVariant),
    ("onSecondaryFixed", .i64 s.onSecondaryFixed),
    ("secondaryFixedDim", .i64 s.secondaryFixedDim),
    ("secondaryFixed", .i64 s.secondaryFixed),
    ("onPrimaryFixedVariant", .i64 s.onPrimaryFixedVariant),
    ("onPrimaryFixed", .i64 s.onPrimaryFixed),
    ("primaryFixedDim", .i64 s.primaryFixedDim),
    ("primaryFixed", .i64 s.primaryFixed),
    ("surfaceContainerLowest", .i64 s.surfaceContainerLowest),
    ("surfaceContainerLow", .i64 s.surfaceContainerLow),
    ("surfaceContainerHighest", .i64 s.surfaceContainerHighest),
    ("surfaceContainerHigh", .i64 s.surfaceContainerHigh),
    ("surfaceContainer", .i64 s.surfaceContainer),
    ("surfaceDim", .i64 s.surfaceDim),
    ("surfaceBright", .i64 s.surfaceBright),
    ("scrim", .i64 s.scrim),
    ("outlineVariant", .i64 s.outlineVariant),
    ("outline", .i64 s.outline),
    ("onErrorContainer", .i64 s.onErrorContainer),
    ("errorContainer", .i64 s.errorContainer),
    ("onError", .i64 s.onError),
    ("error", .i64 s.error),
    ("inverseOnSurface", .i64 s.inverseOnSurface),
    ("inverseSurface", .i64 s.inverseSurface),
    ("surfaceTint", .i64 s.surfaceTint),
    ("onSurfaceVariant", .i64 s.onSurfaceVariant),
    ("surfaceVariant", .i64 s.surfaceVariant),
    ("onSurface", .i64 s.onSurface),
    ("surface", .i64 s.surface),
    ("onBackground", .i64 s.onBackground),
    ("background", .i64 s.background),
    ("onTertiaryContainer", .i64 s.onTertiaryContainer),
    ("tertiaryContainer", .i64 s.tertiaryContainer),
    ("onTertiary", .i64 s.onTertiary),
    ("tertiary", .i64 s.tertiary),
    ("onSecondaryContainer", .i64 s.onSecondaryContainer),
    ("secondaryContainer", .i64 s.secondaryContainer),
    ("onSecondary", .i64 s.onSecondary),
    ("secondary", .i64 s.secondary),
    ("inversePrimary", .i64 s.inversePrimary),
    ("onPrimaryContainer", .i64 s.onPrimaryContainer),
    ("primaryContainer", .i64 s.primaryContainer),
    ("onPrimary", .i64 s.onPrimary),
    ("primary", .i64 s.primary)
  ]

/-- Read a 48-channel `M3csColorScheme48` from a real heap-allocated `ColorScheme` object. -/
def m3csReadScheme48? (h : JvmHeap M3csExt) (v : JvmVal M3csExt) : Option M3csColorScheme48 :=
  match v with
  | .heapRef addr =>
    match h.get? addr with
    | some (.instance "androidx/compose/material3/ColorScheme" fields) =>
      let get64 (name : String) : Option UInt64 :=
        match (fields.find? (fun (f, _) => f == name)).map Prod.snd with
        | some (.i64 x) => some x
        | _ => none
      do
        let v_primary ← get64 "primary"
        let v_onPrimary ← get64 "onPrimary"
        let v_primaryContainer ← get64 "primaryContainer"
        let v_onPrimaryContainer ← get64 "onPrimaryContainer"
        let v_inversePrimary ← get64 "inversePrimary"
        let v_secondary ← get64 "secondary"
        let v_onSecondary ← get64 "onSecondary"
        let v_secondaryContainer ← get64 "secondaryContainer"
        let v_onSecondaryContainer ← get64 "onSecondaryContainer"
        let v_tertiary ← get64 "tertiary"
        let v_onTertiary ← get64 "onTertiary"
        let v_tertiaryContainer ← get64 "tertiaryContainer"
        let v_onTertiaryContainer ← get64 "onTertiaryContainer"
        let v_background ← get64 "background"
        let v_onBackground ← get64 "onBackground"
        let v_surface ← get64 "surface"
        let v_onSurface ← get64 "onSurface"
        let v_surfaceVariant ← get64 "surfaceVariant"
        let v_onSurfaceVariant ← get64 "onSurfaceVariant"
        let v_surfaceTint ← get64 "surfaceTint"
        let v_inverseSurface ← get64 "inverseSurface"
        let v_inverseOnSurface ← get64 "inverseOnSurface"
        let v_error ← get64 "error"
        let v_onError ← get64 "onError"
        let v_errorContainer ← get64 "errorContainer"
        let v_onErrorContainer ← get64 "onErrorContainer"
        let v_outline ← get64 "outline"
        let v_outlineVariant ← get64 "outlineVariant"
        let v_scrim ← get64 "scrim"
        let v_surfaceBright ← get64 "surfaceBright"
        let v_surfaceDim ← get64 "surfaceDim"
        let v_surfaceContainer ← get64 "surfaceContainer"
        let v_surfaceContainerHigh ← get64 "surfaceContainerHigh"
        let v_surfaceContainerHighest ← get64 "surfaceContainerHighest"
        let v_surfaceContainerLow ← get64 "surfaceContainerLow"
        let v_surfaceContainerLowest ← get64 "surfaceContainerLowest"
        let v_primaryFixed ← get64 "primaryFixed"
        let v_primaryFixedDim ← get64 "primaryFixedDim"
        let v_onPrimaryFixed ← get64 "onPrimaryFixed"
        let v_onPrimaryFixedVariant ← get64 "onPrimaryFixedVariant"
        let v_secondaryFixed ← get64 "secondaryFixed"
        let v_secondaryFixedDim ← get64 "secondaryFixedDim"
        let v_onSecondaryFixed ← get64 "onSecondaryFixed"
        let v_onSecondaryFixedVariant ← get64 "onSecondaryFixedVariant"
        let v_tertiaryFixed ← get64 "tertiaryFixed"
        let v_tertiaryFixedDim ← get64 "tertiaryFixedDim"
        let v_onTertiaryFixed ← get64 "onTertiaryFixed"
        let v_onTertiaryFixedVariant ← get64 "onTertiaryFixedVariant"
        pure {
          primary := v_primary
          onPrimary := v_onPrimary
          primaryContainer := v_primaryContainer
          onPrimaryContainer := v_onPrimaryContainer
          inversePrimary := v_inversePrimary
          secondary := v_secondary
          onSecondary := v_onSecondary
          secondaryContainer := v_secondaryContainer
          onSecondaryContainer := v_onSecondaryContainer
          tertiary := v_tertiary
          onTertiary := v_onTertiary
          tertiaryContainer := v_tertiaryContainer
          onTertiaryContainer := v_onTertiaryContainer
          background := v_background
          onBackground := v_onBackground
          surface := v_surface
          onSurface := v_onSurface
          surfaceVariant := v_surfaceVariant
          onSurfaceVariant := v_onSurfaceVariant
          surfaceTint := v_surfaceTint
          inverseSurface := v_inverseSurface
          inverseOnSurface := v_inverseOnSurface
          error := v_error
          onError := v_onError
          errorContainer := v_errorContainer
          onErrorContainer := v_onErrorContainer
          outline := v_outline
          outlineVariant := v_outlineVariant
          scrim := v_scrim
          surfaceBright := v_surfaceBright
          surfaceDim := v_surfaceDim
          surfaceContainer := v_surfaceContainer
          surfaceContainerHigh := v_surfaceContainerHigh
          surfaceContainerHighest := v_surfaceContainerHighest
          surfaceContainerLow := v_surfaceContainerLow
          surfaceContainerLowest := v_surfaceContainerLowest
          primaryFixed := v_primaryFixed
          primaryFixedDim := v_primaryFixedDim
          onPrimaryFixed := v_onPrimaryFixed
          onPrimaryFixedVariant := v_onPrimaryFixedVariant
          secondaryFixed := v_secondaryFixed
          secondaryFixedDim := v_secondaryFixedDim
          onSecondaryFixed := v_onSecondaryFixed
          onSecondaryFixedVariant := v_onSecondaryFixedVariant
          tertiaryFixed := v_tertiaryFixed
          tertiaryFixedDim := v_tertiaryFixedDim
          onTertiaryFixed := v_onTertiaryFixed
          onTertiaryFixedVariant := v_onTertiaryFixedVariant
        }
    | _ => none
  | _ => none

/-- Read the 36-channel `M3ColorSchemeModel` from a real heap-allocated `ColorScheme` object. -/
def m3csReadSchemeModel? (h : JvmHeap M3csExt) (v : JvmVal M3csExt) : Option M3ColorSchemeModel :=
  (m3csReadScheme48? h v).map M3csColorScheme48.toModel

theorem m3csReadScheme48_of_fields (s : M3csColorScheme48) :
    m3csReadScheme48? { objects := #[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields s)] }
      (.heapRef 0) = some s := by
  rfl

/-- Exact 48-arg Kotlin bitmask selection for `lightColorScheme-_VG5OTI$default` / `darkColorScheme-_VG5OTI$default`. -/
def m3csApplyFactoryMask48 (inp defs : M3csColorScheme48) (mask1 mask2 : UInt32) : M3csColorScheme48 :=
  let effPrimary := if (mask1 &&& 1) == 0 then inp.primary else defs.primary
  {
    primary := if (mask1 &&& 1) == 0 then inp.primary else defs.primary
    onPrimary := if (mask1 &&& 2) == 0 then inp.onPrimary else defs.onPrimary
    primaryContainer := if (mask1 &&& 4) == 0 then inp.primaryContainer else defs.primaryContainer
    onPrimaryContainer := if (mask1 &&& 8) == 0 then inp.onPrimaryContainer else defs.onPrimaryContainer
    inversePrimary := if (mask1 &&& 16) == 0 then inp.inversePrimary else defs.inversePrimary
    secondary := if (mask1 &&& 32) == 0 then inp.secondary else defs.secondary
    onSecondary := if (mask1 &&& 64) == 0 then inp.onSecondary else defs.onSecondary
    secondaryContainer := if (mask1 &&& 128) == 0 then inp.secondaryContainer else defs.secondaryContainer
    onSecondaryContainer := if (mask1 &&& 256) == 0 then inp.onSecondaryContainer else defs.onSecondaryContainer
    tertiary := if (mask1 &&& 512) == 0 then inp.tertiary else defs.tertiary
    onTertiary := if (mask1 &&& 1024) == 0 then inp.onTertiary else defs.onTertiary
    tertiaryContainer := if (mask1 &&& 2048) == 0 then inp.tertiaryContainer else defs.tertiaryContainer
    onTertiaryContainer := if (mask1 &&& 4096) == 0 then inp.onTertiaryContainer else defs.onTertiaryContainer
    background := if (mask1 &&& 8192) == 0 then inp.background else defs.background
    onBackground := if (mask1 &&& 16384) == 0 then inp.onBackground else defs.onBackground
    surface := if (mask1 &&& 32768) == 0 then inp.surface else defs.surface
    onSurface := if (mask1 &&& 65536) == 0 then inp.onSurface else defs.onSurface
    surfaceVariant := if (mask1 &&& 131072) == 0 then inp.surfaceVariant else defs.surfaceVariant
    onSurfaceVariant := if (mask1 &&& 262144) == 0 then inp.onSurfaceVariant else defs.onSurfaceVariant
    surfaceTint := if (mask1 &&& 524288) == 0 then inp.surfaceTint else effPrimary
    inverseSurface := if (mask1 &&& 1048576) == 0 then inp.inverseSurface else defs.inverseSurface
    inverseOnSurface := if (mask1 &&& 2097152) == 0 then inp.inverseOnSurface else defs.inverseOnSurface
    error := if (mask1 &&& 4194304) == 0 then inp.error else defs.error
    onError := if (mask1 &&& 8388608) == 0 then inp.onError else defs.onError
    errorContainer := if (mask1 &&& 16777216) == 0 then inp.errorContainer else defs.errorContainer
    onErrorContainer := if (mask1 &&& 33554432) == 0 then inp.onErrorContainer else defs.onErrorContainer
    outline := if (mask1 &&& 67108864) == 0 then inp.outline else defs.outline
    outlineVariant := if (mask1 &&& 134217728) == 0 then inp.outlineVariant else defs.outlineVariant
    scrim := if (mask1 &&& 268435456) == 0 then inp.scrim else defs.scrim
    surfaceBright := if (mask1 &&& 536870912) == 0 then inp.surfaceBright else defs.surfaceBright
    surfaceDim := if (mask2 &&& 8) == 0 then inp.surfaceDim else defs.surfaceDim
    surfaceContainer := if (mask1 &&& 1073741824) == 0 then inp.surfaceContainer else defs.surfaceContainer
    surfaceContainerHigh := if (mask1 &&& 2147483648) == 0 then inp.surfaceContainerHigh else defs.surfaceContainerHigh
    surfaceContainerHighest := if (mask2 &&& 1) == 0 then inp.surfaceContainerHighest else defs.surfaceContainerHighest
    surfaceContainerLow := if (mask2 &&& 2) == 0 then inp.surfaceContainerLow else defs.surfaceContainerLow
    surfaceContainerLowest := if (mask2 &&& 4) == 0 then inp.surfaceContainerLowest else defs.surfaceContainerLowest
    primaryFixed := if (mask2 &&& 16) == 0 then inp.primaryFixed else defs.primaryFixed
    primaryFixedDim := if (mask2 &&& 32) == 0 then inp.primaryFixedDim else defs.primaryFixedDim
    onPrimaryFixed := if (mask2 &&& 64) == 0 then inp.onPrimaryFixed else defs.onPrimaryFixed
    onPrimaryFixedVariant := if (mask2 &&& 128) == 0 then inp.onPrimaryFixedVariant else defs.onPrimaryFixedVariant
    secondaryFixed := if (mask2 &&& 256) == 0 then inp.secondaryFixed else defs.secondaryFixed
    secondaryFixedDim := if (mask2 &&& 512) == 0 then inp.secondaryFixedDim else defs.secondaryFixedDim
    onSecondaryFixed := if (mask2 &&& 1024) == 0 then inp.onSecondaryFixed else defs.onSecondaryFixed
    onSecondaryFixedVariant := if (mask2 &&& 2048) == 0 then inp.onSecondaryFixedVariant else defs.onSecondaryFixedVariant
    tertiaryFixed := if (mask2 &&& 4096) == 0 then inp.tertiaryFixed else defs.tertiaryFixed
    tertiaryFixedDim := if (mask2 &&& 8192) == 0 then inp.tertiaryFixedDim else defs.tertiaryFixedDim
    onTertiaryFixed := if (mask2 &&& 16384) == 0 then inp.onTertiaryFixed else defs.onTertiaryFixed
    onTertiaryFixedVariant := if (mask2 &&& 32768) == 0 then inp.onTertiaryFixedVariant else defs.onTertiaryFixedVariant
  }

/-- Exact 36-arg Kotlin bitmask selection for `lightColorScheme-C-Xl9yA$default` / `darkColorScheme-C-Xl9yA$default`. -/
def m3csApplyFactoryMask36 (inp defs : M3csColorScheme48) (mask1 mask2 : UInt32) : M3csColorScheme48 :=
  let effPrimary := if (mask1 &&& 1) == 0 then inp.primary else defs.primary
  { defs with
    primary := if (mask1 &&& 1) == 0 then inp.primary else defs.primary
    onPrimary := if (mask1 &&& 2) == 0 then inp.onPrimary else defs.onPrimary
    primaryContainer := if (mask1 &&& 4) == 0 then inp.primaryContainer else defs.primaryContainer
    onPrimaryContainer := if (mask1 &&& 8) == 0 then inp.onPrimaryContainer else defs.onPrimaryContainer
    inversePrimary := if (mask1 &&& 16) == 0 then inp.inversePrimary else defs.inversePrimary
    secondary := if (mask1 &&& 32) == 0 then inp.secondary else defs.secondary
    onSecondary := if (mask1 &&& 64) == 0 then inp.onSecondary else defs.onSecondary
    secondaryContainer := if (mask1 &&& 128) == 0 then inp.secondaryContainer else defs.secondaryContainer
    onSecondaryContainer := if (mask1 &&& 256) == 0 then inp.onSecondaryContainer else defs.onSecondaryContainer
    tertiary := if (mask1 &&& 512) == 0 then inp.tertiary else defs.tertiary
    onTertiary := if (mask1 &&& 1024) == 0 then inp.onTertiary else defs.onTertiary
    tertiaryContainer := if (mask1 &&& 2048) == 0 then inp.tertiaryContainer else defs.tertiaryContainer
    onTertiaryContainer := if (mask1 &&& 4096) == 0 then inp.onTertiaryContainer else defs.onTertiaryContainer
    background := if (mask1 &&& 8192) == 0 then inp.background else defs.background
    onBackground := if (mask1 &&& 16384) == 0 then inp.onBackground else defs.onBackground
    surface := if (mask1 &&& 32768) == 0 then inp.surface else defs.surface
    onSurface := if (mask1 &&& 65536) == 0 then inp.onSurface else defs.onSurface
    surfaceVariant := if (mask1 &&& 131072) == 0 then inp.surfaceVariant else defs.surfaceVariant
    onSurfaceVariant := if (mask1 &&& 262144) == 0 then inp.onSurfaceVariant else defs.onSurfaceVariant
    surfaceTint := if (mask1 &&& 524288) == 0 then inp.surfaceTint else effPrimary
    inverseSurface := if (mask1 &&& 1048576) == 0 then inp.inverseSurface else defs.inverseSurface
    inverseOnSurface := if (mask1 &&& 2097152) == 0 then inp.inverseOnSurface else defs.inverseOnSurface
    error := if (mask1 &&& 4194304) == 0 then inp.error else defs.error
    onError := if (mask1 &&& 8388608) == 0 then inp.onError else defs.onError
    errorContainer := if (mask1 &&& 16777216) == 0 then inp.errorContainer else defs.errorContainer
    onErrorContainer := if (mask1 &&& 33554432) == 0 then inp.onErrorContainer else defs.onErrorContainer
    outline := if (mask1 &&& 67108864) == 0 then inp.outline else defs.outline
    outlineVariant := if (mask1 &&& 134217728) == 0 then inp.outlineVariant else defs.outlineVariant
    scrim := if (mask1 &&& 268435456) == 0 then inp.scrim else defs.scrim
    surfaceBright := if (mask1 &&& 536870912) == 0 then inp.surfaceBright else defs.surfaceBright
    surfaceDim := if (mask2 &&& 8) == 0 then inp.surfaceDim else defs.surfaceDim
    surfaceContainer := if (mask1 &&& 1073741824) == 0 then inp.surfaceContainer else defs.surfaceContainer
    surfaceContainerHigh := if (mask1 &&& 2147483648) == 0 then inp.surfaceContainerHigh else defs.surfaceContainerHigh
    surfaceContainerHighest := if (mask2 &&& 1) == 0 then inp.surfaceContainerHighest else defs.surfaceContainerHighest
    surfaceContainerLow := if (mask2 &&& 2) == 0 then inp.surfaceContainerLow else defs.surfaceContainerLow
    surfaceContainerLowest := if (mask2 &&& 4) == 0 then inp.surfaceContainerLowest else defs.surfaceContainerLowest
  }

/-- Exact 29-arg Kotlin bitmask selection for `lightColorScheme-G1PFc-w$default` / `darkColorScheme-G1PFc-w$default`. -/
def m3csApplyFactoryMask29 (inp defs : M3csColorScheme48) (mask1 : UInt32) : M3csColorScheme48 :=
  let effPrimary := if (mask1 &&& 1) == 0 then inp.primary else defs.primary
  { defs with
    primary := if (mask1 &&& 1) == 0 then inp.primary else defs.primary
    onPrimary := if (mask1 &&& 2) == 0 then inp.onPrimary else defs.onPrimary
    primaryContainer := if (mask1 &&& 4) == 0 then inp.primaryContainer else defs.primaryContainer
    onPrimaryContainer := if (mask1 &&& 8) == 0 then inp.onPrimaryContainer else defs.onPrimaryContainer
    inversePrimary := if (mask1 &&& 16) == 0 then inp.inversePrimary else defs.inversePrimary
    secondary := if (mask1 &&& 32) == 0 then inp.secondary else defs.secondary
    onSecondary := if (mask1 &&& 64) == 0 then inp.onSecondary else defs.onSecondary
    secondaryContainer := if (mask1 &&& 128) == 0 then inp.secondaryContainer else defs.secondaryContainer
    onSecondaryContainer := if (mask1 &&& 256) == 0 then inp.onSecondaryContainer else defs.onSecondaryContainer
    tertiary := if (mask1 &&& 512) == 0 then inp.tertiary else defs.tertiary
    onTertiary := if (mask1 &&& 1024) == 0 then inp.onTertiary else defs.onTertiary
    tertiaryContainer := if (mask1 &&& 2048) == 0 then inp.tertiaryContainer else defs.tertiaryContainer
    onTertiaryContainer := if (mask1 &&& 4096) == 0 then inp.onTertiaryContainer else defs.onTertiaryContainer
    background := if (mask1 &&& 8192) == 0 then inp.background else defs.background
    onBackground := if (mask1 &&& 16384) == 0 then inp.onBackground else defs.onBackground
    surface := if (mask1 &&& 32768) == 0 then inp.surface else defs.surface
    onSurface := if (mask1 &&& 65536) == 0 then inp.onSurface else defs.onSurface
    surfaceVariant := if (mask1 &&& 131072) == 0 then inp.surfaceVariant else defs.surfaceVariant
    onSurfaceVariant := if (mask1 &&& 262144) == 0 then inp.onSurfaceVariant else defs.onSurfaceVariant
    surfaceTint := if (mask1 &&& 524288) == 0 then inp.surfaceTint else effPrimary
    inverseSurface := if (mask1 &&& 1048576) == 0 then inp.inverseSurface else defs.inverseSurface
    inverseOnSurface := if (mask1 &&& 2097152) == 0 then inp.inverseOnSurface else defs.inverseOnSurface
    error := if (mask1 &&& 4194304) == 0 then inp.error else defs.error
    onError := if (mask1 &&& 8388608) == 0 then inp.onError else defs.onError
    errorContainer := if (mask1 &&& 16777216) == 0 then inp.errorContainer else defs.errorContainer
    onErrorContainer := if (mask1 &&& 33554432) == 0 then inp.onErrorContainer else defs.onErrorContainer
    outline := if (mask1 &&& 67108864) == 0 then inp.outline else defs.outline
    outlineVariant := if (mask1 &&& 134217728) == 0 then inp.outlineVariant else defs.outlineVariant
    scrim := if (mask1 &&& 268435456) == 0 then inp.scrim else defs.scrim
  }

/-- Exact 48-arg `ColorScheme.copy-_VG5OTI$default` bitmask selection. -/
def m3csApplyCopyMask48 (orig inp : M3csColorScheme48) (mask1 mask2 : UInt32) : M3csColorScheme48 where
  primary := if (mask1 &&& 1) == 0 then inp.primary else orig.primary
  onPrimary := if (mask1 &&& 2) == 0 then inp.onPrimary else orig.onPrimary
  primaryContainer := if (mask1 &&& 4) == 0 then inp.primaryContainer else orig.primaryContainer
  onPrimaryContainer := if (mask1 &&& 8) == 0 then inp.onPrimaryContainer else orig.onPrimaryContainer
  inversePrimary := if (mask1 &&& 16) == 0 then inp.inversePrimary else orig.inversePrimary
  secondary := if (mask1 &&& 32) == 0 then inp.secondary else orig.secondary
  onSecondary := if (mask1 &&& 64) == 0 then inp.onSecondary else orig.onSecondary
  secondaryContainer := if (mask1 &&& 128) == 0 then inp.secondaryContainer else orig.secondaryContainer
  onSecondaryContainer := if (mask1 &&& 256) == 0 then inp.onSecondaryContainer else orig.onSecondaryContainer
  tertiary := if (mask1 &&& 512) == 0 then inp.tertiary else orig.tertiary
  onTertiary := if (mask1 &&& 1024) == 0 then inp.onTertiary else orig.onTertiary
  tertiaryContainer := if (mask1 &&& 2048) == 0 then inp.tertiaryContainer else orig.tertiaryContainer
  onTertiaryContainer := if (mask1 &&& 4096) == 0 then inp.onTertiaryContainer else orig.onTertiaryContainer
  background := if (mask1 &&& 8192) == 0 then inp.background else orig.background
  onBackground := if (mask1 &&& 16384) == 0 then inp.onBackground else orig.onBackground
  surface := if (mask1 &&& 32768) == 0 then inp.surface else orig.surface
  onSurface := if (mask1 &&& 65536) == 0 then inp.onSurface else orig.onSurface
  surfaceVariant := if (mask1 &&& 131072) == 0 then inp.surfaceVariant else orig.surfaceVariant
  onSurfaceVariant := if (mask1 &&& 262144) == 0 then inp.onSurfaceVariant else orig.onSurfaceVariant
  surfaceTint := if (mask1 &&& 524288) == 0 then inp.surfaceTint else orig.surfaceTint
  inverseSurface := if (mask1 &&& 1048576) == 0 then inp.inverseSurface else orig.inverseSurface
  inverseOnSurface := if (mask1 &&& 2097152) == 0 then inp.inverseOnSurface else orig.inverseOnSurface
  error := if (mask1 &&& 4194304) == 0 then inp.error else orig.error
  onError := if (mask1 &&& 8388608) == 0 then inp.onError else orig.onError
  errorContainer := if (mask1 &&& 16777216) == 0 then inp.errorContainer else orig.errorContainer
  onErrorContainer := if (mask1 &&& 33554432) == 0 then inp.onErrorContainer else orig.onErrorContainer
  outline := if (mask1 &&& 67108864) == 0 then inp.outline else orig.outline
  outlineVariant := if (mask1 &&& 134217728) == 0 then inp.outlineVariant else orig.outlineVariant
  scrim := if (mask1 &&& 268435456) == 0 then inp.scrim else orig.scrim
  surfaceBright := if (mask1 &&& 536870912) == 0 then inp.surfaceBright else orig.surfaceBright
  surfaceDim := if (mask1 &&& 1073741824) == 0 then inp.surfaceDim else orig.surfaceDim
  surfaceContainer := if (mask1 &&& 2147483648) == 0 then inp.surfaceContainer else orig.surfaceContainer
  surfaceContainerHigh := if (mask2 &&& 1) == 0 then inp.surfaceContainerHigh else orig.surfaceContainerHigh
  surfaceContainerHighest := if (mask2 &&& 2) == 0 then inp.surfaceContainerHighest else orig.surfaceContainerHighest
  surfaceContainerLow := if (mask2 &&& 4) == 0 then inp.surfaceContainerLow else orig.surfaceContainerLow
  surfaceContainerLowest := if (mask2 &&& 8) == 0 then inp.surfaceContainerLowest else orig.surfaceContainerLowest
  primaryFixed := if (mask2 &&& 16) == 0 then inp.primaryFixed else orig.primaryFixed
  primaryFixedDim := if (mask2 &&& 32) == 0 then inp.primaryFixedDim else orig.primaryFixedDim
  onPrimaryFixed := if (mask2 &&& 64) == 0 then inp.onPrimaryFixed else orig.onPrimaryFixed
  onPrimaryFixedVariant := if (mask2 &&& 128) == 0 then inp.onPrimaryFixedVariant else orig.onPrimaryFixedVariant
  secondaryFixed := if (mask2 &&& 256) == 0 then inp.secondaryFixed else orig.secondaryFixed
  secondaryFixedDim := if (mask2 &&& 512) == 0 then inp.secondaryFixedDim else orig.secondaryFixedDim
  onSecondaryFixed := if (mask2 &&& 1024) == 0 then inp.onSecondaryFixed else orig.onSecondaryFixed
  onSecondaryFixedVariant := if (mask2 &&& 2048) == 0 then inp.onSecondaryFixedVariant else orig.onSecondaryFixedVariant
  tertiaryFixed := if (mask2 &&& 4096) == 0 then inp.tertiaryFixed else orig.tertiaryFixed
  tertiaryFixedDim := if (mask2 &&& 8192) == 0 then inp.tertiaryFixedDim else orig.tertiaryFixedDim
  onTertiaryFixed := if (mask2 &&& 16384) == 0 then inp.onTertiaryFixed else orig.onTertiaryFixed
  onTertiaryFixedVariant := if (mask2 &&& 32768) == 0 then inp.onTertiaryFixedVariant else orig.onTertiaryFixedVariant

/-- Exact 36-arg `ColorScheme.copy-C-Xl9yA$default` bitmask selection. -/
def m3csApplyCopyMask36 (orig inp : M3csColorScheme48) (mask1 mask2 : UInt32) : M3csColorScheme48 :=
  { orig with
    primary := if (mask1 &&& 1) == 0 then inp.primary else orig.primary
    onPrimary := if (mask1 &&& 2) == 0 then inp.onPrimary else orig.onPrimary
    primaryContainer := if (mask1 &&& 4) == 0 then inp.primaryContainer else orig.primaryContainer
    onPrimaryContainer := if (mask1 &&& 8) == 0 then inp.onPrimaryContainer else orig.onPrimaryContainer
    inversePrimary := if (mask1 &&& 16) == 0 then inp.inversePrimary else orig.inversePrimary
    secondary := if (mask1 &&& 32) == 0 then inp.secondary else orig.secondary
    onSecondary := if (mask1 &&& 64) == 0 then inp.onSecondary else orig.onSecondary
    secondaryContainer := if (mask1 &&& 128) == 0 then inp.secondaryContainer else orig.secondaryContainer
    onSecondaryContainer := if (mask1 &&& 256) == 0 then inp.onSecondaryContainer else orig.onSecondaryContainer
    tertiary := if (mask1 &&& 512) == 0 then inp.tertiary else orig.tertiary
    onTertiary := if (mask1 &&& 1024) == 0 then inp.onTertiary else orig.onTertiary
    tertiaryContainer := if (mask1 &&& 2048) == 0 then inp.tertiaryContainer else orig.tertiaryContainer
    onTertiaryContainer := if (mask1 &&& 4096) == 0 then inp.onTertiaryContainer else orig.onTertiaryContainer
    background := if (mask1 &&& 8192) == 0 then inp.background else orig.background
    onBackground := if (mask1 &&& 16384) == 0 then inp.onBackground else orig.onBackground
    surface := if (mask1 &&& 32768) == 0 then inp.surface else orig.surface
    onSurface := if (mask1 &&& 65536) == 0 then inp.onSurface else orig.onSurface
    surfaceVariant := if (mask1 &&& 131072) == 0 then inp.surfaceVariant else orig.surfaceVariant
    onSurfaceVariant := if (mask1 &&& 262144) == 0 then inp.onSurfaceVariant else orig.onSurfaceVariant
    surfaceTint := if (mask1 &&& 524288) == 0 then inp.surfaceTint else orig.surfaceTint
    inverseSurface := if (mask1 &&& 1048576) == 0 then inp.inverseSurface else orig.inverseSurface
    inverseOnSurface := if (mask1 &&& 2097152) == 0 then inp.inverseOnSurface else orig.inverseOnSurface
    error := if (mask1 &&& 4194304) == 0 then inp.error else orig.error
    onError := if (mask1 &&& 8388608) == 0 then inp.onError else orig.onError
    errorContainer := if (mask1 &&& 16777216) == 0 then inp.errorContainer else orig.errorContainer
    onErrorContainer := if (mask1 &&& 33554432) == 0 then inp.onErrorContainer else orig.onErrorContainer
    outline := if (mask1 &&& 67108864) == 0 then inp.outline else orig.outline
    outlineVariant := if (mask1 &&& 134217728) == 0 then inp.outlineVariant else orig.outlineVariant
    scrim := if (mask1 &&& 268435456) == 0 then inp.scrim else orig.scrim
    surfaceBright := if (mask1 &&& 536870912) == 0 then inp.surfaceBright else orig.surfaceBright
    surfaceDim := if (mask1 &&& 1073741824) == 0 then inp.surfaceDim else orig.surfaceDim
    surfaceContainer := if (mask1 &&& 2147483648) == 0 then inp.surfaceContainer else orig.surfaceContainer
    surfaceContainerHigh := if (mask2 &&& 1) == 0 then inp.surfaceContainerHigh else orig.surfaceContainerHigh
    surfaceContainerHighest := if (mask2 &&& 2) == 0 then inp.surfaceContainerHighest else orig.surfaceContainerHighest
    surfaceContainerLow := if (mask2 &&& 4) == 0 then inp.surfaceContainerLow else orig.surfaceContainerLow
    surfaceContainerLowest := if (mask2 &&& 8) == 0 then inp.surfaceContainerLowest else orig.surfaceContainerLowest
  }

/-- Exact 29-arg `ColorScheme.copy-G1PFc-w$default` bitmask selection. -/
def m3csApplyCopyMask29 (orig inp : M3csColorScheme48) (mask1 : UInt32) : M3csColorScheme48 :=
  { orig with
    primary := if (mask1 &&& 1) == 0 then inp.primary else orig.primary
    onPrimary := if (mask1 &&& 2) == 0 then inp.onPrimary else orig.onPrimary
    primaryContainer := if (mask1 &&& 4) == 0 then inp.primaryContainer else orig.primaryContainer
    onPrimaryContainer := if (mask1 &&& 8) == 0 then inp.onPrimaryContainer else orig.onPrimaryContainer
    inversePrimary := if (mask1 &&& 16) == 0 then inp.inversePrimary else orig.inversePrimary
    secondary := if (mask1 &&& 32) == 0 then inp.secondary else orig.secondary
    onSecondary := if (mask1 &&& 64) == 0 then inp.onSecondary else orig.onSecondary
    secondaryContainer := if (mask1 &&& 128) == 0 then inp.secondaryContainer else orig.secondaryContainer
    onSecondaryContainer := if (mask1 &&& 256) == 0 then inp.onSecondaryContainer else orig.onSecondaryContainer
    tertiary := if (mask1 &&& 512) == 0 then inp.tertiary else orig.tertiary
    onTertiary := if (mask1 &&& 1024) == 0 then inp.onTertiary else orig.onTertiary
    tertiaryContainer := if (mask1 &&& 2048) == 0 then inp.tertiaryContainer else orig.tertiaryContainer
    onTertiaryContainer := if (mask1 &&& 4096) == 0 then inp.onTertiaryContainer else orig.onTertiaryContainer
    background := if (mask1 &&& 8192) == 0 then inp.background else orig.background
    onBackground := if (mask1 &&& 16384) == 0 then inp.onBackground else orig.onBackground
    surface := if (mask1 &&& 32768) == 0 then inp.surface else orig.surface
    onSurface := if (mask1 &&& 65536) == 0 then inp.onSurface else orig.onSurface
    surfaceVariant := if (mask1 &&& 131072) == 0 then inp.surfaceVariant else orig.surfaceVariant
    onSurfaceVariant := if (mask1 &&& 262144) == 0 then inp.onSurfaceVariant else orig.onSurfaceVariant
    surfaceTint := if (mask1 &&& 524288) == 0 then inp.surfaceTint else orig.surfaceTint
    inverseSurface := if (mask1 &&& 1048576) == 0 then inp.inverseSurface else orig.inverseSurface
    inverseOnSurface := if (mask1 &&& 2097152) == 0 then inp.inverseOnSurface else orig.inverseOnSurface
    error := if (mask1 &&& 4194304) == 0 then inp.error else orig.error
    onError := if (mask1 &&& 8388608) == 0 then inp.onError else orig.onError
    errorContainer := if (mask1 &&& 16777216) == 0 then inp.errorContainer else orig.errorContainer
    onErrorContainer := if (mask1 &&& 33554432) == 0 then inp.onErrorContainer else orig.onErrorContainer
    outline := if (mask1 &&& 67108864) == 0 then inp.outline else orig.outline
    outlineVariant := if (mask1 &&& 134217728) == 0 then inp.outlineVariant else orig.outlineVariant
    scrim := if (mask1 &&& 268435456) == 0 then inp.scrim else orig.scrim
  }

/-- Pure specification of `ColorSchemeKt.contentColorFor-4WTKRHQ(ColorScheme, Color)`. -/
def m3csContentColorFor48 (s : M3csColorScheme48) (bg : UInt64) : UInt64 :=
  if bg == s.primary then s.onPrimary
  else if bg == s.secondary then s.onSecondary
  else if bg == s.tertiary then s.onTertiary
  else if bg == s.background then s.onBackground
  else if bg == s.error then s.onError
  else if bg == s.primaryContainer then s.onPrimaryContainer
  else if bg == s.secondaryContainer then s.onSecondaryContainer
  else if bg == s.tertiaryContainer then s.onTertiaryContainer
  else if bg == s.errorContainer then s.onErrorContainer
  else if bg == s.inverseSurface then s.inverseOnSurface
  else if bg == s.surface then s.onSurface
  else if bg == s.surfaceVariant then s.onSurfaceVariant
  else if bg == s.surfaceBright then s.onSurface
  else if bg == s.surfaceContainer then s.onSurface
  else if bg == s.surfaceContainerHigh then s.onSurface
  else if bg == s.surfaceContainerHighest then s.onSurface
  else if bg == s.surfaceContainerLow then s.onSurface
  else if bg == s.surfaceContainerLowest then s.onSurface
  else if bg == s.surfaceDim then s.onSurface
  else if bg == s.primaryFixed then s.onPrimaryFixed
  else if bg == s.primaryFixedDim then s.onPrimaryFixed
  else if bg == s.secondaryFixed then s.onSecondaryFixed
  else if bg == s.secondaryFixedDim then s.onSecondaryFixed
  else if bg == s.tertiaryFixed then s.onTertiaryFixed
  else if bg == s.tertiaryFixedDim then s.onTertiaryFixed
  else m3csColorUnspecified

/-- Pure specification of `ColorSchemeKt.fromToken-_Htp75A(ColorScheme, ColorSchemeKeyTokens)`. -/
def m3csFromToken48 (s : M3csColorScheme48) (tok : UInt32) : UInt64 :=
  if tok == 0 then s.background
  else if tok == 1 then s.error
  else if tok == 2 then s.errorContainer
  else if tok == 3 then s.inverseOnSurface
  else if tok == 4 then s.inversePrimary
  else if tok == 5 then s.inverseSurface
  else if tok == 6 then s.onBackground
  else if tok == 7 then s.onError
  else if tok == 8 then s.onErrorContainer
  else if tok == 9 then s.onPrimary
  else if tok == 10 then s.onPrimaryContainer
  else if tok == 11 then s.onSecondary
  else if tok == 12 then s.onSecondaryContainer
  else if tok == 13 then s.onSurface
  else if tok == 14 then s.onSurfaceVariant
  else if tok == 15 then s.surfaceTint
  else if tok == 16 then s.onTertiary
  else if tok == 17 then s.onTertiaryContainer
  else if tok == 18 then s.outline
  else if tok == 19 then s.outlineVariant
  else if tok == 20 then s.primary
  else if tok == 21 then s.primaryContainer
  else if tok == 22 then s.scrim
  else if tok == 23 then s.secondary
  else if tok == 24 then s.secondaryContainer
  else if tok == 25 then s.surface
  else if tok == 26 then s.surfaceVariant
  else if tok == 27 then s.surfaceBright
  else if tok == 28 then s.surfaceContainer
  else if tok == 29 then s.surfaceContainerHigh
  else if tok == 30 then s.surfaceContainerHighest
  else if tok == 31 then s.surfaceContainerLow
  else if tok == 32 then s.surfaceContainerLowest
  else if tok == 33 then s.surfaceDim
  else if tok == 34 then s.tertiary
  else if tok == 35 then s.tertiaryContainer
  else if tok == 36 then s.primaryFixed
  else if tok == 37 then s.primaryFixedDim
  else if tok == 38 then s.onPrimaryFixed
  else if tok == 39 then s.onPrimaryFixedVariant
  else if tok == 40 then s.secondaryFixed
  else if tok == 41 then s.secondaryFixedDim
  else if tok == 42 then s.onSecondaryFixed
  else if tok == 43 then s.onSecondaryFixedVariant
  else if tok == 44 then s.tertiaryFixed
  else if tok == 45 then s.tertiaryFixedDim
  else if tok == 46 then s.onTertiaryFixed
  else if tok == 47 then s.onTertiaryFixedVariant
  else m3csColorUnspecified

/-- Pure specification of `ColorScheme.toString()` matching the exact compiled bytecode field order. -/
def m3csRenderLitsArgs : List String → List String → String → String
  | lit :: lits, arg :: args, tail => lit ++ (arg ++ m3csRenderLitsArgs lits args tail)
  | _, _, tail => tail

private def m3tkPrependLit : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ m3tkPrependLit cs tail

private def m3tkRenderLitsArgsRaw : List String → List String → String → String
  | [], _, tail => m3tkPrependLit tail.toList ""
  | lit :: lits, arg :: args, tail => m3tkPrependLit lit.toList (arg ++ m3tkRenderLitsArgsRaw lits args tail)
  | _, _, tail => tail

def m3csToStringLits : List String :=
  ["ColorScheme(primary=", "onPrimary=", "primaryContainer=", "onPrimaryContainer=", "inversePrimary=", "secondary=", "onSecondary=", "secondaryContainer=", "onSecondaryContainer=", "tertiary=", "onTertiary=", "tertiaryContainer=", "onTertiaryContainer=", "background=", "onBackground=", "surface=", "onSurface=", "surfaceVariant=", "onSurfaceVariant=", "surfaceTint=", "inverseSurface=", "inverseOnSurface=", "error=", "onError=", "errorContainer=", "onErrorContainer=", "outline=", "outlineVariant=", "scrim=", "surfaceBright=", "surfaceDim=", "surfaceContainer=", "surfaceContainerHigh=", "surfaceContainerHighest=", "surfaceContainerLow=", "surfaceContainerLowest=", "primaryFixed=", "primaryFixedDim=", "onPrimaryFixed=", "onPrimaryFixedVariant=", "secondaryFixed=", "secondaryFixedDim=", "onSecondaryFixed=", "onSecondaryFixedVariant=", "tertiaryFixed=", "tertiaryFixedDim=", "onTertiaryFixed=", "onTertiaryFixedVariant="]

def m3csToStringTail : String := ")"

def m3csColorSchemeToString (fmt : UInt64 → String) (s : M3csColorScheme48) : String :=
  m3csRenderLitsArgs m3csToStringLits
    [fmt s.primary, fmt s.onPrimary, fmt s.primaryContainer, fmt s.onPrimaryContainer, fmt s.inversePrimary, fmt s.secondary, fmt s.onSecondary, fmt s.secondaryContainer, fmt s.onSecondaryContainer, fmt s.tertiary, fmt s.onTertiary, fmt s.tertiaryContainer, fmt s.onTertiaryContainer, fmt s.background, fmt s.onBackground, fmt s.surface, fmt s.onSurface, fmt s.surfaceVariant, fmt s.onSurfaceVariant, fmt s.surfaceTint, fmt s.inverseSurface, fmt s.inverseOnSurface, fmt s.error, fmt s.onError, fmt s.errorContainer, fmt s.onErrorContainer, fmt s.outline, fmt s.outlineVariant, fmt s.scrim, fmt s.surfaceBright, fmt s.surfaceDim, fmt s.surfaceContainer, fmt s.surfaceContainerHigh, fmt s.surfaceContainerHighest, fmt s.surfaceContainerLow, fmt s.surfaceContainerLowest, fmt s.primaryFixed, fmt s.primaryFixedDim, fmt s.onPrimaryContainer, fmt s.onPrimaryFixedVariant, fmt s.secondaryFixed, fmt s.secondaryFixedDim, fmt s.onSecondaryFixed, fmt s.onSecondaryFixedVariant, fmt s.tertiaryFixed, fmt s.tertiaryFixedDim, fmt s.onTertiaryFixed, fmt s.onTertiaryFixedVariant]
    m3csToStringTail

/-- Pure specification of `ColorSchemeKt.surfaceColorAtElevation-3ABfNKs`. -/
def m3csSurfaceColorAtElevation (hp : M3csHeap) (s : M3csColorScheme48) (elevation : Float32) : UInt64 :=
  if elevation == i32ToFloat32 0 then
    s.surface
  else
    let alpha : Float32 :=
      ((Float32.ofBits 1083179008 *
        (hp.logFn (elevation + i32ToFloat32 1).toFloat).toFloat32) +
        Float32.ofBits 1073741824) / Float32.ofBits 1120403456
    hp.compositeOverFn (hp.colorCopyAlphaFn s.surfaceTint alpha) s.surface

/-! ### 2. Real Lifted Bytecode Primitive Executors (Layer 0) -/

private def m3tkPrim0Hooks : JvmHooks M3csExt M3csHeap where
  stepInvokeStatic st cls method desc :=
    match cls with
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "constructor-impl", "(J)J", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/graphics/Color" =>
      match method, desc, st.stack with
      | "constructor-impl", "(J)J", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match cls with
    | "java/lang/Object" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | _ => .inr none

private def m3tkPrim1Hooks : JvmHooks M3csExt M3csHeap where
  stepInvokeStatic st cls method desc :=
    match cls with
    | "androidx/compose/ui/graphics/ColorKt" =>
      match method, desc, st.stack with
      | "Color", "(I)J", .i32 argb :: rest =>
        match runJvmFast m3tkPrim0Hooks 15 ColorKt_Color_1_prog 0 ColorKt_Color_1_prog
            (initJvmState [(0, .i32 argb)] (.i32 0) st.heap {}) with
        | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | _ => .inr none
      | _, _, _ => .inr none
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
        match runJvmFast m3tkPrim0Hooks 15 ULong_equals_impl0_prog 0 ULong_equals_impl0_prog
            (initJvmState [(0, .i64 a), (2, .i64 b)] (.i32 0) st.heap {}) with
        | some (.i32 eq) => .inl (some { st with pc := st.pc + 1, stack := .i32 eq :: rest })
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

private def m3tkPrim2Hooks : JvmHooks M3csExt M3csHeap where
  stepInvokeStatic st cls method desc :=
    match cls with
    | "androidx/compose/ui/graphics/ColorKt" =>
      match method, desc, st.stack with
      | "Color", "(IIII)J", .i32 a :: .i32 b :: .i32 g :: .i32 r :: rest =>
        match runJvmFast m3tkPrim1Hooks 30 ColorKt_Color_3_prog 0 ColorKt_Color_3_prog
            (initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a)] (.i32 0) st.heap {}) with
        | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

/-- Execute real lifted `ColorKt.Color$default(r, g, b, a, mask, null)` through
    `ColorKt_Color_default_1_prog` → `ColorKt_Color_3_prog` → `ColorKt_Color_1_prog`. -/
def m3csExecColorDefault (r g b a mask : UInt32) : Option UInt64 :=
  match runJvmFast m3tkPrim2Hooks 25 ColorKt_Color_default_1_prog 0 ColorKt_Color_default_1_prog
      (initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a), (4, .i32 mask), (5, .null)]
        (.i32 0) ({} : M3csHeap) {}) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `Color.equals-impl0(a, b)` through `Color_equals_impl0_prog` →
    `ULong_equals_impl0_prog`. -/
def m3csExecColorEquals (a b : UInt64) : Option UInt32 :=
  match runJvmFast m3tkPrim1Hooks 15 Color_equals_impl0_prog 0 Color_equals_impl0_prog
      (initJvmState [(0, .i64 a), (2, .i64 b)] (.i32 0) ({} : M3csHeap) {}) with
  | some (.i32 eq) => some eq
  | _ => none

/-- Execute a real lifted 3-instruction `ColorScheme.get*(0d7_KjU)J` bytecode getter on `jh`. -/
def m3csExecColorSchemeGetter (prog : List JvmInstr) (addr : Nat) (jh : JvmHeap M3csExt) : Option UInt64 :=
  match runJvmFast m3tkPrim0Hooks 8 prog 0 prog
      (initJvmState [(0, .heapRef addr)] (.i32 0) ({} : M3csHeap) jh) with
  | some (.i64 c) => some c
  | _ => none

/-- Build initial local-slot map for `ColorScheme.<init>` from `addr` and 48 colors. -/
def m3csInitSlots48 (addr : Nat) (s : M3csColorScheme48) : List (Nat × JvmVal M3csExt) :=
  [ (0, .heapRef addr)
  , (1, .i64 s.primary)
  , (3, .i64 s.onPrimary)
  , (5, .i64 s.primaryContainer)
  , (7, .i64 s.onPrimaryContainer)
  , (9, .i64 s.inversePrimary)
  , (11, .i64 s.secondary)
  , (13, .i64 s.onSecondary)
  , (15, .i64 s.secondaryContainer)
  , (17, .i64 s.onSecondaryContainer)
  , (19, .i64 s.tertiary)
  , (21, .i64 s.onTertiary)
  , (23, .i64 s.tertiaryContainer)
  , (25, .i64 s.onTertiaryContainer)
  , (27, .i64 s.background)
  , (29, .i64 s.onBackground)
  , (31, .i64 s.surface)
  , (33, .i64 s.onSurface)
  , (35, .i64 s.surfaceVariant)
  , (37, .i64 s.onSurfaceVariant)
  , (39, .i64 s.surfaceTint)
  , (41, .i64 s.inverseSurface)
  , (43, .i64 s.inverseOnSurface)
  , (45, .i64 s.error)
  , (47, .i64 s.onError)
  , (49, .i64 s.errorContainer)
  , (51, .i64 s.onErrorContainer)
  , (53, .i64 s.outline)
  , (55, .i64 s.outlineVariant)
  , (57, .i64 s.scrim)
  , (59, .i64 s.surfaceBright)
  , (61, .i64 s.surfaceDim)
  , (63, .i64 s.surfaceContainer)
  , (65, .i64 s.surfaceContainerHigh)
  , (67, .i64 s.surfaceContainerHighest)
  , (69, .i64 s.surfaceContainerLow)
  , (71, .i64 s.surfaceContainerLowest)
  , (73, .i64 s.primaryFixed)
  , (75, .i64 s.primaryFixedDim)
  , (77, .i64 s.onPrimaryFixed)
  , (79, .i64 s.onPrimaryFixedVariant)
  , (81, .i64 s.secondaryFixed)
  , (83, .i64 s.secondaryFixedDim)
  , (85, .i64 s.onSecondaryFixed)
  , (87, .i64 s.onSecondaryFixedVariant)
  , (89, .i64 s.tertiaryFixed)
  , (91, .i64 s.tertiaryFixedDim)
  , (93, .i64 s.onTertiaryFixed)
  , (95, .i64 s.onTertiaryFixedVariant)
  ]

/-- Build initial local-slot map for `ColorSchemeKt.lightColorScheme` / `darkColorScheme` (48 args,
    with `surfaceDim` at slot 70 matching the compiled Kotlin parameter order). -/
def m3csFactorySlots48 (s : M3csColorScheme48) : List (Nat × JvmVal M3csExt) :=
  [
    (0, .i64 s.primary),
    (2, .i64 s.onPrimary),
    (4, .i64 s.primaryContainer),
    (6, .i64 s.onPrimaryContainer),
    (8, .i64 s.inversePrimary),
    (10, .i64 s.secondary),
    (12, .i64 s.onSecondary),
    (14, .i64 s.secondaryContainer),
    (16, .i64 s.onSecondaryContainer),
    (18, .i64 s.tertiary),
    (20, .i64 s.onTertiary),
    (22, .i64 s.tertiaryContainer),
    (24, .i64 s.onTertiaryContainer),
    (26, .i64 s.background),
    (28, .i64 s.onBackground),
    (30, .i64 s.surface),
    (32, .i64 s.onSurface),
    (34, .i64 s.surfaceVariant),
    (36, .i64 s.onSurfaceVariant),
    (38, .i64 s.surfaceTint),
    (40, .i64 s.inverseSurface),
    (42, .i64 s.inverseOnSurface),
    (44, .i64 s.error),
    (46, .i64 s.onError),
    (48, .i64 s.errorContainer),
    (50, .i64 s.onErrorContainer),
    (52, .i64 s.outline),
    (54, .i64 s.outlineVariant),
    (56, .i64 s.scrim),
    (58, .i64 s.surfaceBright),
    (60, .i64 s.surfaceContainer),
    (62, .i64 s.surfaceContainerHigh),
    (64, .i64 s.surfaceContainerHighest),
    (66, .i64 s.surfaceContainerLow),
    (68, .i64 s.surfaceContainerLowest),
    (70, .i64 s.surfaceDim),
    (72, .i64 s.primaryFixed),
    (74, .i64 s.primaryFixedDim),
    (76, .i64 s.onPrimaryFixed),
    (78, .i64 s.onPrimaryFixedVariant),
    (80, .i64 s.secondaryFixed),
    (82, .i64 s.secondaryFixedDim),
    (84, .i64 s.onSecondaryFixed),
    (86, .i64 s.onSecondaryFixedVariant),
    (88, .i64 s.tertiaryFixed),
    (90, .i64 s.tertiaryFixedDim),
    (92, .i64 s.onTertiaryFixed),
    (94, .i64 s.onTertiaryFixedVariant)
  ]

/-- Execute real lifted `ColorScheme.<init>(48 J)` on heap object `addr`. -/
def m3csExecColorSchemeInit (addr : Nat) (s : M3csColorScheme48) (jh : JvmHeap M3csExt) :
    Option (JvmHeap M3csExt) :=
  match runJvmResFast m3tkPrim0Hooks 200 ColorScheme_init_prog 0 ColorScheme_init_prog
      (initJvmState (m3csInitSlots48 addr s) (.i32 0) ({} : M3csHeap) jh) with
  | some (.unit, endSt) => some endSt.jvmHeap
  | _ => none

/-! ### 3. O(1) Symbolic Lemmas for Real Lifted Primitives (Kernel `jvm_rfl`) -/

private theorem m3tk_signExtend_shl32 (x : UInt32) :
    UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32 = x.toUInt64 <<< 32 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub : i - 32 < 32 := by omega
    simp [h32, hi, hsub, BitVec.getElem_signExtend]

theorem m3cs_runJvm_of_fast {hooks : JvmHooks M3csExt M3csHeap}
    (hz : hooks.iteZero? = fun v jump fall =>
      match v.asI32? with | some x => defaultIteVal (x == 0) jump fall | none => none)
    (hnz : hooks.iteNonZero? = fun v jump fall =>
      match v.asI32? with | some x => defaultIteVal (!(x == 0)) jump fall | none => none)
    (hisz : hooks.isZero? = fun v => v.asI32?.map (· == 0))
    {fuel : Nat} {prog : List JvmInstr} {st : JvmState M3csExt M3csHeap} {v : JvmVal M3csExt}
    (hpc : st.pc = 0)
    (hfast : runJvmFast hooks fuel prog 0 prog st = some v) :
    runJvm hooks fuel prog st = some v := by
  apply runJvm_of_runJvmFast hooks
  · intro x t e; rw [hz, hisz]; cases h : x.asI32? with
    | none => simp [h]
    | some u => cases hu : (u == 0) <;> simp [h, hu, defaultIteVal_eq_if]
  · intro x t e; rw [hnz, hisz]; cases h : x.asI32? with
    | none => simp [h]
    | some u => cases hu : (u == 0) <;> simp [h, hu, defaultIteVal_eq_if]
  · rw [hpc]; exact hfast

theorem m3cs_runJvmResFast_step (hooks : JvmHooks M3csExt M3csHeap)
    {f pc : Nat} {prog rest : List JvmInstr} {instr : JvmInstr}
    {stk : List (JvmVal M3csExt)} {locs : Nat → JvmVal M3csExt}
    {jh : JvmHeap M3csExt} {hp : M3csHeap}
    {st' : JvmState M3csExt M3csHeap}
    (hbr : isBranchInstr instr = false)
    (hno : instr ≠ .i2l)
    (hstep : stepInstr hooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    runJvmResFast hooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      runJvmResFast hooks f prog (pc + 1) rest st' :=
  runJvmResFast_step_of_stepInstr hooks hbr (fun ⟨h, _⟩ => hno h) hstep hpc'

theorem m3cs_runJvmFast_step (hooks : JvmHooks M3csExt M3csHeap)
    {f pc : Nat} {prog rest : List JvmInstr} {instr : JvmInstr}
    {stk : List (JvmVal M3csExt)} {locs : Nat → JvmVal M3csExt}
    {jh : JvmHeap M3csExt} {hp : M3csHeap}
    {st' : JvmState M3csExt M3csHeap}
    (hbr : isBranchInstr instr = false)
    (hno : instr ≠ .i2l)
    (hstep : stepInstr hooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    runJvmFast hooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      runJvmFast hooks f prog (pc + 1) rest st' := by
  unfold runJvmFast
  rw [m3cs_runJvmResFast_step hooks hbr hno hstep hpc']

private theorem m3tk_color1_fast (argb : UInt32) :
    runJvmFast m3tkPrim0Hooks 15 ColorKt_Color_1_prog 0 ColorKt_Color_1_prog
      (initJvmState [(0, .i32 argb)] (.i32 0) ({} : M3csHeap) {}) =
      some (.i64 (argb.toUInt64 <<< 32)) := by
  have hraw :
      runJvmFast m3tkPrim0Hooks 15 ColorKt_Color_1_prog 0 ColorKt_Color_1_prog
        (initJvmState [(0, .i32 argb)] (.i32 0) ({} : M3csHeap) {}) =
      some (.i64 (UInt64.ofBitVec (argb.toBitVec.signExtend 64) <<< 32)) := by
    jvm_rfl
  rw [hraw, m3tk_signExtend_shl32]

private theorem m3tk_color3_fast (r g b a : UInt32) :
    runJvmFast m3tkPrim1Hooks 30 ColorKt_Color_3_prog 0 ColorKt_Color_3_prog
      (initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a)] (.i32 0) ({} : M3csHeap) {}) =
      some (.i64 (((((a &&& 255) <<< 24) ||| ((r &&& 255) <<< 16) |||
        ((g &&& 255) <<< 8) ||| (b &&& 255))).toUInt64 <<< 32)) := by
  let argb : UInt32 := ((a &&& 255) <<< 24) ||| ((r &&& 255) <<< 16) ||| ((g &&& 255) <<< 8) ||| (b &&& 255)
  let st0 : JvmState M3csExt M3csHeap :=
    initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a)] (.i32 0) ({} : M3csHeap) {}
  let locs1 : Nat → JvmVal M3csExt := setLocal st0.locals 4 (.i32 argb)
  have hpre (k : Nat) :
      runJvmFast m3tkPrim1Hooks (k + 23) ColorKt_Color_3_prog 0 ColorKt_Color_3_prog st0 =
      runJvmFast m3tkPrim1Hooks k ColorKt_Color_3_prog 23
        [.invokestatic "androidx/compose/ui/graphics/ColorKt" "Color" "(I)J", .lreturn]
        ⟨23, [.i32 argb], locs1, {}, {}⟩ := by
    jvm_rfl
  rw [show initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 a)] (.i32 0) ({} : M3csHeap) {} = st0 from rfl]
  rw [hpre 7]
  rw [m3cs_runJvmFast_step m3tkPrim1Hooks (st' := ⟨24, [.i64 (argb.toUInt64 <<< 32)], locs1, {}, {}⟩)
    rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match runJvmFast m3tkPrim0Hooks 15 ColorKt_Color_1_prog 0 ColorKt_Color_1_prog
          (initJvmState [(0, .i32 argb)] (.i32 0) ({} : M3csHeap) {}) with
        | some (.i64 c) => Sum.inl (some (⟨24, [.i64 c], locs1, {}, {}⟩ : JvmState M3csExt M3csHeap))
        | _ => Sum.inr none) = _
      rw [m3tk_color1_fast argb]) rfl]
  jvm_rfl

theorem m3cs_execColorDefault_eq (r g b : UInt32) :
    m3csExecColorDefault r g b 0 8 = some (m3csPackRgb r g b) := by
  unfold m3csExecColorDefault
  let st0 : JvmState M3csExt M3csHeap :=
    initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 0), (4, .i32 8), (5, .null)]
      (.i32 0) ({} : M3csHeap) {}
  let locs1 : Nat → JvmVal M3csExt := setLocal st0.locals 3 (.i32 255)
  have hpre (k : Nat) :
      runJvmFast m3tkPrim2Hooks (k + 10) ColorKt_Color_default_1_prog 0 ColorKt_Color_default_1_prog st0 =
      runJvmFast m3tkPrim2Hooks k ColorKt_Color_default_1_prog 10
        [.invokestatic "androidx/compose/ui/graphics/ColorKt" "Color" "(IIII)J", .lreturn]
        ⟨10, [.i32 255, .i32 b, .i32 g, .i32 r], locs1, {}, {}⟩ := by
    jvm_rfl
  have hfull :
      runJvmFast m3tkPrim2Hooks 25 ColorKt_Color_default_1_prog 0 ColorKt_Color_default_1_prog st0 =
      some (.i64 (m3csPackRgb r g b)) := by
    rw [hpre 15]
    rw [m3cs_runJvmFast_step m3tkPrim2Hooks (st' := ⟨11, [.i64 (m3csPackRgb r g b)], locs1, {}, {}⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3tkPrim1Hooks 30 ColorKt_Color_3_prog 0 ColorKt_Color_3_prog
            (initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 255)] (.i32 0) ({} : M3csHeap) {}) with
          | some (.i64 c) => Sum.inl (some (⟨11, [.i64 c], locs1, {}, {}⟩ : JvmState M3csExt M3csHeap))
          | _ => Sum.inr none) = _
        rw [m3tk_color3_fast r g b 255]; rfl) rfl]
    jvm_rfl
  rw [show initJvmState [(0, .i32 r), (1, .i32 g), (2, .i32 b), (3, .i32 0), (4, .i32 8), (5, .null)]
      (.i32 0) ({} : M3csHeap) {} = st0 from rfl, hfull]

theorem m3cs_execColorEquals_eq (a b : UInt64) :
    m3csExecColorEquals a b = some (if a == b then 1 else 0) := by
  let st0 : JvmState M3csExt M3csHeap :=
    initJvmState [(0, .i64 a), (2, .i64 b)] (.i32 0) ({} : M3csHeap) {}
  have hu :
      runJvmFast m3tkPrim0Hooks 15 ULong_equals_impl0_prog 0 ULong_equals_impl0_prog st0 =
      some (.i32 (if a == b then 1 else 0)) := by
    have hpre (k : Nat) :
        runJvmFast m3tkPrim0Hooks (k + 3) ULong_equals_impl0_prog 0 ULong_equals_impl0_prog st0 =
        runJvmFast m3tkPrim0Hooks k ULong_equals_impl0_prog 3 (ULong_equals_impl0_prog.drop 3)
          ⟨3, [.i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1)], st0.locals, {}, {}⟩ := by
      jvm_rfl
    rw [hpre 12]
    by_cases hab : a == b
    · simp only [hab, ↓reduceIte]; jvm_rfl
    · have habF : (a == b) = false := Bool.eq_false_iff.mpr hab
      by_cases hlt : a.toBitVec.slt b.toBitVec
      · simp only [habF, Bool.false_eq_true, ↓reduceIte, hlt]; jvm_rfl
      · simp only [habF, Bool.false_eq_true, ↓reduceIte, hlt]; jvm_rfl
  unfold m3csExecColorEquals
  have hpre (k : Nat) :
      runJvmFast m3tkPrim1Hooks (k + 2) Color_equals_impl0_prog 0 Color_equals_impl0_prog st0 =
      runJvmFast m3tkPrim1Hooks k Color_equals_impl0_prog 2
        [.invokestatic "kotlin/ULong" "equals-impl0" "(JJ)Z", .ireturn]
        ⟨2, [.i64 b, .i64 a], st0.locals, {}, {}⟩ := by
    jvm_rfl
  have hfull :
      runJvmFast m3tkPrim1Hooks 15 Color_equals_impl0_prog 0 Color_equals_impl0_prog st0 =
      some (.i32 (if a == b then 1 else 0)) := by
    rw [hpre 13]
    rw [m3cs_runJvmFast_step m3tkPrim1Hooks (st' := ⟨3, [.i32 (if a == b then 1 else 0)], st0.locals, {}, {}⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3tkPrim0Hooks 15 ULong_equals_impl0_prog 0 ULong_equals_impl0_prog st0 with
          | some (.i32 eq) => Sum.inl (some (⟨3, [.i32 eq], st0.locals, {}, {}⟩ : JvmState M3csExt M3csHeap))
          | _ => Sum.inr none) = _
        rw [hu]) rfl]
    jvm_rfl
  rw [show initJvmState [(0, .i64 a), (2, .i64 b)] (.i32 0) ({} : M3csHeap) {} = st0 from rfl, hfull]

private theorem m3tk_execColorSchemeGetter_eq (fieldName : String) (v : UInt64)
    (fields : List (String × JvmVal M3csExt))
    (hFind : (fields.find? (fun x => x.fst == fieldName)).map Prod.snd = some (.i64 v)) :
    m3csExecColorSchemeGetter
      [.aload 0, .getfield "androidx/compose/material3/ColorScheme" fieldName "J", .lreturn]
      0 { objects := #[.instance "androidx/compose/material3/ColorScheme" fields] } = some v := by
  unfold m3csExecColorSchemeGetter
  let prog : List JvmInstr := [.aload 0, .getfield "androidx/compose/material3/ColorScheme" fieldName "J", .lreturn]
  let jh : JvmHeap M3csExt := { objects := #[.instance "androidx/compose/material3/ColorScheme" fields] }
  let locs : Nat → JvmVal M3csExt := (initJvmState [(0, .heapRef 0)] (.i32 0) ({} : M3csHeap) jh).locals
  have hfull : runJvmFast m3tkPrim0Hooks 8 prog 0 prog ⟨0, [], locs, jh, {}⟩ = some (.i64 v) := by
    rw [m3cs_runJvmFast_step m3tkPrim0Hooks (st' := ⟨1, [.heapRef 0], locs, jh, {}⟩)
      rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmFast_step m3tkPrim0Hooks (st' := ⟨2, [.i64 v], locs, jh, {}⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr
        dsimp only
        rw [show jh.get? 0 = some (.instance "androidx/compose/material3/ColorScheme" fields) from rfl]
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hFind]) rfl]
    jvm_rfl
  change (match runJvmFast m3tkPrim0Hooks 8 prog 0 prog ⟨0, [], locs, jh, {}⟩ with | some (.i64 c) => some c | _ => none) = some v
  rw [hfull]

private theorem m3tk_execColorSchemeInit_eq (s : M3csColorScheme48)
    (statics : List (String × String × JvmVal M3csExt)) :
    m3csExecColorSchemeInit 0 s ⟨#[.instance "androidx/compose/material3/ColorScheme" []], statics⟩ =
      some ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields s)], statics⟩ := by
  jvm_rfl

private theorem m3tk_execColorSchemeInit_addr1_eq (obj0 : HeapObj M3csExt) (s : M3csColorScheme48)
    (statics : List (String × String × JvmVal M3csExt)) :
    m3csExecColorSchemeInit 1 s ⟨#[obj0, .instance "androidx/compose/material3/ColorScheme" []], statics⟩ =
      some ⟨#[obj0, .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields s)], statics⟩ := by
  jvm_rfl

/-! ### 4. Layered Hooks Composing Real Lifted Bytecode -/

private def m3tkColorSchemeGetterProg? (method : String) : Option (List JvmInstr) :=
  match method with
  | "getPrimary-0d7_KjU" => some ColorScheme_getPrimary_prog
  | "getOnPrimary-0d7_KjU" => some ColorScheme_getOnPrimary_prog
  | "getPrimaryContainer-0d7_KjU" => some ColorScheme_getPrimaryContainer_prog
  | "getOnPrimaryContainer-0d7_KjU" => some ColorScheme_getOnPrimaryContainer_prog
  | "getInversePrimary-0d7_KjU" => some ColorScheme_getInversePrimary_prog
  | "getSecondary-0d7_KjU" => some ColorScheme_getSecondary_prog
  | "getOnSecondary-0d7_KjU" => some ColorScheme_getOnSecondary_prog
  | "getSecondaryContainer-0d7_KjU" => some ColorScheme_getSecondaryContainer_prog
  | "getOnSecondaryContainer-0d7_KjU" => some ColorScheme_getOnSecondaryContainer_prog
  | "getTertiary-0d7_KjU" => some ColorScheme_getTertiary_prog
  | "getOnTertiary-0d7_KjU" => some ColorScheme_getOnTertiary_prog
  | "getTertiaryContainer-0d7_KjU" => some ColorScheme_getTertiaryContainer_prog
  | "getOnTertiaryContainer-0d7_KjU" => some ColorScheme_getOnTertiaryContainer_prog
  | "getBackground-0d7_KjU" => some ColorScheme_getBackground_prog
  | "getOnBackground-0d7_KjU" => some ColorScheme_getOnBackground_prog
  | "getSurface-0d7_KjU" => some ColorScheme_getSurface_prog
  | "getOnSurface-0d7_KjU" => some ColorScheme_getOnSurface_prog
  | "getSurfaceVariant-0d7_KjU" => some ColorScheme_getSurfaceVariant_prog
  | "getOnSurfaceVariant-0d7_KjU" => some ColorScheme_getOnSurfaceVariant_prog
  | "getSurfaceTint-0d7_KjU" => some ColorScheme_getSurfaceTint_prog
  | "getInverseSurface-0d7_KjU" => some ColorScheme_getInverseSurface_prog
  | "getInverseOnSurface-0d7_KjU" => some ColorScheme_getInverseOnSurface_prog
  | "getError-0d7_KjU" => some ColorScheme_getError_prog
  | "getOnError-0d7_KjU" => some ColorScheme_getOnError_prog
  | "getErrorContainer-0d7_KjU" => some ColorScheme_getErrorContainer_prog
  | "getOnErrorContainer-0d7_KjU" => some ColorScheme_getOnErrorContainer_prog
  | "getOutline-0d7_KjU" => some ColorScheme_getOutline_prog
  | "getOutlineVariant-0d7_KjU" => some ColorScheme_getOutlineVariant_prog
  | "getScrim-0d7_KjU" => some ColorScheme_getScrim_prog
  | "getSurfaceBright-0d7_KjU" => some ColorScheme_getSurfaceBright_prog
  | "getSurfaceDim-0d7_KjU" => some ColorScheme_getSurfaceDim_prog
  | "getSurfaceContainer-0d7_KjU" => some ColorScheme_getSurfaceContainer_prog
  | "getSurfaceContainerHigh-0d7_KjU" => some ColorScheme_getSurfaceContainerHigh_prog
  | "getSurfaceContainerHighest-0d7_KjU" => some ColorScheme_getSurfaceContainerHighest_prog
  | "getSurfaceContainerLow-0d7_KjU" => some ColorScheme_getSurfaceContainerLow_prog
  | "getSurfaceContainerLowest-0d7_KjU" => some ColorScheme_getSurfaceContainerLowest_prog
  | "getPrimaryFixed-0d7_KjU" => some ColorScheme_getPrimaryFixed_prog
  | "getPrimaryFixedDim-0d7_KjU" => some ColorScheme_getPrimaryFixedDim_prog
  | "getOnPrimaryFixed-0d7_KjU" => some ColorScheme_getOnPrimaryFixed_prog
  | "getOnPrimaryFixedVariant-0d7_KjU" => some ColorScheme_getOnPrimaryFixedVariant_prog
  | "getSecondaryFixed-0d7_KjU" => some ColorScheme_getSecondaryFixed_prog
  | "getSecondaryFixedDim-0d7_KjU" => some ColorScheme_getSecondaryFixedDim_prog
  | "getOnSecondaryFixed-0d7_KjU" => some ColorScheme_getOnSecondaryFixed_prog
  | "getOnSecondaryFixedVariant-0d7_KjU" => some ColorScheme_getOnSecondaryFixedVariant_prog
  | "getTertiaryFixed-0d7_KjU" => some ColorScheme_getTertiaryFixed_prog
  | "getTertiaryFixedDim-0d7_KjU" => some ColorScheme_getTertiaryFixedDim_prog
  | "getOnTertiaryFixed-0d7_KjU" => some ColorScheme_getOnTertiaryFixed_prog
  | "getOnTertiaryFixedVariant-0d7_KjU" => some ColorScheme_getOnTertiaryFixedVariant_prog
  | _ => none

def m3csColorSchemeKeyTokenId? (method : String) : Option UInt32 :=
  match method with
  | "getBackground-NyzneTY" => some 0
  | "getError-NyzneTY" => some 1
  | "getErrorContainer-NyzneTY" => some 2
  | "getInverseOnSurface-NyzneTY" => some 3
  | "getInversePrimary-NyzneTY" => some 4
  | "getInverseSurface-NyzneTY" => some 5
  | "getOnBackground-NyzneTY" => some 6
  | "getOnError-NyzneTY" => some 7
  | "getOnErrorContainer-NyzneTY" => some 8
  | "getOnPrimary-NyzneTY" => some 9
  | "getOnPrimaryContainer-NyzneTY" => some 10
  | "getOnSecondary-NyzneTY" => some 11
  | "getOnSecondaryContainer-NyzneTY" => some 12
  | "getOnSurface-NyzneTY" => some 13
  | "getOnSurfaceVariant-NyzneTY" => some 14
  | "getSurfaceTint-NyzneTY" => some 15
  | "getOnTertiary-NyzneTY" => some 16
  | "getOnTertiaryContainer-NyzneTY" => some 17
  | "getOutline-NyzneTY" => some 18
  | "getOutlineVariant-NyzneTY" => some 19
  | "getPrimary-NyzneTY" => some 20
  | "getPrimaryContainer-NyzneTY" => some 21
  | "getScrim-NyzneTY" => some 22
  | "getSecondary-NyzneTY" => some 23
  | "getSecondaryContainer-NyzneTY" => some 24
  | "getSurface-NyzneTY" => some 25
  | "getSurfaceVariant-NyzneTY" => some 26
  | "getSurfaceBright-NyzneTY" => some 27
  | "getSurfaceContainer-NyzneTY" => some 28
  | "getSurfaceContainerHigh-NyzneTY" => some 29
  | "getSurfaceContainerHighest-NyzneTY" => some 30
  | "getSurfaceContainerLow-NyzneTY" => some 31
  | "getSurfaceContainerLowest-NyzneTY" => some 32
  | "getSurfaceDim-NyzneTY" => some 33
  | "getTertiary-NyzneTY" => some 34
  | "getTertiaryContainer-NyzneTY" => some 35
  | "getPrimaryFixed-NyzneTY" => some 36
  | "getPrimaryFixedDim-NyzneTY" => some 37
  | "getOnPrimaryFixed-NyzneTY" => some 38
  | "getOnPrimaryFixedVariant-NyzneTY" => some 39
  | "getSecondaryFixed-NyzneTY" => some 40
  | "getSecondaryFixedDim-NyzneTY" => some 41
  | "getOnSecondaryFixed-NyzneTY" => some 42
  | "getOnSecondaryFixedVariant-NyzneTY" => some 43
  | "getTertiaryFixed-NyzneTY" => some 44
  | "getTertiaryFixedDim-NyzneTY" => some 45
  | "getOnTertiaryFixed-NyzneTY" => some 46
  | "getOnTertiaryFixedVariant-NyzneTY" => some 47
  | _ => none

private def m3tkPop48Colors : List (JvmVal M3csExt) → Option (M3csColorScheme48 × List (JvmVal M3csExt))
  | .i64 v47 :: .i64 v46 :: .i64 v45 :: .i64 v44 :: .i64 v43 :: .i64 v42 :: .i64 v41 :: .i64 v40 :: .i64 v39 :: .i64 v38 :: .i64 v37 :: .i64 v36 :: .i64 v35 :: .i64 v34 :: .i64 v33 :: .i64 v32 :: .i64 v31 :: .i64 v30 :: .i64 v29 :: .i64 v28 :: .i64 v27 :: .i64 v26 :: .i64 v25 :: .i64 v24 :: .i64 v23 :: .i64 v22 :: .i64 v21 :: .i64 v20 :: .i64 v19 :: .i64 v18 :: .i64 v17 :: .i64 v16 :: .i64 v15 :: .i64 v14 :: .i64 v13 :: .i64 v12 :: .i64 v11 :: .i64 v10 :: .i64 v9 :: .i64 v8 :: .i64 v7 :: .i64 v6 :: .i64 v5 :: .i64 v4 :: .i64 v3 :: .i64 v2 :: .i64 v1 :: .i64 v0 :: rest =>
    some ({
      primary := v0
      onPrimary := v1
      primaryContainer := v2
      onPrimaryContainer := v3
      inversePrimary := v4
      secondary := v5
      onSecondary := v6
      secondaryContainer := v7
      onSecondaryContainer := v8
      tertiary := v9
      onTertiary := v10
      tertiaryContainer := v11
      onTertiaryContainer := v12
      background := v13
      onBackground := v14
      surface := v15
      onSurface := v16
      surfaceVariant := v17
      onSurfaceVariant := v18
      surfaceTint := v19
      inverseSurface := v20
      inverseOnSurface := v21
      error := v22
      onError := v23
      errorContainer := v24
      onErrorContainer := v25
      outline := v26
      outlineVariant := v27
      scrim := v28
      surfaceBright := v29
      surfaceDim := v30
      surfaceContainer := v31
      surfaceContainerHigh := v32
      surfaceContainerHighest := v33
      surfaceContainerLow := v34
      surfaceContainerLowest := v35
      primaryFixed := v36
      primaryFixedDim := v37
      onPrimaryFixed := v38
      onPrimaryFixedVariant := v39
      secondaryFixed := v40
      secondaryFixedDim := v41
      onSecondaryFixed := v42
      onSecondaryFixedVariant := v43
      tertiaryFixed := v44
      tertiaryFixedDim := v45
      onTertiaryFixed := v46
      onTertiaryFixedVariant := v47
    }, rest)
  | _ => none

private def m3tkPopFactory48Colors : List (JvmVal M3csExt) → Option (M3csColorScheme48 × List (JvmVal M3csExt))
  | .i64 v47 :: .i64 v46 :: .i64 v45 :: .i64 v44 :: .i64 v43 :: .i64 v42 :: .i64 v41 :: .i64 v40 :: .i64 v39 :: .i64 v38 :: .i64 v37 :: .i64 v36 :: .i64 v35 :: .i64 v34 :: .i64 v33 :: .i64 v32 :: .i64 v31 :: .i64 v30 :: .i64 v29 :: .i64 v28 :: .i64 v27 :: .i64 v26 :: .i64 v25 :: .i64 v24 :: .i64 v23 :: .i64 v22 :: .i64 v21 :: .i64 v20 :: .i64 v19 :: .i64 v18 :: .i64 v17 :: .i64 v16 :: .i64 v15 :: .i64 v14 :: .i64 v13 :: .i64 v12 :: .i64 v11 :: .i64 v10 :: .i64 v9 :: .i64 v8 :: .i64 v7 :: .i64 v6 :: .i64 v5 :: .i64 v4 :: .i64 v3 :: .i64 v2 :: .i64 v1 :: .i64 v0 :: rest =>
    some ({
      primary := v0
      onPrimary := v1
      primaryContainer := v2
      onPrimaryContainer := v3
      inversePrimary := v4
      secondary := v5
      onSecondary := v6
      secondaryContainer := v7
      onSecondaryContainer := v8
      tertiary := v9
      onTertiary := v10
      tertiaryContainer := v11
      onTertiaryContainer := v12
      background := v13
      onBackground := v14
      surface := v15
      onSurface := v16
      surfaceVariant := v17
      onSurfaceVariant := v18
      surfaceTint := v19
      inverseSurface := v20
      inverseOnSurface := v21
      error := v22
      onError := v23
      errorContainer := v24
      onErrorContainer := v25
      outline := v26
      outlineVariant := v27
      scrim := v28
      surfaceBright := v29
      surfaceDim := v35
      surfaceContainer := v30
      surfaceContainerHigh := v31
      surfaceContainerHighest := v32
      surfaceContainerLow := v33
      surfaceContainerLowest := v34
      primaryFixed := v36
      primaryFixedDim := v37
      onPrimaryFixed := v38
      onPrimaryFixedVariant := v39
      secondaryFixed := v40
      secondaryFixedDim := v41
      onSecondaryFixed := v42
      onSecondaryFixedVariant := v43
      tertiaryFixed := v44
      tertiaryFixedDim := v45
      onTertiaryFixed := v46
      onTertiaryFixedVariant := v47
    }, rest)
  | _ => none

private def m3tkPop36Colors : List (JvmVal M3csExt) → Option (M3csColorScheme48 × List (JvmVal M3csExt))
  | .i64 v35 :: .i64 v34 :: .i64 v33 :: .i64 v32 :: .i64 v31 :: .i64 v30 :: .i64 v29 :: .i64 v28 :: .i64 v27 :: .i64 v26 :: .i64 v25 :: .i64 v24 :: .i64 v23 :: .i64 v22 :: .i64 v21 :: .i64 v20 :: .i64 v19 :: .i64 v18 :: .i64 v17 :: .i64 v16 :: .i64 v15 :: .i64 v14 :: .i64 v13 :: .i64 v12 :: .i64 v11 :: .i64 v10 :: .i64 v9 :: .i64 v8 :: .i64 v7 :: .i64 v6 :: .i64 v5 :: .i64 v4 :: .i64 v3 :: .i64 v2 :: .i64 v1 :: .i64 v0 :: rest =>
    some ({
      primary := v0
      onPrimary := v1
      primaryContainer := v2
      onPrimaryContainer := v3
      inversePrimary := v4
      secondary := v5
      onSecondary := v6
      secondaryContainer := v7
      onSecondaryContainer := v8
      tertiary := v9
      onTertiary := v10
      tertiaryContainer := v11
      onTertiaryContainer := v12
      background := v13
      onBackground := v14
      surface := v15
      onSurface := v16
      surfaceVariant := v17
      onSurfaceVariant := v18
      surfaceTint := v19
      inverseSurface := v20
      inverseOnSurface := v21
      error := v22
      onError := v23
      errorContainer := v24
      onErrorContainer := v25
      outline := v26
      outlineVariant := v27
      scrim := v28
      surfaceBright := v29
      surfaceDim := v30
      surfaceContainer := v31
      surfaceContainerHigh := v32
      surfaceContainerHighest := v33
      surfaceContainerLow := v34
      surfaceContainerLowest := v35
      primaryFixed := m3csColorUnspecified
      primaryFixedDim := m3csColorUnspecified
      onPrimaryFixed := m3csColorUnspecified
      onPrimaryFixedVariant := m3csColorUnspecified
      secondaryFixed := m3csColorUnspecified
      secondaryFixedDim := m3csColorUnspecified
      onSecondaryFixed := m3csColorUnspecified
      onSecondaryFixedVariant := m3csColorUnspecified
      tertiaryFixed := m3csColorUnspecified
      tertiaryFixedDim := m3csColorUnspecified
      onTertiaryFixed := m3csColorUnspecified
      onTertiaryFixedVariant := m3csColorUnspecified
    }, rest)
  | _ => none

private def m3tkPop29Colors : List (JvmVal M3csExt) → Option (M3csColorScheme48 × List (JvmVal M3csExt))
  | .i64 v28 :: .i64 v27 :: .i64 v26 :: .i64 v25 :: .i64 v24 :: .i64 v23 :: .i64 v22 :: .i64 v21 :: .i64 v20 :: .i64 v19 :: .i64 v18 :: .i64 v17 :: .i64 v16 :: .i64 v15 :: .i64 v14 :: .i64 v13 :: .i64 v12 :: .i64 v11 :: .i64 v10 :: .i64 v9 :: .i64 v8 :: .i64 v7 :: .i64 v6 :: .i64 v5 :: .i64 v4 :: .i64 v3 :: .i64 v2 :: .i64 v1 :: .i64 v0 :: rest =>
    some ({
      primary := v0
      onPrimary := v1
      primaryContainer := v2
      onPrimaryContainer := v3
      inversePrimary := v4
      secondary := v5
      onSecondary := v6
      secondaryContainer := v7
      onSecondaryContainer := v8
      tertiary := v9
      onTertiary := v10
      tertiaryContainer := v11
      onTertiaryContainer := v12
      background := v13
      onBackground := v14
      surface := v15
      onSurface := v16
      surfaceVariant := v17
      onSurfaceVariant := v18
      surfaceTint := v19
      inverseSurface := v20
      inverseOnSurface := v21
      error := v22
      onError := v23
      errorContainer := v24
      onErrorContainer := v25
      outline := v26
      outlineVariant := v27
      scrim := v28
      surfaceBright := m3csColorUnspecified
      surfaceDim := m3csColorUnspecified
      surfaceContainer := m3csColorUnspecified
      surfaceContainerHigh := m3csColorUnspecified
      surfaceContainerHighest := m3csColorUnspecified
      surfaceContainerLow := m3csColorUnspecified
      surfaceContainerLowest := m3csColorUnspecified
      primaryFixed := m3csColorUnspecified
      primaryFixedDim := m3csColorUnspecified
      onPrimaryFixed := m3csColorUnspecified
      onPrimaryFixedVariant := m3csColorUnspecified
      secondaryFixed := m3csColorUnspecified
      secondaryFixedDim := m3csColorUnspecified
      onSecondaryFixed := m3csColorUnspecified
      onSecondaryFixedVariant := m3csColorUnspecified
      tertiaryFixed := m3csColorUnspecified
      tertiaryFixedDim := m3csColorUnspecified
      onTertiaryFixed := m3csColorUnspecified
      onTertiaryFixedVariant := m3csColorUnspecified
    }, rest)
  | _ => none

private def m3tkPopFactory36Colors : List (JvmVal M3csExt) → Option (M3csColorScheme48 × List (JvmVal M3csExt))
  | .i64 v35 :: .i64 v34 :: .i64 v33 :: .i64 v32 :: .i64 v31 :: .i64 v30 :: .i64 v29 :: .i64 v28 :: .i64 v27 :: .i64 v26 :: .i64 v25 :: .i64 v24 :: .i64 v23 :: .i64 v22 :: .i64 v21 :: .i64 v20 :: .i64 v19 :: .i64 v18 :: .i64 v17 :: .i64 v16 :: .i64 v15 :: .i64 v14 :: .i64 v13 :: .i64 v12 :: .i64 v11 :: .i64 v10 :: .i64 v9 :: .i64 v8 :: .i64 v7 :: .i64 v6 :: .i64 v5 :: .i64 v4 :: .i64 v3 :: .i64 v2 :: .i64 v1 :: .i64 v0 :: rest =>
    some ({
      primary := v0
      onPrimary := v1
      primaryContainer := v2
      onPrimaryContainer := v3
      inversePrimary := v4
      secondary := v5
      onSecondary := v6
      secondaryContainer := v7
      onSecondaryContainer := v8
      tertiary := v9
      onTertiary := v10
      tertiaryContainer := v11
      onTertiaryContainer := v12
      background := v13
      onBackground := v14
      surface := v15
      onSurface := v16
      surfaceVariant := v17
      onSurfaceVariant := v18
      surfaceTint := v19
      inverseSurface := v20
      inverseOnSurface := v21
      error := v22
      onError := v23
      errorContainer := v24
      onErrorContainer := v25
      outline := v26
      outlineVariant := v27
      scrim := v28
      surfaceBright := v29
      surfaceDim := v35
      surfaceContainer := v30
      surfaceContainerHigh := v31
      surfaceContainerHighest := v32
      surfaceContainerLow := v33
      surfaceContainerLowest := v34
      primaryFixed := m3csColorUnspecified
      primaryFixedDim := m3csColorUnspecified
      onPrimaryFixed := m3csColorUnspecified
      onPrimaryFixedVariant := m3csColorUnspecified
      secondaryFixed := m3csColorUnspecified
      secondaryFixedDim := m3csColorUnspecified
      onSecondaryFixed := m3csColorUnspecified
      onSecondaryFixedVariant := m3csColorUnspecified
      tertiaryFixed := m3csColorUnspecified
      tertiaryFixedDim := m3csColorUnspecified
      onTertiaryFixed := m3csColorUnspecified
      onTertiaryFixedVariant := m3csColorUnspecified
    }, rest)
  | _ => none

private def m3tkResolveStatic (_st : JvmState M3csExt M3csHeap) (cls field desc : String) :
    Option (JvmVal M3csExt) :=
  match cls with
  | "androidx/compose/ui/graphics/Color" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/graphics/Color$Companion;" then some (.ext .colorCompanion) else none
  | "androidx/compose/material3/tokens/ColorLightTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ColorLightTokens;" then some (.ext .colorLightTokens) else none
  | "androidx/compose/material3/tokens/ColorDarkTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ColorDarkTokens;" then some (.ext .colorDarkTokens) else none
  | "androidx/compose/material3/tokens/PaletteTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/PaletteTokens;" then some (.ext .paletteTokens) else none
  | "androidx/compose/material3/tokens/ColorSchemeKeyTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ColorSchemeKeyTokens;" then some (.ext .colorSchemeKeyTokens) else none
  | "androidx/compose/material3/MaterialTheme" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/MaterialTheme;" then some (.ext .materialTheme) else none
  | "androidx/compose/material3/ContentColorKt" =>
    if field == "LocalContentColor" && desc == "Landroidx/compose/runtime/ProvidableCompositionLocal;" then some (.ext (.compositionLocal "LocalContentColor")) else none
  | "androidx/compose/material3/ContentColorKt$LocalContentColor$1" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/ContentColorKt$LocalContentColor$1;" then some (.ext .localContentColorFn) else none
  | "androidx/compose/material3/ColorSchemeKt" =>
    if field == "LocalTonalElevationEnabled" && desc == "Landroidx/compose/runtime/ProvidableCompositionLocal;" then some (.ext (.compositionLocal "LocalTonalElevationEnabled")) else none
  | _ => none

private def m3tkStepNewClass (st : JvmState M3csExt M3csHeap) (cls : String) :
    Option (JvmState M3csExt M3csHeap) ⊕ Option (JvmVal M3csExt) :=
  let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

private def m3tkCheckCast : String → JvmVal M3csExt → Option (JvmVal M3csExt) :=
  defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/CompositionLocal", .compositionLocal tag => some (.ext (.compositionLocal tag))
    | "kotlin/jvm/functions/Function0", .localContentColorFn => some (.ext .localContentColorFn)
    | "kotlin/jvm/functions/Function0", .localTonalElevationFn => some (.ext .localTonalElevationFn)
    | "androidx/compose/ui/graphics/Color", .boxedColor bits => some (.ext (.boxedColor bits))
    | "androidx/compose/material3/MaterialTheme$Values", .themeValues a t s m => some (.ext (.themeValues a t s m))
    | "java/lang/Object", v => some (.ext v)
    | _, _ => none

private def m3tkStepInvokeInterface (st : JvmState M3csExt M3csHeap) (cls method desc : String) :
    Option (JvmState M3csExt M3csHeap) ⊕ Option (JvmVal M3csExt) :=
  match cls with
  | "androidx/compose/runtime/Composer" =>
    match method, desc, st.stack with
    | "startReplaceGroup", "(I)V", .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "endReplaceGroup", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "consume", "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
        .ext (.compositionLocal tag) :: .ext .composer :: rest =>
      let res : JvmVal M3csExt :=
        match tag with
        | "LocalMaterialTheme" =>
          .ext (.themeValues st.heap.themeSchemeAddr st.heap.themeTypoId st.heap.themeShapeId st.heap.themeMotionId)
        | "LocalContentColor" => .ext (.boxedColor st.heap.localContentColor)
        | "LocalTonalElevationEnabled" => .boxedBool st.heap.tonalElevationEnabled
        | _ => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def m3tkStepInvokeDynamic (st : JvmState M3csExt M3csHeap) (bsmKind bsmArg desc : String) :
    Option (JvmState M3csExt M3csHeap) ⊕ Option (JvmVal M3csExt) :=
  match bsmKind, bsmArg, desc with
  | "LambdaMetafactory",
      "REF_invokeStatic androidx/compose/material3/ColorSchemeKt.LocalTonalElevationEnabled$lambda$0:()Z",
      "()Lkotlin/jvm/functions/Function0;" =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .localTonalElevationFn :: st.stack })
  | _, _, _ => .inr none

/-- Layer 1 (`m3csBaseHooks`): directly composes real lifted `ColorKt_Color_default_1_prog`,
    `Color_equals_impl0_prog`, `ColorScheme_init_prog`, and all 48 `ColorScheme_get*_prog`. -/
def m3csBaseHooks : JvmHooks M3csExt M3csHeap where
  beqExt := fun a b => a == b
  checkCast := m3tkCheckCast
  resolveStatic := m3tkResolveStatic
  stepNewClass := m3tkStepNewClass
  stepInvokeInterface := m3tkStepInvokeInterface
  stepInvokeDynamic := m3tkStepInvokeDynamic
  stepInvokeSpecial st cls method desc :=
    match cls with
    | "java/lang/Object" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "androidx/compose/material3/ColorScheme" =>
      match method with
      | "<init>" =>
        if desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJLkotlin/jvm/internal/DefaultConstructorMarker;)V" then
          match st.stack with
          | _marker :: rest1 =>
            match m3tkPop48Colors rest1 with
            | some (s, .heapRef addr :: rest2) =>
              match m3csExecColorSchemeInit addr s st.jvmHeap with
              | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest2, jvmHeap := jh' })
              | none => .inr none
            | _ => .inr none
          | _ => .inr none
        else if desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)V" then
          match m3tkPop48Colors st.stack with
          | some (s, .heapRef addr :: rest2) =>
            match m3csExecColorSchemeInit addr s st.jvmHeap with
            | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest2, jvmHeap := jh' })
            | none => .inr none
          | _ => .inr none
        else .inr none
      | _ => .inr none
    | "androidx/compose/material3/MaterialTheme"
    | "androidx/compose/material3/ContentColorKt$LocalContentColor$1"
    | "androidx/compose/material3/tokens/ColorLightTokens"
    | "androidx/compose/material3/tokens/ColorDarkTokens"
    | "androidx/compose/material3/tokens/PaletteTokens" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls with
    | "androidx/compose/material3/ColorScheme" =>
      if desc == "()J" then
        match m3tkColorSchemeGetterProg? method, st.stack with
        | some prog, .heapRef addr :: rest =>
          match m3csExecColorSchemeGetter prog addr st.jvmHeap with
          | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
          | none => .inr none
        | _, _ => .inr none
      else .inr none
    | "androidx/compose/ui/graphics/Color$Companion" =>
      match method, desc, st.stack with
      | "getUnspecified-0d7_KjU", "()J", .ext .colorCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 m3csColorUnspecified :: rest })
      | "getBlack-0d7_KjU", "()J", .ext .colorCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 m3csColorBlack :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/graphics/Color" =>
      match method, desc, st.stack with
      | "unbox-impl", "()J", .ext (.boxedColor bits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/material3/tokens/ColorSchemeKeyTokens" =>
      if desc == "()I" then
        match m3csColorSchemeKeyTokenId? method, st.stack with
        | some tid, .ext .colorSchemeKeyTokens :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 tid :: rest })
        | _, _ => .inr none
      else .inr none
    | "androidx/compose/material3/MaterialTheme$Values" =>
      match method, desc, st.stack with
      | "getColorScheme", "()Landroidx/compose/material3/ColorScheme;", .ext (.themeValues addr _ _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
      | "getTypography", "()Landroidx/compose/material3/Typography;", .ext (.themeValues _ t _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.typography t) :: rest })
      | "getShapes", "()Landroidx/compose/material3/Shapes;", .ext (.themeValues _ _ sh _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.shapes sh) :: rest })
      | "getMotionScheme", "()Landroidx/compose/material3/MotionScheme;", .ext (.themeValues _ _ _ m) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.motionScheme m) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Boolean" =>
      match method, desc, st.stack with
      | "booleanValue", "()Z", .boxedBool b :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls with
    | "androidx/compose/ui/graphics/ColorKt" =>
      match method, desc, st.stack with
      | "Color$default", "(IIIIILjava/lang/Object;)J",
          _handler :: .i32 mask :: .i32 a :: .i32 b :: .i32 g :: .i32 r :: rest =>
        match m3csExecColorDefault r g b a mask with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | "compositeOver--OWjLjI", "(JJ)J", .i64 bg :: .i64 fg :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.compositeOverFn fg bg) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/graphics/Color" =>
      match method, desc, st.stack with
      | "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
        match m3csExecColorEquals a b with
        | some eq => .inl (some { st with pc := st.pc + 1, stack := .i32 eq :: rest })
        | none => .inr none
      | "box-impl", "(J)Landroidx/compose/ui/graphics/Color;", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedColor bits) :: rest })
      | "toString-impl", "(J)Ljava/lang/String;", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.colorToStringFn bits) :: rest })
      | "copy-wmQWz5c$default", "(JFFFFILjava/lang/Object;)J",
          _h :: .i32 _m :: .f32 _b :: .f32 _g :: .f32 _r :: .f32 alpha :: .i64 base :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.colorCopyAlphaFn base alpha) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/material3/tokens/ColorToken" =>
      match method, desc, st.stack with
      | "equals-impl0", "(II)Z", .i32 b :: .i32 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/unit/Dp" =>
      match method, desc, st.stack with
      | "constructor-impl", "(F)F", .f32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
      | "equals-impl0", "(FF)Z", .f32 b :: .f32 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Math" =>
      match method, desc, st.stack with
      | "log", "(D)D", .f64 x :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (st.heap.logFn x) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt" =>
      match method, desc, st.stack with
      | "isTraceInProgress", "()Z", stack =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.traceEnabled then 1 else 0) :: stack })
      | "sourceInformationMarkerStart", "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
          .str _ :: .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "sourceInformationMarkerEnd", "(Landroidx/compose/runtime/Composer;)V", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "sourceInformation", "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V",
          .str _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "traceEventStart", "(IIILjava/lang/String;)V", .str _ :: .i32 _ :: .i32 _ :: .i32 _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "traceEventEnd", "()V", stack =>
        .inl (some { st with pc := st.pc + 1, stack := stack })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/CompositionLocalKt" =>
      match method, desc, st.stack with
      | "staticCompositionLocalOf", "(Lkotlin/jvm/functions/Function0;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
          .ext .localTonalElevationFn :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalTonalElevationEnabled") :: rest })
      | "compositionLocalOf$default", "(Landroidx/compose/runtime/SnapshotMutationPolicy;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
          _h :: .i32 _m :: .ext .localContentColorFn :: _pol :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalContentColor") :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/material3/MaterialThemeKt" =>
      match method, desc, st.stack with
      | "access$get_localMaterialTheme$p", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", stack =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalMaterialTheme") :: stack })
      | _, _, _ => .inr none
    | _ => .inr none

/-- Layer 2 (`m3csHooks`): composes real lifted `ColorSchemeKt` / `ColorScheme` / `MaterialTheme` /
    `ContentColorKt` methods directly. -/
def m3csHooks : JvmHooks M3csExt M3csHeap :=
  { m3csBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/ColorScheme" =>
        if method == "<init>" && desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)V" then
          match m3tkPop36Colors st.stack with
          | some (s, .heapRef addr :: rest) =>
            match runJvmResFast m3csBaseHooks 120 ColorScheme_init_1_prog 0 ColorScheme_init_1_prog
                (initJvmState ((m3csInitSlots48 addr s).take 37) (.i32 0) st.heap st.jvmHeap) with
            | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
            | _ => .inr none
          | _ => .inr none
        else if method == "<init>" && desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)V" then
          match m3tkPop29Colors st.stack with
          | some (s, .heapRef addr :: rest) =>
            match runJvmResFast m3csBaseHooks 120 ColorScheme_init_2_prog 0 ColorScheme_init_2_prog
                (initJvmState ((m3csInitSlots48 addr s).take 30) (.i32 0) st.heap st.jvmHeap) with
            | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
            | _ => .inr none
          | _ => .inr none
        else m3csBaseHooks.stepInvokeSpecial st cls method desc
      | _ => m3csBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/MaterialTheme" =>
        match method, desc, st.stack with
        | "getLocalMaterialTheme", "()Landroidx/compose/runtime/CompositionLocal;", .ext .materialTheme :: rest =>
          match runJvmFast m3csBaseHooks 10 MaterialTheme_getLocalMaterialTheme_prog 0 MaterialTheme_getLocalMaterialTheme_prog
              (initJvmState [(0, .ext .materialTheme)] (.i32 0) st.heap st.jvmHeap) with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => m3csBaseHooks.stepInvokeVirtual st cls method desc
      | "androidx/compose/material3/ContentColorKt$LocalContentColor$1" =>
        match method, desc, st.stack with
        | "invoke-0d7_KjU", "()J", .ext .localContentColorFn :: rest =>
          match runJvmFast m3csBaseHooks 10 ContentColorKt_LocalContentColor_1_invoke_prog 0 ContentColorKt_LocalContentColor_1_invoke_prog
              (initJvmState [(0, .ext .localContentColorFn)] (.i32 0) st.heap st.jvmHeap) with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => m3csBaseHooks.stepInvokeVirtual st cls method desc
      | "androidx/compose/material3/ColorScheme" =>
        if method == "copy-_VG5OTI" && desc == "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" then
          match m3tkPop48Colors st.stack with
          | some (s, .heapRef addr :: rest) =>
            match runJvmResFast m3csBaseHooks 100 ColorScheme_copy_prog 0 ColorScheme_copy_prog
                (initJvmState (m3csInitSlots48 addr s) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else m3csBaseHooks.stepInvokeVirtual st cls method desc
      | _ => m3csBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/ColorSchemeKt" =>
        match method, desc with
        | "lightColorScheme-_VG5OTI", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPopFactory48Colors st.stack with
          | some (s, rest) =>
            match runJvmResFast m3csBaseHooks 100 ColorSchemeKt_lightColorScheme_prog 0 ColorSchemeKt_lightColorScheme_prog
                (initJvmState (m3csFactorySlots48 s) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | "darkColorScheme-_VG5OTI", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPopFactory48Colors st.stack with
          | some (s, rest) =>
            match runJvmResFast m3csBaseHooks 100 ColorSchemeKt_darkColorScheme_prog 0 ColorSchemeKt_darkColorScheme_prog
                (initJvmState (m3csFactorySlots48 s) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | "contentColorFor-4WTKRHQ", "(Landroidx/compose/material3/ColorScheme;J)J" =>
          match st.stack with
          | .i64 bg :: .heapRef addr :: rest =>
            match runJvmFast m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog 0 ColorSchemeKt_contentColorFor_prog
                (initJvmState [(0, .heapRef addr), (1, .i64 bg)] (.i32 0) st.heap st.jvmHeap) with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _ => .inr none
        | "fromToken-_Htp75A", "(Landroidx/compose/material3/ColorScheme;I)J" =>
          match st.stack with
          | .i32 tok :: .heapRef addr :: rest =>
            match runJvmFast m3csBaseHooks 500 ColorSchemeKt_fromToken_prog 0 ColorSchemeKt_fromToken_prog
                (initJvmState [(0, .heapRef addr), (1, .i32 tok)] (.i32 0) st.heap st.jvmHeap) with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _ => .inr none
        | "surfaceColorAtElevation-3ABfNKs", "(Landroidx/compose/material3/ColorScheme;F)J" =>
          match st.stack with
          | .f32 elev :: .heapRef addr :: rest =>
            match runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
                (initJvmState [(0, .heapRef addr), (1, .f32 elev)] (.i32 0) st.heap st.jvmHeap) with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _ => .inr none
        | _, _ => m3csBaseHooks.stepInvokeStatic st cls method desc
      | "androidx/compose/material3/ContentColorKt" =>
        match method, desc, st.stack with
        | "getLocalContentColor", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", stack =>
          match runJvmFast m3csBaseHooks 10 ContentColorKt_getLocalContentColor_prog 0 ContentColorKt_getLocalContentColor_prog
              (initJvmState [] (.i32 0) st.heap st.jvmHeap) with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: stack })
          | none => .inr none
        | _, _, _ => m3csBaseHooks.stepInvokeStatic st cls method desc
      | _ => m3csBaseHooks.stepInvokeStatic st cls method desc }

/-- Layer 3 (`m3csDelegHooks`): extends `m3csHooks` with real lifted 48-arg `$default` factories
    and `MaterialTheme.getColorScheme`. -/
def m3csDelegHooks : JvmHooks M3csExt M3csHeap :=
  { m3csHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/MaterialTheme" =>
        match method, desc, st.stack with
        | "getColorScheme", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;",
            .i32 changed :: .ext .composer :: .ext .materialTheme :: rest =>
          match runJvmFast m3csHooks 60 MaterialTheme_getColorScheme_prog 0 MaterialTheme_getColorScheme_prog
              (initJvmState [(0, .ext .materialTheme), (1, .ext .composer), (2, .i32 changed)] (.i32 0) st.heap st.jvmHeap) with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => m3csHooks.stepInvokeVirtual st cls method desc
      | _ => m3csHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/ColorScheme" =>
        match method, desc, st.stack with
        | "copy-_VG5OTI$default",
            "(Landroidx/compose/material3/ColorScheme;JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
            _h :: .i32 m2 :: .i32 m1 :: rest1 =>
          match m3tkPop48Colors rest1 with
          | some (inp, .heapRef addr :: rest2) =>
            match runJvmResFast m3csHooks 500 ColorScheme_copy__VG5OTI_default_prog 0 ColorScheme_copy__VG5OTI_default_prog
                (initJvmState (m3csInitSlots48 addr inp ++ [(97, .i32 m1), (98, .i32 m2), (99, .null)])
                  (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest2, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        | _, _, _ => m3csHooks.stepInvokeStatic st cls method desc
      | "androidx/compose/material3/ColorSchemeKt" =>
        match method, desc, st.stack with
        | "lightColorScheme-_VG5OTI$default",
            "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
            _h :: .i32 m2 :: .i32 m1 :: rest1 =>
          match m3tkPopFactory48Colors rest1 with
          | some (inp, rest2) =>
            match runJvmResFast m3csHooks 1200 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 0
                ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
                (initJvmState (m3csFactorySlots48 inp ++ [(96, .i32 m1), (97, .i32 m2), (98, .null)])
                  (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest2, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | "darkColorScheme-_VG5OTI$default",
            "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
            _h :: .i32 m2 :: .i32 m1 :: rest1 =>
          match m3tkPopFactory48Colors rest1 with
          | some (inp, rest2) =>
            match runJvmResFast m3csHooks 1200 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 0
                ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
                (initJvmState (m3csFactorySlots48 inp ++ [(96, .i32 m1), (97, .i32 m2), (98, .null)])
                  (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest2, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | _, _, _ => m3csHooks.stepInvokeStatic st cls method desc
      | _ => m3csHooks.stepInvokeStatic st cls method desc }

/-- Layer 4 (`m3csTopHooks`): extends `m3csDelegHooks` by routing deprecated 36-arg / 29-arg
    `copy` and `lightColorScheme`/`darkColorScheme` overloads directly to their real lifted `_prog`s
    (zero shadow-model shortcuts). -/
def m3csTopHooks : JvmHooks M3csExt M3csHeap :=
  { m3csDelegHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/ColorScheme" =>
        match method, desc with
        | "copy-C-Xl9yA", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPop36Colors st.stack with
          | some (inp, .heapRef addr :: rest) =>
            match runJvmResFast m3csDelegHooks 100 ColorScheme_copy_2_prog 0 ColorScheme_copy_2_prog
                (initJvmState ((m3csInitSlots48 addr inp).take 37) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        | "copy-G1PFc-w", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPop29Colors st.stack with
          | some (inp, .heapRef addr :: rest) =>
            match runJvmResFast m3csDelegHooks 100 ColorScheme_copy_1_prog 0 ColorScheme_copy_1_prog
                (initJvmState ((m3csInitSlots48 addr inp).take 30) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        | _, _ => m3csDelegHooks.stepInvokeVirtual st cls method desc
      | _ => m3csDelegHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "androidx/compose/material3/ColorSchemeKt" =>
        match method, desc with
        | "lightColorScheme-C-Xl9yA", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPopFactory36Colors st.stack with
          | some (inp, rest) =>
            match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_1_prog 0 ColorSchemeKt_lightColorScheme_1_prog
                (initJvmState ((m3csFactorySlots48 inp).take 36) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | "lightColorScheme-G1PFc-w", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPop29Colors st.stack with
          | some (inp, rest) =>
            match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_2_prog 0 ColorSchemeKt_lightColorScheme_2_prog
                (initJvmState ((m3csFactorySlots48 inp).take 29) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | "darkColorScheme-C-Xl9yA", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPopFactory36Colors st.stack with
          | some (inp, rest) =>
            match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_1_prog 0 ColorSchemeKt_darkColorScheme_1_prog
                (initJvmState ((m3csFactorySlots48 inp).take 36) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | "darkColorScheme-G1PFc-w", "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;" =>
          match m3tkPop29Colors st.stack with
          | some (inp, rest) =>
            match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_2_prog 0 ColorSchemeKt_darkColorScheme_2_prog
                (initJvmState ((m3csFactorySlots48 inp).take 29) (.i32 0) st.heap st.jvmHeap) with
            | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | _, _ => m3csDelegHooks.stepInvokeStatic st cls method desc
      | _ => m3csDelegHooks.stepInvokeStatic st cls method desc }

instance : HasDefaultIsZero m3csBaseHooks := ⟨rfl⟩
instance : HasDefaultIsZero m3csHooks := ⟨rfl⟩
instance : HasDefaultIsZero m3csDelegHooks := ⟨rfl⟩
instance : HasDefaultIsZero m3csTopHooks := ⟨rfl⟩

def m3csInitState (slots : List (Nat × JvmVal M3csExt))
    (jh : JvmHeap M3csExt := {}) (hp : M3csHeap := {}) : JvmState M3csExt M3csHeap :=
  initJvmState slots (.i32 0) hp jh

def m3csSchemeHeap (s : M3csColorScheme48) : JvmHeap M3csExt :=
  { objects := #[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields s)] }

/-! ### 5. Reusable O(1) Symbolic Stepping Lemmas -/

private theorem m3tk_palette_token_step (r g b : UInt32) (expected : UInt64)
    (hpack : m3csPackRgb r g b = expected) :
    runJvm m3csBaseHooks 15
      [.iconst 0, .istore 1, .iconst r, .iconst g, .iconst b, .iconst 0, .iconst 8, .aconstNull,
       .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J",
       .lreturn]
      (m3csInitState [(0, .ext .paletteTokens)]) = some (.i64 expected) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let prog : List JvmInstr := [.iconst 0, .istore 1, .iconst r, .iconst g, .iconst b, .iconst 0, .iconst 8, .aconstNull,
    .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J", .lreturn]
  let locs1 := setLocal (m3csInitState [(0, .ext .paletteTokens)]).locals 1 (.i32 0)
  have hpre (k : Nat) : runJvmFast m3csBaseHooks (k + 8) prog 0 prog (m3csInitState [(0, .ext .paletteTokens)]) =
      runJvmFast m3csBaseHooks k prog 8
        [.invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J", .lreturn]
        ⟨8, [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r], locs1, {}, {}⟩ := by
    jvm_rfl
  rw [hpre 7]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨9, [.i64 expected], locs1, {}, {}⟩)
    rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorDefault r g b 0 8 with
        | some c => Sum.inl (some (⟨9, [.i64 c], locs1, {}, {}⟩ : JvmState M3csExt M3csHeap))
        | none => Sum.inr none) = _
      rw [m3cs_execColorDefault_eq, hpack]) rfl]
  jvm_rfl

private theorem m3tk_color_token_step (tokVal : M3csExt) (r g b : UInt32) (expected : UInt64)
    (hpack : m3csPackRgb r g b = expected) :
    runJvm m3csBaseHooks 20
      [.iconst 0, .istore 1,
       .getstatic "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE"
         "Landroidx/compose/material3/tokens/PaletteTokens;",
       .astore 2, .iconst 0, .istore 3,
       .iconst r, .iconst g, .iconst b, .iconst 0, .iconst 8, .aconstNull,
       .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J",
       .lreturn]
      (m3csInitState [(0, .ext tokVal)]) = some (.i64 expected) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let prog : List JvmInstr := [.iconst 0, .istore 1,
    .getstatic "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE" "Landroidx/compose/material3/tokens/PaletteTokens;",
    .astore 2, .iconst 0, .istore 3, .iconst r, .iconst g, .iconst b, .iconst 0, .iconst 8, .aconstNull,
    .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J", .lreturn]
  let locs1 := setLocal (setLocal (setLocal (m3csInitState [(0, .ext tokVal)]).locals 1 (.i32 0)) 2 (.ext .paletteTokens)) 3 (.i32 0)
  have hpre (k : Nat) : runJvmFast m3csBaseHooks (k + 12) prog 0 prog (m3csInitState [(0, .ext tokVal)]) =
      runJvmFast m3csBaseHooks k prog 12
        [.invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J", .lreturn]
        ⟨12, [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r], locs1, {}, {}⟩ := by
    jvm_rfl
  rw [hpre 8]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨13, [.i64 expected], locs1, {}, {}⟩)
    rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorDefault r g b 0 8 with
        | some c => Sum.inl (some (⟨13, [.i64 c], locs1, {}, {}⟩ : JvmState M3csExt M3csHeap))
        | none => Sum.inr none) = _
      rw [m3cs_execColorDefault_eq, hpack]) rfl]
  jvm_rfl

private theorem m3tk_color_getter_step (fieldName : String) (v : UInt64) :
    runJvm m3csBaseHooks 10
      [.aload 0, .getfield "androidx/compose/material3/ColorScheme" fieldName "J", .lreturn]
      (m3csInitState [(0, .heapRef 0)]
        { objects := #[.instance "androidx/compose/material3/ColorScheme" [(fieldName, .i64 v)]] }) =
      some (.i64 v) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let prog : List JvmInstr := [.aload 0, .getfield "androidx/compose/material3/ColorScheme" fieldName "J", .lreturn]
  let jh : JvmHeap M3csExt := { objects := #[.instance "androidx/compose/material3/ColorScheme" [(fieldName, .i64 v)]] }
  let locs := (m3csInitState [(0, .heapRef 0)] jh).locals
  rw [show m3csInitState [(0, .heapRef 0)] jh = ⟨0, [], locs, jh, {}⟩ from rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨1, [.heapRef 0], locs, jh, {}⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨2, [.i64 v], locs, jh, {}⟩) rfl (by intro h; cases h) (by
    unfold stepInstr
    dsimp only
    rw [show jh.get? 0 = some (.instance "androidx/compose/material3/ColorScheme" [(fieldName, .i64 v)]) from rfl]
    simp only [List.find?, beq_self_eq_true, Bool.true_or, ↓reduceIte, Option.map]) rfl]
  jvm_rfl

private theorem m3tk_cached_get_step (fieldName desc tag : String) (id : Nat) :
    runJvm m3csBaseHooks 10
      [.aload 0, .getfield "androidx/compose/material3/ColorScheme" fieldName desc, .areturn]
      (m3csInitState [(0, .heapRef 0)]
        { objects := #[.instance "androidx/compose/material3/ColorScheme" [(fieldName, .ext (.cachedObj tag id))]] }) =
      some (.ext (.cachedObj tag id)) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let prog : List JvmInstr := [.aload 0, .getfield "androidx/compose/material3/ColorScheme" fieldName desc, .areturn]
  let jh : JvmHeap M3csExt := { objects := #[.instance "androidx/compose/material3/ColorScheme" [(fieldName, .ext (.cachedObj tag id))]] }
  let locs := (m3csInitState [(0, .heapRef 0)] jh).locals
  rw [show m3csInitState [(0, .heapRef 0)] jh = ⟨0, [], locs, jh, {}⟩ from rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨1, [.heapRef 0], locs, jh, {}⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨2, [.ext (.cachedObj tag id)], locs, jh, {}⟩) rfl (by intro h; cases h) (by
    unfold stepInstr
    dsimp only
    rw [show jh.get? 0 = some (.instance "androidx/compose/material3/ColorScheme" [(fieldName, .ext (.cachedObj tag id))]) from rfl]
    simp only [List.find?, beq_self_eq_true, Bool.true_or, ↓reduceIte, Option.map]) rfl]
  jvm_rfl

private theorem m3tk_cached_set_step (fieldName desc tag : String) (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10
        [.aload 0, .aload 1, .putfield "androidx/compose/material3/ColorScheme" fieldName desc, .vreturn]
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj tag id))]
          { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) fieldName = some (.ext (.cachedObj tag id)) := by
  have heq : (fieldName == fieldName) = true := beq_self_eq_true fieldName
  refine ⟨⟨3, [], (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj tag id))]
      { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }).locals,
      ⟨#[.instance "androidx/compose/material3/ColorScheme" [(fieldName, narrowForFieldDesc desc (.ext (.cachedObj tag id)))]], []⟩, {}⟩,
    ?_, ?_⟩
  · apply runJvmRes_of_runJvmResFast m3csBaseHooks _ _ _ _ _ _ rfl rfl
    jvm_rfl
  · unfold JvmHeap.readField?
    change (([(fieldName, narrowForFieldDesc desc (JvmVal.ext (M3csExt.cachedObj tag id)))].find? (fun (f, _) => f == fieldName)).map Prod.snd) =
      some (JvmVal.ext (M3csExt.cachedObj tag id))
    simp only [List.find?, heq, Option.map, narrowForFieldDesc]
    split <;> rfl

private theorem m3tk_vreturn_step :
    runJvm m3csBaseHooks 5 [.vreturn] (m3csInitState []) = some .unit := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

/-- O(1) invariant update for `lightColorScheme$default` / `darkColorScheme$default`. -/
private theorem m3tk_update_factory_inv {n k s1 s2 s3 s4 : Nat}
    {expected inp : M3csColorScheme48} {locs locs' : Nat → JvmVal M3csExt}
    (hs1 : s1 ≥ 2 * n) (hs2 : s2 ≥ 2 * n) (hs3 : s3 ≥ 2 * n) (hs4 : s4 ≥ 2 * n)
    (hinv : ∀ j, j < n → locs (2 * j) = .i64 (if j < k then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j))
    (hv : locs' (2 * k) = .i64 (m3csFactorySlotVal expected k))
    (hpres : ∀ s, s ≠ 2 * k → s ≠ s1 → s ≠ s2 → s ≠ s3 → s ≠ s4 → locs' s = locs s) :
    ∀ j, j < n → locs' (2 * j) = .i64 (if j < k + 1 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; simp [hv]
  · rw [hpres (2 * j) (by omega) (by omega) (by omega) (by omega) (by omega), hinv j hj]
    by_cases hlt : j < k
    · simp [hlt, show j < k + 1 by omega]
    · simp [hlt, show ¬ (j < k + 1) by omega]

/-- O(1) invariant update for `surfaceTint` step (no scratch slots). -/
private theorem m3tk_update_factory_inv_st {n k : Nat}
    {expected inp : M3csColorScheme48} {locs locs' : Nat → JvmVal M3csExt}
    (hinv : ∀ j, j < n → locs (2 * j) = .i64 (if j < k then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j))
    (hv : locs' (2 * k) = .i64 (m3csFactorySlotVal expected k))
    (hpres : ∀ s, s ≠ 2 * k → locs' s = locs s) :
    ∀ j, j < n → locs' (2 * j) = .i64 (if j < k + 1 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; simp [hv]
  · rw [hpres (2 * j) (by omega), hinv j hj]
    by_cases hlt : j < k
    · simp [hlt, show j < k + 1 by omega]
    · simp [hlt, show ¬ (j < k + 1) by omega]

/-- O(1) invariant update for `ColorScheme.copy*$default`. -/
private theorem m3tk_update_copy_inv {n k : Nat}
    {expected inp : M3csColorScheme48} {locs locs' : Nat → JvmVal M3csExt}
    (hinv : ∀ j, j < n → locs (1 + 2 * j) = .i64 (if j < k then m3csInitSlotVal expected j else m3csInitSlotVal inp j))
    (hv : locs' (1 + 2 * k) = .i64 (m3csInitSlotVal expected k))
    (hpres : ∀ s, s ≠ 1 + 2 * k → locs' s = locs s) :
    ∀ j, j < n → locs' (1 + 2 * j) = .i64 (if j < k + 1 then m3csInitSlotVal expected j else m3csInitSlotVal inp j) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; simp [hv]
  · rw [hpres (1 + 2 * j) (by omega), hinv j hj]
    by_cases hlt : j < k
    · simp [hlt, show j < k + 1 by omega]
    · simp [hlt, show ¬ (j < k + 1) by omega]

/-- Generic 21-instruction Kotlin `$default` token block (`lightColorScheme$default` / `darkColorScheme$default`). -/
private theorem m3tk_step_token_bit {hooks : JvmHooks M3csExt M3csHeap} [HasDefaultIsZero hooks]
    {tokCls tokDesc : String} {tokExt : M3csExt}
    (hStatTok : ∀ st, hooks.resolveStatic st tokCls "INSTANCE" tokDesc = some (.ext tokExt))
    (hStatPal : ∀ st, hooks.resolveStatic st "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE"
      "Landroidx/compose/material3/tokens/PaletteTokens;" = some (.ext .paletteTokens))
    (hColorDef : ∀ st r g b,
      st.stack = [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r] →
      hooks.stepInvokeStatic st "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" =
        .inl (some { st with pc := st.pc + 1, stack := [.i64 (m3csPackRgb r g b)] }))
    {f pc maskSlot targetSlot s1 s2 s3 s4 : Nat}
    {bit mask r g b : UInt32} {curVal : UInt64}
    {prog rest : List JvmInstr} {retVal : JvmVal M3csExt} {targetHeap : JvmHeap M3csExt}
    {locs : Nat → JvmVal M3csExt} {jh : JvmHeap M3csExt} {hp : M3csHeap}
    (hdropCur : prog.drop pc =
      .iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 21) ::
      .getstatic tokCls "INSTANCE" tokDesc :: .astore s1 :: .iconst 0 :: .istore s2 ::
      .getstatic "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE"
        "Landroidx/compose/material3/tokens/PaletteTokens;" ::
      .astore s3 :: .iconst 0 :: .istore s4 ::
      .iconst r :: .iconst g :: .iconst b :: .iconst 0 :: .iconst 8 :: .aconstNull ::
      .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" ::
      .nop :: .lstore targetSlot :: rest)
    (hmask : locs maskSlot = .i32 mask)
    (hcur : locs targetSlot = .i64 curVal)
    (hjhTok : jh.getStatic? tokCls "INSTANCE" = none)
    (hjhPal : jh.getStatic? "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE" = none)
    (hres : ∀ locs',
      locs' targetSlot = .i64 (if (mask &&& bit) == 0 then curVal else m3csPackRgb r g b) →
      (∀ k, k ≠ targetSlot → k ≠ s1 → k ≠ s2 → k ≠ s3 → k ≠ s4 → locs' k = locs k) →
      prog.drop (pc + 21) = rest →
      ∀ f', f' ≥ f →
        ∃ endSt, runJvmResFast hooks f' prog (pc + 21) rest ⟨pc + 21, [], locs', jh, hp⟩ = some (retVal, endSt) ∧
          endSt.jvmHeap = targetHeap) :
    ∃ endSt,
      runJvmResFast hooks (f + 21) prog pc
        (.iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 21) ::
         .getstatic tokCls "INSTANCE" tokDesc :: .astore s1 :: .iconst 0 :: .istore s2 ::
         .getstatic "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE"
           "Landroidx/compose/material3/tokens/PaletteTokens;" ::
         .astore s3 :: .iconst 0 :: .istore s4 ::
         .iconst r :: .iconst g :: .iconst b :: .iconst 0 :: .iconst 8 :: .aconstNull ::
         .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" ::
         .nop :: .lstore targetSlot :: rest)
        ⟨pc, [], locs, jh, hp⟩ = some (retVal, endSt) ∧
      endSt.jvmHeap = targetHeap := by
  have hdrop : prog.drop (pc + 21) = rest := by
    rw [← List.drop_drop, hdropCur]; rfl
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 1, [.i32 mask], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hmask]) rfl]
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  cases hbit : ((mask &&& bit) == 0)
  · rw [runJvmResFast_ifeq_fallthrough hooks hbit]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 5, [.ext tokExt], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hjhTok, hStatTok]) rfl]
    let l1 := setLocal (setLocal locs s1 (.ext tokExt)) s2 (.i32 0)
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 6, [], setLocal locs s1 (.ext tokExt), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 7, [.i32 0], setLocal locs s1 (.ext tokExt), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 8, [], l1, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 9, [.ext .paletteTokens], l1, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hjhPal, hStatPal]) rfl]
    let l2 := setLocal (setLocal l1 s3 (.ext .paletteTokens)) s4 (.i32 0)
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 10, [], setLocal l1 s3 (.ext .paletteTokens), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 11, [.i32 0], setLocal l1 s3 (.ext .paletteTokens), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 12, [], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 13, [.i32 r], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 14, [.i32 g, .i32 r], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 15, [.i32 b, .i32 g, .i32 r], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 16, [.i32 0, .i32 b, .i32 g, .i32 r], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 17, [.i32 8, .i32 0, .i32 b, .i32 g, .i32 r], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 18, [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 19, [.i64 (m3csPackRgb r g b)], l2, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr stepInvokeStaticGeneric; exact hColorDef _ r g b rfl) rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 20, [.i64 (m3csPackRgb r g b)], l2, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 21, [], setLocal l2 targetSlot (.i64 (m3csPackRgb r g b)), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    exact hres _
      (by simp [setLocal, hbit])
      (fun k hkt h1 h2 h3 h4 => by simp [l2, l1, setLocal, hkt, h1, h2, h3, h4])
      hdrop f (Nat.le_refl f)
  · rw [runJvmResFast_ifeq_branch hooks (beq_iff_eq.mp hbit), hdrop]
    exact hres locs (by simp [hcur, hbit]) (fun _ _ _ _ _ _ => rfl) hdrop (f + 17) (by omega)

/-- Generic 6-instruction `surfaceTint` default block (`if (mask &&& 524288) != 0 then local 38 := local 0`). -/
private theorem m3tk_step_surfaceTint_bit {hooks : JvmHooks M3csExt M3csHeap} [HasDefaultIsZero hooks]
    {f pc maskSlot : Nat} {mask : UInt32} {pVal curVal : UInt64}
    {prog rest : List JvmInstr} {retVal : JvmVal M3csExt} {targetHeap : JvmHeap M3csExt}
    {locs : Nat → JvmVal M3csExt} {jh : JvmHeap M3csExt} {hp : M3csHeap}
    (hdropCur : prog.drop pc =
      .iload maskSlot :: .iconst 524288 :: .iand :: .ifeq (pc + 6) ::
      .lload 0 :: .lstore 38 :: rest)
    (hmask : locs maskSlot = .i32 mask)
    (h0 : locs 0 = .i64 pVal)
    (hcur : locs 38 = .i64 curVal)
    (hres : ∀ locs',
      locs' 38 = .i64 (if (mask &&& 524288) == 0 then curVal else pVal) →
      (∀ k, k ≠ 38 → locs' k = locs k) →
      prog.drop (pc + 6) = rest →
      ∀ f', f' ≥ f →
        ∃ endSt, runJvmResFast hooks f' prog (pc + 6) rest ⟨pc + 6, [], locs', jh, hp⟩ = some (retVal, endSt) ∧
          endSt.jvmHeap = targetHeap) :
    ∃ endSt,
      runJvmResFast hooks (f + 6) prog pc
        (.iload maskSlot :: .iconst 524288 :: .iand :: .ifeq (pc + 6) ::
         .lload 0 :: .lstore 38 :: rest)
        ⟨pc, [], locs, jh, hp⟩ = some (retVal, endSt) ∧
      endSt.jvmHeap = targetHeap := by
  have hdrop : prog.drop (pc + 6) = rest := by
    rw [← List.drop_drop, hdropCur]; rfl
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 1, [.i32 mask], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hmask]) rfl]
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 2, [.i32 524288, .i32 mask], locs, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 3, [.i32 (mask &&& 524288)], locs, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  cases hbit : ((mask &&& 524288) == 0)
  · rw [runJvmResFast_ifeq_fallthrough hooks hbit]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 5, [.i64 pVal], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 6, [], setLocal locs 38 (.i64 pVal), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    exact hres _ (by simp [setLocal, hbit]) (fun k hk => by simp [setLocal, hk]) hdrop f (Nat.le_refl f)
  · rw [runJvmResFast_ifeq_branch hooks (beq_iff_eq.mp hbit), hdrop]
    exact hres locs (by simp [hcur, hbit]) (fun _ _ => rfl) hdrop (f + 2) (by omega)

/-- Generic 7-instruction `ColorScheme.copy*$default` bitmask block. -/
private theorem m3tk_step_copy_bit {hooks : JvmHooks M3csExt M3csHeap} [HasDefaultIsZero hooks]
    {f pc maskSlot targetSlot : Nat} {bit mask : UInt32} {field : String} {origVal curVal : UInt64}
    {prog rest : List JvmInstr} {retVal : JvmVal M3csExt} {targetHeap : JvmHeap M3csExt}
    {locs : Nat → JvmVal M3csExt} {jh : JvmHeap M3csExt} {hp : M3csHeap}
    (hdropCur : prog.drop pc =
      .iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 7) ::
      .aload 0 :: .getfield "androidx/compose/material3/ColorScheme" field "J" :: .lstore targetSlot :: rest)
    (h0 : locs 0 = .heapRef 0)
    (hmask : locs maskSlot = .i32 mask)
    (hcur : locs targetSlot = .i64 curVal)
    (hget : stepInstr hooks (.getfield "androidx/compose/material3/ColorScheme" field "J")
      ⟨pc + 5, [.heapRef 0], locs, jh, hp⟩ = .inl (some ⟨pc + 6, [.i64 origVal], locs, jh, hp⟩))
    (hres : ∀ locs',
      locs' targetSlot = .i64 (if (mask &&& bit) == 0 then curVal else origVal) →
      (∀ k, k ≠ targetSlot → locs' k = locs k) →
      prog.drop (pc + 7) = rest →
      ∀ f', f' ≥ f →
        ∃ endSt, runJvmResFast hooks f' prog (pc + 7) rest ⟨pc + 7, [], locs', jh, hp⟩ = some (retVal, endSt) ∧
          endSt.jvmHeap = targetHeap) :
    ∃ endSt,
      runJvmResFast hooks (f + 7) prog pc
        (.iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 7) ::
         .aload 0 :: .getfield "androidx/compose/material3/ColorScheme" field "J" :: .lstore targetSlot :: rest)
        ⟨pc, [], locs, jh, hp⟩ = some (retVal, endSt) ∧
      endSt.jvmHeap = targetHeap := by
  have hdrop : prog.drop (pc + 7) = rest := by
    rw [← List.drop_drop, hdropCur]; rfl
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 1, [.i32 mask], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hmask]) rfl]
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  cases hbit : ((mask &&& bit) == 0)
  · rw [runJvmResFast_ifeq_fallthrough hooks hbit]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 5, [.heapRef 0], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 6, [.i64 origVal], locs, jh, hp⟩) rfl (by intro h; cases h) hget rfl]
    rw [m3cs_runJvmResFast_step hooks (st' := ⟨pc + 7, [], setLocal locs targetSlot (.i64 origVal), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
    exact hres _ (by simp [setLocal, hbit]) (fun k hk => by simp [setLocal, hk]) hdrop f (Nat.le_refl f)
  · rw [runJvmResFast_ifeq_branch hooks (beq_iff_eq.mp hbit), hdrop]
    exact hres locs (by simp [hcur, hbit]) (fun _ _ => rfl) hdrop (f + 3) (by omega)

/-- Generic 8-instruction branch step for `ColorSchemeKt.contentColorFor-4WTKRHQ`,
    executing real lifted `ColorScheme.get*` and real lifted `Color.equals-impl0`. -/
theorem m3cs_step_ccf_branch {f pc : Nat}
    {bgMeth onMeth : String} {bgVal onVal bg fallbackVal : UInt64} {s : M3csColorScheme48}
    {rest : List JvmInstr} {locs : Nat → JvmVal M3csExt} {hp : M3csHeap}
    (h0 : locs 0 = .heapRef 0)
    (h3 : locs 3 = .i64 bg)
    (hbg : m3csBaseHooks.stepInvokeVirtual ⟨pc + 2, [.heapRef 0, .i64 bg], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" bgMeth "()J" =
      .inl (some ⟨pc + 3, [.i64 bgVal, .i64 bg], locs, m3csSchemeHeap s, hp⟩))
    (hon : m3csBaseHooks.stepInvokeVirtual ⟨pc + 6, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" onMeth "()J" =
      .inl (some ⟨pc + 7, [.i64 onVal], locs, m3csSchemeHeap s, hp⟩))
    (hdropCur : ColorSchemeKt_contentColorFor_prog.drop pc =
      .lload 3 :: .aload 0 ::
      .invokevirtual "androidx/compose/material3/ColorScheme" bgMeth "()J" ::
      .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" ::
      .ifeq (pc + 8) :: .aload 0 ::
      .invokevirtual "androidx/compose/material3/ColorScheme" onMeth "()J" ::
      .goto 204 :: rest)
    (hrest : ColorSchemeKt_contentColorFor_prog.drop (pc + 8) = rest →
      ∀ f', f' ≥ f →
      runJvmFast m3csBaseHooks f' ColorSchemeKt_contentColorFor_prog (pc + 8) rest
        ⟨pc + 8, [], locs, m3csSchemeHeap s, hp⟩ = some (.i64 fallbackVal)) :
    runJvmFast m3csBaseHooks (f + 10) ColorSchemeKt_contentColorFor_prog pc
      (.lload 3 :: .aload 0 ::
       .invokevirtual "androidx/compose/material3/ColorScheme" bgMeth "()J" ::
       .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" ::
       .ifeq (pc + 8) ::
       .aload 0 ::
       .invokevirtual "androidx/compose/material3/ColorScheme" onMeth "()J" ::
       .goto 204 :: rest)
      ⟨pc, [], locs, m3csSchemeHeap s, hp⟩ =
    some (.i64 (if bg == bgVal then onVal else fallbackVal)) := by
  have hdrop : ColorSchemeKt_contentColorFor_prog.drop (pc + 8) = rest := by
    rw [← List.drop_drop, hdropCur]; rfl
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 1, [.i64 bg], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h3]) rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 2, [.heapRef 0, .i64 bg], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 3, [.i64 bgVal, .i64 bg], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr stepInvokeVirtualGeneric; exact hbg) rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 4, [.i32 (if bg == bgVal then 1 else 0)], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric
    change (match m3csExecColorEquals bg bgVal with
      | some eq => Sum.inl (some (⟨pc + 4, [.i32 eq], locs, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap))
      | none => Sum.inr none) = _
    rw [m3cs_execColorEquals_eq]) rfl]
  cases heq : (bg == bgVal)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold runJvmFast
    rw [runJvmResFast_ifeq_branch m3csBaseHooks rfl, hdrop]
    exact hrest hdrop (f + 5) (by omega)
  · simp only [↓reduceIte]
    have a4 : runJvmFast m3csBaseHooks (f + 6) ColorSchemeKt_contentColorFor_prog (pc + 4)
        (.ifeq (pc + 8) :: .aload 0 ::
         .invokevirtual "androidx/compose/material3/ColorScheme" onMeth "()J" ::
         .goto 204 :: rest) ⟨pc + 4, [.i32 1], locs, m3csSchemeHeap s, hp⟩ =
        runJvmFast m3csBaseHooks (f + 5) ColorSchemeKt_contentColorFor_prog (pc + 5)
        (.aload 0 :: .invokevirtual "androidx/compose/material3/ColorScheme" onMeth "()J" :: .goto 204 :: rest)
        ⟨pc + 5, [], locs, m3csSchemeHeap s, hp⟩ := by
      unfold runJvmFast; rw [runJvmResFast_ifeq_fallthrough m3csBaseHooks rfl]
    rw [a4]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 6, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 7, [.i64 onVal], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr stepInvokeVirtualGeneric; exact hon) rfl]
    jvm_rfl

/-- Generic 8-instruction branch step for `ColorSchemeKt.fromToken-_Htp75A`. -/
theorem m3cs_step_fromToken_branch {f pc : Nat}
    {tokMeth csMeth : String} {tokId tok : UInt32} {csVal fallbackVal : UInt64} {s : M3csColorScheme48}
    {rest : List JvmInstr} {locs : Nat → JvmVal M3csExt} {hp : M3csHeap}
    (h0 : locs 0 = .heapRef 0)
    (h2 : locs 2 = .i32 tok)
    (htok : m3csColorSchemeKeyTokenId? tokMeth = some tokId)
    (hcs : m3csBaseHooks.stepInvokeVirtual ⟨pc + 6, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" csMeth "()J" =
      .inl (some ⟨pc + 7, [.i64 csVal], locs, m3csSchemeHeap s, hp⟩))
    (hdropCur : ColorSchemeKt_fromToken_prog.drop pc =
      .iload 2 ::
      .getstatic "androidx/compose/material3/tokens/ColorSchemeKeyTokens" "INSTANCE"
        "Landroidx/compose/material3/tokens/ColorSchemeKeyTokens;" ::
      .invokevirtual "androidx/compose/material3/tokens/ColorSchemeKeyTokens" tokMeth "()I" ::
      .invokestatic "androidx/compose/material3/tokens/ColorToken" "equals-impl0" "(II)Z" ::
      .ifeq (pc + 8) :: .aload 0 ::
      .invokevirtual "androidx/compose/material3/ColorScheme" csMeth "()J" ::
      .goto 388 :: rest)
    (hrest : ColorSchemeKt_fromToken_prog.drop (pc + 8) = rest →
      ∀ f', f' ≥ f →
      runJvmFast m3csBaseHooks f' ColorSchemeKt_fromToken_prog (pc + 8) rest
        ⟨pc + 8, [], locs, m3csSchemeHeap s, hp⟩ = some (.i64 fallbackVal)) :
    runJvmFast m3csBaseHooks (f + 10) ColorSchemeKt_fromToken_prog pc
      (.iload 2 ::
       .getstatic "androidx/compose/material3/tokens/ColorSchemeKeyTokens" "INSTANCE"
         "Landroidx/compose/material3/tokens/ColorSchemeKeyTokens;" ::
       .invokevirtual "androidx/compose/material3/tokens/ColorSchemeKeyTokens" tokMeth "()I" ::
       .invokestatic "androidx/compose/material3/tokens/ColorToken" "equals-impl0" "(II)Z" ::
       .ifeq (pc + 8) ::
       .aload 0 ::
       .invokevirtual "androidx/compose/material3/ColorScheme" csMeth "()J" ::
       .goto 388 :: rest)
      ⟨pc, [], locs, m3csSchemeHeap s, hp⟩ =
    some (.i64 (if tok == tokId then csVal else fallbackVal)) := by
  have hdrop : ColorSchemeKt_fromToken_prog.drop (pc + 8) = rest := by
    rw [← List.drop_drop, hdropCur]; rfl
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 1, [.i32 tok], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h2]) rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 2, [.ext .colorSchemeKeyTokens, .i32 tok], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 3, [.i32 tokId, .i32 tok], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    dsimp only
    have hstep : m3csBaseHooks.stepInvokeVirtual
        ⟨pc + 2, [.ext .colorSchemeKeyTokens, .i32 tok], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/tokens/ColorSchemeKeyTokens" tokMeth "()I" =
        .inl (some ⟨pc + 3, [.i32 tokId, .i32 tok], locs, m3csSchemeHeap s, hp⟩) := by
      unfold m3csBaseHooks
      dsimp only
      rw [htok]
      rfl
    rw [hstep]
    rfl) rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 4, [.i32 (if tok == tokId then 1 else 0)], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) rfl rfl]
  cases heq : (tok == tokId)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold runJvmFast
    rw [runJvmResFast_ifeq_branch m3csBaseHooks rfl, hdrop]
    exact hrest hdrop (f + 5) (by omega)
  · simp only [↓reduceIte]
    have a4 : runJvmFast m3csBaseHooks (f + 6) ColorSchemeKt_fromToken_prog (pc + 4)
        (.ifeq (pc + 8) :: .aload 0 ::
         .invokevirtual "androidx/compose/material3/ColorScheme" csMeth "()J" ::
         .goto 388 :: rest) ⟨pc + 4, [.i32 1], locs, m3csSchemeHeap s, hp⟩ =
        runJvmFast m3csBaseHooks (f + 5) ColorSchemeKt_fromToken_prog (pc + 5)
        (.aload 0 :: .invokevirtual "androidx/compose/material3/ColorScheme" csMeth "()J" :: .goto 388 :: rest)
        ⟨pc + 5, [], locs, m3csSchemeHeap s, hp⟩ := by
      unfold runJvmFast; rw [runJvmResFast_ifeq_fallthrough m3csBaseHooks rfl]
    rw [a4]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 6, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 7, [.i64 csVal], locs, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr stepInvokeVirtualGeneric; exact hcs) rfl]
    jvm_rfl

theorem m3csHooks_colorDefault (st : JvmState M3csExt M3csHeap) (r g b : UInt32)
    (hst : st.stack = [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r]) :
    m3csHooks.stepInvokeStatic st "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" =
      .inl (some { st with pc := st.pc + 1, stack := [.i64 (m3csPackRgb r g b)] }) := by
  cases st with
  | mk pc stk locs jh hp =>
    simp only at hst
    subst hst
    have hstep : m3csHooks.stepInvokeStatic
        ⟨pc, [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r], locs, jh, hp⟩
        "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" =
        (match m3csExecColorDefault r g b 0 8 with
          | some c => Sum.inl (some ⟨pc + 1, [.i64 c], locs, jh, hp⟩)
          | none => Sum.inr none) := rfl
    rw [hstep, m3cs_execColorDefault_eq]

theorem m3csTopHooks_colorDefault (st : JvmState M3csExt M3csHeap) (r g b : UInt32)
    (hst : st.stack = [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r]) :
    m3csTopHooks.stepInvokeStatic st "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" =
      .inl (some { st with pc := st.pc + 1, stack := [.i64 (m3csPackRgb r g b)] }) :=
  m3csHooks_colorDefault st r g b hst

def m3csStrTagChars : List Char :=
  ['L','j','a','v','a','/','l','a','n','g','/','S','t','r','i','n','g',';']

def m3csMkStrDesc (n : Nat) : String :=
  String.ofList ('(' :: ((List.replicate n m3csStrTagChars).flatten ++ ")Ljava/lang/String;".toList))

private theorem m3tk_parseMethodParamTags_step (rest : List Char) :
    parseMethodParamTags (String.ofList ('(' :: (m3csStrTagChars ++ rest))) =
      'L' :: parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; jvm_rfl

private theorem m3tk_parseMethodParamTags_mkDesc (n : Nat) :
    parseMethodParamTags (m3csMkStrDesc n) = List.replicate n 'L' := by
  induction n with
  | zero => unfold m3csMkStrDesc parseMethodParamTags; rw [String.toList_ofList]; decide
  | succ n ih =>
    unfold m3csMkStrDesc at ih ⊢
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [m3tk_parseMethodParamTags_step, ih]

private theorem m3tk_evalConcat_step_arg (fmt : JvmVal M3csExt → Option String)
    (n : Nat) (cs : List Char) (arg : String) (args : List (JvmVal M3csExt))
    (hlen : args.length = n) (tail : String)
    (h : evalMakeConcatWithConstants (String.ofList cs) (m3csMkStrDesc n) args fmt = some (tail, [])) :
    evalMakeConcatWithConstants (String.ofList ('\x01' :: cs)) (m3csMkStrDesc (n + 1)) (args ++ [JvmVal.str arg]) fmt =
      some (arg ++ tail, []) := by
  unfold evalMakeConcatWithConstants at h ⊢
  dsimp only at h ⊢
  rw [m3tk_parseMethodParamTags_mkDesc, List.length_replicate, String.toList_ofList] at h ⊢
  have hl1 : (args ++ [JvmVal.str arg]).length = n + 1 := by simp [hlen]
  rw [hlen] at h; rw [hl1]
  simp only [Nat.lt_irrefl, ↓reduceIte, ← hlen, List.take_length, List.drop_length] at h
  simp only [Nat.lt_irrefl, ↓reduceIte, ← hl1, List.take_length, List.drop_length,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [hl1, List.replicate_succ, List.zip_cons_cons, ← hlen]
  change (match (match formatConcatArg fmt 'L' (JvmVal.str arg), _ with | some s1, some s2 => some (s1 ++ s2) | _, _ => none) with
    | some s => some (s, []) | none => none) = some (arg ++ tail, [])
  split at h
  · rename_i s2 heq
    cases h
    simp [heq, formatConcatArg]
  · contradiction

private theorem m3tk_evalConcat_step_char (fmt : JvmVal M3csExt → Option String)
    (c : Char) (hc1 : (c.toNat == 1) = false) (hc2 : (c.toNat == 2) = false)
    (n : Nat) (cs : List Char) (args : List (JvmVal M3csExt))
    (hlen : args.length = n) (tail : String)
    (h : evalMakeConcatWithConstants (String.ofList cs) (m3csMkStrDesc n) args fmt = some (tail, [])) :
    evalMakeConcatWithConstants (String.ofList (c :: cs)) (m3csMkStrDesc n) args fmt =
      some (String.singleton c ++ tail, []) := by
  unfold evalMakeConcatWithConstants at h ⊢
  dsimp only at h ⊢
  rw [m3tk_parseMethodParamTags_mkDesc, List.length_replicate, String.toList_ofList] at h ⊢
  rw [hlen] at h ⊢
  simp only [Nat.lt_irrefl, ↓reduceIte, ← hlen, List.take_length, List.drop_length] at h ⊢
  change (match (if c.toNat == 2 then none else if c.toNat == 1 then _ else
      match _ with | some s2 => some (String.singleton c ++ s2) | none => none) with
    | some s => some (s, []) | none => none) = some (String.singleton c ++ tail, [])
  rw [hc2, hc1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split at h
  · rename_i s2 heq
    cases h
    simp [heq]
  · contradiction

private theorem m3tk_singleton_append_ofList (c : Char) (cs : List Char) :
    String.singleton c ++ String.ofList cs = String.ofList (c :: cs) := by
  have h1 : String.singleton c = String.ofList [c] := by rw [String.singleton]; rfl
  rw [h1, ← String.ofList_append]; rfl

private theorem m3tk_evalConcat_step_chars (fmt : JvmVal M3csExt → Option String)
    (lit cs : List Char) (n : Nat) (args : List (JvmVal M3csExt))
    (hNoCtrl : lit.all (fun c => c.toNat != 1 && c.toNat != 2) = true)
    (hlen : args.length = n) (tail : String)
    (h : evalMakeConcatWithConstants (String.ofList cs) (m3csMkStrDesc n) args fmt = some (tail, [])) :
    evalMakeConcatWithConstants (String.ofList (lit ++ cs)) (m3csMkStrDesc n) args fmt =
      some (String.ofList lit ++ tail, []) := by
  induction lit with
  | nil => simpa using h
  | cons c lit ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hNoCtrl
    rcases hNoCtrl with ⟨⟨hc1, hc2⟩, hlit⟩
    have hsub := ih hlit
    have hstep := m3tk_evalConcat_step_char fmt c (beq_false_of_ne hc1) (beq_false_of_ne hc2) n (lit ++ cs) args hlen _ hsub
    rw [List.cons_append, hstep, ← String.append_assoc, m3tk_singleton_append_ofList]

def m3csRecipeChars : List String → String → List Char
  | [], tail => tail.toList
  | lit :: lits, tail => lit.toList ++ '\x01' :: m3csRecipeChars lits tail

def m3csRecipeStr : List String → String → String
  | [], tail => tail
  | lit :: lits, tail => lit ++ "\x01" ++ m3csRecipeStr lits tail

theorem m3cs_ofList_recipeChars (lits : List String) (tail : String) :
    String.ofList (m3csRecipeChars lits tail) = m3csRecipeStr lits tail := by
  induction lits with
  | nil => simp [m3csRecipeChars, m3csRecipeStr, String.ofList_toList]
  | cons lit lits ih =>
    unfold m3csRecipeChars m3csRecipeStr
    have h1 : '\x01' :: m3csRecipeChars lits tail = ['\x01'] ++ m3csRecipeChars lits tail := rfl
    rw [h1, String.ofList_append, String.ofList_append, String.ofList_toList, ih, ← String.append_assoc]

theorem m3cs_evalConcat_lits (fmt : JvmVal M3csExt → Option String)
    (lits args : List String) (tail : String)
    (hLen : lits.length = args.length)
    (hLits : lits.all (fun s => s.toList.all (fun c => c.toNat != 1 && c.toNat != 2)) = true)
    (hTail : tail.toList.all (fun c => c.toNat != 1 && c.toNat != 2) = true) :
    evalMakeConcatWithConstants (m3csRecipeStr lits tail) (m3csMkStrDesc args.length)
      (args.reverse.map (JvmVal.str (Ext := M3csExt))) fmt =
      some (m3csRenderLitsArgs lits args tail, []) := by
  rw [← m3cs_ofList_recipeChars]
  induction lits generalizing args with
  | nil =>
    cases args with
    | nil =>
      have h0 : evalMakeConcatWithConstants (String.ofList []) (m3csMkStrDesc 0) [] fmt = some ("", []) := by
        unfold evalMakeConcatWithConstants m3csMkStrDesc parseMethodParamTags
        rw [String.toList_ofList]; rfl
      have h1 := m3tk_evalConcat_step_chars fmt tail.toList [] 0 [] hTail rfl "" h0
      simpa [m3csRecipeChars, m3csRenderLitsArgs, String.ofList_toList] using h1
    | cons _ _ => simp at hLen
  | cons lit lits ih =>
    cases args with
    | nil => simp at hLen
    | cons arg args =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      simp only [List.all_cons, Bool.and_eq_true] at hLits
      rcases hLits with ⟨hlit, hlits⟩
      have hsub := ih args hLen hlits
      have hlenMap : (args.reverse.map (JvmVal.str (Ext := M3csExt))).length = args.length := by simp
      have harg := m3tk_evalConcat_step_arg fmt args.length (m3csRecipeChars lits tail) arg
        (args.reverse.map (JvmVal.str (Ext := M3csExt))) hlenMap (m3csRenderLitsArgs lits args tail) hsub
      have hlen1 : ((args.reverse.map (JvmVal.str (Ext := M3csExt))) ++ [JvmVal.str arg]).length = args.length + 1 := by simp
      have hchars := m3tk_evalConcat_step_chars fmt lit.toList ('\x01' :: m3csRecipeChars lits tail)
        (args.length + 1) ((args.reverse.map (JvmVal.str (Ext := M3csExt))) ++ [JvmVal.str arg]) hlit hlen1 _ harg
      simpa [m3csRecipeChars, m3csRenderLitsArgs, String.ofList_toList, List.reverse_cons, List.map_append] using hchars

/-- Inductive loop engine for all 3 `ColorScheme.copy*$default` methods (O(1) proof size!). -/
structure M3csCopyStep where
  maskSlot : Nat
  targetSlot : Nat
  bit : UInt32
  field : String
  origVal : UInt64
  inpVal : UInt64

def m3csCopyProg (pc : Nat) (tail : List JvmInstr) : List M3csCopyStep → List JvmInstr
  | [] => tail
  | st :: rest =>
    .iload st.maskSlot :: .iconst st.bit :: .iand :: .ifeq (pc + 7) ::
    .aload 0 :: .getfield "androidx/compose/material3/ColorScheme" st.field "J" ::
    .lstore st.targetSlot :: m3csCopyProg (pc + 7) tail rest

theorem m3cs_run_copy_blocks {hooks : JvmHooks M3csExt M3csHeap} [HasDefaultIsZero hooks]
    {prog tail : List JvmInstr} {orig inp expected : M3csColorScheme48}
    {m1Slot m2Slot n : Nat} {mask1 mask2 : UInt32} {targetHeap : JvmHeap M3csExt}
    (hm1Pos : m1Slot ≥ 1 + 2 * n) (hm2Pos : m2Slot ≥ 1 + 2 * n)
    (steps : List M3csCopyStep) (k pc f : Nat) (locs : Nat → JvmVal M3csExt)
    (hkn : k + steps.length = n)
    (h0 : locs 0 = .heapRef 0)
    (hm1 : locs m1Slot = .i32 mask1)
    (hm2 : locs m2Slot = .i32 mask2)
    (hinv : ∀ j, j < n → locs (1 + 2 * j) = .i64 (if j < k then m3csInitSlotVal expected j else m3csInitSlotVal inp j))
    (hdrop : prog.drop pc = m3csCopyProg pc tail steps)
    (hsteps : ∀ i (hi : i < steps.length),
      let st := steps[i]
      st.targetSlot = 1 + 2 * (k + i) ∧
      (st.maskSlot = m1Slot ∨ st.maskSlot = m2Slot) ∧
      m3csInitSlotVal inp (k + i) = st.inpVal ∧
      m3csInitSlotVal expected (k + i) =
        (if ((if st.maskSlot = m1Slot then mask1 else mask2) &&& st.bit) == 0 then st.inpVal else st.origVal) ∧
      ((m3csColorSchemeFields orig).find? (fun x => x.fst == st.field)).map Prod.snd = some (.i64 st.origVal))
    (htail : ∀ locs' f', f' ≥ f → locs' 0 = .heapRef 0 →
      (∀ j, j < n → locs' (1 + 2 * j) = .i64 (m3csInitSlotVal expected j)) →
      ∃ endSt, runJvmResFast hooks f' prog (pc + 7 * steps.length) tail ⟨pc + 7 * steps.length, [], locs', m3csSchemeHeap orig, {}⟩ =
        some (.heapRef 1, endSt) ∧ endSt.jvmHeap = targetHeap) :
    ∃ endSt,
      runJvmResFast hooks (f + 7 * steps.length) prog pc (m3csCopyProg pc tail steps)
        ⟨pc, [], locs, m3csSchemeHeap orig, {}⟩ = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = targetHeap := by
  induction steps generalizing k pc f locs with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, m3csCopyProg] at hkn htail ⊢
    exact htail locs f (Nat.le_refl f) h0 (fun j hj => by simpa [hkn, hj] using hinv j hj)
  | cons st rest ih =>
    simp only [List.length_cons] at hkn hsteps htail ⊢
    have hst := hsteps 0 (by omega)
    dsimp only [List.getElem_cons_zero] at hst
    rcases hst with ⟨htgt, hms, hinp, hexp, hfld⟩
    simp only [Nat.add_zero] at htgt hinp hexp
    have hcur : locs st.targetSlot = .i64 st.inpVal := by
      rw [htgt, hinv k (by omega)]; simp [hinp]
    have hmask : locs st.maskSlot = .i32 (if st.maskSlot = m1Slot then mask1 else mask2) := by
      rcases hms with hm | hm
      · rw [hm]; simp [hm1]
      · by_cases heq : st.maskSlot = m1Slot
        · rw [heq]; simp [hm1]
        · simp only [heq, ↓reduceIte]; rw [hm, hm2]
    have hget : stepInstr hooks (.getfield "androidx/compose/material3/ColorScheme" st.field "J")
        ⟨pc + 5, [.heapRef 0], locs, m3csSchemeHeap orig, {}⟩ =
        .inl (some ⟨pc + 6, [.i64 st.origVal], locs, m3csSchemeHeap orig, {}⟩) := by
      unfold stepInstr
      dsimp only
      rw [show (m3csSchemeHeap orig).get? 0 = some (.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig)) from rfl]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfld]
    rw [show f + 7 * (rest.length + 1) = (f + 7 * rest.length) + 7 by omega]
    unfold m3csCopyProg at hdrop ⊢
    refine m3tk_step_copy_bit hdrop h0 hmask hcur hget (fun locs' hv hpres hdrop' f' hf' => ?_)
    have h0' : locs' 0 = .heapRef 0 := by rw [hpres 0 (by omega)]; exact h0
    have hm1' : locs' m1Slot = .i32 mask1 := by rw [hpres m1Slot (by omega)]; exact hm1
    have hm2' : locs' m2Slot = .i32 mask2 := by rw [hpres m2Slot (by omega)]; exact hm2
    have hv' : locs' (1 + 2 * k) = .i64 (m3csInitSlotVal expected k) := by rw [← htgt, hv, hexp]
    have hpres' : ∀ s, s ≠ 1 + 2 * k → locs' s = locs s := fun s hs => hpres s (by omega)
    have hinv' := m3tk_update_copy_inv (n := n) (k := k) hinv hv' hpres'
    rw [show f' = (f' - 7 * rest.length) + 7 * rest.length by omega]
    refine ih (k + 1) (pc + 7) (f' - 7 * rest.length) locs' (by omega) h0' hm1' hm2' hinv' hdrop'
      (fun i hi => by
        have hsi := hsteps (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsi)
      (fun locs'' f'' hf'' h0'' hinv'' => by
        rw [show pc + 7 + 7 * rest.length = pc + 7 * (rest.length + 1) by omega]
        exact htail locs'' f'' (by omega) h0'' hinv'')

/-- Inductive loop engine for all 6 `lightColorScheme$default` / `darkColorScheme$default` methods (O(1) proof size!). -/
inductive M3csFactoryStep where
  | rgb (maskSlot targetSlot s1 s2 s3 s4 : Nat) (bit r g b : UInt32) (inpVal : UInt64)
  | surfaceTint (maskSlot : Nat) (inpVal : UInt64)

def m3csFactoryStepLen : M3csFactoryStep → Nat
  | .rgb .. => 21
  | .surfaceTint .. => 6

def m3csFactoryStepsLen : List M3csFactoryStep → Nat
  | [] => 0
  | st :: rest => m3csFactoryStepLen st + m3csFactoryStepsLen rest

def m3csFactoryProg (tokCls tokDesc : String) (pc : Nat) (tail : List JvmInstr) :
    List M3csFactoryStep → List JvmInstr
  | [] => tail
  | .rgb ms ts s1 s2 s3 s4 bit r g b _ :: rest =>
    .iload ms :: .iconst bit :: .iand :: .ifeq (pc + 21) ::
    .getstatic tokCls "INSTANCE" tokDesc :: .astore s1 :: .iconst 0 :: .istore s2 ::
    .getstatic "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE"
      "Landroidx/compose/material3/tokens/PaletteTokens;" ::
    .astore s3 :: .iconst 0 :: .istore s4 ::
    .iconst r :: .iconst g :: .iconst b :: .iconst 0 :: .iconst 8 :: .aconstNull ::
    .invokestatic "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" ::
    .nop :: .lstore ts :: m3csFactoryProg tokCls tokDesc (pc + 21) tail rest
  | .surfaceTint ms _ :: rest =>
    .iload ms :: .iconst 524288 :: .iand :: .ifeq (pc + 6) ::
    .lload 0 :: .lstore 38 :: m3csFactoryProg tokCls tokDesc (pc + 6) tail rest

def m3csScratchOk (n m1Slot m2Slot s1 s2 s3 s4 : Nat) : Bool :=
  decide (s1 ≥ 2 * n) && decide (s2 ≥ 2 * n) && decide (s3 ≥ 2 * n) && decide (s4 ≥ 2 * n) &&
  decide (s1 ≠ m1Slot) && decide (s2 ≠ m1Slot) && decide (s3 ≠ m1Slot) && decide (s4 ≠ m1Slot) &&
  decide (s1 ≠ m2Slot) && decide (s2 ≠ m2Slot) && decide (s3 ≠ m2Slot) && decide (s4 ≠ m2Slot)

theorem m3cs_run_factory_blocks {hooks : JvmHooks M3csExt M3csHeap} [HasDefaultIsZero hooks]
    {tokCls tokDesc : String} {tokExt : M3csExt}
    (hStatTok : ∀ st, hooks.resolveStatic st tokCls "INSTANCE" tokDesc = some (.ext tokExt))
    (hStatPal : ∀ st, hooks.resolveStatic st "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE"
      "Landroidx/compose/material3/tokens/PaletteTokens;" = some (.ext .paletteTokens))
    (hColorDef : ∀ st r g b,
      st.stack = [.null, .i32 8, .i32 0, .i32 b, .i32 g, .i32 r] →
      hooks.stepInvokeStatic st "androidx/compose/ui/graphics/ColorKt" "Color$default" "(IIIIILjava/lang/Object;)J" =
        .inl (some { st with pc := st.pc + 1, stack := [.i64 (m3csPackRgb r g b)] }))
    {prog tail : List JvmInstr} {inp expected : M3csColorScheme48}
    {m1Slot m2Slot n : Nat} {mask1 mask2 : UInt32} {targetHeap : JvmHeap M3csExt}
    (hm1Pos : m1Slot ≥ 2 * n) (hm2Pos : m2Slot ≥ 2 * n)
    (steps : List M3csFactoryStep) (k pc f : Nat) (locs : Nat → JvmVal M3csExt)
    (hkn : k + steps.length = n)
    (hm1 : locs m1Slot = .i32 mask1)
    (hm2 : locs m2Slot = .i32 mask2)
    (hinv : ∀ j, j < n → locs (2 * j) = .i64 (if j < k then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j))
    (hdrop : prog.drop pc = m3csFactoryProg tokCls tokDesc pc tail steps)
    (hsteps : ∀ i (hi : i < steps.length),
      match steps[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (k + i) ∧
        (ms = m1Slot ∨ ms = m2Slot) ∧
        m3csScratchOk n m1Slot m2Slot s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (k + i) = inpVal ∧
        m3csFactorySlotVal expected (k + i) =
          (if ((if ms = m1Slot then mask1 else mask2) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        k + i = 19 ∧ ms = m1Slot ∧
        m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 =
          (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0))
    (htail : ∀ locs' f', f' ≥ f →
      (∀ j, j < n → locs' (2 * j) = .i64 (m3csFactorySlotVal expected j)) →
      ∃ endSt, runJvmResFast hooks f' prog (pc + m3csFactoryStepsLen steps) tail
        ⟨pc + m3csFactoryStepsLen steps, [], locs', {}, {}⟩ =
        some (.heapRef 0, endSt) ∧ endSt.jvmHeap = targetHeap) :
    ∃ endSt,
      runJvmResFast hooks (f + m3csFactoryStepsLen steps) prog pc (m3csFactoryProg tokCls tokDesc pc tail steps)
        ⟨pc, [], locs, {}, {}⟩ = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = targetHeap := by
  induction steps generalizing k pc f locs with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, m3csFactoryStepsLen, m3csFactoryProg] at hkn htail ⊢
    exact htail locs f (Nat.le_refl f) (fun j hj => by simpa [hkn, hj] using hinv j hj)
  | cons st rest ih =>
    simp only [List.length_cons, m3csFactoryStepsLen] at hkn hsteps htail ⊢
    have hst := hsteps 0 (by omega)
    dsimp only [List.getElem_cons_zero] at hst
    cases st with
    | rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
      rcases hst with ⟨hts, hms, hscr, hinp, hexp⟩
      simp only [m3csScratchOk, Bool.and_eq_true, decide_eq_true_eq] at hscr
      rcases hscr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, h11⟩, h21⟩, h31⟩, h41⟩, h12⟩, h22⟩, h32⟩, h42⟩
      simp only [Nat.add_zero] at hts hinp hexp
      have hcur : locs ts = .i64 inpVal := by rw [hts, hinv k (by omega)]; simp [hinp]
      have hmask : locs ms = .i32 (if ms = m1Slot then mask1 else mask2) := by
        rcases hms with hm | hm
        · rw [hm]; simp [hm1]
        · by_cases heq : ms = m1Slot
          · rw [heq]; simp [hm1]
          · simp only [heq, ↓reduceIte]; rw [hm, hm2]
      simp only [m3csFactoryStepLen] at htail ⊢
      rw [show f + (21 + m3csFactoryStepsLen rest) = (f + m3csFactoryStepsLen rest) + 21 by omega]
      unfold m3csFactoryProg at hdrop ⊢
      refine m3tk_step_token_bit hStatTok hStatPal hColorDef hdrop hmask hcur rfl rfl (fun locs' hv hpres hdrop' f' hf' => ?_)
      have hm1' : locs' m1Slot = .i32 mask1 := by rw [hpres m1Slot (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm1
      have hm2' : locs' m2Slot = .i32 mask2 := by rw [hpres m2Slot (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm2
      have hv' : locs' (2 * k) = .i64 (m3csFactorySlotVal expected k) := by rw [← hts, hv, hexp]
      have hpres' : ∀ s, s ≠ 2 * k → s ≠ s1 → s ≠ s2 → s ≠ s3 → s ≠ s4 → locs' s = locs s :=
        fun s h0 h1 h2 h3 h4 => hpres s (by omega) h1 h2 h3 h4
      have hinv' := m3tk_update_factory_inv (n := n) (k := k) hs1 hs2 hs3 hs4 hinv hv' hpres'
      rw [show f' = (f' - m3csFactoryStepsLen rest) + m3csFactoryStepsLen rest by omega]
      refine ih (k + 1) (pc + 21) (f' - m3csFactoryStepsLen rest) locs' (by omega) hm1' hm2' hinv' hdrop'
        (fun i hi => by
          have hsi := hsteps (i + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsi)
        (fun locs'' f'' hf'' hinv'' => by
          rw [show pc + 21 + m3csFactoryStepsLen rest = pc + (21 + m3csFactoryStepsLen rest) by omega]
          exact htail locs'' f'' (by omega) hinv'')
    | surfaceTint ms inpVal =>
      rcases hst with ⟨hk19, hms, hinp, hexp⟩
      simp only [Nat.add_zero] at hk19
      have hmsMask : locs ms = .i32 mask1 := by rw [hms]; exact hm1
      have h0 : locs 0 = .i64 (m3csFactorySlotVal expected 0) := by
        have := hinv 0 (by omega); simpa [hk19] using this
      have hcur : locs 38 = .i64 inpVal := by
        have := hinv 19 (by omega); simpa [hk19, hinp] using this
      simp only [m3csFactoryStepLen] at htail ⊢
      rw [show f + (6 + m3csFactoryStepsLen rest) = (f + m3csFactoryStepsLen rest) + 6 by omega]
      unfold m3csFactoryProg at hdrop ⊢
      refine m3tk_step_surfaceTint_bit hdrop hmsMask h0 hcur (fun locs' hv hpres hdrop' f' hf' => ?_)
      have hm1' : locs' m1Slot = .i32 mask1 := by rw [hpres m1Slot (by omega)]; exact hm1
      have hm2' : locs' m2Slot = .i32 mask2 := by rw [hpres m2Slot (by omega)]; exact hm2
      have hv' : locs' (2 * k) = .i64 (m3csFactorySlotVal expected k) := by rw [hk19, hv, hexp]
      have hpres' : ∀ s, s ≠ 2 * k → locs' s = locs s := fun s hs => hpres s (by omega)
      have hinv' := m3tk_update_factory_inv_st (n := n) (k := k) hinv hv' hpres'
      rw [show f' = (f' - m3csFactoryStepsLen rest) + m3csFactoryStepsLen rest by omega]
      refine ih (k + 1) (pc + 6) (f' - m3csFactoryStepsLen rest) locs' (by omega) hm1' hm2' hinv' hdrop'
        (fun i hi => by
          have hsi := hsteps (i + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsi)
        (fun locs'' f'' hf'' hinv'' => by
          rw [show pc + 6 + m3csFactoryStepsLen rest = pc + (6 + m3csFactoryStepsLen rest) by omega]
          exact htail locs'' f'' (by omega) hinv'')

/-! ### Section A: `PaletteTokens` (93 methods) -/

theorem m3_paletteTokens_init_equiv :
    runJvm m3csBaseHooks 10 PaletteTokens_init_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/tokens/PaletteTokens" []] }) =
      some .unit := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_paletteTokens_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 PaletteTokens_clinit_prog (m3csInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/tokens/PaletteTokens" "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem m3_paletteTokens_getBlack_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getBlack_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getError0_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError0_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getError10_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError10_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF410E0B00000000) :=
  m3tk_palette_token_step 65 14 11 0xFF410E0B00000000 rfl

theorem m3_paletteTokens_getError100_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError100_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_paletteTokens_getError20_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError20_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF60141000000000) :=
  m3tk_palette_token_step 96 20 16 0xFF60141000000000 rfl

theorem m3_paletteTokens_getError30_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError30_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF8C1D1800000000) :=
  m3tk_palette_token_step 140 29 24 0xFF8C1D1800000000 rfl

theorem m3_paletteTokens_getError40_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError40_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFB3261E00000000) :=
  m3tk_palette_token_step 179 38 30 0xFFB3261E00000000 rfl

theorem m3_paletteTokens_getError50_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError50_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFDC362E00000000) :=
  m3tk_palette_token_step 220 54 46 0xFFDC362E00000000 rfl

theorem m3_paletteTokens_getError60_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError60_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFE4696200000000) :=
  m3tk_palette_token_step 228 105 98 0xFFE4696200000000 rfl

theorem m3_paletteTokens_getError70_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError70_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFEC928E00000000) :=
  m3tk_palette_token_step 236 146 142 0xFFEC928E00000000 rfl

theorem m3_paletteTokens_getError80_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError80_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF2B8B500000000) :=
  m3tk_palette_token_step 242 184 181 0xFFF2B8B500000000 rfl

theorem m3_paletteTokens_getError90_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError90_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF9DEDC00000000) :=
  m3tk_palette_token_step 249 222 220 0xFFF9DEDC00000000 rfl

theorem m3_paletteTokens_getError95_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError95_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFCEEEE00000000) :=
  m3tk_palette_token_step 252 238 238 0xFFFCEEEE00000000 rfl

theorem m3_paletteTokens_getError99_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getError99_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFBF900000000) :=
  m3tk_palette_token_step 255 251 249 0xFFFFFBF900000000 rfl

theorem m3_paletteTokens_getNeutral0_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral0_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getNeutral10_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral10_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF1D1B2000000000) :=
  m3tk_palette_token_step 29 27 32 0xFF1D1B2000000000 rfl

theorem m3_paletteTokens_getNeutral100_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral100_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_paletteTokens_getNeutral12_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral12_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF211F2600000000) :=
  m3tk_palette_token_step 33 31 38 0xFF211F2600000000 rfl

theorem m3_paletteTokens_getNeutral17_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral17_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF2B293000000000) :=
  m3tk_palette_token_step 43 41 48 0xFF2B293000000000 rfl

theorem m3_paletteTokens_getNeutral20_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral20_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF322F3500000000) :=
  m3tk_palette_token_step 50 47 53 0xFF322F3500000000 rfl

theorem m3_paletteTokens_getNeutral22_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral22_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF36343B00000000) :=
  m3tk_palette_token_step 54 52 59 0xFF36343B00000000 rfl

theorem m3_paletteTokens_getNeutral24_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral24_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF3B383E00000000) :=
  m3tk_palette_token_step 59 56 62 0xFF3B383E00000000 rfl

theorem m3_paletteTokens_getNeutral30_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral30_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF48464C00000000) :=
  m3tk_palette_token_step 72 70 76 0xFF48464C00000000 rfl

theorem m3_paletteTokens_getNeutral4_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral4_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF0F0D1300000000) :=
  m3tk_palette_token_step 15 13 19 0xFF0F0D1300000000 rfl

theorem m3_paletteTokens_getNeutral40_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral40_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF605D6400000000) :=
  m3tk_palette_token_step 96 93 100 0xFF605D6400000000 rfl

theorem m3_paletteTokens_getNeutral50_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral50_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF79767D00000000) :=
  m3tk_palette_token_step 121 118 125 0xFF79767D00000000 rfl

theorem m3_paletteTokens_getNeutral6_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral6_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF14121800000000) :=
  m3tk_palette_token_step 20 18 24 0xFF14121800000000 rfl

theorem m3_paletteTokens_getNeutral60_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral60_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF938F9600000000) :=
  m3tk_palette_token_step 147 143 150 0xFF938F9600000000 rfl

theorem m3_paletteTokens_getNeutral70_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral70_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFAEA9B100000000) :=
  m3tk_palette_token_step 174 169 177 0xFFAEA9B100000000 rfl

theorem m3_paletteTokens_getNeutral80_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral80_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFCAC5CD00000000) :=
  m3tk_palette_token_step 202 197 205 0xFFCAC5CD00000000 rfl

theorem m3_paletteTokens_getNeutral87_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral87_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFDED8E100000000) :=
  m3tk_palette_token_step 222 216 225 0xFFDED8E100000000 rfl

theorem m3_paletteTokens_getNeutral90_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral90_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFE6E0E900000000) :=
  m3tk_palette_token_step 230 224 233 0xFFE6E0E900000000 rfl

theorem m3_paletteTokens_getNeutral92_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral92_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFECE6F000000000) :=
  m3tk_palette_token_step 236 230 240 0xFFECE6F000000000 rfl

theorem m3_paletteTokens_getNeutral94_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral94_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF3EDF700000000) :=
  m3tk_palette_token_step 243 237 247 0xFFF3EDF700000000 rfl

theorem m3_paletteTokens_getNeutral95_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral95_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF5EFF700000000) :=
  m3tk_palette_token_step 245 239 247 0xFFF5EFF700000000 rfl

theorem m3_paletteTokens_getNeutral96_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral96_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF7F2FA00000000) :=
  m3tk_palette_token_step 247 242 250 0xFFF7F2FA00000000 rfl

theorem m3_paletteTokens_getNeutral98_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral98_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFEF7FF00000000) :=
  m3tk_palette_token_step 254 247 255 0xFFFEF7FF00000000 rfl

theorem m3_paletteTokens_getNeutral99_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutral99_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFBFF00000000) :=
  m3tk_palette_token_step 255 251 255 0xFFFFFBFF00000000 rfl

theorem m3_paletteTokens_getNeutralVariant0_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant0_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getNeutralVariant10_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant10_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF1D1A2200000000) :=
  m3tk_palette_token_step 29 26 34 0xFF1D1A2200000000 rfl

theorem m3_paletteTokens_getNeutralVariant100_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant100_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_paletteTokens_getNeutralVariant20_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant20_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF322F3700000000) :=
  m3tk_palette_token_step 50 47 55 0xFF322F3700000000 rfl

theorem m3_paletteTokens_getNeutralVariant30_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant30_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF49454F00000000) :=
  m3tk_palette_token_step 73 69 79 0xFF49454F00000000 rfl

theorem m3_paletteTokens_getNeutralVariant40_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant40_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF605D6600000000) :=
  m3tk_palette_token_step 96 93 102 0xFF605D6600000000 rfl

theorem m3_paletteTokens_getNeutralVariant50_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant50_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF79747E00000000) :=
  m3tk_palette_token_step 121 116 126 0xFF79747E00000000 rfl

theorem m3_paletteTokens_getNeutralVariant60_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant60_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF938F9900000000) :=
  m3tk_palette_token_step 147 143 153 0xFF938F9900000000 rfl

theorem m3_paletteTokens_getNeutralVariant70_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant70_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFAEA9B400000000) :=
  m3tk_palette_token_step 174 169 180 0xFFAEA9B400000000 rfl

theorem m3_paletteTokens_getNeutralVariant80_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant80_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFCAC4D000000000) :=
  m3tk_palette_token_step 202 196 208 0xFFCAC4D000000000 rfl

theorem m3_paletteTokens_getNeutralVariant90_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant90_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFE7E0EC00000000) :=
  m3tk_palette_token_step 231 224 236 0xFFE7E0EC00000000 rfl

theorem m3_paletteTokens_getNeutralVariant95_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant95_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF5EEFA00000000) :=
  m3tk_palette_token_step 245 238 250 0xFFF5EEFA00000000 rfl

theorem m3_paletteTokens_getNeutralVariant99_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getNeutralVariant99_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFBFE00000000) :=
  m3tk_palette_token_step 255 251 254 0xFFFFFBFE00000000 rfl

theorem m3_paletteTokens_getPrimary0_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary0_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getPrimary10_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary10_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF21005D00000000) :=
  m3tk_palette_token_step 33 0 93 0xFF21005D00000000 rfl

theorem m3_paletteTokens_getPrimary100_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary100_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_paletteTokens_getPrimary20_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary20_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF381E7200000000) :=
  m3tk_palette_token_step 56 30 114 0xFF381E7200000000 rfl

theorem m3_paletteTokens_getPrimary30_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary30_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF4F378B00000000) :=
  m3tk_palette_token_step 79 55 139 0xFF4F378B00000000 rfl

theorem m3_paletteTokens_getPrimary40_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary40_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF6750A400000000) :=
  m3tk_palette_token_step 103 80 164 0xFF6750A400000000 rfl

theorem m3_paletteTokens_getPrimary50_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary50_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF7F67BE00000000) :=
  m3tk_palette_token_step 127 103 190 0xFF7F67BE00000000 rfl

theorem m3_paletteTokens_getPrimary60_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary60_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF9A82DB00000000) :=
  m3tk_palette_token_step 154 130 219 0xFF9A82DB00000000 rfl

theorem m3_paletteTokens_getPrimary70_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary70_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFB69DF800000000) :=
  m3tk_palette_token_step 182 157 248 0xFFB69DF800000000 rfl

theorem m3_paletteTokens_getPrimary80_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary80_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFD0BCFF00000000) :=
  m3tk_palette_token_step 208 188 255 0xFFD0BCFF00000000 rfl

theorem m3_paletteTokens_getPrimary90_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary90_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFEADDFF00000000) :=
  m3tk_palette_token_step 234 221 255 0xFFEADDFF00000000 rfl

theorem m3_paletteTokens_getPrimary95_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary95_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF6EDFF00000000) :=
  m3tk_palette_token_step 246 237 255 0xFFF6EDFF00000000 rfl

theorem m3_paletteTokens_getPrimary99_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getPrimary99_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFBFE00000000) :=
  m3tk_palette_token_step 255 251 254 0xFFFFFBFE00000000 rfl

theorem m3_paletteTokens_getSecondary0_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary0_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getSecondary10_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary10_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF1D192B00000000) :=
  m3tk_palette_token_step 29 25 43 0xFF1D192B00000000 rfl

theorem m3_paletteTokens_getSecondary100_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary100_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_paletteTokens_getSecondary20_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary20_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF332D4100000000) :=
  m3tk_palette_token_step 51 45 65 0xFF332D4100000000 rfl

theorem m3_paletteTokens_getSecondary30_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary30_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF4A445800000000) :=
  m3tk_palette_token_step 74 68 88 0xFF4A445800000000 rfl

theorem m3_paletteTokens_getSecondary40_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary40_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF625B7100000000) :=
  m3tk_palette_token_step 98 91 113 0xFF625B7100000000 rfl

theorem m3_paletteTokens_getSecondary50_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary50_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF7A728900000000) :=
  m3tk_palette_token_step 122 114 137 0xFF7A728900000000 rfl

theorem m3_paletteTokens_getSecondary60_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary60_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF958DA500000000) :=
  m3tk_palette_token_step 149 141 165 0xFF958DA500000000 rfl

theorem m3_paletteTokens_getSecondary70_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary70_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFB0A7C000000000) :=
  m3tk_palette_token_step 176 167 192 0xFFB0A7C000000000 rfl

theorem m3_paletteTokens_getSecondary80_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary80_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFCCC2DC00000000) :=
  m3tk_palette_token_step 204 194 220 0xFFCCC2DC00000000 rfl

theorem m3_paletteTokens_getSecondary90_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary90_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFE8DEF800000000) :=
  m3tk_palette_token_step 232 222 248 0xFFE8DEF800000000 rfl

theorem m3_paletteTokens_getSecondary95_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary95_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFF6EDFF00000000) :=
  m3tk_palette_token_step 246 237 255 0xFFF6EDFF00000000 rfl

theorem m3_paletteTokens_getSecondary99_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getSecondary99_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFBFE00000000) :=
  m3tk_palette_token_step 255 251 254 0xFFFFFBFE00000000 rfl

theorem m3_paletteTokens_getTertiary0_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary0_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_palette_token_step 0 0 0 0xFF00000000000000 rfl

theorem m3_paletteTokens_getTertiary10_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary10_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF31111D00000000) :=
  m3tk_palette_token_step 49 17 29 0xFF31111D00000000 rfl

theorem m3_paletteTokens_getTertiary100_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary100_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_paletteTokens_getTertiary20_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary20_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF49253200000000) :=
  m3tk_palette_token_step 73 37 50 0xFF49253200000000 rfl

theorem m3_paletteTokens_getTertiary30_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary30_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF633B4800000000) :=
  m3tk_palette_token_step 99 59 72 0xFF633B4800000000 rfl

theorem m3_paletteTokens_getTertiary40_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary40_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF7D526000000000) :=
  m3tk_palette_token_step 125 82 96 0xFF7D526000000000 rfl

theorem m3_paletteTokens_getTertiary50_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary50_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFF98697700000000) :=
  m3tk_palette_token_step 152 105 119 0xFF98697700000000 rfl

theorem m3_paletteTokens_getTertiary60_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary60_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFB5839200000000) :=
  m3tk_palette_token_step 181 131 146 0xFFB5839200000000 rfl

theorem m3_paletteTokens_getTertiary70_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary70_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFD29DAC00000000) :=
  m3tk_palette_token_step 210 157 172 0xFFD29DAC00000000 rfl

theorem m3_paletteTokens_getTertiary80_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary80_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFEFB8C800000000) :=
  m3tk_palette_token_step 239 184 200 0xFFEFB8C800000000 rfl

theorem m3_paletteTokens_getTertiary90_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary90_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFD8E400000000) :=
  m3tk_palette_token_step 255 216 228 0xFFFFD8E400000000 rfl

theorem m3_paletteTokens_getTertiary95_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary95_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFECF100000000) :=
  m3tk_palette_token_step 255 236 241 0xFFFFECF100000000 rfl

theorem m3_paletteTokens_getTertiary99_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getTertiary99_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFBFA00000000) :=
  m3tk_palette_token_step 255 251 250 0xFFFFFBFA00000000 rfl

theorem m3_paletteTokens_getWhite_equiv :
    runJvm m3csBaseHooks 15 PaletteTokens_getWhite_prog (m3csInitState [(0, .ext .paletteTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_palette_token_step 255 255 255 0xFFFFFFFF00000000 rfl

/-! ### Section B: `ColorLightTokens` (50 methods) & Exact Equivalence -/

theorem m3_colorLightTokens_init_equiv :
    runJvm m3csBaseHooks 10 ColorLightTokens_init_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/tokens/ColorLightTokens" []] }) =
      some .unit := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_colorLightTokens_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 ColorLightTokens_clinit_prog (m3csInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/tokens/ColorLightTokens" "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem m3_colorLightTokens_getBackground_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getBackground_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFEF7FF00000000) :=
  m3tk_color_token_step .colorLightTokens 254 247 255 0xFFFEF7FF00000000 rfl

theorem m3_colorLightTokens_getError_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getError_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFB3261E00000000) :=
  m3tk_color_token_step .colorLightTokens 179 38 30 0xFFB3261E00000000 rfl

theorem m3_colorLightTokens_getErrorContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getErrorContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFF9DEDC00000000) :=
  m3tk_color_token_step .colorLightTokens 249 222 220 0xFFF9DEDC00000000 rfl

theorem m3_colorLightTokens_getInverseOnSurface_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getInverseOnSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFF5EFF700000000) :=
  m3tk_color_token_step .colorLightTokens 245 239 247 0xFFF5EFF700000000 rfl

theorem m3_colorLightTokens_getInversePrimary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getInversePrimary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFD0BCFF00000000) :=
  m3tk_color_token_step .colorLightTokens 208 188 255 0xFFD0BCFF00000000 rfl

theorem m3_colorLightTokens_getInverseSurface_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getInverseSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF322F3500000000) :=
  m3tk_color_token_step .colorLightTokens 50 47 53 0xFF322F3500000000 rfl

theorem m3_colorLightTokens_getOnBackground_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnBackground_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF1D1B2000000000) :=
  m3tk_color_token_step .colorLightTokens 29 27 32 0xFF1D1B2000000000 rfl

theorem m3_colorLightTokens_getOnError_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnError_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_color_token_step .colorLightTokens 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_colorLightTokens_getOnErrorContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnErrorContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF410E0B00000000) :=
  m3tk_color_token_step .colorLightTokens 65 14 11 0xFF410E0B00000000 rfl

theorem m3_colorLightTokens_getOnPrimary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnPrimary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_color_token_step .colorLightTokens 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_colorLightTokens_getOnPrimaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnPrimaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF21005D00000000) :=
  m3tk_color_token_step .colorLightTokens 33 0 93 0xFF21005D00000000 rfl

theorem m3_colorLightTokens_getOnPrimaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnPrimaryFixed_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF21005D00000000) :=
  m3tk_color_token_step .colorLightTokens 33 0 93 0xFF21005D00000000 rfl

theorem m3_colorLightTokens_getOnPrimaryFixedVariant_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnPrimaryFixedVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF4F378B00000000) :=
  m3tk_color_token_step .colorLightTokens 79 55 139 0xFF4F378B00000000 rfl

theorem m3_colorLightTokens_getOnSecondary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSecondary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_color_token_step .colorLightTokens 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_colorLightTokens_getOnSecondaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSecondaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF1D192B00000000) :=
  m3tk_color_token_step .colorLightTokens 29 25 43 0xFF1D192B00000000 rfl

theorem m3_colorLightTokens_getOnSecondaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSecondaryFixed_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF1D192B00000000) :=
  m3tk_color_token_step .colorLightTokens 29 25 43 0xFF1D192B00000000 rfl

theorem m3_colorLightTokens_getOnSecondaryFixedVariant_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSecondaryFixedVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF4A445800000000) :=
  m3tk_color_token_step .colorLightTokens 74 68 88 0xFF4A445800000000 rfl

theorem m3_colorLightTokens_getOnSurface_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF1D1B2000000000) :=
  m3tk_color_token_step .colorLightTokens 29 27 32 0xFF1D1B2000000000 rfl

theorem m3_colorLightTokens_getOnSurfaceVariant_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSurfaceVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF49454F00000000) :=
  m3tk_color_token_step .colorLightTokens 73 69 79 0xFF49454F00000000 rfl

theorem m3_colorLightTokens_getOnTertiary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnTertiary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_color_token_step .colorLightTokens 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_colorLightTokens_getOnTertiaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnTertiaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF31111D00000000) :=
  m3tk_color_token_step .colorLightTokens 49 17 29 0xFF31111D00000000 rfl

theorem m3_colorLightTokens_getOnTertiaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnTertiaryFixed_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF31111D00000000) :=
  m3tk_color_token_step .colorLightTokens 49 17 29 0xFF31111D00000000 rfl

theorem m3_colorLightTokens_getOnTertiaryFixedVariant_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnTertiaryFixedVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF633B4800000000) :=
  m3tk_color_token_step .colorLightTokens 99 59 72 0xFF633B4800000000 rfl

theorem m3_colorLightTokens_getOutline_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOutline_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF79747E00000000) :=
  m3tk_color_token_step .colorLightTokens 121 116 126 0xFF79747E00000000 rfl

theorem m3_colorLightTokens_getOutlineVariant_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getOutlineVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFCAC4D000000000) :=
  m3tk_color_token_step .colorLightTokens 202 196 208 0xFFCAC4D000000000 rfl

theorem m3_colorLightTokens_getPrimary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getPrimary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF6750A400000000) :=
  m3tk_color_token_step .colorLightTokens 103 80 164 0xFF6750A400000000 rfl

theorem m3_colorLightTokens_getPrimaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getPrimaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFEADDFF00000000) :=
  m3tk_color_token_step .colorLightTokens 234 221 255 0xFFEADDFF00000000 rfl

theorem m3_colorLightTokens_getPrimaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getPrimaryFixed_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFEADDFF00000000) :=
  m3tk_color_token_step .colorLightTokens 234 221 255 0xFFEADDFF00000000 rfl

theorem m3_colorLightTokens_getPrimaryFixedDim_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getPrimaryFixedDim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFD0BCFF00000000) :=
  m3tk_color_token_step .colorLightTokens 208 188 255 0xFFD0BCFF00000000 rfl

theorem m3_colorLightTokens_getScrim_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getScrim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_color_token_step .colorLightTokens 0 0 0 0xFF00000000000000 rfl

theorem m3_colorLightTokens_getSecondary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSecondary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF625B7100000000) :=
  m3tk_color_token_step .colorLightTokens 98 91 113 0xFF625B7100000000 rfl

theorem m3_colorLightTokens_getSecondaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSecondaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFE8DEF800000000) :=
  m3tk_color_token_step .colorLightTokens 232 222 248 0xFFE8DEF800000000 rfl

theorem m3_colorLightTokens_getSecondaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSecondaryFixed_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFE8DEF800000000) :=
  m3tk_color_token_step .colorLightTokens 232 222 248 0xFFE8DEF800000000 rfl

theorem m3_colorLightTokens_getSecondaryFixedDim_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSecondaryFixedDim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFCCC2DC00000000) :=
  m3tk_color_token_step .colorLightTokens 204 194 220 0xFFCCC2DC00000000 rfl

theorem m3_colorLightTokens_getSurface_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFEF7FF00000000) :=
  m3tk_color_token_step .colorLightTokens 254 247 255 0xFFFEF7FF00000000 rfl

theorem m3_colorLightTokens_getSurfaceBright_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceBright_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFEF7FF00000000) :=
  m3tk_color_token_step .colorLightTokens 254 247 255 0xFFFEF7FF00000000 rfl

theorem m3_colorLightTokens_getSurfaceContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFF3EDF700000000) :=
  m3tk_color_token_step .colorLightTokens 243 237 247 0xFFF3EDF700000000 rfl

theorem m3_colorLightTokens_getSurfaceContainerHigh_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerHigh_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFECE6F000000000) :=
  m3tk_color_token_step .colorLightTokens 236 230 240 0xFFECE6F000000000 rfl

theorem m3_colorLightTokens_getSurfaceContainerHighest_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerHighest_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFE6E0E900000000) :=
  m3tk_color_token_step .colorLightTokens 230 224 233 0xFFE6E0E900000000 rfl

theorem m3_colorLightTokens_getSurfaceContainerLow_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerLow_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFF7F2FA00000000) :=
  m3tk_color_token_step .colorLightTokens 247 242 250 0xFFF7F2FA00000000 rfl

theorem m3_colorLightTokens_getSurfaceContainerLowest_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerLowest_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFFFFF00000000) :=
  m3tk_color_token_step .colorLightTokens 255 255 255 0xFFFFFFFF00000000 rfl

theorem m3_colorLightTokens_getSurfaceDim_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceDim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFDED8E100000000) :=
  m3tk_color_token_step .colorLightTokens 222 216 225 0xFFDED8E100000000 rfl

theorem m3_colorLightTokens_getSurfaceTint_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceTint_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF6750A400000000) :=
  m3tk_color_token_step .colorLightTokens 103 80 164 0xFF6750A400000000 rfl

theorem m3_colorLightTokens_getSurfaceVariant_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFE7E0EC00000000) :=
  m3tk_color_token_step .colorLightTokens 231 224 236 0xFFE7E0EC00000000 rfl

theorem m3_colorLightTokens_getTertiary_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getTertiary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFF7D526000000000) :=
  m3tk_color_token_step .colorLightTokens 125 82 96 0xFF7D526000000000 rfl

theorem m3_colorLightTokens_getTertiaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getTertiaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFD8E400000000) :=
  m3tk_color_token_step .colorLightTokens 255 216 228 0xFFFFD8E400000000 rfl

theorem m3_colorLightTokens_getTertiaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getTertiaryFixed_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFFFD8E400000000) :=
  m3tk_color_token_step .colorLightTokens 255 216 228 0xFFFFD8E400000000 rfl

theorem m3_colorLightTokens_getTertiaryFixedDim_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getTertiaryFixedDim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 0xFFEFB8C800000000) :=
  m3tk_color_token_step .colorLightTokens 239 184 200 0xFFEFB8C800000000 rfl

/-- **Critical Bridge Theorem 1**: Executing every real lifted `ColorLightTokens.get*` method
    (with real lifted `ColorKt.Color$default`) produces the exact 36 colors of `m3DefaultLightColorScheme`. -/
theorem m3_colorLightTokens_exact_equiv :
    runJvm m3csBaseHooks 20 ColorLightTokens_getPrimary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.primary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnPrimary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onPrimary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getPrimaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.primaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnPrimaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onPrimaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getInversePrimary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.inversePrimary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSecondary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.secondary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSecondary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onSecondary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSecondaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.secondaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSecondaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onSecondaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getTertiary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.tertiary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnTertiary_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onTertiary) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getTertiaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.tertiaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnTertiaryContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onTertiaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getBackground_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.background) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnBackground_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onBackground) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surface) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onSurface) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceVariant) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnSurfaceVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onSurfaceVariant) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceTint_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceTint) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getInverseSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.inverseSurface) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getInverseOnSurface_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.inverseOnSurface) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getError_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.error) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnError_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onError) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getErrorContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.errorContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOnErrorContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.onErrorContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOutline_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.outline) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getOutlineVariant_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.outlineVariant) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getScrim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.scrim) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceBright_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceBright) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceDim_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceDim) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainer_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceContainer) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerHigh_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceContainerHigh) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerHighest_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceContainerHighest) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerLow_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceContainerLow) ∧
    runJvm m3csBaseHooks 20 ColorLightTokens_getSurfaceContainerLowest_prog (m3csInitState [(0, .ext .colorLightTokens)]) =
      some (.i64 m3DefaultLightColorScheme.surfaceContainerLowest) :=
  ⟨m3_colorLightTokens_getPrimary_equiv,
   m3_colorLightTokens_getOnPrimary_equiv,
   m3_colorLightTokens_getPrimaryContainer_equiv,
   m3_colorLightTokens_getOnPrimaryContainer_equiv,
   m3_colorLightTokens_getInversePrimary_equiv,
   m3_colorLightTokens_getSecondary_equiv,
   m3_colorLightTokens_getOnSecondary_equiv,
   m3_colorLightTokens_getSecondaryContainer_equiv,
   m3_colorLightTokens_getOnSecondaryContainer_equiv,
   m3_colorLightTokens_getTertiary_equiv,
   m3_colorLightTokens_getOnTertiary_equiv,
   m3_colorLightTokens_getTertiaryContainer_equiv,
   m3_colorLightTokens_getOnTertiaryContainer_equiv,
   m3_colorLightTokens_getBackground_equiv,
   m3_colorLightTokens_getOnBackground_equiv,
   m3_colorLightTokens_getSurface_equiv,
   m3_colorLightTokens_getOnSurface_equiv,
   m3_colorLightTokens_getSurfaceVariant_equiv,
   m3_colorLightTokens_getOnSurfaceVariant_equiv,
   m3_colorLightTokens_getSurfaceTint_equiv,
   m3_colorLightTokens_getInverseSurface_equiv,
   m3_colorLightTokens_getInverseOnSurface_equiv,
   m3_colorLightTokens_getError_equiv,
   m3_colorLightTokens_getOnError_equiv,
   m3_colorLightTokens_getErrorContainer_equiv,
   m3_colorLightTokens_getOnErrorContainer_equiv,
   m3_colorLightTokens_getOutline_equiv,
   m3_colorLightTokens_getOutlineVariant_equiv,
   m3_colorLightTokens_getScrim_equiv,
   m3_colorLightTokens_getSurfaceBright_equiv,
   m3_colorLightTokens_getSurfaceDim_equiv,
   m3_colorLightTokens_getSurfaceContainer_equiv,
   m3_colorLightTokens_getSurfaceContainerHigh_equiv,
   m3_colorLightTokens_getSurfaceContainerHighest_equiv,
   m3_colorLightTokens_getSurfaceContainerLow_equiv,
   m3_colorLightTokens_getSurfaceContainerLowest_equiv⟩

/-! ### Section C: `ColorDarkTokens` (50 methods) & Exact Equivalence -/

theorem m3_colorDarkTokens_init_equiv :
    runJvm m3csBaseHooks 10 ColorDarkTokens_init_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/tokens/ColorDarkTokens" []] }) =
      some .unit := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_colorDarkTokens_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 ColorDarkTokens_clinit_prog (m3csInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/tokens/ColorDarkTokens" "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem m3_colorDarkTokens_getBackground_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getBackground_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF14121800000000) :=
  m3tk_color_token_step .colorDarkTokens 20 18 24 0xFF14121800000000 rfl

theorem m3_colorDarkTokens_getError_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getError_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFF2B8B500000000) :=
  m3tk_color_token_step .colorDarkTokens 242 184 181 0xFFF2B8B500000000 rfl

theorem m3_colorDarkTokens_getErrorContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getErrorContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF8C1D1800000000) :=
  m3tk_color_token_step .colorDarkTokens 140 29 24 0xFF8C1D1800000000 rfl

theorem m3_colorDarkTokens_getInverseOnSurface_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getInverseOnSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF322F3500000000) :=
  m3tk_color_token_step .colorDarkTokens 50 47 53 0xFF322F3500000000 rfl

theorem m3_colorDarkTokens_getInversePrimary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getInversePrimary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF6750A400000000) :=
  m3tk_color_token_step .colorDarkTokens 103 80 164 0xFF6750A400000000 rfl

theorem m3_colorDarkTokens_getInverseSurface_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getInverseSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFE6E0E900000000) :=
  m3tk_color_token_step .colorDarkTokens 230 224 233 0xFFE6E0E900000000 rfl

theorem m3_colorDarkTokens_getOnBackground_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnBackground_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFE6E0E900000000) :=
  m3tk_color_token_step .colorDarkTokens 230 224 233 0xFFE6E0E900000000 rfl

theorem m3_colorDarkTokens_getOnError_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnError_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF60141000000000) :=
  m3tk_color_token_step .colorDarkTokens 96 20 16 0xFF60141000000000 rfl

theorem m3_colorDarkTokens_getOnErrorContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnErrorContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFF9DEDC00000000) :=
  m3tk_color_token_step .colorDarkTokens 249 222 220 0xFFF9DEDC00000000 rfl

theorem m3_colorDarkTokens_getOnPrimary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnPrimary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF381E7200000000) :=
  m3tk_color_token_step .colorDarkTokens 56 30 114 0xFF381E7200000000 rfl

theorem m3_colorDarkTokens_getOnPrimaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnPrimaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFEADDFF00000000) :=
  m3tk_color_token_step .colorDarkTokens 234 221 255 0xFFEADDFF00000000 rfl

theorem m3_colorDarkTokens_getOnPrimaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnPrimaryFixed_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF21005D00000000) :=
  m3tk_color_token_step .colorDarkTokens 33 0 93 0xFF21005D00000000 rfl

theorem m3_colorDarkTokens_getOnPrimaryFixedVariant_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnPrimaryFixedVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF4F378B00000000) :=
  m3tk_color_token_step .colorDarkTokens 79 55 139 0xFF4F378B00000000 rfl

theorem m3_colorDarkTokens_getOnSecondary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSecondary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF332D4100000000) :=
  m3tk_color_token_step .colorDarkTokens 51 45 65 0xFF332D4100000000 rfl

theorem m3_colorDarkTokens_getOnSecondaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSecondaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFE8DEF800000000) :=
  m3tk_color_token_step .colorDarkTokens 232 222 248 0xFFE8DEF800000000 rfl

theorem m3_colorDarkTokens_getOnSecondaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSecondaryFixed_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF1D192B00000000) :=
  m3tk_color_token_step .colorDarkTokens 29 25 43 0xFF1D192B00000000 rfl

theorem m3_colorDarkTokens_getOnSecondaryFixedVariant_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSecondaryFixedVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF4A445800000000) :=
  m3tk_color_token_step .colorDarkTokens 74 68 88 0xFF4A445800000000 rfl

theorem m3_colorDarkTokens_getOnSurface_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFE6E0E900000000) :=
  m3tk_color_token_step .colorDarkTokens 230 224 233 0xFFE6E0E900000000 rfl

theorem m3_colorDarkTokens_getOnSurfaceVariant_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSurfaceVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFCAC4D000000000) :=
  m3tk_color_token_step .colorDarkTokens 202 196 208 0xFFCAC4D000000000 rfl

theorem m3_colorDarkTokens_getOnTertiary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnTertiary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF49253200000000) :=
  m3tk_color_token_step .colorDarkTokens 73 37 50 0xFF49253200000000 rfl

theorem m3_colorDarkTokens_getOnTertiaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnTertiaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFFFD8E400000000) :=
  m3tk_color_token_step .colorDarkTokens 255 216 228 0xFFFFD8E400000000 rfl

theorem m3_colorDarkTokens_getOnTertiaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnTertiaryFixed_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF31111D00000000) :=
  m3tk_color_token_step .colorDarkTokens 49 17 29 0xFF31111D00000000 rfl

theorem m3_colorDarkTokens_getOnTertiaryFixedVariant_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnTertiaryFixedVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF633B4800000000) :=
  m3tk_color_token_step .colorDarkTokens 99 59 72 0xFF633B4800000000 rfl

theorem m3_colorDarkTokens_getOutline_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOutline_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF938F9900000000) :=
  m3tk_color_token_step .colorDarkTokens 147 143 153 0xFF938F9900000000 rfl

theorem m3_colorDarkTokens_getOutlineVariant_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOutlineVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF49454F00000000) :=
  m3tk_color_token_step .colorDarkTokens 73 69 79 0xFF49454F00000000 rfl

theorem m3_colorDarkTokens_getPrimary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getPrimary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFD0BCFF00000000) :=
  m3tk_color_token_step .colorDarkTokens 208 188 255 0xFFD0BCFF00000000 rfl

theorem m3_colorDarkTokens_getPrimaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getPrimaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF4F378B00000000) :=
  m3tk_color_token_step .colorDarkTokens 79 55 139 0xFF4F378B00000000 rfl

theorem m3_colorDarkTokens_getPrimaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getPrimaryFixed_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFEADDFF00000000) :=
  m3tk_color_token_step .colorDarkTokens 234 221 255 0xFFEADDFF00000000 rfl

theorem m3_colorDarkTokens_getPrimaryFixedDim_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getPrimaryFixedDim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFD0BCFF00000000) :=
  m3tk_color_token_step .colorDarkTokens 208 188 255 0xFFD0BCFF00000000 rfl

theorem m3_colorDarkTokens_getScrim_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getScrim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF00000000000000) :=
  m3tk_color_token_step .colorDarkTokens 0 0 0 0xFF00000000000000 rfl

theorem m3_colorDarkTokens_getSecondary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSecondary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFCCC2DC00000000) :=
  m3tk_color_token_step .colorDarkTokens 204 194 220 0xFFCCC2DC00000000 rfl

theorem m3_colorDarkTokens_getSecondaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSecondaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF4A445800000000) :=
  m3tk_color_token_step .colorDarkTokens 74 68 88 0xFF4A445800000000 rfl

theorem m3_colorDarkTokens_getSecondaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSecondaryFixed_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFE8DEF800000000) :=
  m3tk_color_token_step .colorDarkTokens 232 222 248 0xFFE8DEF800000000 rfl

theorem m3_colorDarkTokens_getSecondaryFixedDim_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSecondaryFixedDim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFCCC2DC00000000) :=
  m3tk_color_token_step .colorDarkTokens 204 194 220 0xFFCCC2DC00000000 rfl

theorem m3_colorDarkTokens_getSurface_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF14121800000000) :=
  m3tk_color_token_step .colorDarkTokens 20 18 24 0xFF14121800000000 rfl

theorem m3_colorDarkTokens_getSurfaceBright_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceBright_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF3B383E00000000) :=
  m3tk_color_token_step .colorDarkTokens 59 56 62 0xFF3B383E00000000 rfl

theorem m3_colorDarkTokens_getSurfaceContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF211F2600000000) :=
  m3tk_color_token_step .colorDarkTokens 33 31 38 0xFF211F2600000000 rfl

theorem m3_colorDarkTokens_getSurfaceContainerHigh_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerHigh_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF2B293000000000) :=
  m3tk_color_token_step .colorDarkTokens 43 41 48 0xFF2B293000000000 rfl

theorem m3_colorDarkTokens_getSurfaceContainerHighest_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerHighest_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF36343B00000000) :=
  m3tk_color_token_step .colorDarkTokens 54 52 59 0xFF36343B00000000 rfl

theorem m3_colorDarkTokens_getSurfaceContainerLow_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerLow_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF1D1B2000000000) :=
  m3tk_color_token_step .colorDarkTokens 29 27 32 0xFF1D1B2000000000 rfl

theorem m3_colorDarkTokens_getSurfaceContainerLowest_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerLowest_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF0F0D1300000000) :=
  m3tk_color_token_step .colorDarkTokens 15 13 19 0xFF0F0D1300000000 rfl

theorem m3_colorDarkTokens_getSurfaceDim_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceDim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF14121800000000) :=
  m3tk_color_token_step .colorDarkTokens 20 18 24 0xFF14121800000000 rfl

theorem m3_colorDarkTokens_getSurfaceTint_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceTint_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFD0BCFF00000000) :=
  m3tk_color_token_step .colorDarkTokens 208 188 255 0xFFD0BCFF00000000 rfl

theorem m3_colorDarkTokens_getSurfaceVariant_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF49454F00000000) :=
  m3tk_color_token_step .colorDarkTokens 73 69 79 0xFF49454F00000000 rfl

theorem m3_colorDarkTokens_getTertiary_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getTertiary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFEFB8C800000000) :=
  m3tk_color_token_step .colorDarkTokens 239 184 200 0xFFEFB8C800000000 rfl

theorem m3_colorDarkTokens_getTertiaryContainer_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getTertiaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFF633B4800000000) :=
  m3tk_color_token_step .colorDarkTokens 99 59 72 0xFF633B4800000000 rfl

theorem m3_colorDarkTokens_getTertiaryFixed_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getTertiaryFixed_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFFFD8E400000000) :=
  m3tk_color_token_step .colorDarkTokens 255 216 228 0xFFFFD8E400000000 rfl

theorem m3_colorDarkTokens_getTertiaryFixedDim_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getTertiaryFixedDim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 0xFFEFB8C800000000) :=
  m3tk_color_token_step .colorDarkTokens 239 184 200 0xFFEFB8C800000000 rfl

/-- **Critical Bridge Theorem 2**: Executing every real lifted `ColorDarkTokens.get*` method
    (with real lifted `ColorKt.Color$default`) produces the exact 36 colors of `m3DefaultDarkColorScheme`. -/
theorem m3_colorDarkTokens_exact_equiv :
    runJvm m3csBaseHooks 20 ColorDarkTokens_getPrimary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.primary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnPrimary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onPrimary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getPrimaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.primaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnPrimaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onPrimaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getInversePrimary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.inversePrimary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSecondary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.secondary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSecondary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onSecondary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSecondaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.secondaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSecondaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onSecondaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getTertiary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.tertiary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnTertiary_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onTertiary) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getTertiaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.tertiaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnTertiaryContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onTertiaryContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getBackground_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.background) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnBackground_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onBackground) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surface) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onSurface) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceVariant) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnSurfaceVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onSurfaceVariant) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceTint_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceTint) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getInverseSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.inverseSurface) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getInverseOnSurface_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.inverseOnSurface) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getError_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.error) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnError_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onError) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getErrorContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.errorContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOnErrorContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.onErrorContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOutline_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.outline) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getOutlineVariant_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.outlineVariant) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getScrim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.scrim) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceBright_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceBright) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceDim_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceDim) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainer_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceContainer) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerHigh_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceContainerHigh) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerHighest_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceContainerHighest) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerLow_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceContainerLow) ∧
    runJvm m3csBaseHooks 20 ColorDarkTokens_getSurfaceContainerLowest_prog (m3csInitState [(0, .ext .colorDarkTokens)]) =
      some (.i64 m3DefaultDarkColorScheme.surfaceContainerLowest) :=
  ⟨m3_colorDarkTokens_getPrimary_equiv,
   m3_colorDarkTokens_getOnPrimary_equiv,
   m3_colorDarkTokens_getPrimaryContainer_equiv,
   m3_colorDarkTokens_getOnPrimaryContainer_equiv,
   m3_colorDarkTokens_getInversePrimary_equiv,
   m3_colorDarkTokens_getSecondary_equiv,
   m3_colorDarkTokens_getOnSecondary_equiv,
   m3_colorDarkTokens_getSecondaryContainer_equiv,
   m3_colorDarkTokens_getOnSecondaryContainer_equiv,
   m3_colorDarkTokens_getTertiary_equiv,
   m3_colorDarkTokens_getOnTertiary_equiv,
   m3_colorDarkTokens_getTertiaryContainer_equiv,
   m3_colorDarkTokens_getOnTertiaryContainer_equiv,
   m3_colorDarkTokens_getBackground_equiv,
   m3_colorDarkTokens_getOnBackground_equiv,
   m3_colorDarkTokens_getSurface_equiv,
   m3_colorDarkTokens_getOnSurface_equiv,
   m3_colorDarkTokens_getSurfaceVariant_equiv,
   m3_colorDarkTokens_getOnSurfaceVariant_equiv,
   m3_colorDarkTokens_getSurfaceTint_equiv,
   m3_colorDarkTokens_getInverseSurface_equiv,
   m3_colorDarkTokens_getInverseOnSurface_equiv,
   m3_colorDarkTokens_getError_equiv,
   m3_colorDarkTokens_getOnError_equiv,
   m3_colorDarkTokens_getErrorContainer_equiv,
   m3_colorDarkTokens_getOnErrorContainer_equiv,
   m3_colorDarkTokens_getOutline_equiv,
   m3_colorDarkTokens_getOutlineVariant_equiv,
   m3_colorDarkTokens_getScrim_equiv,
   m3_colorDarkTokens_getSurfaceBright_equiv,
   m3_colorDarkTokens_getSurfaceDim_equiv,
   m3_colorDarkTokens_getSurfaceContainer_equiv,
   m3_colorDarkTokens_getSurfaceContainerHigh_equiv,
   m3_colorDarkTokens_getSurfaceContainerHighest_equiv,
   m3_colorDarkTokens_getSurfaceContainerLow_equiv,
   m3_colorDarkTokens_getSurfaceContainerLowest_equiv⟩

/-! ### Section D: `ContentColorKt` & `ContentColorKt$LocalContentColor$1` (6 methods) -/

theorem m3_contentColorKt_getLocalContentColor_equiv :
    runJvm m3csBaseHooks 10 ContentColorKt_getLocalContentColor_prog (m3csInitState []) =
      some (.ext (.compositionLocal "LocalContentColor")) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_contentColorKt_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 ContentColorKt_clinit_prog (m3csInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/ContentColorKt" "LocalContentColor" =
        some (.ext (.compositionLocal "LocalContentColor")) := by
  jvm_prove

theorem m3_localContentColor1_init_equiv :
    runJvm m3csBaseHooks 10 ContentColorKt_LocalContentColor_1_init_prog
      (m3csInitState [(0, .heapRef 0)]
        { objects := #[.instance "androidx/compose/material3/ContentColorKt$LocalContentColor$1" []] }) =
      some .unit := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_localContentColor1_invoke_equiv :
    runJvm m3csBaseHooks 10 ContentColorKt_LocalContentColor_1_invoke_prog
      (m3csInitState [(0, .ext .localContentColorFn)]) =
      some (.i64 m3csColorBlack) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_localContentColor1_invoke1_equiv :
    runJvm m3csHooks 15 ContentColorKt_LocalContentColor_1_invoke_1_prog
      (m3csInitState [(0, .ext .localContentColorFn)]) =
      some (.ext (.boxedColor m3csColorBlack)) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_localContentColor1_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 ContentColorKt_LocalContentColor_1_clinit_prog (m3csInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/ContentColorKt$LocalContentColor$1" "INSTANCE" =
        some (.heapRef 0) := by
  jvm_prove

/-! ### Section E: `MaterialTheme` (7 methods) -/

theorem m3_materialTheme_init_equiv :
    runJvm m3csBaseHooks 10 MaterialTheme_init_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/MaterialTheme" []] }) =
      some .unit := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_materialTheme_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 MaterialTheme_clinit_prog (m3csInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/MaterialTheme" "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem m3_materialTheme_getLocalMaterialTheme_equiv :
    runJvm m3csBaseHooks 10 MaterialTheme_getLocalMaterialTheme_prog
      (m3csInitState [(0, .ext .materialTheme)]) =
      some (.ext (.compositionLocal "LocalMaterialTheme")) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_materialTheme_getColorScheme_equiv (trace : Bool) (schemeAddr typoId shapeId motionId : Nat)
    (changed : UInt32) :
    let hp : M3csHeap :=
      { traceEnabled := trace, themeSchemeAddr := schemeAddr,
        themeTypoId := typoId, themeShapeId := shapeId, themeMotionId := motionId }
    runJvm m3csHooks 60 MaterialTheme_getColorScheme_prog
      (m3csInitState [(0, .ext .materialTheme), (1, .ext .composer), (2, .i32 changed)] {} hp) =
      some (.heapRef schemeAddr) := by
  intro hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  cases trace <;> jvm_rfl

theorem m3_materialTheme_getTypography_equiv (trace : Bool) (schemeAddr typoId shapeId motionId : Nat)
    (changed : UInt32) :
    let hp : M3csHeap :=
      { traceEnabled := trace, themeSchemeAddr := schemeAddr,
        themeTypoId := typoId, themeShapeId := shapeId, themeMotionId := motionId }
    runJvm m3csHooks 60 MaterialTheme_getTypography_prog
      (m3csInitState [(0, .ext .materialTheme), (1, .ext .composer), (2, .i32 changed)] {} hp) =
      some (.ext (.typography typoId)) := by
  intro hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  cases trace <;> jvm_rfl

theorem m3_materialTheme_getShapes_equiv (trace : Bool) (schemeAddr typoId shapeId motionId : Nat)
    (changed : UInt32) :
    let hp : M3csHeap :=
      { traceEnabled := trace, themeSchemeAddr := schemeAddr,
        themeTypoId := typoId, themeShapeId := shapeId, themeMotionId := motionId }
    runJvm m3csHooks 60 MaterialTheme_getShapes_prog
      (m3csInitState [(0, .ext .materialTheme), (1, .ext .composer), (2, .i32 changed)] {} hp) =
      some (.ext (.shapes shapeId)) := by
  intro hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  cases trace <;> jvm_rfl

theorem m3_materialTheme_getMotionScheme_equiv (trace : Bool) (schemeAddr typoId shapeId motionId : Nat)
    (changed : UInt32) :
    let hp : M3csHeap :=
      { traceEnabled := trace, themeSchemeAddr := schemeAddr,
        themeTypoId := typoId, themeShapeId := shapeId, themeMotionId := motionId }
    runJvm m3csHooks 60 MaterialTheme_getMotionScheme_prog
      (m3csInitState [(0, .ext .materialTheme), (1, .ext .composer), (2, .i32 changed)] {} hp) =
      some (.ext (.motionScheme motionId)) := by
  intro hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  cases trace <;> jvm_rfl

/-! ### Section F: `ColorScheme` (200 methods) -/

theorem m3_colorScheme_clinit_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_clinit_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultTopAppBarColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultTopAppBarColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultDatePickerColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultDatePickerColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultTimePickerColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultTimePickerColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultVibrantTimePickerColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultVibrantTimePickerColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultScrollFieldColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultScrollFieldColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultRichTooltipColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultRichTooltipColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultFloatingToolbarStandardColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultFloatingToolbarStandardColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_ColorScheme_getDefaultFloatingToolbarVibrantColorsCached_org_jetbrains_compose_material3_material3_annotations_prog_equiv :
    runJvm m3csBaseHooks 5 ColorScheme_getDefaultFloatingToolbarVibrantColorsCached_org_jetbrains_compose_material3_material3_annotations_prog (m3csInitState []) = some .unit :=
  m3tk_vreturn_step

theorem m3_colorScheme_getPrimary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getPrimary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("primary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "primary" v

theorem m3_colorScheme_getOnPrimary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnPrimary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onPrimary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onPrimary" v

theorem m3_colorScheme_getPrimaryContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getPrimaryContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("primaryContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "primaryContainer" v

theorem m3_colorScheme_getOnPrimaryContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnPrimaryContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onPrimaryContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onPrimaryContainer" v

theorem m3_colorScheme_getInversePrimary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getInversePrimary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("inversePrimary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "inversePrimary" v

theorem m3_colorScheme_getSecondary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSecondary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("secondary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "secondary" v

theorem m3_colorScheme_getOnSecondary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnSecondary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onSecondary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onSecondary" v

theorem m3_colorScheme_getSecondaryContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSecondaryContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("secondaryContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "secondaryContainer" v

theorem m3_colorScheme_getOnSecondaryContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnSecondaryContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onSecondaryContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onSecondaryContainer" v

theorem m3_colorScheme_getTertiary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getTertiary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("tertiary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "tertiary" v

theorem m3_colorScheme_getOnTertiary_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnTertiary_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onTertiary", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onTertiary" v

theorem m3_colorScheme_getTertiaryContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getTertiaryContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("tertiaryContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "tertiaryContainer" v

theorem m3_colorScheme_getOnTertiaryContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnTertiaryContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onTertiaryContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onTertiaryContainer" v

theorem m3_colorScheme_getBackground_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getBackground_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("background", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "background" v

theorem m3_colorScheme_getOnBackground_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnBackground_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onBackground", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onBackground" v

theorem m3_colorScheme_getSurface_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurface_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surface", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surface" v

theorem m3_colorScheme_getOnSurface_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnSurface_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onSurface", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onSurface" v

theorem m3_colorScheme_getSurfaceVariant_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceVariant_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceVariant", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceVariant" v

theorem m3_colorScheme_getOnSurfaceVariant_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnSurfaceVariant_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onSurfaceVariant", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onSurfaceVariant" v

theorem m3_colorScheme_getSurfaceTint_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceTint_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceTint", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceTint" v

theorem m3_colorScheme_getInverseSurface_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getInverseSurface_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("inverseSurface", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "inverseSurface" v

theorem m3_colorScheme_getInverseOnSurface_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getInverseOnSurface_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("inverseOnSurface", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "inverseOnSurface" v

theorem m3_colorScheme_getError_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getError_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("error", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "error" v

theorem m3_colorScheme_getOnError_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnError_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onError", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onError" v

theorem m3_colorScheme_getErrorContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getErrorContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("errorContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "errorContainer" v

theorem m3_colorScheme_getOnErrorContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnErrorContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onErrorContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onErrorContainer" v

theorem m3_colorScheme_getOutline_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOutline_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("outline", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "outline" v

theorem m3_colorScheme_getOutlineVariant_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOutlineVariant_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("outlineVariant", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "outlineVariant" v

theorem m3_colorScheme_getScrim_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getScrim_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("scrim", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "scrim" v

theorem m3_colorScheme_getSurfaceBright_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceBright_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceBright", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceBright" v

theorem m3_colorScheme_getSurfaceDim_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceDim_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceDim", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceDim" v

theorem m3_colorScheme_getSurfaceContainer_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceContainer_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceContainer", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceContainer" v

theorem m3_colorScheme_getSurfaceContainerHigh_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceContainerHigh_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceContainerHigh", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceContainerHigh" v

theorem m3_colorScheme_getSurfaceContainerHighest_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceContainerHighest_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceContainerHighest", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceContainerHighest" v

theorem m3_colorScheme_getSurfaceContainerLow_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceContainerLow_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceContainerLow", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceContainerLow" v

theorem m3_colorScheme_getSurfaceContainerLowest_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSurfaceContainerLowest_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("surfaceContainerLowest", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "surfaceContainerLowest" v

theorem m3_colorScheme_getPrimaryFixed_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getPrimaryFixed_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("primaryFixed", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "primaryFixed" v

theorem m3_colorScheme_getPrimaryFixedDim_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getPrimaryFixedDim_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("primaryFixedDim", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "primaryFixedDim" v

theorem m3_colorScheme_getOnPrimaryFixed_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnPrimaryFixed_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onPrimaryFixed", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onPrimaryFixed" v

theorem m3_colorScheme_getOnPrimaryFixedVariant_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnPrimaryFixedVariant_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onPrimaryFixedVariant", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onPrimaryFixedVariant" v

theorem m3_colorScheme_getSecondaryFixed_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSecondaryFixed_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("secondaryFixed", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "secondaryFixed" v

theorem m3_colorScheme_getSecondaryFixedDim_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getSecondaryFixedDim_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("secondaryFixedDim", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "secondaryFixedDim" v

theorem m3_colorScheme_getOnSecondaryFixed_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnSecondaryFixed_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onSecondaryFixed", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onSecondaryFixed" v

theorem m3_colorScheme_getOnSecondaryFixedVariant_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnSecondaryFixedVariant_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onSecondaryFixedVariant", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onSecondaryFixedVariant" v

theorem m3_colorScheme_getTertiaryFixed_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getTertiaryFixed_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("tertiaryFixed", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "tertiaryFixed" v

theorem m3_colorScheme_getTertiaryFixedDim_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getTertiaryFixedDim_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("tertiaryFixedDim", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "tertiaryFixedDim" v

theorem m3_colorScheme_getOnTertiaryFixed_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnTertiaryFixed_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onTertiaryFixed", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onTertiaryFixed" v

theorem m3_colorScheme_getOnTertiaryFixedVariant_equiv (v : UInt64) :
    runJvm m3csBaseHooks 10 ColorScheme_getOnTertiaryFixedVariant_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("onTertiaryFixedVariant", .i64 v)]] }) =
      some (.i64 v) :=
  m3tk_color_getter_step "onTertiaryFixedVariant" v

theorem m3_ColorScheme_getDefaultButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultButtonColorsCached", .ext (.cachedObj "defaultButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultButtonColorsCached" id

theorem m3_ColorScheme_getDefaultElevatedButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultElevatedButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultElevatedButtonColorsCached", .ext (.cachedObj "defaultElevatedButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultElevatedButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultElevatedButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultElevatedButtonColorsCached" id

theorem m3_ColorScheme_getDefaultFilledTonalButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilledTonalButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilledTonalButtonColorsCached", .ext (.cachedObj "defaultFilledTonalButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilledTonalButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilledTonalButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultFilledTonalButtonColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedButtonColorsCached", .ext (.cachedObj "defaultOutlinedButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultOutlinedButtonColorsCached" id

theorem m3_ColorScheme_getDefaultTextButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTextButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTextButtonColorsCached", .ext (.cachedObj "defaultTextButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTextButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultTextButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultTextButtonColorsCached" id

theorem m3_ColorScheme_getDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultCardColorsCached", .ext (.cachedObj "defaultCardColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultCardColorsCached" id)) :=
  m3tk_cached_get_step "defaultCardColorsCached" "Landroidx/compose/material3/CardColors;" "defaultCardColorsCached" id

theorem m3_ColorScheme_getDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultElevatedCardColorsCached", .ext (.cachedObj "defaultElevatedCardColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultElevatedCardColorsCached" id)) :=
  m3tk_cached_get_step "defaultElevatedCardColorsCached" "Landroidx/compose/material3/CardColors;" "defaultElevatedCardColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedCardColorsCached", .ext (.cachedObj "defaultOutlinedCardColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedCardColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedCardColorsCached" "Landroidx/compose/material3/CardColors;" "defaultOutlinedCardColorsCached" id

theorem m3_ColorScheme_getDefaultAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultAssistChipColorsCached", .ext (.cachedObj "defaultAssistChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultAssistChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultAssistChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultAssistChipColorsCached" id

theorem m3_ColorScheme_getDefaultElevatedAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultElevatedAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultElevatedAssistChipColorsCached", .ext (.cachedObj "defaultElevatedAssistChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultElevatedAssistChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultElevatedAssistChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultElevatedAssistChipColorsCached" id

theorem m3_ColorScheme_getDefaultSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultSuggestionChipColorsCached", .ext (.cachedObj "defaultSuggestionChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultSuggestionChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultSuggestionChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultSuggestionChipColorsCached" id

theorem m3_ColorScheme_getDefaultElevatedSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultElevatedSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultElevatedSuggestionChipColorsCached", .ext (.cachedObj "defaultElevatedSuggestionChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultElevatedSuggestionChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultElevatedSuggestionChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultElevatedSuggestionChipColorsCached" id

theorem m3_ColorScheme_getDefaultFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilterChipColorsCached", .ext (.cachedObj "defaultFilterChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilterChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultFilterChipColorsCached" id

theorem m3_ColorScheme_getDefaultTonalFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTonalFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTonalFilterChipColorsCached", .ext (.cachedObj "defaultTonalFilterChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTonalFilterChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultTonalFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultTonalFilterChipColorsCached" id

theorem m3_ColorScheme_getDefaultElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultElevatedFilterChipColorsCached", .ext (.cachedObj "defaultElevatedFilterChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultElevatedFilterChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultElevatedFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultElevatedFilterChipColorsCached" id

theorem m3_ColorScheme_getDefaultTonalElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTonalElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTonalElevatedFilterChipColorsCached", .ext (.cachedObj "defaultTonalElevatedFilterChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTonalElevatedFilterChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultTonalElevatedFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultTonalElevatedFilterChipColorsCached" id

theorem m3_ColorScheme_getDefaultInputChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultInputChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultInputChipColorsCached", .ext (.cachedObj "defaultInputChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultInputChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultInputChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultInputChipColorsCached" id

theorem m3_ColorScheme_getDefaultTonalInputChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTonalInputChipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTonalInputChipColorsCached", .ext (.cachedObj "defaultTonalInputChipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTonalInputChipColorsCached" id)) :=
  m3tk_cached_get_step "defaultTonalInputChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultTonalInputChipColorsCached" id

theorem m3_ColorScheme_getDefaultVerticalDragHandleColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultVerticalDragHandleColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultVerticalDragHandleColorsCached", .ext (.cachedObj "defaultVerticalDragHandleColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultVerticalDragHandleColorsCached" id)) :=
  m3tk_cached_get_step "defaultVerticalDragHandleColorsCached" "Landroidx/compose/material3/DragHandleColors;" "defaultVerticalDragHandleColorsCached" id

theorem m3_ColorScheme_getDefaultTopAppBarColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTopAppBarColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTopAppBarColorsCached", .ext (.cachedObj "defaultTopAppBarColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTopAppBarColorsCached" id)) :=
  m3tk_cached_get_step "defaultTopAppBarColorsCached" "Landroidx/compose/material3/TopAppBarColors;" "defaultTopAppBarColorsCached" id

theorem m3_ColorScheme_getDefaultCheckboxColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultCheckboxColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultCheckboxColorsCached", .ext (.cachedObj "defaultCheckboxColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultCheckboxColorsCached" id)) :=
  m3tk_cached_get_step "defaultCheckboxColorsCached" "Landroidx/compose/material3/CheckboxColors;" "defaultCheckboxColorsCached" id

theorem m3_ColorScheme_getDefaultDatePickerColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultDatePickerColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultDatePickerColorsCached", .ext (.cachedObj "defaultDatePickerColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultDatePickerColorsCached" id)) :=
  m3tk_cached_get_step "defaultDatePickerColorsCached" "Landroidx/compose/material3/DatePickerColors;" "defaultDatePickerColorsCached" id

theorem m3_ColorScheme_getDefaultIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultIconButtonColorsCached", .ext (.cachedObj "defaultIconButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultIconButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultIconButtonColorsCached" id

theorem m3_ColorScheme_getDefaultIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultIconButtonVibrantColorsCached", .ext (.cachedObj "defaultIconButtonVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultIconButtonVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultIconButtonVibrantColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultIconButtonVibrantColorsCached" id

theorem m3_ColorScheme_getDefaultIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultIconToggleButtonColorsCached", .ext (.cachedObj "defaultIconToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultIconToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultIconToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultIconToggleButtonVibrantColorsCached", .ext (.cachedObj "defaultIconToggleButtonVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultIconToggleButtonVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultIconToggleButtonVibrantColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultIconToggleButtonVibrantColorsCached" id

theorem m3_ColorScheme_getDefaultFilledIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilledIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilledIconButtonColorsCached", .ext (.cachedObj "defaultFilledIconButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilledIconButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilledIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultFilledIconButtonColorsCached" id

theorem m3_ColorScheme_getDefaultFilledIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilledIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilledIconToggleButtonColorsCached", .ext (.cachedObj "defaultFilledIconToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilledIconToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilledIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultFilledIconToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultFilledTonalIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilledTonalIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilledTonalIconButtonColorsCached", .ext (.cachedObj "defaultFilledTonalIconButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilledTonalIconButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilledTonalIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultFilledTonalIconButtonColorsCached" id

theorem m3_ColorScheme_getDefaultFilledTonalIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilledTonalIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilledTonalIconToggleButtonColorsCached", .ext (.cachedObj "defaultFilledTonalIconToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilledTonalIconToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilledTonalIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultFilledTonalIconToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedIconButtonColorsCached", .ext (.cachedObj "defaultOutlinedIconButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedIconButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultOutlinedIconButtonColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedIconButtonVibrantColorsCached", .ext (.cachedObj "defaultOutlinedIconButtonVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedIconButtonVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedIconButtonVibrantColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultOutlinedIconButtonVibrantColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedIconToggleButtonColorsCached", .ext (.cachedObj "defaultOutlinedIconToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedIconToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultOutlinedIconToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedIconToggleButtonVibrantColorsCached", .ext (.cachedObj "defaultOutlinedIconToggleButtonVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedIconToggleButtonVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedIconToggleButtonVibrantColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultOutlinedIconToggleButtonVibrantColorsCached" id

theorem m3_ColorScheme_getDefaultToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultToggleButtonColorsCached", .ext (.cachedObj "defaultToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultElevatedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultElevatedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultElevatedToggleButtonColorsCached", .ext (.cachedObj "defaultElevatedToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultElevatedToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultElevatedToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultElevatedToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultFilledTonalToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFilledTonalToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFilledTonalToggleButtonColorsCached", .ext (.cachedObj "defaultFilledTonalToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFilledTonalToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultFilledTonalToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultFilledTonalToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedToggleButtonColorsCached", .ext (.cachedObj "defaultOutlinedToggleButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedToggleButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultOutlinedToggleButtonColorsCached" id

theorem m3_ColorScheme_getDefaultListItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultListItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultListItemColorsCached", .ext (.cachedObj "defaultListItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultListItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultListItemColorsCached" "Landroidx/compose/material3/ListItemColors;" "defaultListItemColorsCached" id

theorem m3_ColorScheme_getDefaultSegmentedListItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultSegmentedListItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultSegmentedListItemColorsCached", .ext (.cachedObj "defaultSegmentedListItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultSegmentedListItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultSegmentedListItemColorsCached" "Landroidx/compose/material3/ListItemColors;" "defaultSegmentedListItemColorsCached" id

theorem m3_ColorScheme_getDefaultMenuItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultMenuItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultMenuItemColorsCached", .ext (.cachedObj "defaultMenuItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultMenuItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultMenuItemColorsCached" "Landroidx/compose/material3/MenuItemColors;" "defaultMenuItemColorsCached" id

theorem m3_ColorScheme_getDefaultMenuItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultMenuItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultMenuItemVibrantColorsCached", .ext (.cachedObj "defaultMenuItemVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultMenuItemVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultMenuItemVibrantColorsCached" "Landroidx/compose/material3/MenuItemColors;" "defaultMenuItemVibrantColorsCached" id

theorem m3_ColorScheme_getDefaultMenuSelectableItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultMenuSelectableItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultMenuSelectableItemColorsCached", .ext (.cachedObj "defaultMenuSelectableItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultMenuSelectableItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultMenuSelectableItemColorsCached" "Landroidx/compose/material3/SelectableMenuItemColors;" "defaultMenuSelectableItemColorsCached" id

theorem m3_ColorScheme_getDefaultMenuSelectableItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultMenuSelectableItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultMenuSelectableItemVibrantColorsCached", .ext (.cachedObj "defaultMenuSelectableItemVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultMenuSelectableItemVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultMenuSelectableItemVibrantColorsCached" "Landroidx/compose/material3/SelectableMenuItemColors;" "defaultMenuSelectableItemVibrantColorsCached" id

theorem m3_ColorScheme_getDefaultNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultNavigationBarItemColorsCached", .ext (.cachedObj "defaultNavigationBarItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultNavigationBarItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultNavigationBarItemColorsCached" "Landroidx/compose/material3/NavigationBarItemColors;" "defaultNavigationBarItemColorsCached" id

theorem m3_ColorScheme_getDefaultShortNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultShortNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultShortNavigationBarItemColorsCached", .ext (.cachedObj "defaultShortNavigationBarItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultShortNavigationBarItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultShortNavigationBarItemColorsCached" "Landroidx/compose/material3/NavigationItemColors;" "defaultShortNavigationBarItemColorsCached" id

theorem m3_ColorScheme_getDefaultNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultNavigationRailItemColorsCached", .ext (.cachedObj "defaultNavigationRailItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultNavigationRailItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultNavigationRailItemColorsCached" "Landroidx/compose/material3/NavigationRailItemColors;" "defaultNavigationRailItemColorsCached" id

theorem m3_ColorScheme_getDefaultWideWideNavigationRailColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultWideWideNavigationRailColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultWideWideNavigationRailColorsCached", .ext (.cachedObj "defaultWideWideNavigationRailColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultWideWideNavigationRailColorsCached" id)) :=
  m3tk_cached_get_step "defaultWideWideNavigationRailColorsCached" "Landroidx/compose/material3/WideNavigationRailColors;" "defaultWideWideNavigationRailColorsCached" id

theorem m3_ColorScheme_getDefaultWideNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultWideNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultWideNavigationRailItemColorsCached", .ext (.cachedObj "defaultWideNavigationRailItemColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultWideNavigationRailItemColorsCached" id)) :=
  m3tk_cached_get_step "defaultWideNavigationRailItemColorsCached" "Landroidx/compose/material3/NavigationItemColors;" "defaultWideNavigationRailItemColorsCached" id

theorem m3_ColorScheme_getDefaultRadioButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultRadioButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultRadioButtonColorsCached", .ext (.cachedObj "defaultRadioButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultRadioButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultRadioButtonColorsCached" "Landroidx/compose/material3/RadioButtonColors;" "defaultRadioButtonColorsCached" id

theorem m3_ColorScheme_getDefaultSegmentedButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultSegmentedButtonColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultSegmentedButtonColorsCached", .ext (.cachedObj "defaultSegmentedButtonColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultSegmentedButtonColorsCached" id)) :=
  m3tk_cached_get_step "defaultSegmentedButtonColorsCached" "Landroidx/compose/material3/SegmentedButtonColors;" "defaultSegmentedButtonColorsCached" id

theorem m3_ColorScheme_getDefaultSliderColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultSliderColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultSliderColorsCached", .ext (.cachedObj "defaultSliderColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultSliderColorsCached" id)) :=
  m3tk_cached_get_step "defaultSliderColorsCached" "Landroidx/compose/material3/SliderColors;" "defaultSliderColorsCached" id

theorem m3_ColorScheme_getDefaultSwitchColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultSwitchColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultSwitchColorsCached", .ext (.cachedObj "defaultSwitchColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultSwitchColorsCached" id)) :=
  m3tk_cached_get_step "defaultSwitchColorsCached" "Landroidx/compose/material3/SwitchColors;" "defaultSwitchColorsCached" id

theorem m3_ColorScheme_getDefaultOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultOutlinedTextFieldColorsCached", .ext (.cachedObj "defaultOutlinedTextFieldColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultOutlinedTextFieldColorsCached" id)) :=
  m3tk_cached_get_step "defaultOutlinedTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "defaultOutlinedTextFieldColorsCached" id

theorem m3_ColorScheme_getDefaultTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTextFieldColorsCached", .ext (.cachedObj "defaultTextFieldColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTextFieldColorsCached" id)) :=
  m3tk_cached_get_step "defaultTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "defaultTextFieldColorsCached" id

theorem m3_ColorScheme_getTonalTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getTonalTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("tonalTextFieldColorsCached", .ext (.cachedObj "tonalTextFieldColorsCached" id))]] }) =
      some (.ext (.cachedObj "tonalTextFieldColorsCached" id)) :=
  m3tk_cached_get_step "tonalTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "tonalTextFieldColorsCached" id

theorem m3_ColorScheme_getTonalOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getTonalOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("tonalOutlinedTextFieldColorsCached", .ext (.cachedObj "tonalOutlinedTextFieldColorsCached" id))]] }) =
      some (.ext (.cachedObj "tonalOutlinedTextFieldColorsCached" id)) :=
  m3tk_cached_get_step "tonalOutlinedTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "tonalOutlinedTextFieldColorsCached" id

theorem m3_ColorScheme_getDefaultTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTimePickerColorsCached", .ext (.cachedObj "defaultTimePickerColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTimePickerColorsCached" id)) :=
  m3tk_cached_get_step "defaultTimePickerColorsCached" "Landroidx/compose/material3/TimePickerColors;" "defaultTimePickerColorsCached" id

theorem m3_ColorScheme_getDefaultVibrantTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultVibrantTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultVibrantTimePickerColorsCached", .ext (.cachedObj "defaultVibrantTimePickerColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultVibrantTimePickerColorsCached" id)) :=
  m3tk_cached_get_step "defaultVibrantTimePickerColorsCached" "Landroidx/compose/material3/TimePickerColors;" "defaultVibrantTimePickerColorsCached" id

theorem m3_ColorScheme_getDefaultTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultTimeInputColorsCached", .ext (.cachedObj "defaultTimeInputColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultTimeInputColorsCached" id)) :=
  m3tk_cached_get_step "defaultTimeInputColorsCached" "Landroidx/compose/material3/TimeInputColors;" "defaultTimeInputColorsCached" id

theorem m3_ColorScheme_getDefaultVibrantTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultVibrantTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultVibrantTimeInputColorsCached", .ext (.cachedObj "defaultVibrantTimeInputColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultVibrantTimeInputColorsCached" id)) :=
  m3tk_cached_get_step "defaultVibrantTimeInputColorsCached" "Landroidx/compose/material3/TimeInputColors;" "defaultVibrantTimeInputColorsCached" id

theorem m3_ColorScheme_getDefaultScrollFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultScrollFieldColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultScrollFieldColorsCached", .ext (.cachedObj "defaultScrollFieldColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultScrollFieldColorsCached" id)) :=
  m3tk_cached_get_step "defaultScrollFieldColorsCached" "Landroidx/compose/material3/ScrollFieldColors;" "defaultScrollFieldColorsCached" id

theorem m3_ColorScheme_getDefaultRichTooltipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultRichTooltipColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultRichTooltipColorsCached", .ext (.cachedObj "defaultRichTooltipColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultRichTooltipColorsCached" id)) :=
  m3tk_cached_get_step "defaultRichTooltipColorsCached" "Landroidx/compose/material3/RichTooltipColors;" "defaultRichTooltipColorsCached" id

theorem m3_ColorScheme_getDefaultFloatingToolbarStandardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFloatingToolbarStandardColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFloatingToolbarStandardColorsCached", .ext (.cachedObj "defaultFloatingToolbarStandardColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFloatingToolbarStandardColorsCached" id)) :=
  m3tk_cached_get_step "defaultFloatingToolbarStandardColorsCached" "Landroidx/compose/material3/FloatingToolbarColors;" "defaultFloatingToolbarStandardColorsCached" id

theorem m3_ColorScheme_getDefaultFloatingToolbarVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    runJvm m3csBaseHooks 10 ColorScheme_getDefaultFloatingToolbarVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
      (m3csInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/ColorScheme" [("defaultFloatingToolbarVibrantColorsCached", .ext (.cachedObj "defaultFloatingToolbarVibrantColorsCached" id))]] }) =
      some (.ext (.cachedObj "defaultFloatingToolbarVibrantColorsCached" id)) :=
  m3tk_cached_get_step "defaultFloatingToolbarVibrantColorsCached" "Landroidx/compose/material3/FloatingToolbarColors;" "defaultFloatingToolbarVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultButtonColorsCached" = some (.ext (.cachedObj "defaultButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultButtonColorsCached" id

theorem m3_ColorScheme_setDefaultElevatedButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultElevatedButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultElevatedButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedButtonColorsCached" = some (.ext (.cachedObj "defaultElevatedButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultElevatedButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultElevatedButtonColorsCached" id

theorem m3_ColorScheme_setDefaultFilledTonalButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilledTonalButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilledTonalButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilledTonalButtonColorsCached" = some (.ext (.cachedObj "defaultFilledTonalButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilledTonalButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultFilledTonalButtonColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedButtonColorsCached" = some (.ext (.cachedObj "defaultOutlinedButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultOutlinedButtonColorsCached" id

theorem m3_ColorScheme_setDefaultTextButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTextButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTextButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTextButtonColorsCached" = some (.ext (.cachedObj "defaultTextButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultTextButtonColorsCached" "Landroidx/compose/material3/ButtonColors;" "defaultTextButtonColorsCached" id

theorem m3_ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultCardColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultCardColorsCached" = some (.ext (.cachedObj "defaultCardColorsCached" id)) :=
  m3tk_cached_set_step "defaultCardColorsCached" "Landroidx/compose/material3/CardColors;" "defaultCardColorsCached" id

theorem m3_ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultElevatedCardColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedCardColorsCached" = some (.ext (.cachedObj "defaultElevatedCardColorsCached" id)) :=
  m3tk_cached_set_step "defaultElevatedCardColorsCached" "Landroidx/compose/material3/CardColors;" "defaultElevatedCardColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedCardColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedCardColorsCached" = some (.ext (.cachedObj "defaultOutlinedCardColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedCardColorsCached" "Landroidx/compose/material3/CardColors;" "defaultOutlinedCardColorsCached" id

theorem m3_ColorScheme_setDefaultAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultAssistChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultAssistChipColorsCached" = some (.ext (.cachedObj "defaultAssistChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultAssistChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultAssistChipColorsCached" id

theorem m3_ColorScheme_setDefaultElevatedAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultElevatedAssistChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultElevatedAssistChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedAssistChipColorsCached" = some (.ext (.cachedObj "defaultElevatedAssistChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultElevatedAssistChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultElevatedAssistChipColorsCached" id

theorem m3_ColorScheme_setDefaultSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultSuggestionChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultSuggestionChipColorsCached" = some (.ext (.cachedObj "defaultSuggestionChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultSuggestionChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultSuggestionChipColorsCached" id

theorem m3_ColorScheme_setDefaultElevatedSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultElevatedSuggestionChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultElevatedSuggestionChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedSuggestionChipColorsCached" = some (.ext (.cachedObj "defaultElevatedSuggestionChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultElevatedSuggestionChipColorsCached" "Landroidx/compose/material3/ChipColors;" "defaultElevatedSuggestionChipColorsCached" id

theorem m3_ColorScheme_setDefaultFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilterChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilterChipColorsCached" = some (.ext (.cachedObj "defaultFilterChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultFilterChipColorsCached" id

theorem m3_ColorScheme_setDefaultTonalFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTonalFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTonalFilterChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTonalFilterChipColorsCached" = some (.ext (.cachedObj "defaultTonalFilterChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultTonalFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultTonalFilterChipColorsCached" id

theorem m3_ColorScheme_setDefaultElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultElevatedFilterChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedFilterChipColorsCached" = some (.ext (.cachedObj "defaultElevatedFilterChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultElevatedFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultElevatedFilterChipColorsCached" id

theorem m3_ColorScheme_setDefaultTonalElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTonalElevatedFilterChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTonalElevatedFilterChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTonalElevatedFilterChipColorsCached" = some (.ext (.cachedObj "defaultTonalElevatedFilterChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultTonalElevatedFilterChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultTonalElevatedFilterChipColorsCached" id

theorem m3_ColorScheme_setDefaultInputChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultInputChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultInputChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultInputChipColorsCached" = some (.ext (.cachedObj "defaultInputChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultInputChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultInputChipColorsCached" id

theorem m3_ColorScheme_setDefaultTonalInputChipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTonalInputChipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTonalInputChipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTonalInputChipColorsCached" = some (.ext (.cachedObj "defaultTonalInputChipColorsCached" id)) :=
  m3tk_cached_set_step "defaultTonalInputChipColorsCached" "Landroidx/compose/material3/SelectableChipColors;" "defaultTonalInputChipColorsCached" id

theorem m3_ColorScheme_setDefaultVerticalDragHandleColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultVerticalDragHandleColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultVerticalDragHandleColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultVerticalDragHandleColorsCached" = some (.ext (.cachedObj "defaultVerticalDragHandleColorsCached" id)) :=
  m3tk_cached_set_step "defaultVerticalDragHandleColorsCached" "Landroidx/compose/material3/DragHandleColors;" "defaultVerticalDragHandleColorsCached" id

theorem m3_ColorScheme_setDefaultTopAppBarColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTopAppBarColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTopAppBarColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTopAppBarColorsCached" = some (.ext (.cachedObj "defaultTopAppBarColorsCached" id)) :=
  m3tk_cached_set_step "defaultTopAppBarColorsCached" "Landroidx/compose/material3/TopAppBarColors;" "defaultTopAppBarColorsCached" id

theorem m3_ColorScheme_setDefaultCheckboxColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultCheckboxColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultCheckboxColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultCheckboxColorsCached" = some (.ext (.cachedObj "defaultCheckboxColorsCached" id)) :=
  m3tk_cached_set_step "defaultCheckboxColorsCached" "Landroidx/compose/material3/CheckboxColors;" "defaultCheckboxColorsCached" id

theorem m3_ColorScheme_setDefaultDatePickerColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultDatePickerColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultDatePickerColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultDatePickerColorsCached" = some (.ext (.cachedObj "defaultDatePickerColorsCached" id)) :=
  m3tk_cached_set_step "defaultDatePickerColorsCached" "Landroidx/compose/material3/DatePickerColors;" "defaultDatePickerColorsCached" id

theorem m3_ColorScheme_setDefaultIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultIconButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultIconButtonColorsCached" = some (.ext (.cachedObj "defaultIconButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultIconButtonColorsCached" id

theorem m3_ColorScheme_setDefaultIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultIconButtonVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultIconButtonVibrantColorsCached" = some (.ext (.cachedObj "defaultIconButtonVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultIconButtonVibrantColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultIconButtonVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultIconToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultIconToggleButtonColorsCached" = some (.ext (.cachedObj "defaultIconToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultIconToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultIconToggleButtonVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultIconToggleButtonVibrantColorsCached" = some (.ext (.cachedObj "defaultIconToggleButtonVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultIconToggleButtonVibrantColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultIconToggleButtonVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultFilledIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilledIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilledIconButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilledIconButtonColorsCached" = some (.ext (.cachedObj "defaultFilledIconButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilledIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultFilledIconButtonColorsCached" id

theorem m3_ColorScheme_setDefaultFilledIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilledIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilledIconToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilledIconToggleButtonColorsCached" = some (.ext (.cachedObj "defaultFilledIconToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilledIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultFilledIconToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultFilledTonalIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilledTonalIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilledTonalIconButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilledTonalIconButtonColorsCached" = some (.ext (.cachedObj "defaultFilledTonalIconButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilledTonalIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultFilledTonalIconButtonColorsCached" id

theorem m3_ColorScheme_setDefaultFilledTonalIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilledTonalIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilledTonalIconToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilledTonalIconToggleButtonColorsCached" = some (.ext (.cachedObj "defaultFilledTonalIconToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilledTonalIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultFilledTonalIconToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedIconButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedIconButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedIconButtonColorsCached" = some (.ext (.cachedObj "defaultOutlinedIconButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedIconButtonColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultOutlinedIconButtonColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedIconButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedIconButtonVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedIconButtonVibrantColorsCached" = some (.ext (.cachedObj "defaultOutlinedIconButtonVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedIconButtonVibrantColorsCached" "Landroidx/compose/material3/IconButtonColors;" "defaultOutlinedIconButtonVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedIconToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedIconToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedIconToggleButtonColorsCached" = some (.ext (.cachedObj "defaultOutlinedIconToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedIconToggleButtonColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultOutlinedIconToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedIconToggleButtonVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedIconToggleButtonVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedIconToggleButtonVibrantColorsCached" = some (.ext (.cachedObj "defaultOutlinedIconToggleButtonVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedIconToggleButtonVibrantColorsCached" "Landroidx/compose/material3/IconToggleButtonColors;" "defaultOutlinedIconToggleButtonVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultToggleButtonColorsCached" = some (.ext (.cachedObj "defaultToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultElevatedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultElevatedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultElevatedToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedToggleButtonColorsCached" = some (.ext (.cachedObj "defaultElevatedToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultElevatedToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultElevatedToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultFilledTonalToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFilledTonalToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFilledTonalToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFilledTonalToggleButtonColorsCached" = some (.ext (.cachedObj "defaultFilledTonalToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultFilledTonalToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultFilledTonalToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedToggleButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedToggleButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedToggleButtonColorsCached" = some (.ext (.cachedObj "defaultOutlinedToggleButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedToggleButtonColorsCached" "Landroidx/compose/material3/ToggleButtonColors;" "defaultOutlinedToggleButtonColorsCached" id

theorem m3_ColorScheme_setDefaultListItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultListItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultListItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultListItemColorsCached" = some (.ext (.cachedObj "defaultListItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultListItemColorsCached" "Landroidx/compose/material3/ListItemColors;" "defaultListItemColorsCached" id

theorem m3_ColorScheme_setDefaultSegmentedListItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultSegmentedListItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultSegmentedListItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultSegmentedListItemColorsCached" = some (.ext (.cachedObj "defaultSegmentedListItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultSegmentedListItemColorsCached" "Landroidx/compose/material3/ListItemColors;" "defaultSegmentedListItemColorsCached" id

theorem m3_ColorScheme_setDefaultMenuItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultMenuItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultMenuItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultMenuItemColorsCached" = some (.ext (.cachedObj "defaultMenuItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultMenuItemColorsCached" "Landroidx/compose/material3/MenuItemColors;" "defaultMenuItemColorsCached" id

theorem m3_ColorScheme_setDefaultMenuItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultMenuItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultMenuItemVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultMenuItemVibrantColorsCached" = some (.ext (.cachedObj "defaultMenuItemVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultMenuItemVibrantColorsCached" "Landroidx/compose/material3/MenuItemColors;" "defaultMenuItemVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultMenuSelectableItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultMenuSelectableItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultMenuSelectableItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultMenuSelectableItemColorsCached" = some (.ext (.cachedObj "defaultMenuSelectableItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultMenuSelectableItemColorsCached" "Landroidx/compose/material3/SelectableMenuItemColors;" "defaultMenuSelectableItemColorsCached" id

theorem m3_ColorScheme_setDefaultMenuSelectableItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultMenuSelectableItemVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultMenuSelectableItemVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultMenuSelectableItemVibrantColorsCached" = some (.ext (.cachedObj "defaultMenuSelectableItemVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultMenuSelectableItemVibrantColorsCached" "Landroidx/compose/material3/SelectableMenuItemColors;" "defaultMenuSelectableItemVibrantColorsCached" id

theorem m3_ColorScheme_setDefaultNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultNavigationBarItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultNavigationBarItemColorsCached" = some (.ext (.cachedObj "defaultNavigationBarItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultNavigationBarItemColorsCached" "Landroidx/compose/material3/NavigationBarItemColors;" "defaultNavigationBarItemColorsCached" id

theorem m3_ColorScheme_setDefaultShortNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultShortNavigationBarItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultShortNavigationBarItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultShortNavigationBarItemColorsCached" = some (.ext (.cachedObj "defaultShortNavigationBarItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultShortNavigationBarItemColorsCached" "Landroidx/compose/material3/NavigationItemColors;" "defaultShortNavigationBarItemColorsCached" id

theorem m3_ColorScheme_setDefaultNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultNavigationRailItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultNavigationRailItemColorsCached" = some (.ext (.cachedObj "defaultNavigationRailItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultNavigationRailItemColorsCached" "Landroidx/compose/material3/NavigationRailItemColors;" "defaultNavigationRailItemColorsCached" id

theorem m3_ColorScheme_setDefaultWideWideNavigationRailColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultWideWideNavigationRailColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultWideWideNavigationRailColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultWideWideNavigationRailColorsCached" = some (.ext (.cachedObj "defaultWideWideNavigationRailColorsCached" id)) :=
  m3tk_cached_set_step "defaultWideWideNavigationRailColorsCached" "Landroidx/compose/material3/WideNavigationRailColors;" "defaultWideWideNavigationRailColorsCached" id

theorem m3_ColorScheme_setDefaultWideNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultWideNavigationRailItemColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultWideNavigationRailItemColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultWideNavigationRailItemColorsCached" = some (.ext (.cachedObj "defaultWideNavigationRailItemColorsCached" id)) :=
  m3tk_cached_set_step "defaultWideNavigationRailItemColorsCached" "Landroidx/compose/material3/NavigationItemColors;" "defaultWideNavigationRailItemColorsCached" id

theorem m3_ColorScheme_setDefaultRadioButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultRadioButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultRadioButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultRadioButtonColorsCached" = some (.ext (.cachedObj "defaultRadioButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultRadioButtonColorsCached" "Landroidx/compose/material3/RadioButtonColors;" "defaultRadioButtonColorsCached" id

theorem m3_ColorScheme_setDefaultSegmentedButtonColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultSegmentedButtonColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultSegmentedButtonColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultSegmentedButtonColorsCached" = some (.ext (.cachedObj "defaultSegmentedButtonColorsCached" id)) :=
  m3tk_cached_set_step "defaultSegmentedButtonColorsCached" "Landroidx/compose/material3/SegmentedButtonColors;" "defaultSegmentedButtonColorsCached" id

theorem m3_ColorScheme_setDefaultSliderColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultSliderColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultSliderColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultSliderColorsCached" = some (.ext (.cachedObj "defaultSliderColorsCached" id)) :=
  m3tk_cached_set_step "defaultSliderColorsCached" "Landroidx/compose/material3/SliderColors;" "defaultSliderColorsCached" id

theorem m3_ColorScheme_setDefaultSwitchColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultSwitchColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultSwitchColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultSwitchColorsCached" = some (.ext (.cachedObj "defaultSwitchColorsCached" id)) :=
  m3tk_cached_set_step "defaultSwitchColorsCached" "Landroidx/compose/material3/SwitchColors;" "defaultSwitchColorsCached" id

theorem m3_ColorScheme_setDefaultOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultOutlinedTextFieldColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedTextFieldColorsCached" = some (.ext (.cachedObj "defaultOutlinedTextFieldColorsCached" id)) :=
  m3tk_cached_set_step "defaultOutlinedTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "defaultOutlinedTextFieldColorsCached" id

theorem m3_ColorScheme_setDefaultTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTextFieldColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTextFieldColorsCached" = some (.ext (.cachedObj "defaultTextFieldColorsCached" id)) :=
  m3tk_cached_set_step "defaultTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "defaultTextFieldColorsCached" id

theorem m3_ColorScheme_setTonalTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setTonalTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "tonalTextFieldColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tonalTextFieldColorsCached" = some (.ext (.cachedObj "tonalTextFieldColorsCached" id)) :=
  m3tk_cached_set_step "tonalTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "tonalTextFieldColorsCached" id

theorem m3_ColorScheme_setTonalOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setTonalOutlinedTextFieldColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "tonalOutlinedTextFieldColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tonalOutlinedTextFieldColorsCached" = some (.ext (.cachedObj "tonalOutlinedTextFieldColorsCached" id)) :=
  m3tk_cached_set_step "tonalOutlinedTextFieldColorsCached" "Landroidx/compose/material3/TextFieldColors;" "tonalOutlinedTextFieldColorsCached" id

theorem m3_ColorScheme_setDefaultTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTimePickerColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTimePickerColorsCached" = some (.ext (.cachedObj "defaultTimePickerColorsCached" id)) :=
  m3tk_cached_set_step "defaultTimePickerColorsCached" "Landroidx/compose/material3/TimePickerColors;" "defaultTimePickerColorsCached" id

theorem m3_ColorScheme_setDefaultVibrantTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultVibrantTimePickerColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultVibrantTimePickerColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultVibrantTimePickerColorsCached" = some (.ext (.cachedObj "defaultVibrantTimePickerColorsCached" id)) :=
  m3tk_cached_set_step "defaultVibrantTimePickerColorsCached" "Landroidx/compose/material3/TimePickerColors;" "defaultVibrantTimePickerColorsCached" id

theorem m3_ColorScheme_setDefaultTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultTimeInputColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultTimeInputColorsCached" = some (.ext (.cachedObj "defaultTimeInputColorsCached" id)) :=
  m3tk_cached_set_step "defaultTimeInputColorsCached" "Landroidx/compose/material3/TimeInputColors;" "defaultTimeInputColorsCached" id

theorem m3_ColorScheme_setDefaultVibrantTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultVibrantTimeInputColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultVibrantTimeInputColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultVibrantTimeInputColorsCached" = some (.ext (.cachedObj "defaultVibrantTimeInputColorsCached" id)) :=
  m3tk_cached_set_step "defaultVibrantTimeInputColorsCached" "Landroidx/compose/material3/TimeInputColors;" "defaultVibrantTimeInputColorsCached" id

theorem m3_ColorScheme_setDefaultScrollFieldColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultScrollFieldColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultScrollFieldColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultScrollFieldColorsCached" = some (.ext (.cachedObj "defaultScrollFieldColorsCached" id)) :=
  m3tk_cached_set_step "defaultScrollFieldColorsCached" "Landroidx/compose/material3/ScrollFieldColors;" "defaultScrollFieldColorsCached" id

theorem m3_ColorScheme_setDefaultRichTooltipColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultRichTooltipColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultRichTooltipColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultRichTooltipColorsCached" = some (.ext (.cachedObj "defaultRichTooltipColorsCached" id)) :=
  m3tk_cached_set_step "defaultRichTooltipColorsCached" "Landroidx/compose/material3/RichTooltipColors;" "defaultRichTooltipColorsCached" id

theorem m3_ColorScheme_setDefaultFloatingToolbarStandardColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFloatingToolbarStandardColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFloatingToolbarStandardColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFloatingToolbarStandardColorsCached" = some (.ext (.cachedObj "defaultFloatingToolbarStandardColorsCached" id)) :=
  m3tk_cached_set_step "defaultFloatingToolbarStandardColorsCached" "Landroidx/compose/material3/FloatingToolbarColors;" "defaultFloatingToolbarStandardColorsCached" id

theorem m3_ColorScheme_setDefaultFloatingToolbarVibrantColorsCached_org_jetbrains_compose_material3_material3_prog_equiv (id : Nat) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 10 ColorScheme_setDefaultFloatingToolbarVibrantColorsCached_org_jetbrains_compose_material3_material3_prog
        (m3csInitState [(0, .heapRef 0), (1, .ext (.cachedObj "defaultFloatingToolbarVibrantColorsCached" id))] { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultFloatingToolbarVibrantColorsCached" = some (.ext (.cachedObj "defaultFloatingToolbarVibrantColorsCached" id)) :=
  m3tk_cached_set_step "defaultFloatingToolbarVibrantColorsCached" "Landroidx/compose/material3/FloatingToolbarColors;" "defaultFloatingToolbarVibrantColorsCached" id

theorem m3_colorScheme_init_equiv (s : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3tkPrim0Hooks 200 ColorScheme_init_prog
        (m3csInitState (m3csInitSlots48 0 s) { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  jvm_prove

theorem m3_colorScheme_init_1_equiv (m : M3ColorSchemeModel) :
    let s := M3csColorScheme48.ofModel m m3csColorUnspecified
    ∃ endSt,
      runJvmRes m3csBaseHooks 120 ColorScheme_init_1_prog
        (m3csInitState ((m3csInitSlots48 0 s).take 37)
          { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro s
  jvm_prove

theorem m3_colorScheme_init_2_equiv (m : M3ColorSchemeModel) :
    let s : M3csColorScheme48 :=
      { M3csColorScheme48.ofModel m m3csColorUnspecified with
        surfaceBright := m3csColorUnspecified
        surfaceDim := m3csColorUnspecified
        surfaceContainer := m3csColorUnspecified
        surfaceContainerHigh := m3csColorUnspecified
        surfaceContainerHighest := m3csColorUnspecified
        surfaceContainerLow := m3csColorUnspecified
        surfaceContainerLowest := m3csColorUnspecified }
    ∃ endSt,
      runJvmRes m3csBaseHooks 120 ColorScheme_init_2_prog
        (m3csInitState ((m3csInitSlots48 0 s).take 30)
          { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro s
  jvm_prove

theorem m3_colorScheme_init_3_equiv (s : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 100 ColorScheme_init_3_prog
        (m3csInitState (m3csInitSlots48 0 s)
          { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  jvm_prove

theorem m3_colorScheme_init_4_equiv (m : M3ColorSchemeModel) :
    let s := M3csColorScheme48.ofModel m m3csColorUnspecified
    ∃ endSt,
      runJvmRes m3csHooks 100 ColorScheme_init_4_prog
        (m3csInitState ((m3csInitSlots48 0 s).take 37)
          { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro s
  jvm_prove

theorem m3_colorScheme_init_5_equiv (m : M3ColorSchemeModel) :
    let s : M3csColorScheme48 :=
      { M3csColorScheme48.ofModel m m3csColorUnspecified with
        surfaceBright := m3csColorUnspecified
        surfaceDim := m3csColorUnspecified
        surfaceContainer := m3csColorUnspecified
        surfaceContainerHigh := m3csColorUnspecified
        surfaceContainerHighest := m3csColorUnspecified
        surfaceContainerLow := m3csColorUnspecified
        surfaceContainerLowest := m3csColorUnspecified }
    ∃ endSt,
      runJvmRes m3csHooks 100 ColorScheme_init_5_prog
        (m3csInitState ((m3csInitSlots48 0 s).take 30)
          { objects := #[.instance "androidx/compose/material3/ColorScheme" []] }) =
        some (.unit, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro s
  jvm_prove

theorem m3_colorScheme_copy_equiv (orig s : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 100 ColorScheme_copy_prog
        (m3csInitState (m3csInitSlots48 0 s) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 1) = some s := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification
