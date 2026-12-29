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

import M3ThemeSemantics

namespace ComposeLife.ExternalDeps.Material3

open ComposeJvm.M3Theme ComposeJvm.Display

/-!
# Material 3 1.13.0 Default Light & Dark Color Schemes & Exact WCAG 2.1 Contrast Proofs

Exports the exact 36-channel `M3ColorSchemeModel` instances matching the compiled
`androidx.compose.material3` 1.13.0 `ColorLightTokens` and `ColorDarkTokens` JVM bytecode,
together with machine-checked exact WCAG 2.1 AA (`≥ 4.5 : 1` normal text, `≥ 3.0 : 1` large
text), WCAG 2.1 SC 1.4.11 (`≥ 3.0 : 1` non-text UI components), and WCAG 2.1 AAA (`≥ 7.0 : 1`
and `≥ 14.3 : 1` / `≥ 16.2 : 1` for `onSurface` on `surface`) contrast theorems.
-/

/-- Exact 36-channel Material 3 1.13.0 default Light `ColorScheme` matching `ColorLightTokens`
    and `ColorSchemeKt.lightColorScheme-_VG5OTI$default` (packed Compose sRGB `UInt64`). -/
def m3DefaultLightColorScheme : M3ColorSchemeModel where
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

/-- Exact 36-channel Material 3 1.13.0 default Dark `ColorScheme` matching `ColorDarkTokens`
    and `ColorSchemeKt.darkColorScheme-_VG5OTI$default` (packed Compose sRGB `UInt64`). -/
def m3DefaultDarkColorScheme : M3ColorSchemeModel where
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

/-- Material 3 1.13.0 default color scheme parameterized by `darkTheme`. -/
def m3DefaultColorScheme (darkTheme : Bool) : M3ColorSchemeModel :=
  if darkTheme then m3DefaultDarkColorScheme else m3DefaultLightColorScheme

/-- Every role-compatible M3 text `(bg, fg)` pair in the default Light color scheme meets
    exact WCAG 2.1 AA normal-text contrast (`≥ 4.5 : 1`). -/
theorem m3DefaultLight_allCompatibleTextPairs_meet_wcagAA :
    m3DefaultLightColorScheme.allCompatibleTextPairsMeetWcagAA = true := by
  decide

/-- Every role-compatible M3 text `(bg, fg)` pair in the default Dark color scheme meets
    exact WCAG 2.1 AA normal-text contrast (`≥ 4.5 : 1`). -/
theorem m3DefaultDark_allCompatibleTextPairs_meet_wcagAA :
    m3DefaultDarkColorScheme.allCompatibleTextPairsMeetWcagAA = true := by
  decide

/-- Every non-text compatible M3 `(bg, fg)` UI component pair in the default Light color scheme
    meets exact WCAG 2.1 SC 1.4.11 contrast (`≥ 3.0 : 1`). -/
theorem m3DefaultLight_allNonTextPairs_meet_wcag1411 :
    m3DefaultLightColorScheme.allNonTextPairsMeetWcag1411 = true := by
  decide

/-- Every non-text compatible M3 `(bg, fg)` UI component pair in the default Dark color scheme
    except the deprecated `(surfaceVariant, outline)` pair (NV30 `#49454F` vs NV60 `#938F99`,
    whose true WCAG 2.1 contrast ratio is `2.9498 : 1 < 3.0 : 1`) meets exact WCAG 2.1
    SC 1.4.11 contrast (`≥ 3.0 : 1`). -/
def m3DefaultDarkAllActiveNonTextPairsMeetWcag1411 : Bool :=
  allM3ColorRoles.all fun bg =>
    allM3ColorRoles.all fun fg =>
      if m3NonTextRoleCompatible bg fg && !(bg == .surfaceVariant && fg == .outline) then
        wcagContrastExactMeets
          (composeColorToRgba (m3DefaultDarkColorScheme.colorOfRole fg))
          (composeColorToRgba (m3DefaultDarkColorScheme.colorOfRole bg))
          30 10
      else true

theorem m3DefaultDark_allActiveNonTextPairs_meet_wcag1411 :
    m3DefaultDarkAllActiveNonTextPairsMeetWcag1411 = true := by
  decide

/-- Machine-checked counterexample witness in M3 1.13.0 Dark tokens: `outline` (`#938F99`) on
    deprecated `surfaceVariant` (`#49454F`) fails `3.0 : 1` (true ratio `≈ 2.9498 : 1`). -/
theorem m3DefaultDark_surfaceVariant_outline_below_3_0 :
    wcag1411NonTextMeets
      (composeColorToRgba m3DefaultDarkColorScheme.outline)
      (composeColorToRgba m3DefaultDarkColorScheme.surfaceVariant) = false := by
  decide

/-- For both Light and Dark Material 3 1.13.0 default themes, ANY role-compatible `(bg, fg)` pair
    satisfies exact WCAG 2.1 AA contrast for ALL font sizes and weights. -/
theorem m3DefaultColorScheme_roleCompatible_wcagAA
    (darkTheme : Bool) (bg fg : M3ColorRole)
    (hCompat : m3RoleCompatible bg fg = true)
    (fontSizeSp : Nat) (isBold : Bool) :
    wcagAAMeets
      (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole fg))
      (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole bg))
      fontSizeSp isBold = true := by
  cases darkTheme
  · exact m3Scheme_roleCompatible_implies_wcagAA
      m3DefaultLightColorScheme m3DefaultLight_allCompatibleTextPairs_meet_wcagAA
      bg fg hCompat fontSizeSp isBold
  · exact m3Scheme_roleCompatible_implies_wcagAA
      m3DefaultDarkColorScheme m3DefaultDark_allCompatibleTextPairs_meet_wcagAA
      bg fg hCompat fontSizeSp isBold

/-- For both Light and Dark Material 3 1.13.0 default themes, ANY active non-text role-compatible
    `(bg, fg)` UI component pair (excluding dark `(surfaceVariant, outline)`) satisfies exact
    WCAG 2.1 SC 1.4.11 contrast (`≥ 3.0 : 1`). -/
theorem m3DefaultColorScheme_nonTextRoleCompatible_wcag1411
    (darkTheme : Bool) (bg fg : M3ColorRole)
    (hCompat : m3NonTextRoleCompatible bg fg = true)
    (hNotDarkSvOutline : !(darkTheme && bg == .surfaceVariant && fg == .outline) = true) :
    wcag1411NonTextMeets
      (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole fg))
      (composeColorToRgba ((m3DefaultColorScheme darkTheme).colorOfRole bg)) = true := by
  cases darkTheme
  · exact m3Scheme_nonTextRoleCompatible_implies_wcag1411
      m3DefaultLightColorScheme m3DefaultLight_allNonTextPairs_meet_wcag1411
      bg fg hCompat
  · have hAll := m3DefaultDark_allActiveNonTextPairs_meet_wcag1411
    unfold m3DefaultDarkAllActiveNonTextPairsMeetWcag1411 at hAll
    have hBg := List.all_eq_true.mp hAll bg (mem_allM3ColorRoles bg)
    have hFg := List.all_eq_true.mp hBg fg (mem_allM3ColorRoles fg)
    have hnd : (!(bg == .surfaceVariant && fg == .outline)) = true := by
      simpa [Bool.true_and] using hNotDarkSvOutline
    rw [hCompat, hnd] at hFg
    simpa [wcag1411NonTextMeets, m3DefaultColorScheme] using hFg

/-- Alive (`onSurface`) vs dead (`surface`) cell contrast exceeds WCAG 2.1 AAA (`≥ 7.0 : 1`)
    AND achieves exact `≥ 14.3 : 1` in both Light (`≥ 16.2 : 1`) and Dark (`≥ 14.3 : 1`). -/
theorem m3DefaultColorScheme_alive_vs_dead_exact_wcagAAA :
    (∀ darkTheme : Bool,
      wcagContrastExactMeets
        (composeColorToRgba (m3DefaultColorScheme darkTheme).onSurface)
        (composeColorToRgba (m3DefaultColorScheme darkTheme).surface)
        70 10 = true ∧
      wcagContrastExactMeets
        (composeColorToRgba (m3DefaultColorScheme darkTheme).onSurface)
        (composeColorToRgba (m3DefaultColorScheme darkTheme).surface)
        143 10 = true) ∧
    wcagContrastExactMeets
      (composeColorToRgba m3DefaultLightColorScheme.onSurface)
      (composeColorToRgba m3DefaultLightColorScheme.surface)
      162 10 = true ∧
    wcagContrastExactMeets
      (composeColorToRgba m3DefaultDarkColorScheme.onSurface)
      (composeColorToRgba m3DefaultDarkColorScheme.surface)
      143 10 = true := by
  refine ⟨?_, by decide, by decide⟩
  intro darkTheme
  cases darkTheme
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- Tonal elevation surface color obtained by compositing `surfaceTint` at alpha byte `a`
    over `surface` via Porter-Duff `SrcOver` (`RGBA.blendSrcOver`). -/
def m3TonalElevatedSurface (scheme : M3ColorSchemeModel) (alphaByte : UInt8) : RGBA :=
  let tint := composeColorToRgba scheme.surfaceTint
  RGBA.blendSrcOver { tint with a := alphaByte } (composeColorToRgba scheme.surface)

/-- Decidable check that for BOTH Light and Dark Material 3 1.13.0 default themes, compositing
    `surfaceTint` over `surface` via `RGBA.blendSrcOver` at every alpha byte `a ∈ [0, 39]`
    (`0%` through `15.3%`, covering Material 3 tonal elevations `0.dp` through `12.dp`+, including
    `3.dp` scrolled app bars) meets exact WCAG 2.1 AA (`≥ 4.5 : 1`) against BOTH `onSurface`
    AND `onSurfaceVariant`. -/
def m3AllTonalElevationsMeetWcagAA (scheme : M3ColorSchemeModel) : Bool :=
  (List.range 40).all fun a =>
    let bg := m3TonalElevatedSurface scheme (UInt8.ofNat a)
    wcagContrastExactMeets (composeColorToRgba scheme.onSurface) bg 45 10 &&
    wcagContrastExactMeets (composeColorToRgba scheme.onSurfaceVariant) bg 45 10

theorem m3DefaultLight_tonalElevation_wcagAA_all :
    m3AllTonalElevationsMeetWcagAA m3DefaultLightColorScheme = true := by
  decide

theorem m3DefaultDark_tonalElevation_wcagAA_all :
    m3AllTonalElevationsMeetWcagAA m3DefaultDarkColorScheme = true := by
  decide

/-- Tonal elevation WCAG 2.1 AA soundness: for BOTH Light and Dark default Material 3 1.13.0
    color schemes, ANY alpha byte `a ≤ 39` (`0%` through `15.3%`, covering Material 3 tonal
    elevations `0.dp` through `12.dp`+), ANY `fontSizeSp : Nat`, and ANY `isBold : Bool`,
    compositing `surfaceTint` at alpha `a` over `surface` via `RGBA.blendSrcOver` meets exact
    WCAG 2.1 AA contrast (`≥ 4.5 : 1`) against BOTH `onSurface` AND `onSurfaceVariant`. -/
theorem m3DefaultColorScheme_tonalElevation_wcagAA
    (darkTheme : Bool) (a : Nat) (ha : a ≤ 39) (fontSizeSp : Nat) (isBold : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let bg := m3TonalElevatedSurface scheme (UInt8.ofNat a)
    wcagAAMeets (composeColorToRgba scheme.onSurface) bg fontSizeSp isBold = true ∧
    wcagAAMeets (composeColorToRgba scheme.onSurfaceVariant) bg fontSizeSp isBold = true := by
  intro scheme bg
  have hmem : a ∈ List.range 40 := List.mem_range.mpr (by omega)
  have hAll : m3AllTonalElevationsMeetWcagAA scheme = true := by
    cases darkTheme
    · exact m3DefaultLight_tonalElevation_wcagAA_all
    · exact m3DefaultDark_tonalElevation_wcagAA_all
  have haOk := List.all_eq_true.mp hAll a hmem
  simp only [Bool.and_eq_true] at haOk
  rcases haOk with ⟨hOnSurf, hOnSurfVar⟩
  exact ⟨wcagContrastExactMeets_45_implies_wcagAAMeets _ _ hOnSurf fontSizeSp isBold,
         wcagContrastExactMeets_45_implies_wcagAAMeets _ _ hOnSurfVar fontSizeSp isBold⟩

end ComposeLife.ExternalDeps.Material3
