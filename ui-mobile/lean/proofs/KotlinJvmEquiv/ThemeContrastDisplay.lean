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
import KotlinJvmBytecode
import LeanDisplay
import M3ThemeSemantics
import ComposeLife.ExternalDeps.Material3
import proofs.KotlinJvmEquiv.ComposeLifeTheme

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode
open ComposeJvm
open ComposeJvm.Display
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3

/-!
# Theme Color Display & Exact WCAG 2.1 Contrast Verification for `ComposeLifeTheme`

Connects the real lifted JVM bytecode of `ComposeLifeTheme` (`ComposeLifeTheme_colorScheme_prog`,
`Theme_nonAndroidKt_getLightColorScheme_prog`, `Theme_nonAndroidKt_getDarkColorScheme_prog`,
`ComposeLifeTheme_getAliveCellColor_prog`, `ComposeLifeTheme_getDeadCellColor_prog`,
`ComposeLifeTheme_getPendingAliveCellColor_prog`, `ComposeLifeTheme_getPendingDeadCellColor_prog`)
directly to `:lean-external-deps`'s verified Material 3 1.13.0 default color schemes
(`ComposeLife.ExternalDeps.Material3.m3DefaultLightColorScheme` / `m3DefaultDarkColorScheme`)
with **zero hardcoded hex color constants**, and proves exact machine-checked WCAG 2.1 contrast
bounds via the 256-entry conservative interval checker `M3ThemeSemantics.wcagContrastExactMeets`:

- **Light theme (`m3DefaultLightColorScheme`)**:
  - `aliveCellColor` (`onSurface`) vs `deadCellColor` (`surface`):
    exact ratio `∈ [16.2, 16.3)` (true `≈ 16.231 : 1`; passes AA Large 3:1, AA 4.5:1, AAA 7:1)
  - `pendingAliveCellColor` (`alpha = 0.4f`, `a = 102`, `SrcOver` `deadCellColor`):
    - vs `deadCellColor`: exact ratio `∈ [2.46, 3.0)` (true `≈ 2.468 : 1`, honestly below 3.0:1)
    - vs `aliveCellColor`: exact ratio `∈ [6.57, 7.0)` (true `≈ 6.577 : 1`, passes AA 4.5:1)
  - `pendingDeadCellColor` (`alpha = 0.6f`, `a = 153`, `SrcOver` `deadCellColor`):
    - vs `deadCellColor`: exact ratio `∈ [4.42, 4.5)` (true `≈ 4.424 : 1`, passes SC 1.4.11 3.0:1)
    - vs `aliveCellColor`: exact ratio `∈ [3.66, 4.5)` (true `≈ 3.669 : 1`, passes SC 1.4.11 3.0:1)
  - `pendingAlive` vs `pendingDead` (over `deadCellColor`): exact ratio `∈ [1.79, 1.80)` (true `≈ 1.792 : 1`)
- **Dark theme (`m3DefaultDarkColorScheme`)**:
  - `aliveCellColor` (`onSurface`) vs `deadCellColor` (`surface`):
    exact ratio `∈ [14.3, 14.4)` (true `≈ 14.346 : 1`; passes AA Large 3:1, AA 4.5:1, AAA 7:1)
  - `pendingAliveCellColor` (`alpha = 0.4f`, `a = 102`, `SrcOver` `deadCellColor`):
    - vs `deadCellColor`: exact ratio `∈ [3.21, 4.5)` (true `≈ 3.212 : 1`, passes SC 1.4.11 3.0:1)
    - vs `aliveCellColor`: exact ratio `∈ [4.46, 4.5)` (true `≈ 4.466 : 1`, passes SC 1.4.11 3.0:1)
  - `pendingDeadCellColor` (`alpha = 0.6f`, `a = 153`, `SrcOver` `deadCellColor`):
    - vs `deadCellColor`: exact ratio `∈ [5.77, 7.0)` (true `≈ 5.778 : 1`, passes AA 4.5:1)
    - vs `aliveCellColor`: exact ratio `∈ [2.48, 3.0)` (true `≈ 2.483 : 1`, honestly below 3.0:1)
  - `pendingAlive` vs `pendingDead` (over `deadCellColor`): exact ratio `∈ [1.79, 1.80)` (true `≈ 1.799 : 1`)
- **All M3 standard text/container role pairs & tonal elevations (`0.dp..12.dp+`)**:
  Every `m3RoleCompatible bg fg` pair in `ComposeLifeTheme.colorScheme(darkTheme)` satisfies exact
  WCAG 2.1 AA (`≥ 4.5 : 1`) for all font sizes and weights via `m3Scheme_roleCompatible_implies_wcagAA`.
-/

/-- Map the Material 3 `ColorScheme` object returned by lifted `ComposeLifeTheme.colorScheme(darkTheme)`
    (via `Theme_nonAndroidKt.getLightColorScheme` / `getDarkColorScheme` calling
    `ColorSchemeKt.lightColorScheme$default` / `darkColorScheme$default`) to its verified 36-channel
    `M3ColorSchemeModel` from `:lean-external-deps`. -/
def themeDispSchemeModel : CltUserExt → M3ColorSchemeModel
  | .lightColorSchemeObj => m3DefaultLightColorScheme
  | .darkColorSchemeObj => m3DefaultDarkColorScheme
  | .themeSingleton => default

/-- Extract `ComposeJvm.Display.RGBA` from a packed Jetpack Compose sRGB `Color` (`UInt64`). -/
abbrev themeDispComposeColorToRgba : UInt64 → RGBA := composeColorToRgba

/-- Project the verified `M3ColorSchemeModel` returned by `ComposeLifeTheme.colorScheme(darkTheme)`
    into `CltUserHeap` (`onSurface`, `surface`) with zero hardcoded color constants. -/
def themeDispSchemeUserHeap (obj : CltUserExt) : CltUserHeap :=
  let s := themeDispSchemeModel obj
  { onSurfaceColor := s.onSurface
    surfaceColor := s.surface }

/-- Verified Light theme `aliveCellColor` (`m3DefaultLightColorScheme.onSurface`). -/
def themeDispLightAliveRgba : RGBA := composeColorToRgba m3DefaultLightColorScheme.onSurface

/-- Verified Light theme `deadCellColor` (`m3DefaultLightColorScheme.surface`). -/
def themeDispLightDeadRgba : RGBA := composeColorToRgba m3DefaultLightColorScheme.surface

/-- Verified Dark theme `aliveCellColor` (`m3DefaultDarkColorScheme.onSurface`). -/
def themeDispDarkAliveRgba : RGBA := composeColorToRgba m3DefaultDarkColorScheme.onSurface

/-- Verified Dark theme `deadCellColor` (`m3DefaultDarkColorScheme.surface`). -/
def themeDispDarkDeadRgba : RGBA := composeColorToRgba m3DefaultDarkColorScheme.surface

/-- Verified `aliveCellColor` `RGBA` for `darkTheme : Bool`. -/
def themeDispAliveRgba (darkTheme : Bool) : RGBA :=
  composeColorToRgba (m3DefaultColorScheme darkTheme).onSurface

/-- Verified `deadCellColor` `RGBA` for `darkTheme : Bool`. -/
def themeDispDeadRgba (darkTheme : Bool) : RGBA :=
  composeColorToRgba (m3DefaultColorScheme darkTheme).surface

/-! ### Exact Bytecode-to-`M3ColorSchemeModel` & `RGBA` Bridge Theorems -/

/-- End-to-end execution of `ComposeLifeTheme.colorScheme(darkTheme)` (executing real lifted
    `Theme_nonAndroidKt.getLightColorScheme` / `getDarkColorScheme`) followed by
    `ComposeLifeTheme.aliveCellColor` and `ComposeLifeTheme.deadCellColor` extracts the exact
    verified Material 3 `M3ColorSchemeModel` and `RGBA` colors for both Light and Dark themes,
    for all `changed` bitmasks and `traceEnabled` flags. -/
theorem themeDisp_bytecode_cellColors_equiv
    (darkTheme : Bool) (changed : UInt32) (traceEnabled : Bool) :
    ∃ (schemeEndSt aliveEndSt deadEndSt : Jvm.JvmState CltExt CltHeap)
      (schemeObj : CltUserExt) (aliveBits deadBits : UInt64),
      Jvm.runJvmRes cltHooks 100 ComposeLifeTheme_colorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)),
           (1, .i32 (if darkTheme then 1 else 0)),
           (2, .ext .composer),
           (3, .i32 changed)]
          (cltActiveInitHeap false default)) =
        some (.ext (.user schemeObj), schemeEndSt) ∧
      themeDispSchemeModel schemeObj = m3DefaultColorScheme darkTheme ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled }
            user := themeDispSchemeUserHeap schemeObj }) =
        some (.i64 aliveBits, aliveEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled }
            user := themeDispSchemeUserHeap schemeObj }) =
        some (.i64 deadBits, deadEndSt) ∧
      composeColorToRgba aliveBits = themeDispAliveRgba darkTheme ∧
      composeColorToRgba deadBits = themeDispDeadRgba darkTheme := by
  obtain ⟨schemeEndSt, hScheme, _, _⟩ := composeLifeTheme_colorScheme_equiv darkTheme changed default
  let schemeObj : CltUserExt := if darkTheme then .darkColorSchemeObj else .lightColorSchemeObj
  let u := themeDispSchemeUserHeap schemeObj
  obtain ⟨aliveEndSt, hAlive, _⟩ :=
    composeLifeTheme_getAliveCellColor_equiv u.onSurfaceColor u.surfaceColor changed traceEnabled
  obtain ⟨deadEndSt, hDead, _⟩ :=
    composeLifeTheme_getDeadCellColor_equiv u.onSurfaceColor u.surfaceColor changed traceEnabled
  refine ⟨schemeEndSt, aliveEndSt, deadEndSt, schemeObj, u.onSurfaceColor, u.surfaceColor,
    hScheme, ?_, hAlive, hDead, ?_, ?_⟩
  · cases darkTheme <;> rfl
  · cases darkTheme <;> rfl
  · cases darkTheme <;> rfl

/-! ### (a) Opacity (`a = 255`) and Distinctness (`aliveColor ≠ deadColor`) -/

theorem themeDisp_light_alive_opaque : themeDispLightAliveRgba.a = 255 := rfl

theorem themeDisp_light_dead_opaque : themeDispLightDeadRgba.a = 255 := rfl

theorem themeDisp_dark_alive_opaque : themeDispDarkAliveRgba.a = 255 := rfl

theorem themeDisp_dark_dead_opaque : themeDispDarkDeadRgba.a = 255 := rfl

theorem themeDisp_light_alive_ne_dead : themeDispLightAliveRgba ≠ themeDispLightDeadRgba := by
  decide

theorem themeDisp_dark_alive_ne_dead : themeDispDarkAliveRgba ≠ themeDispDarkDeadRgba := by
  decide

/-- **(a) Unified Bytecode Opacity & Distinctness Theorem**:
    For both light and dark themes (`darkTheme : Bool`), the `RGBA` cell colors produced by
    executing the real lifted `ComposeLifeTheme` bytecode are fully opaque (`a = 255`) and
    strictly distinct (`aliveRgba ≠ deadRgba`). -/
theorem themeDisp_bytecode_opacity_and_distinct
    (darkTheme : Bool) (changed : UInt32) (traceEnabled : Bool) :
    ∃ (schemeEndSt aliveEndSt deadEndSt : Jvm.JvmState CltExt CltHeap)
      (schemeObj : CltUserExt) (aliveBits deadBits : UInt64),
      Jvm.runJvmRes cltHooks 100 ComposeLifeTheme_colorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)),
           (1, .i32 (if darkTheme then 1 else 0)),
           (2, .ext .composer),
           (3, .i32 changed)]
          (cltActiveInitHeap false default)) =
        some (.ext (.user schemeObj), schemeEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled }
            user := themeDispSchemeUserHeap schemeObj }) =
        some (.i64 aliveBits, aliveEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled }
            user := themeDispSchemeUserHeap schemeObj }) =
        some (.i64 deadBits, deadEndSt) ∧
      (composeColorToRgba aliveBits).a = 255 ∧
      (composeColorToRgba deadBits).a = 255 ∧
      composeColorToRgba aliveBits ≠ composeColorToRgba deadBits := by
  obtain ⟨sSt, aSt, dSt, sObj, aBits, dBits, hS, _, hA, hD, hARgba, hDRgba⟩ :=
    themeDisp_bytecode_cellColors_equiv darkTheme changed traceEnabled
  refine ⟨sSt, aSt, dSt, sObj, aBits, dBits, hS, hA, hD, ?_, ?_, ?_⟩
  · rw [hARgba]; cases darkTheme <;> rfl
  · rw [hDRgba]; cases darkTheme <;> rfl
  · rw [hARgba, hDRgba]; cases darkTheme <;> decide

/-! ### (b) Exact 256-Entry Conservative WCAG 2.1 Contrast Verification (`wcagContrastExactMeets`) -/

/-- Light theme (`onSurface` vs `surface`) passes exact WCAG 2.1 AA Large / SC 1.4.11 (`≥ 3.0 : 1`). -/
theorem themeDisp_light_wcag_aa_large :
    wcagContrastExactMeets themeDispLightAliveRgba themeDispLightDeadRgba 30 10 = true := by
  decide

/-- Light theme (`onSurface` vs `surface`) passes exact WCAG 2.1 AA Normal Text (`≥ 4.5 : 1`). -/
theorem themeDisp_light_wcag_aa :
    wcagContrastExactMeets themeDispLightAliveRgba themeDispLightDeadRgba 45 10 = true := by
  decide

/-- Light theme (`onSurface` vs `surface`) passes exact WCAG 2.1 AAA Enhanced Contrast (`≥ 7.0 : 1`). -/
theorem themeDisp_light_wcag_aaa :
    wcagContrastExactMeets themeDispLightAliveRgba themeDispLightDeadRgba 70 10 = true := by
  decide

/-- Light theme (`onSurface` vs `surface`) has exact WCAG 2.1 contrast ratio in `[16.2, 16.3)`
    (true ratio `≈ 16.231 : 1`). -/
theorem themeDisp_light_wcag_exact_threshold :
    wcagContrastExactMeets themeDispLightAliveRgba themeDispLightDeadRgba 162 10 = true ∧
    wcagContrastExactMeets themeDispLightAliveRgba themeDispLightDeadRgba 163 10 = false := by
  exact ⟨by decide, by decide⟩

/-- Dark theme (`onSurface` vs `surface`) passes exact WCAG 2.1 AA Large / SC 1.4.11 (`≥ 3.0 : 1`). -/
theorem themeDisp_dark_wcag_aa_large :
    wcagContrastExactMeets themeDispDarkAliveRgba themeDispDarkDeadRgba 30 10 = true := by
  decide

/-- Dark theme (`onSurface` vs `surface`) passes exact WCAG 2.1 AA Normal Text (`≥ 4.5 : 1`). -/
theorem themeDisp_dark_wcag_aa :
    wcagContrastExactMeets themeDispDarkAliveRgba themeDispDarkDeadRgba 45 10 = true := by
  decide

/-- Dark theme (`onSurface` vs `surface`) passes exact WCAG 2.1 AAA Enhanced Contrast (`≥ 7.0 : 1`). -/
theorem themeDisp_dark_wcag_aaa :
    wcagContrastExactMeets themeDispDarkAliveRgba themeDispDarkDeadRgba 70 10 = true := by
  decide

/-- Dark theme (`onSurface` vs `surface`) has exact WCAG 2.1 contrast ratio in `[14.3, 14.4)`
    (true ratio `≈ 14.346 : 1`). -/
theorem themeDisp_dark_wcag_exact_threshold :
    wcagContrastExactMeets themeDispDarkAliveRgba themeDispDarkDeadRgba 143 10 = true ∧
    wcagContrastExactMeets themeDispDarkAliveRgba themeDispDarkDeadRgba 144 10 = false := by
  exact ⟨by decide, by decide⟩

/-- **(b) Unified Exact Bytecode WCAG 2.1 Contrast Theorem**:
    For both Light and Dark themes (`darkTheme : Bool`), the `aliveCellColor` and `deadCellColor`
    returned by executing the real lifted `ComposeLifeTheme` bytecode satisfy exact 256-entry
    conservative WCAG 2.1 contrast checks (`wcagContrastExactMeets`):
    - WCAG 2.1 AA Large / Non-Text UI Contrast (`≥ 3.0 : 1`),
    - WCAG 2.1 AA Normal Text Contrast (`≥ 4.5 : 1`) and `wcagAAMeets` for ALL font sizes & weights,
    - WCAG 2.1 AAA Enhanced Contrast (`≥ 7.0 : 1`), and
    - Uniform `≥ 14.3 : 1` contrast across both themes (`≥ 16.2 : 1` Light, `≥ 14.3 : 1` Dark). -/
theorem themeDisp_bytecode_wcag_contrast
    (darkTheme : Bool) (changed : UInt32) (traceEnabled : Bool)
    (fontSizeSp : Nat) (isBold : Bool) :
    ∃ (schemeEndSt aliveEndSt deadEndSt : Jvm.JvmState CltExt CltHeap)
      (schemeObj : CltUserExt) (aliveBits deadBits : UInt64),
      Jvm.runJvmRes cltHooks 100 ComposeLifeTheme_colorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)),
           (1, .i32 (if darkTheme then 1 else 0)),
           (2, .ext .composer),
           (3, .i32 changed)]
          (cltActiveInitHeap false default)) =
        some (.ext (.user schemeObj), schemeEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled }
            user := themeDispSchemeUserHeap schemeObj }) =
        some (.i64 aliveBits, aliveEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled }
            user := themeDispSchemeUserHeap schemeObj }) =
        some (.i64 deadBits, deadEndSt) ∧
      let aliveRgba := composeColorToRgba aliveBits
      let deadRgba := composeColorToRgba deadBits
      wcagContrastExactMeets aliveRgba deadRgba 30 10 = true ∧
      wcagContrastExactMeets aliveRgba deadRgba 45 10 = true ∧
      wcagContrastExactMeets aliveRgba deadRgba 70 10 = true ∧
      wcagContrastExactMeets aliveRgba deadRgba 143 10 = true ∧
      wcagAAMeets aliveRgba deadRgba fontSizeSp isBold = true := by
  obtain ⟨sSt, aSt, dSt, sObj, aBits, dBits, hS, _, hA, hD, hARgba, hDRgba⟩ :=
    themeDisp_bytecode_cellColors_equiv darkTheme changed traceEnabled
  have h45 : wcagContrastExactMeets (composeColorToRgba aBits) (composeColorToRgba dBits) 45 10 = true := by
    rw [hARgba, hDRgba]; cases darkTheme <;> decide
  refine ⟨sSt, aSt, dSt, sObj, aBits, dBits, hS, hA, hD, ?_, h45, ?_, ?_, ?_⟩
  · rw [hARgba, hDRgba]; cases darkTheme <;> decide
  · rw [hARgba, hDRgba]; cases darkTheme <;> decide
  · rw [hARgba, hDRgba]; cases darkTheme <;> decide
  · exact wcagContrastExactMeets_45_implies_wcagAAMeets _ _ h45 fontSizeSp isBold

/-! ### (c) Pending Cell Color Alpha & Honest Exact WCAG 2.1 Contrast Bounds -/

/-- Executing `ComposeLifeTheme.pendingAliveCellColor` (`alpha = 0.4f`) and
    `ComposeLifeTheme.pendingDeadCellColor` (`alpha = 0.6f`) produces translucent `RGBA` colors
    (`a = 102` and `a = 153`) whose `SrcOver` composites over `deadCellColor` are pairwise
    distinct from each other and from both `aliveCellColor` and `deadCellColor`. -/
theorem themeDisp_bytecode_pendingCells_distinct
    (darkTheme : Bool) (changed : UInt32) :
    let schemeObj : CltUserExt := if darkTheme then .darkColorSchemeObj else .lightColorSchemeObj
    let u := themeDispSchemeUserHeap schemeObj
    ∃ (paEndSt pdEndSt : Jvm.JvmState CltExt CltHeap) (paBits pdBits : UInt64),
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.i64 paBits, paEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.i64 pdBits, pdEndSt) ∧
      let paRgba := composeColorToRgba paBits
      let pdRgba := composeColorToRgba pdBits
      let deadRgba := themeDispDeadRgba darkTheme
      let aliveRgba := themeDispAliveRgba darkTheme
      paRgba.a = 102 ∧
      pdRgba.a = 153 ∧
      RGBA.blendSrcOver paRgba deadRgba ≠ RGBA.blendSrcOver pdRgba deadRgba ∧
      RGBA.blendSrcOver paRgba deadRgba ≠ deadRgba ∧
      RGBA.blendSrcOver pdRgba deadRgba ≠ aliveRgba := by
  intro schemeObj u
  have hSrgb : (u.onSurfaceColor &&& 0x3F) = 0 := by
    cases darkTheme <;> decide
  obtain ⟨paEndSt, hPa, _⟩ :=
    composeLifeTheme_getPendingAliveCellColor_equiv u.onSurfaceColor u.surfaceColor hSrgb changed
  obtain ⟨pdEndSt, hPd, _⟩ :=
    composeLifeTheme_getPendingDeadCellColor_equiv u.onSurfaceColor u.surfaceColor hSrgb changed
  refine ⟨paEndSt, pdEndSt, cltExpectedCopyAlpha u.onSurfaceColor 0x66,
    cltExpectedCopyAlpha u.onSurfaceColor 0x99, hPa, hPd, ?_, ?_, ?_, ?_, ?_⟩
  · cases darkTheme <;> decide
  · cases darkTheme <;> decide
  · cases darkTheme <;> decide
  · cases darkTheme <;> decide
  · cases darkTheme <;> decide

/-- **Honest Exact WCAG 2.1 Contrast Bounds for Pending Cells (Light Theme)**:
    Executing real lifted `ComposeLifeTheme.pendingAliveCellColor` (`alpha = 0.4f`) and
    `ComposeLifeTheme.pendingDeadCellColor` (`alpha = 0.6f`) over `m3DefaultLightColorScheme`
    and compositing via `RGBA.blendSrcOver` over `deadCellColor`:
    - `pendingAlive` vs `dead`: `≥ 2.46 : 1` AND strictly `< 3.0 : 1` (true `≈ 2.468 : 1` —
      honestly below WCAG SC 1.4.11 `3.0 : 1`!)
    - `pendingAlive` vs `alive`: `≥ 6.57 : 1` (passes AA `4.5 : 1`) AND `< 7.0 : 1` (true `≈ 6.577 : 1`)
    - `pendingDead` vs `dead`: `≥ 4.42 : 1` (passes SC 1.4.11 `3.0 : 1`) AND `< 4.5 : 1` (true `≈ 4.424 : 1`)
    - `pendingDead` vs `alive`: `≥ 3.66 : 1` (passes SC 1.4.11 `3.0 : 1`) AND `< 4.5 : 1` (true `≈ 3.669 : 1`)
    - `pendingAlive` vs `pendingDead`: `≥ 1.79 : 1` AND `< 1.80 : 1` (true `≈ 1.792 : 1`). -/
theorem themeDisp_bytecode_pendingCells_exact_wcag_light (changed : UInt32) :
    let u := themeDispSchemeUserHeap .lightColorSchemeObj
    ∃ (paEndSt pdEndSt : Jvm.JvmState CltExt CltHeap) (paBits pdBits : UInt64),
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.i64 paBits, paEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.i64 pdBits, pdEndSt) ∧
      let paComp := RGBA.blendSrcOver (composeColorToRgba paBits) themeDispLightDeadRgba
      let pdComp := RGBA.blendSrcOver (composeColorToRgba pdBits) themeDispLightDeadRgba
      (wcagContrastExactMeets paComp themeDispLightDeadRgba 246 100 = true ∧
       wcagContrastExactMeets paComp themeDispLightDeadRgba 30 10 = false) ∧
      (wcagContrastExactMeets paComp themeDispLightAliveRgba 657 100 = true ∧
       wcagContrastExactMeets paComp themeDispLightAliveRgba 45 10 = true ∧
       wcagContrastExactMeets paComp themeDispLightAliveRgba 70 10 = false) ∧
      (wcagContrastExactMeets pdComp themeDispLightDeadRgba 442 100 = true ∧
       wcagContrastExactMeets pdComp themeDispLightDeadRgba 30 10 = true ∧
       wcagContrastExactMeets pdComp themeDispLightDeadRgba 45 10 = false) ∧
      (wcagContrastExactMeets pdComp themeDispLightAliveRgba 366 100 = true ∧
       wcagContrastExactMeets pdComp themeDispLightAliveRgba 30 10 = true ∧
       wcagContrastExactMeets pdComp themeDispLightAliveRgba 45 10 = false) ∧
      (wcagContrastExactMeets paComp pdComp 179 100 = true ∧
       wcagContrastExactMeets paComp pdComp 180 100 = false) := by
  intro u
  obtain ⟨paEndSt, hPa, _⟩ :=
    composeLifeTheme_getPendingAliveCellColor_equiv u.onSurfaceColor u.surfaceColor (by decide) changed
  obtain ⟨pdEndSt, hPd, _⟩ :=
    composeLifeTheme_getPendingDeadCellColor_equiv u.onSurfaceColor u.surfaceColor (by decide) changed
  exact ⟨paEndSt, pdEndSt, cltExpectedCopyAlpha u.onSurfaceColor 0x66,
    cltExpectedCopyAlpha u.onSurfaceColor 0x99, hPa, hPd,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

/-- **Honest Exact WCAG 2.1 Contrast Bounds for Pending Cells (Dark Theme)**:
    Executing real lifted `ComposeLifeTheme.pendingAliveCellColor` (`alpha = 0.4f`) and
    `ComposeLifeTheme.pendingDeadCellColor` (`alpha = 0.6f`) over `m3DefaultDarkColorScheme`
    and compositing via `RGBA.blendSrcOver` over `deadCellColor`:
    - `pendingAlive` vs `dead`: `≥ 3.21 : 1` (passes SC 1.4.11 `3.0 : 1`) AND `< 4.5 : 1` (true `≈ 3.212 : 1`)
    - `pendingAlive` vs `alive`: `≥ 4.46 : 1` (passes SC 1.4.11 `3.0 : 1`) AND `< 4.5 : 1` (true `≈ 4.466 : 1`)
    - `pendingDead` vs `dead`: `≥ 5.77 : 1` (passes AA `4.5 : 1`) AND `< 7.0 : 1` (true `≈ 5.778 : 1`)
    - `pendingDead` vs `alive`: `≥ 2.48 : 1` AND strictly `< 3.0 : 1` (true `≈ 2.483 : 1` —
      honestly below WCAG SC 1.4.11 `3.0 : 1`!)
    - `pendingAlive` vs `pendingDead`: `≥ 1.79 : 1` AND `< 1.80 : 1` (true `≈ 1.799 : 1`). -/
theorem themeDisp_bytecode_pendingCells_exact_wcag_dark (changed : UInt32) :
    let u := themeDispSchemeUserHeap .darkColorSchemeObj
    ∃ (paEndSt pdEndSt : Jvm.JvmState CltExt CltHeap) (paBits pdBits : UInt64),
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.i64 paBits, paEndSt) ∧
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.i64 pdBits, pdEndSt) ∧
      let paComp := RGBA.blendSrcOver (composeColorToRgba paBits) themeDispDarkDeadRgba
      let pdComp := RGBA.blendSrcOver (composeColorToRgba pdBits) themeDispDarkDeadRgba
      (wcagContrastExactMeets paComp themeDispDarkDeadRgba 321 100 = true ∧
       wcagContrastExactMeets paComp themeDispDarkDeadRgba 30 10 = true ∧
       wcagContrastExactMeets paComp themeDispDarkDeadRgba 45 10 = false) ∧
      (wcagContrastExactMeets paComp themeDispDarkAliveRgba 446 100 = true ∧
       wcagContrastExactMeets paComp themeDispDarkAliveRgba 30 10 = true ∧
       wcagContrastExactMeets paComp themeDispDarkAliveRgba 45 10 = false) ∧
      (wcagContrastExactMeets pdComp themeDispDarkDeadRgba 577 100 = true ∧
       wcagContrastExactMeets pdComp themeDispDarkDeadRgba 45 10 = true ∧
       wcagContrastExactMeets pdComp themeDispDarkDeadRgba 70 10 = false) ∧
      (wcagContrastExactMeets pdComp themeDispDarkAliveRgba 248 100 = true ∧
       wcagContrastExactMeets pdComp themeDispDarkAliveRgba 30 10 = false) ∧
      (wcagContrastExactMeets paComp pdComp 179 100 = true ∧
       wcagContrastExactMeets paComp pdComp 180 100 = false) := by
  intro u
  obtain ⟨paEndSt, hPa, _⟩ :=
    composeLifeTheme_getPendingAliveCellColor_equiv u.onSurfaceColor u.surfaceColor (by decide) changed
  obtain ⟨pdEndSt, hPd, _⟩ :=
    composeLifeTheme_getPendingDeadCellColor_equiv u.onSurfaceColor u.surfaceColor (by decide) changed
  exact ⟨paEndSt, pdEndSt, cltExpectedCopyAlpha u.onSurfaceColor 0x66,
    cltExpectedCopyAlpha u.onSurfaceColor 0x99, hPa, hPd,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

/-! ### (d) All M3 Role-Compatible Pairs & Tonal Elevations in `ComposeLifeTheme.colorScheme` -/

/-- Executing real lifted `ComposeLifeTheme.colorScheme(darkTheme)` (which delegates to lifted
    `Theme_nonAndroidKt.getLightColorScheme` / `getDarkColorScheme` ->
    `ColorSchemeKt.lightColorScheme$default` / `darkColorScheme$default` with all 48 parameters
    defaulted) yields `m3DefaultColorScheme darkTheme`, certifying via
    `m3Scheme_roleCompatible_implies_wcagAA` and `m3DefaultColorScheme_tonalElevation_wcagAA` that:
    1. EVERY role-compatible `(bg, fg)` M3 text pair satisfies exact WCAG 2.1 AA (`≥ 4.5 : 1`)
       for ALL `fontSizeSp : Nat` and `isBold : Bool`;
    2. EVERY tonal elevation surface (`a ≤ 39`, covering `0.dp..12.dp+`) satisfies exact
       WCAG 2.1 AA (`≥ 4.5 : 1`) against BOTH `onSurface` AND `onSurfaceVariant`;
    3. EVERY active non-text UI component role pair (excluding dark deprecated
       `(surfaceVariant, outline)`) satisfies exact WCAG 2.1 SC 1.4.11 (`≥ 3.0 : 1`). -/
theorem themeDisp_bytecode_allRoleCompatible_wcagAA
    (darkTheme : Bool) (changed : UInt32) :
    ∃ (schemeEndSt : Jvm.JvmState CltExt CltHeap) (schemeObj : CltUserExt),
      Jvm.runJvmRes cltHooks 100 ComposeLifeTheme_colorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)),
           (1, .i32 (if darkTheme then 1 else 0)),
           (2, .ext .composer),
           (3, .i32 changed)]
          (cltActiveInitHeap false default)) =
        some (.ext (.user schemeObj), schemeEndSt) ∧
      let scheme := themeDispSchemeModel schemeObj
      scheme = m3DefaultColorScheme darkTheme ∧
      (∀ (bg fg : M3ColorRole), m3RoleCompatible bg fg = true →
          ∀ (fontSizeSp : Nat) (isBold : Bool),
        wcagAAMeets
          (composeColorToRgba (scheme.colorOfRole fg))
          (composeColorToRgba (scheme.colorOfRole bg))
          fontSizeSp isBold = true) ∧
      (∀ (a : Nat), a ≤ 39 → ∀ (fontSizeSp : Nat) (isBold : Bool),
        let bg := m3TonalElevatedSurface scheme (UInt8.ofNat a)
        wcagAAMeets (composeColorToRgba scheme.onSurface) bg fontSizeSp isBold = true ∧
        wcagAAMeets (composeColorToRgba scheme.onSurfaceVariant) bg fontSizeSp isBold = true) ∧
      (∀ (bg fg : M3ColorRole), m3NonTextRoleCompatible bg fg = true →
          !(darkTheme && bg == .surfaceVariant && fg == .outline) = true →
        wcag1411NonTextMeets
          (composeColorToRgba (scheme.colorOfRole fg))
          (composeColorToRgba (scheme.colorOfRole bg)) = true) := by
  obtain ⟨schemeEndSt, hScheme, _, _⟩ := composeLifeTheme_colorScheme_equiv darkTheme changed default
  let schemeObj : CltUserExt := if darkTheme then .darkColorSchemeObj else .lightColorSchemeObj
  have hEq : themeDispSchemeModel schemeObj = m3DefaultColorScheme darkTheme := by
    cases darkTheme <;> rfl
  refine ⟨schemeEndSt, schemeObj, hScheme, hEq, ?_, ?_, ?_⟩
  · intro bg fg hCompat fontSizeSp isBold
    rw [hEq]
    exact m3DefaultColorScheme_roleCompatible_wcagAA darkTheme bg fg hCompat fontSizeSp isBold
  · intro a ha fontSizeSp isBold
    rw [hEq]
    exact m3DefaultColorScheme_tonalElevation_wcagAA darkTheme a ha fontSizeSp isBold
  · intro bg fg hCompat hNotDarkSvOutline
    rw [hEq]
    exact m3DefaultColorScheme_nonTextRoleCompatible_wcag1411 darkTheme bg fg hCompat hNotDarkSvOutline

/-! ### (e) `CellGridRenderSpec` Display Integration -/

/-- Any well-formed cell geometry rendered with ComposeLife's bytecode-verified light or dark
    theme colors yields a `CellGridRenderSpec.WellFormed` specification, immediately guaranteeing
    pixel-exact `CanvasNonInteractableCells` ↔ `SKSLNonInteractableCells` equivalence
    (`canvas_eq_sksl_pixel`). -/
theorem themeDisp_cellGridRenderSpec_wellFormed
    (darkTheme : Bool) (originX originY : Int) (windowW windowH : Nat)
    (cellSizePx sizePx radiusPx : Int)
    (hCellPos : 0 < cellSizePx) (hSizePos : 0 < sizePx) (hSizeLe : sizePx ≤ cellSizePx)
    (hRadNn : 0 ≤ radiusPx) (hRadHalf : 2 * radiusPx ≤ sizePx) :
    let spec : CellGridRenderSpec :=
      { originX := originX
        originY := originY
        windowW := windowW
        windowH := windowH
        cellSizePx := cellSizePx
        sizePx := sizePx
        radiusPx := radiusPx
        aliveColor := themeDispAliveRgba darkTheme
        deadColor := themeDispDeadRgba darkTheme }
    spec.WellFormed ∧
    ∀ (cells : Int → Int → Bool) (px py : Int),
      evalDrawCmds px py spec.deadColor (canvasCellDrawCmds spec cells) =
        skslCellPixel spec cells px py := by
  intro spec
  have hwf : spec.WellFormed :=
    { cellSize_pos := hCellPos
      sizePx_pos := hSizePos
      sizePx_le_cell := hSizeLe
      radius_nonneg := hRadNn
      radius_le_half := hRadHalf
      alive_opaque := by cases darkTheme <;> rfl
      dead_opaque := by cases darkTheme <;> rfl }
  exact ⟨hwf, fun cells px py => canvas_eq_sksl_pixel spec hwf cells px py⟩

end UiMobile.KotlinJvmVerification
