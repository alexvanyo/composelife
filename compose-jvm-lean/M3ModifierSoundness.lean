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

namespace ComposeJvm.M3Theme

open ComposeJvm.Display

/-!
# Sound Fail-Closed Modifier, Tonal-Elevation & Box-Sibling Background Tracking

Extends `M3ThemeSemantics` with fail-closed background provenance tracking so manually drawn
or translucent backgrounds can NEVER silently bypass role-pairing or WCAG 2.1 AA checks:

1. **`Modifier.background(color)`**: Updates effective background (compositing alpha over the
   parent via `RGBA.blendSrcOver`) **without** updating `LocalContentColor` — catching mismatches
   such as `Box(Modifier.background(primary)) { Text("Hi") }`.
2. **`Modifier.drawBehind` / `drawWithContent` / `drawWithCache` / `Modifier.alpha(a ≠ 1f)` /
   `graphicsLayer { alpha ≠ 1f }`**: Taints effective background to `.unverifiedManualBackground`,
   causing both `roleSound` and `wcagAA` to return `false` for any descendant `Text`.
3. **`Box` z-order sibling occlusion**: Recording a drawn sibling (`Canvas` / `Spacer.drawWithCache`)
   inside a `Box` taints subsequent bare sibling `Text` nodes, unless they sit inside an
   **opaque (`alpha == 255`) `Surface`/`Card`** that completely occludes the underlying sibling.
4. **Tonal Elevation (`surfaceColorAtElevation`)**: Models Material 3 `Surface(color = surface,
   tonalElevation > 0.dp)` via `RGBA.blendSrcOver` of `surfaceTint` over `surface` at alpha byte
   `a ≤ 39` (`0%..15.3%`, covering `0.dp..12.dp+`, including `FullscreenSettingsListPane` and
   `FullscreenSettingsDetailPane`'s `3.dp` scrolled top bars).
5. **Enabled vs Disabled Scoping (WCAG 2.1 SC 1.4.3)**: Explicitly records `enabled : Bool` on
   each emitted `Text` so enabled controls are unconditionally verified against ≥ 4.5:1 while
   inactive/disabled `0.38f` controls are never falsely claimed to hit 4.5:1.

### Explicit External TCB Boundary
Verified properties hold over the exact Compose UI color/role/modifier arguments produced by
executing real lifted JVM bytecode (including Material 3 1.13.0 `PaletteTokens`, `ColorLightTokens`,
`ColorDarkTokens`, `ColorScheme`, `ColorSchemeKt`, `CardColors`, `CardDefaults`, `CardKt`,
`SurfaceKt`, and `TextKt`). Skia/Skiko glyph rasterization, subpixel anti-aliasing, GPU shader
execution, OS color-profile overrides, and OEM Android Material You palette generation remain
outside the JVM bytecode TCB (with cross-platform role-pairing soundness guarding Android dynamic
color against all app-side role mismatches).
-/

/-- Exact background provenance behind a UI subtree. -/
inductive BgProvenance where
  /-- Verified opaque Material 3 `Surface`/`Card` container role. -/
  | m3OpaqueRole (role : M3ColorRole) (color : UInt64)
  /-- Material 3 `Surface(color = surface, tonalElevation > 0.dp)` compositing `surfaceTint`
      over `surface` with `alphaByte ≤ 39` (`0%..15.3%`, covering `0.dp..12.dp+`). -/
  | m3TonalSurface (surfaceColor tintColor : UInt64) (alphaByte : Nat)
  /-- Solid/translucent fill painted via `Modifier.background(color)` WITHOUT updating
      `LocalContentColor`. -/
  | manualBackground (role? : Option M3ColorRole) (compositedRgba : RGBA)
  /-- Tainted/unverified background caused by `drawBehind`, `drawWithContent`, `drawWithCache`,
      non-opaque `Modifier.alpha` / `graphicsLayer`, or an unoccluded drawn sibling in a `Box`. -/
  | unverifiedManualBackground (reason : String)
  deriving DecidableEq, Repr, Inhabited

/-- Compute the concrete composited `RGBA` of a known background provenance (or `none` if tainted). -/
def BgProvenance.concreteRgba? : BgProvenance → Option RGBA
  | .m3OpaqueRole _ color =>
    let rgba := composeColorToRgba color
    if rgba.a == 255 then some rgba else none
  | .m3TonalSurface surf tint a =>
    let sRgba := composeColorToRgba surf
    let tRgba := composeColorToRgba tint
    if sRgba.a == 255 && a ≤ 39 then
      some (RGBA.blendSrcOver { tRgba with a := UInt8.ofNat a } sRgba)
    else
      none
  | .manualBackground _ rgba =>
    if rgba.a == 255 then some rgba else none
  | .unverifiedManualBackground _ => none

/-- Semantic M3 role of a background provenance (or `none` if tainted or non-role manual color). -/
def BgProvenance.role? : BgProvenance → Option M3ColorRole
  | .m3OpaqueRole r _ => some r
  | .m3TonalSurface _ _ a => if a ≤ 39 then some .surface else none
  | .manualBackground r? _ => r?
  | .unverifiedManualBackground _ => none

/-- A `Text` emission captured under sound fail-closed provenance tracking. -/
structure SoundEmittedText where
  label : String
  bg : BgProvenance
  fgRole : Option M3ColorRole
  fgColor : UInt64
  enabled : Bool := true
  ancestorOpaque : Bool := true
  fontSizeSp : Nat := 14
  isBold : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Cross-platform M3 role-pairing soundness for an enabled `Text` node.
    Fails closed (`false`) if the background is tainted, any ancestor has non-`1f` alpha,
    or `(bgRole, fgRole)` is not a compatible M3 pair (e.g., `Modifier.background(primary)`
    under `LocalContentColor = onSurface`). -/
def SoundEmittedText.roleSound (t : SoundEmittedText) : Bool :=
  if !t.enabled then
    true
  else if !t.ancestorOpaque then
    false
  else
    match t.bg.role?, t.fgRole with
    | some bgR, some fgR => m3RoleCompatible bgR fgR
    | _, _ => false

/-- Exact WCAG 2.1 AA contrast check for an enabled `Text` node.
    Fails closed (`false`) if the background is tainted, any ancestor has non-`1f` alpha,
    or the foreground color is translucent (`a ≠ 255`) or fails exact `wcagAAMeets`. -/
def SoundEmittedText.wcagAA (t : SoundEmittedText) : Bool :=
  if !t.enabled then
    true
  else if !t.ancestorOpaque then
    false
  else
    let fgRgba := composeColorToRgba t.fgColor
    if fgRgba.a != 255 then
      false
    else
      match t.bg.concreteRgba? with
      | some bgRgba => wcagAAMeets fgRgba bgRgba t.fontSizeSp t.isBold
      | none => false

/-- Active composition frame tracking background provenance, `LocalContentColor`,
    `LocalBackgroundColor`, ancestor opacity, and `Box` z-order sibling draw taint. -/
structure SoundSurfaceFrame where
  bg : BgProvenance := .unverifiedManualBackground "uninitialized"
  contentRole : M3ColorRole := .onSurface
  contentColor : UInt64 := 0
  localBgRole : Option M3ColorRole := none
  localBgColor : Option UInt64 := none
  ancestorOpaque : Bool := true
  boxHasDrawnSibling : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Stateful fail-closed theme/modifier/z-order tracker for `@Composable` JVM bytecode proofs. -/
structure SoundThemeTrack where
  scheme : M3ColorSchemeModel := default
  frames : List SoundSurfaceFrame := []
  emittedTexts : List SoundEmittedText := []
  deriving DecidableEq, Repr, Inhabited

/-- Root tracker initialized inside `ComposeLifeApp`'s top-level opaque `Surface()`. -/
def SoundThemeTrack.init (scheme : M3ColorSchemeModel) : SoundThemeTrack :=
  { scheme := scheme
    frames :=
      [ { bg := .m3OpaqueRole .surface scheme.surface
          contentRole := .onSurface
          contentColor := scheme.onSurface
          localBgRole := none
          localBgColor := none
          ancestorOpaque := true
          boxHasDrawnSibling := false } ]
    emittedTexts := [] }

/-- Current active frame (fails closed to `.unverifiedManualBackground` if stack is empty). -/
def SoundThemeTrack.currentFrame (tr : SoundThemeTrack) : SoundSurfaceFrame :=
  match tr.frames with
  | f :: _ => f
  | [] => { bg := .unverifiedManualBackground "missing root Surface" }

/-- Enter an opaque Material 3 `Surface` or `Card` (resets `boxHasDrawnSibling` because an opaque
    `alpha == 255` surface completely occludes underlying `Box` siblings). -/
def SoundThemeTrack.enterOpaqueSurface (tr : SoundThemeTrack) (bgRole : M3ColorRole)
    (overrideContentRole : Option M3ColorRole := none)
    (provideLocalBg : Bool := false) : SoundThemeTrack :=
  let cur := tr.currentFrame
  let cRole := match overrideContentRole with
    | some r => r
    | none => (m3ContentRoleFor bgRole).getD cur.contentRole
  let bgCol := tr.scheme.colorOfRole bgRole
  let isOpaque := (composeColorToRgba bgCol).a == 255
  let bgProv :=
    if isOpaque then
      .m3OpaqueRole bgRole bgCol
    else
      .unverifiedManualBackground "translucent Surface color"
  let frame : SoundSurfaceFrame :=
    { bg := bgProv
      contentRole := cRole
      contentColor := tr.scheme.colorOfRole cRole
      localBgRole := if provideLocalBg then some bgRole else cur.localBgRole
      localBgColor := if provideLocalBg then some bgCol else cur.localBgColor
      ancestorOpaque := cur.ancestorOpaque
      boxHasDrawnSibling := false }
  { tr with frames := frame :: tr.frames }

/-- Enter a Material 3 `Surface(color = surface, tonalElevation > 0.dp)` with verified tonal
    elevation alpha byte `alphaByte` (`0..39` covers `0.dp..12.dp+`). -/
def SoundThemeTrack.enterTonalSurface (tr : SoundThemeTrack) (alphaByte : Nat)
    (provideLocalBg : Bool := false) : SoundThemeTrack :=
  let cur := tr.currentFrame
  let bgProv :=
    if alphaByte ≤ 39 && (composeColorToRgba tr.scheme.surface).a == 255 then
      .m3TonalSurface tr.scheme.surface tr.scheme.surfaceTint alphaByte
    else
      .unverifiedManualBackground "tonal elevation alpha out of verified range"
  let frame : SoundSurfaceFrame :=
    { bg := bgProv
      contentRole := .onSurface
      contentColor := tr.scheme.onSurface
      localBgRole := if provideLocalBg then some .surface else cur.localBgRole
      localBgColor := if provideLocalBg then some tr.scheme.surface else cur.localBgColor
      ancestorOpaque := cur.ancestorOpaque
      boxHasDrawnSibling := false }
  { tr with frames := frame :: tr.frames }

/-- Enter `Surface(color = LocalBackgroundColor.current ?: MaterialTheme.colorScheme.surface)`. -/
def SoundThemeTrack.enterLocalBgSurface (tr : SoundThemeTrack) : SoundThemeTrack :=
  let bgRole := tr.currentFrame.localBgRole.getD .surface
  tr.enterOpaqueSurface bgRole

/-- Enter a `Modifier.background(color)` container: updates effective background (compositing
    over parent via `RGBA.blendSrcOver`) **without** updating `LocalContentColor`! -/
def SoundThemeTrack.enterModifierBackground (tr : SoundThemeTrack)
    (bgRole? : Option M3ColorRole) (bgColor : UInt64) : SoundThemeTrack :=
  let cur := tr.currentFrame
  let fgRgba := composeColorToRgba bgColor
  let nextBg :=
    if fgRgba.a == 255 then
      .manualBackground bgRole? fgRgba
    else
      match cur.bg.concreteRgba? with
      | some parentRgba => .manualBackground none (RGBA.blendSrcOver fgRgba parentRgba)
      | none => .unverifiedManualBackground "translucent Modifier.background over tainted parent"
  let frame : SoundSurfaceFrame :=
    { cur with
      bg := nextBg
      boxHasDrawnSibling := false }
  { tr with frames := frame :: tr.frames }

/-- Enter a `Modifier.drawBehind` / `drawWithContent` / `drawWithCache` scope:
    taints descendant background to `.unverifiedManualBackground`. -/
def SoundThemeTrack.enterDrawModifier (tr : SoundThemeTrack) (reason : String) : SoundThemeTrack :=
  let cur := tr.currentFrame
  { tr with frames := { cur with bg := .unverifiedManualBackground reason } :: tr.frames }

/-- Enter a `Modifier.alpha(a)` or `graphicsLayer { alpha = a }` scope:
    if `isOpaque = false` (`a ≠ 1f`), taints `ancestorOpaque := false`. -/
def SoundThemeTrack.enterAlphaModifier (tr : SoundThemeTrack) (isOpaque : Bool) : SoundThemeTrack :=
  let cur := tr.currentFrame
  { tr with frames := { cur with ancestorOpaque := cur.ancestorOpaque && isOpaque } :: tr.frames }

/-- Record a drawn sibling (`Canvas`, `Spacer.drawWithCache`, etc.) inside the current `Box`:
    subsequent bare sibling `Text` nodes without an intervening opaque `Surface` are tainted! -/
def SoundThemeTrack.recordBoxDrawnSibling (tr : SoundThemeTrack) : SoundThemeTrack :=
  match tr.frames with
  | f :: rest => { tr with frames := { f with boxHasDrawnSibling := true } :: rest }
  | [] => tr

/-- Exit the current scope frame. -/
def SoundThemeTrack.exitFrame (tr : SoundThemeTrack) : SoundThemeTrack :=
  match tr.frames with
  | _ :: rest => { tr with frames := rest }
  | [] => tr

/-- Record a `Text` emission, tainting `bg` if an unoccluded `Box` drawn sibling precedes it. -/
def SoundThemeTrack.recordText (tr : SoundThemeTrack) (label : String)
    (explicitFgRole : Option M3ColorRole := none)
    (explicitFgColor? : Option UInt64 := none)
    (enabled : Bool := true)
    (fontSizeSp : Nat := 14) (isBold : Bool := false) : SoundThemeTrack :=
  let cur := tr.currentFrame
  let effBg :=
    if cur.boxHasDrawnSibling then
      .unverifiedManualBackground "bare Text over drawn Box sibling without opaque Surface"
    else
      cur.bg
  let (fgRole, fgColor) :=
    match explicitFgColor? with
    | some c => (explicitFgRole, c)
    | none =>
      match explicitFgRole with
      | some r => (some r, tr.scheme.colorOfRole r)
      | none => (some cur.contentRole, cur.contentColor)
  let rec_ : SoundEmittedText :=
    { label := label
      bg := effBg
      fgRole := fgRole
      fgColor := fgColor
      enabled := enabled
      ancestorOpaque := cur.ancestorOpaque
      fontSizeSp := fontSizeSp
      isBold := isBold }
  { tr with emittedTexts := tr.emittedTexts ++ [rec_] }

def SoundThemeTrack.allTextsRoleSound (tr : SoundThemeTrack) : Bool :=
  tr.emittedTexts.all SoundEmittedText.roleSound

def SoundThemeTrack.allTextsWcagAA (tr : SoundThemeTrack) : Bool :=
  tr.emittedTexts.all SoundEmittedText.wcagAA

/-! ### Fail-Closed Soundness Theorems (Anti-Bypass Guarantees) -/

/-- **Counter-Bypass Theorem 1 (`Modifier.background` without `Surface`)**:
    Applying `Modifier.background(primary)` inside a `surface`/`onSurface` frame leaves
    `LocalContentColor = onSurface`, so emitting an enabled `Text` with default color
    **actively fails `allTextsRoleSound`** (`= false`)! -/
theorem modifierBackground_primary_without_surface_fails_roleSound
    (s : M3ColorSchemeModel) (hPrimOpaque : (composeColorToRgba s.primary).a = 255)
    (label : String) (fontSizeSp : Nat) (isBold : Bool) :
    let tr := ((SoundThemeTrack.init s).enterModifierBackground (some .primary) s.primary).recordText
      label none none true fontSizeSp isBold
    tr.allTextsRoleSound = false := by
  simp [SoundThemeTrack.init, SoundThemeTrack.enterModifierBackground, SoundThemeTrack.currentFrame,
    SoundThemeTrack.recordText, SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound,
    BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole, hPrimOpaque]

/-- **Counter-Bypass Theorem 2 (`Modifier.drawBehind` / `drawWithContent` taint)**:
    Any enabled `Text` inside a `drawBehind` / `drawWithContent` / `drawWithCache` modifier
    **actively fails BOTH `allTextsRoleSound` and `allTextsWcagAA`** (`= false`). -/
theorem drawModifier_taints_descendant_text
    (tr : SoundThemeTrack) (reason label : String)
    (explicitFgRole : Option M3ColorRole) (explicitFgColor? : Option UInt64)
    (fontSizeSp : Nat) (isBold : Bool) :
    let tr' := (tr.enterDrawModifier reason).recordText
      label explicitFgRole explicitFgColor? true fontSizeSp isBold
    tr'.allTextsRoleSound = false ∧ tr'.allTextsWcagAA = false := by
  have hCur : (tr.enterDrawModifier reason).currentFrame =
      { tr.currentFrame with bg := .unverifiedManualBackground reason } := rfl
  constructor
  · simp only [SoundThemeTrack.recordText, SoundThemeTrack.allTextsRoleSound,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, hCur]
    cases tr.currentFrame.boxHasDrawnSibling <;>
      simp [SoundEmittedText.roleSound, BgProvenance.role?]
  · simp only [SoundThemeTrack.recordText, SoundThemeTrack.allTextsWcagAA,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, hCur]
    cases tr.currentFrame.boxHasDrawnSibling <;>
      simp [SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]

/-- **Counter-Bypass Theorem 3 (`Modifier.alpha(a ≠ 1f)` / `graphicsLayer { alpha ≠ 1f }`)**:
    Any enabled `Text` inside a non-opaque alpha modifier **actively fails BOTH
    `allTextsRoleSound` and `allTextsWcagAA`** (`= false`). -/
theorem nonOpaqueAlpha_taints_descendant_text
    (tr : SoundThemeTrack) (label : String)
    (explicitFgRole : Option M3ColorRole) (explicitFgColor? : Option UInt64)
    (fontSizeSp : Nat) (isBold : Bool) :
    let tr' := (tr.enterAlphaModifier false).recordText
      label explicitFgRole explicitFgColor? true fontSizeSp isBold
    tr'.allTextsRoleSound = false ∧ tr'.allTextsWcagAA = false := by
  constructor
  · simp [SoundThemeTrack.enterAlphaModifier, SoundThemeTrack.recordText,
      SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
      SoundEmittedText.roleSound]
  · simp [SoundThemeTrack.enterAlphaModifier, SoundThemeTrack.recordText,
      SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsWcagAA,
      SoundEmittedText.wcagAA]

/-- **Counter-Bypass Theorem 4 (`Box` drawn sibling taint vs opaque `Surface` occlusion)**:
    After a drawn sibling (`Canvas`) is recorded inside a `Box`, a bare `Text` sibling
    **actively fails BOTH `allTextsRoleSound` and `allTextsWcagAA`**, whereas entering an
    opaque `Surface` (`alpha == 255`, such as `CellUniverseActionCard`/`CellUniverseInfoCard`
    over `CellWindow`) resets the sibling taint and restores `roleSound = true`! -/
theorem boxSiblingCanvas_taints_bare_text
    (s : M3ColorSchemeModel) (label : String) (fontSizeSp : Nat) (isBold : Bool) :
    let tr := ((SoundThemeTrack.init s).recordBoxDrawnSibling).recordText
      label none none true fontSizeSp isBold
    tr.allTextsRoleSound = false ∧ tr.allTextsWcagAA = false := by
  constructor
  · simp [SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling, SoundThemeTrack.recordText,
      SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
      SoundEmittedText.roleSound, BgProvenance.role?]
  · simp [SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling, SoundThemeTrack.recordText,
      SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsWcagAA,
      SoundEmittedText.wcagAA, BgProvenance.concreteRgba?]

/-- Entering an opaque `Surface(bgRole)` over a `Box` with a drawn sibling restores
    role-pairing soundness for default-colored `Text` (for ANY `M3ColorSchemeModel`,
    including Android Material You dynamic color). -/
theorem boxSiblingCanvas_occluded_by_opaque_surface_roleSound
    (s : M3ColorSchemeModel) (bgRole cRole : M3ColorRole)
    (hContent : m3ContentRoleFor bgRole = some cRole)
    (hBgOpaque : (composeColorToRgba (s.colorOfRole bgRole)).a = 255)
    (label : String) (fontSizeSp : Nat) (isBold : Bool) :
    let tr := (((SoundThemeTrack.init s).recordBoxDrawnSibling).enterOpaqueSurface bgRole).recordText
      label none none true fontSizeSp isBold
    tr.allTextsRoleSound = true := by
  simp [SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling,
    SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText,
    SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
    SoundEmittedText.roleSound, BgProvenance.role?, hContent, hBgOpaque,
    m3ContentRoleFor_compatible bgRole cRole hContent]

end ComposeJvm.M3Theme
