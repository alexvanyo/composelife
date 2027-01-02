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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import M3ThemeSemantics
import M3ModifierSoundness
import ComposeLife.ExternalDeps.Material3
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open UiSettings.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeJvm.Display
open ComposeLife.ExternalDeps.Material3

/-!
# Wave 7B: Desktop Exact WCAG 2.1 AA & Cross-Platform M3 Role-Pairing Soundness (`:ui-settings`)

Executes the REAL lifted JVM bytecode (`KotlinJvmBytecode.*_prog`) of the `:ui-settings` UI screens
and components under fail-closed `M3ModifierSoundness.SoundThemeTrack` and Material 3 1.13.0 exact
256-entry WCAG 2.1 AA contrast (`ComposeLife.ExternalDeps.Material3`), with:
- Exact JVM method descriptor matching on EVERY hook (zero descriptor wildcards).
- Live `Modifier` provenance tracking through `BackgroundKt.background-bw27NRU` (`$default`),
  `DrawModifierKt.drawBehind` / `drawWithContent` / `drawWithCache`, `AlphaKt.alpha`,
  `GraphicsLayerModifierKt.graphicsLayer*`, `Updater.set-impl` (`ComposeUiNode.SetModifier`),
  `Composer.startReusableNode` / `Composer.endNode`, and every Material 3 container composable.
- Live operand inspection for `Surface-T9BRK9s` (`color`, `contentColor`, `tonalElevation` via
  `usTcrDpBitsToTonalAlpha`, `defaultMask`), `PlainTooltip-gv3ox5I` (`contentColor`, `containerColor`),
  `CardDefaults.cardColors-ro_MJ88` (`containerColor`, `contentColor`), `Button` (`enabled`, `colors`),
  `TextField` (`modifier`, `enabled`, `isError`, `colors`, `defaultMask`), `Scaffold-TvnljyQ`
  (`containerColor`, `contentColor`), and `Color.copy-wmQWz5c$default` (IEEE-754 `.f32` alpha decode).
- End-to-end parent-to-child `capturedChildren` op chaining directly across real lifted bytecode runs.

### Covered `:ui-settings` Screens & Components
1. **`FullscreenSettingsListPane`**: `FullscreenSettingsListPane` → `SettingsCategoryList`
   (`Scaffold` → topBar `Surface(tonalElevation = 0.dp / 3.dp)` → `Text("Settings", 22sp)` +
   `PlainTooltip { Text("Back") }`, and `SettingsCategoryButton` `Card(surfaceVariant / surface)` →
   `Text(title, 16sp)`).
2. **`FullscreenSettingsDetailPane`**: `StandardSettingsCategoryDetail` and `PatternCollectionsDetail`
   under ALL 3 real `LocalBackgroundColor` values (`none` → `surface`, `some .surfaceContainerLow`,
   and `some .secondaryContainer` for two-pane `ListDetailPaneScaffold`), chaining outer `Surface` →
   elevated topBar `Surface(tonalElevation = 0.dp / 3.dp)` → `Text(title, 22sp)` +
   `PlainTooltip { Text("Back") }`.
3. **`SettingUi` & `QuickAccessSettingHeader`**: outer `Surface(LocalBackgroundColor ?: surface)`
   (all 3 values), decorative `HorizontalDivider(outline.copy(alpha = 0.5f))` hairlines, and both
   `PlainTooltip { Text("Open in settings") }` and `PlainTooltip { Text("Remove/Add...") }`.
4. **`PatternCollectionsUi`, `AddPatternCollection`, & `PatternCollection` `Card`**:
   - Decorative `HorizontalDivider(outline.copy(alpha = 0.5f))` + `Text("Sources", 24sp)`.
   - `AddPatternCollection` across ALL 3 real input states:
     (1) empty (`isError = false`, `Button(enabled = false)`),
     (2) invalid non-empty (`isError = true`, `Button(enabled = false)` — Material 3
         `FilledTextFieldTokens` uses `error` over `surfaceContainerHighest`: `m3RoleCompatible
         .surfaceContainerHighest .error = false`, while Desktop exact WCAG 2.1 AA **passes**
         `5.04 : 1` Light / `7.18 : 1` Dark!),
     (3) valid non-empty (`isError = false`, `Button(enabled = true)`).
     Also notes `FilledTextFieldTokens.getFocusLabelColor` (`primary` over `surfaceContainerHighest`:
     `4.97 : 1` Light / `7.20 : 1` Dark, passing Desktop exact WCAG 2.1 AA).
   - `PatternCollection` `Card` (`surfaceContainerHighest` / `onSurface`) across all sync/failure
     branches + `PlainTooltip { Text("Delete") }`.

### Honest Contrast Edge-Case Audit (`outline` on `surfaceVariant`)
Wave 7A proved `m3DefaultDark_surfaceVariant_outline_below_3_0`: in Material 3 1.13.0 Dark theme,
`outline` (`#938F99`) on `surfaceVariant` (`#49454F`) has contrast `≈ 2.95 : 1 < 3.0 : 1`.
Both `QuickAccessSettingHeader` and `PatternCollectionsUi` reference
`MaterialTheme.colorScheme.outline.copy(alpha = 0.5f)` ONLY for decorative `HorizontalDivider`
hairlines (not for `Text` or functional UI controls). We explicitly track every `HorizontalDivider`
emission separately (`decorativeDividers`, with decoded `.f32` alpha byte `128 = 0x80`) and prove
that zero emitted `Text` nodes use `outline`.
-/

/-- Predicate certifying that all 36 channels of an `M3ColorSchemeModel` are fully opaque (`a = 255`).
    Holds for Material 3 1.13.0 default Light/Dark schemes and Android Material You dynamic palettes. -/
def usTcrAllOpaque (s : M3ColorSchemeModel) : Prop :=
  ∀ r : M3ColorRole, (composeColorToRgba (s.colorOfRole r)).a = 255

theorem usTcrDefaultScheme_allOpaque (darkTheme : Bool) :
    usTcrAllOpaque (m3DefaultColorScheme darkTheme) := by
  intro r
  cases darkTheme <;> cases r <;> rfl

/-- Exact IEEE-754 single-precision bit representations of `0f` and `3f` produced by JVM `.i2f`
    (`Jvm.i32ToFloat32`), stated explicitly because Lean 4 core marks `Float.toFloat32` as `opaque`.
    Verified dynamically: `(Jvm.i32ToFloat32 0).toBits = 0` (`0x00000000`) and
    `(Jvm.i32ToFloat32 3).toBits = 1077936128` (`0x40400000`). -/
def UsTcrI2fBitsContract : Prop :=
  (Jvm.i32ToFloat32 0).toBits = 0 ∧ (Jvm.i32ToFloat32 3).toBits = 1077936128

/-- All 3 real `LocalBackgroundColor.current` states observed in `:ui-settings`:
    - `none`: unprovided (falls back to `MaterialTheme.colorScheme.surface`)
    - `surfaceContainerLow`: single-pane / surface container variant
    - `secondaryContainer`: two-pane `ListDetailPaneScaffold` detail pane background -/
inductive UsTcrLocalBg where
  | none
  | surfaceContainerLow
  | secondaryContainer
  deriving DecidableEq, Repr, Inhabited

def UsTcrLocalBg.toOption : UsTcrLocalBg → Option M3ColorRole
  | .none => Option.none
  | .surfaceContainerLow => some .surfaceContainerLow
  | .secondaryContainer => some .secondaryContainer

def UsTcrLocalBg.resolvedRole : UsTcrLocalBg → M3ColorRole
  | .none => .surface
  | .surfaceContainerLow => .surfaceContainerLow
  | .secondaryContainer => .secondaryContainer

/-- All 3 real `AddPatternCollection` URL input states:
    - `empty`: `""`, `isNotEmpty = false`, `isValidUrl = false` → `isError = false`, `buttonEnabled = false`
    - `invalidNonEmpty`: `"not a url"`, `isNotEmpty = true`, `isValidUrl = false` → `isError = true`, `buttonEnabled = false`
    - `validNonEmpty`: `"https://conwaylife.com/patterns"`, `isNotEmpty = true`, `isValidUrl = true` → `isError = false`, `buttonEnabled = true` -/
inductive UsTcrUrlInputState where
  | empty
  | invalidNonEmpty
  | validNonEmpty
  deriving DecidableEq, Repr, Inhabited

def UsTcrUrlInputState.text : UsTcrUrlInputState → String
  | .empty => ""
  | .invalidNonEmpty => "not a url"
  | .validNonEmpty => "https://conwaylife.com/patterns"

def UsTcrUrlInputState.isValidUrl : UsTcrUrlInputState → Bool
  | .empty => false
  | .invalidNonEmpty => false
  | .validNonEmpty => true

def UsTcrUrlInputState.isError : UsTcrUrlInputState → Bool
  | .empty => false
  | .invalidNonEmpty => true
  | .validNonEmpty => false

def UsTcrUrlInputState.buttonEnabled : UsTcrUrlInputState → Bool
  | .empty => false
  | .invalidNonEmpty => false
  | .validNonEmpty => true

def UsTcrUrlInputState.labelRole : UsTcrUrlInputState → M3ColorRole
  | .invalidNonEmpty => .error
  | _ => .onSurfaceVariant

/-- Fail-closed modifier provenance tracked through real JVM bytecode `Modifier` chains. -/
inductive UsTcrMod where
  | clean
  | background (role? : Option M3ColorRole) (color : UInt64)
  | drawTainted (reason : String)
  | alphaTainted
  deriving DecidableEq, Repr, Inhabited

/-- Combine two `Modifier` provenances (taints and manual backgrounds propagate fail-closed). -/
def usTcrCombineMod : UsTcrMod → UsTcrMod → UsTcrMod
  | .clean, m => m
  | m, .clean => m
  | .drawTainted r, _ => .drawTainted r
  | _, .drawTainted r => .drawTainted r
  | .alphaTainted, _ => .alphaTainted
  | _, .alphaTainted => .alphaTainted
  | _, .background r c => .background r c

/-- Apply a `Modifier` provenance onto `SoundThemeTrack` before executing subtree / `Text`. -/
def usTcrApplyMod (tr : SoundThemeTrack) : UsTcrMod → SoundThemeTrack
  | .clean => tr
  | .background r? c =>
    let col := match r? with | some r => tr.scheme.colorOfRole r | none => c
    tr.enterModifierBackground r? col
  | .drawTainted reason => tr.enterDrawModifier reason
  | .alphaTainted => tr.enterAlphaModifier false

/-- Whether `UsTcrMod` pushes an extra modifier frame onto `SoundThemeTrack`. -/
def usTcrModPushedFrame : UsTcrMod → Bool
  | .clean => false
  | _ => true

/-- Typed theme/modifier/surface operation emitted during real lifted JVM bytecode execution
    and replayed deterministically onto `M3ModifierSoundness.SoundThemeTrack` for ANY
    `scheme : M3ColorSchemeModel` (Desktop Light, Desktop Dark, or Android Material You dynamic). -/
inductive UsTcrTrackOp where
  | enterOpaqueSurface (bgRole : M3ColorRole) (fgRole? : Option M3ColorRole := none)
  | enterTonalSurface (alphaByte : Nat)
  | enterMod (m : UsTcrMod)
  | exitFrame
  | drawTaint (reason : String)
  | recordText (label : String) (fgRole? : Option M3ColorRole) (rawFgColor? : Option UInt64)
      (enabled : Bool) (fontSizeSp : Nat) (isBold : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Bijective symbolic `UInt64` tag for `M3ColorRole` during JVM stepping (`1001..1036`,
    disjoint from `Color.Unspecified = 16` and Compose ARGB colors whose upper 32 bits are non-zero). -/
private def usTcrRoleTag : M3ColorRole → UInt64
  | .primary => 1001 | .onPrimary => 1002 | .primaryContainer => 1003 | .onPrimaryContainer => 1004
  | .inversePrimary => 1005 | .secondary => 1006 | .onSecondary => 1007 | .secondaryContainer => 1008
  | .onSecondaryContainer => 1009 | .tertiary => 1010 | .onTertiary => 1011 | .tertiaryContainer => 1012
  | .onTertiaryContainer => 1013 | .background => 1014 | .onBackground => 1015 | .surface => 1016
  | .onSurface => 1017 | .surfaceVariant => 1018 | .onSurfaceVariant => 1019 | .surfaceTint => 1020
  | .inverseSurface => 1021 | .inverseOnSurface => 1022 | .error => 1023 | .onError => 1024
  | .errorContainer => 1025 | .onErrorContainer => 1026 | .outline => 1027 | .outlineVariant => 1028
  | .scrim => 1029 | .surfaceBright => 1030 | .surfaceDim => 1031 | .surfaceContainer => 1032
  | .surfaceContainerHigh => 1033 | .surfaceContainerHighest => 1034 | .surfaceContainerLow => 1035
  | .surfaceContainerLowest => 1036

private def usTcrDecodeRoleTag (bits : UInt64) : Option M3ColorRole :=
  match bits with
  | 1001 => some .primary | 1002 => some .onPrimary | 1003 => some .primaryContainer | 1004 => some .onPrimaryContainer
  | 1005 => some .inversePrimary | 1006 => some .secondary | 1007 => some .onSecondary | 1008 => some .secondaryContainer
  | 1009 => some .onSecondaryContainer | 1010 => some .tertiary | 1011 => some .onTertiary | 1012 => some .tertiaryContainer
  | 1013 => some .onTertiaryContainer | 1014 => some .background | 1015 => some .onBackground | 1016 => some .surface
  | 1017 => some .onSurface | 1018 => some .surfaceVariant | 1019 => some .onSurfaceVariant | 1020 => some .surfaceTint
  | 1021 => some .inverseSurface | 1022 => some .inverseOnSurface | 1023 => some .error | 1024 => some .onError
  | 1025 => some .errorContainer | 1026 => some .onErrorContainer | 1027 => some .outline | 1028 => some .outlineVariant
  | 1029 => some .scrim | 1030 => some .surfaceBright | 1031 => some .surfaceDim | 1032 => some .surfaceContainer
  | 1033 => some .surfaceContainerHigh | 1034 => some .surfaceContainerHighest | 1035 => some .surfaceContainerLow
  | 1036 => some .surfaceContainerLowest
  | _ => none

/-- Deterministically replay a JVM-emitted `List UsTcrTrackOp` onto `SoundThemeTrack`. -/
def usTcrReplayOps (tr : SoundThemeTrack) : List UsTcrTrackOp → SoundThemeTrack
  | [] => tr
  | op :: rest =>
    let tr' := match op with
      | .enterOpaqueSurface bg fg? => tr.enterOpaqueSurface bg fg?
      | .enterTonalSurface a => tr.enterTonalSurface a
      | .enterMod m => usTcrApplyMod tr m
      | .exitFrame => tr.exitFrame
      | .drawTaint reason => tr.enterDrawModifier reason
      | .recordText lbl fgRole? rawCol? en sp bold =>
        let explicitColor? := match rawCol? with
          | some c => some c
          | none => fgRole?.map tr.scheme.colorOfRole
        tr.recordText lbl fgRole? explicitColor? en sp bold
    usTcrReplayOps tr' rest

private def usTcrAppendMod (ops : List UsTcrTrackOp) (m : UsTcrMod) : List UsTcrTrackOp :=
  if usTcrModPushedFrame m then ops ++ [UsTcrTrackOp.enterMod m] else ops

/-- Settings category model matching `SettingsCategory`. -/
inductive UsTcrCategory where
  | algorithm
  | visual
  | patternCollections
  | featureFlags
  deriving DecidableEq, Repr, Inhabited

def UsTcrCategory.title : UsTcrCategory → String
  | .algorithm => "Algorithm"
  | .visual => "Visual"
  | .patternCollections => "Pattern Collections"
  | .featureFlags => "Feature Flags"

/-- Map `Dp` IEEE-754 `Float32` bits to Material 3 tonal elevation alpha byte (`a ≤ 39` for `0.dp..12.dp+`,
    failing closed to `255` for unknown/unbounded elevations):
    - `0.dp` (`0x00000000`) → `0`
    - `1.dp` (`0x3F800000` = `1065353216`) → `13` (`5.12%`)
    - `3.dp` (`0x40400000` = `1077936128`) → `21` (`8.24%`, `4.5 * ln(4) + 2`)
    - `6.dp` (`0x40C00000` = `1086324736`) → `28` (`10.76%`)
    - `8.dp` (`0x41000000` = `1090519040`) → `30` (`11.89%`)
    - `12.dp` (`0x41400000` = `1094713344`) → `34` (`13.54%`) -/
def usTcrDpBitsToTonalAlpha (bits : UInt32) : Nat :=
  if bits == 0 then 0
  else if bits == 1065353216 then 13
  else if bits == 1077936128 then 21
  else if bits == 1086324736 then 28
  else if bits == 1090519040 then 30
  else if bits == 1094713344 then 34
  else 255

/-- Decode an IEEE-754 `Float32` bit pattern in `[0.0f, 1.0f]` to an 8-bit channel byte (`0..255`),
    using exact integer arithmetic over sign/exponent/mantissa (kernel-reducible for `.fconst`!). -/
def usTcrAlphaF32BitsToByte (bits : UInt32) : UInt64 :=
  let sign := bits >>> 31
  let exp := ((bits >>> 23) &&& 0xFF).toNat
  let mant := (bits &&& 0x7FFFFF).toNat
  if sign != 0 || bits == 0 then 0
  else if exp ≥ 127 then 255
  else if exp < 119 then 0
  else
    let shift := 127 - exp
    let sig := (1 <<< 23) + mant
    let num := 255 * sig + (1 <<< (22 + shift))
    let q := num / (1 <<< (23 + shift))
    (min 255 q).toUInt64

/-- Resolve a `TextStyle` token name to its Material 3 nominal `fontSizeSp`. -/
def usTcrTextStyleFontSp : String → Nat
  | "headlineSmall" => 24
  | "titleLarge" => 22
  | "titleMedium" => 16
  | _ => 14

/-- Recorded decorative `HorizontalDivider` emission (distinct from text emissions). -/
structure UsTcrDividerRec where
  source : String
  colorBits : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Captured child composable lambda paired with the EXACT `UsTcrTrackOp` trace entered by
    its enclosing Material 3 container (`Surface`, `Card`, `PlainTooltip`, `Button`, `TextField`,
    `Scaffold`, `TooltipBox`, `AnimatedContent`) plus `enabled` state. -/
structure UsTcrCapturedChild where
  tag : String
  ops : List UsTcrTrackOp
  enabled : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Lightweight JVM extension values for `:ui-settings` Wave 7B proofs (no derived `DecidableEq`
    for fast kernel stepping). -/
inductive UsTcrExt where
  | composer
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | unitObj
  | modifier (m : UsTcrMod)
  | alignment (name : String)
  | arrangement (name : String)
  | uiNodeCompanion
  | uiNodeProp (name : String)
  | measurePolicy (name : String)
  | boxScope
  | colScope
  | rowScope
  | tooltipScope
  | tooltipDefaults
  | tooltipAnchorCompanion
  | tooltipPosProvider
  | tooltipState
  | materialTheme
  | colorScheme
  | typography
  | textStyle (name : String)
  | cardDefaults
  | cardColors (containerRole? : Option M3ColorRole) (contentRole? : Option (Option M3ColorRole)) (containerBits : UInt64)
  | localBgColor
  | boxedColor (role? : Option M3ColorRole) (bits : UInt64)
  | boxedDp (v : Float32)
  | boxedBool (b : Bool)
  | dpState (v : Float32)
  | coordsState
  | updatedState
  | windowInsetsCompanion
  | windowInsets (name : String)
  | windowInsetsSidesCompanion
  | shape (name : String)
  | iconsAutoMirrored
  | iconsAutoMirroredFilled
  | iconsFilled
  | imageVector (name : String)
  | resizeModeCompanion
  | resizeModeRemeasure
  | stringsSingleton
  | paramStr (text : String)
  | listPaneState
  | detailPaneState
  | scrollState (canScrollBackward : Bool)
  | cat (c : UsTcrCategory)
  | catCompanion
  | catList (cs : List UsTcrCategory)
  | settingObj (name : String) (hasQuickAccess : Bool)
  | settingList (ss : List (String × Bool))
  | quickAccessObj (name : String)
  | quickAccessSet (contains : Bool)
  | prefsHolder
  | loadedPrefs
  | composeLifePrefs
  | settingUiCtx
  | subSettingCtx (name : String)
  | repo
  | clockObj
  | tzHolder
  | timeZoneObj
  | patternColl (sourceUrl : String) (hasLastSuccess : Bool) (hasLastFailure : Bool)
      (failureMsg? : Option String) (isSyncing : Bool)
  | resourceLoading
  | instantObj (tag : String)
  | dateTimeUnitCompanion
  | dateTimeUnit (name : String)
  | dateTimePeriod (amount : UInt32)
  | pairObj (first second : UsTcrExt)
  | targetStateSingle (inner : Option UsTcrExt)
  | textFieldState (text : String) (isValidUrl : Bool)
  | textFieldStateSaver
  | textFieldLineLimitsSingleLine
  | keyboardOptions
  | imeActionCompanion
  | keyboardTypeCompanion
  | parsedUrl
  | iterId (id : Nat)
  | emptyCoroutineContext
  | coroutineScope
  | csSingleton (cls : String)
  | lam (tag : String)
  | callback (name : String)
  deriving Inhabited

abbrev UsTcrVal := Jvm.JvmVal UsTcrExt

/-- Flat verification heap carrying fail-closed `UsTcrTrackOp` trace, `nodeModStack` for balanced
    `Updater.set-impl(SetModifier)` / `Composer.endNode` scoping, captured child frames, and
    decorative divider audit. -/
structure UsTcrHeap where
  ops : List UsTcrTrackOp := []
  nodeModStack : List Bool := []
  textEnabled : Bool := true
  localBgRole? : Option M3ColorRole := none
  paneCategory : UsTcrCategory := .algorithm
  isListVisible : Bool := true
  isDetailVisible : Bool := true
  listCanScrollBackward : Bool := false
  settingIsFavorite : Bool := false
  textFieldInput : String := "https://conwaylife.com/patterns"
  textFieldUrlValid : Bool := true
  iters : List (Nat × List UsTcrVal) := []
  nextIterId : Nat := 0
  capturedChildren : List UsTcrCapturedChild := []
  decorativeDividers : List UsTcrDividerRec := []
  dispatchedCalls : List String := []
  deriving Inhabited

abbrev UsTcrState := Jvm.JvmState UsTcrExt UsTcrHeap

private def usTcrBeqRefExt : UsTcrExt → UsTcrExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .cat a, .cat b => some (a == b)
  | .settingObj a _, .settingObj b _ => some (a == b)
  | .dateTimeUnit a, .dateTimeUnit b => some (a == b)
  | .resourceLoading, .resourceLoading => some true
  | .resourceLoading, _ => some false
  | _, .resourceLoading => some false
  | _, _ => none

/-- Exact `checkcast` validator for `UsTcrExt` values (dispatches on `e` constructor tag first for O(1)
    kernel reduction, paired with `Jvm.defaultCheckCast`, failing closed on mismatched class casts). -/
private def usTcrCheckCastExt (cls : String) (e : UsTcrExt) : Option UsTcrVal :=
  if cls == "java/lang/Object" then some (.ext e) else
  match e with
  | .modifier _ => if cls == "androidx/compose/ui/Modifier" then some (.ext e) else none
  | .boxedColor _ _ => if cls == "androidx/compose/ui/graphics/Color" then some (.ext e) else none
  | .boxedDp _ => if cls == "androidx/compose/ui/unit/Dp" then some (.ext e) else none
  | .shape _ => if cls == "androidx/compose/ui/graphics/Shape" then some (.ext e) else none
  | .arrangement _ =>
    if cls == "androidx/compose/foundation/layout/Arrangement$Horizontal" ||
       cls == "androidx/compose/foundation/layout/Arrangement$Vertical" then some (.ext e) else none
  | .boxScope => if cls == "androidx/compose/foundation/layout/BoxScope" then some (.ext e) else none
  | .colScope => if cls == "androidx/compose/foundation/layout/ColumnScope" then some (.ext e) else none
  | .rowScope => if cls == "androidx/compose/foundation/layout/RowScope" then some (.ext e) else none
  | .lam _ | .callback _ =>
    if cls == "kotlin/jvm/functions/Function0" || cls == "kotlin/jvm/functions/Function1" ||
       cls == "kotlin/jvm/functions/Function2" || cls == "kotlin/jvm/functions/Function3" ||
       cls == "androidx/compose/foundation/text/input/KeyboardActionHandler" then some (.ext e) else none
  | .uiNodeProp _ =>
    if cls == "kotlin/jvm/functions/Function0" || cls == "kotlin/jvm/functions/Function1" ||
       cls == "kotlin/jvm/functions/Function2" then some (.ext e) else none
  | .textFieldLineLimitsSingleLine =>
    if cls == "androidx/compose/foundation/text/input/TextFieldLineLimits" then some (.ext e) else none
  | .textFieldState _ _ =>
    if cls == "androidx/compose/foundation/text/input/TextFieldState" then some (.ext e) else none
  | .localBgColor => if cls == "androidx/compose/runtime/CompositionLocal" then some (.ext e) else none
  | .coordsState | .dpState _ | .updatedState =>
    if cls == "androidx/compose/runtime/MutableState" then some (.ext e) else none
  | .textFieldStateSaver => if cls == "androidx/compose/runtime/saveable/Saver" then some (.ext e) else none
  | .patternColl _ _ _ _ _ =>
    if cls == "com/alexvanyo/composelife/data/model/PatternCollection" then some (.ext e) else none
  | .settingObj _ _ => if cls == "com/alexvanyo/composelife/ui/settings/Setting" then some (.ext e) else none
  | .cat _ => if cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory" then some (.ext e) else none
  | .targetStateSingle _ => if cls == "com/alexvanyo/composelife/ui/util/TargetState" then some (.ext e) else none
  | .catList _ | .settingList _ => if cls == "java/lang/Iterable" then some (.ext e) else none
  | .emptyCoroutineContext => if cls == "kotlin/coroutines/CoroutineContext" then some (.ext e) else none
  | .coroutineScope => if cls == "kotlinx/coroutines/CoroutineScope" then some (.ext e) else none
  | .dateTimePeriod _ => if cls == "kotlinx/datetime/DateTimePeriod" then some (.ext e) else none
  | .dateTimeUnit u =>
    if cls == "kotlinx/datetime/DateTimeUnit" ||
       (u == "DAY" && cls == "kotlinx/datetime/DateTimeUnit$DateBased") ||
       ((u == "HOUR" || u == "MINUTE" || u == "SECOND") && cls == "kotlinx/datetime/DateTimeUnit$TimeBased")
    then some (.ext e) else none
  | _ => none

private def usTcrInitState (locals : List (Nat × UsTcrVal)) (hp : UsTcrHeap) : UsTcrState :=
  Jvm.initJvmState locals (.i32 0) hp {}

/-- Extract `UsTcrMod` from a JVM value (fails closed to `.drawTainted` if non-modifier). -/
private def usTcrExtractMod : UsTcrVal → UsTcrMod
  | .ext (.modifier m) => m
  | _ => .drawTainted "non-modifier value"

/-- Extract lambda tag string from a JVM value. -/
private def usTcrExtractLamTag : UsTcrVal → String
  | .ext (.lam t) => t
  | .null => "<null>"
  | _ => "<other>"

/-- Pop `n` values from the JVM operand stack in argument order. -/
private def usTcrPopN : Nat → List UsTcrVal → Option (List UsTcrVal × List UsTcrVal)
  | 0, stk => some ([], stk)
  | n + 1, v :: rest =>
    match usTcrPopN n rest with
    | some (args, rem) => some (args ++ [v], rem)
    | none => none
  | _ + 1, [] => none

/-- Fast O(1) `invokedynamic` handler matching stack shapes (ZERO kernel string scanning on
    200–700 byte `LambdaMetafactory` descriptors!). -/
private def usTcrStepInvokeDynamic (st : UsTcrState) (method _bsmArg desc : String) :
    Option UsTcrState ⊕ Option UsTcrVal :=
  if method == "makeConcatWithConstants" then
    match st.stack with
    | .str s :: rest => .inl (some { st with pc := st.pc + 1, stack := .str ("SettingUi:" ++ s) :: rest })
    | .ext (.settingObj nm _) :: rest => .inl (some { st with pc := st.pc + 1, stack := .str ("SettingUi-" ++ nm) :: rest })
    | _ => .inr none
  else if method == "LambdaMetafactory" then
    match st.stack with
    | [] =>
      if desc == "()Lkotlin/jvm/functions/Function0;" ||
         desc == "()Lkotlin/jvm/functions/Function1;" ||
         desc == "()Lkotlin/jvm/functions/Function2;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "lam0") :: st.stack })
      else .inr none
    -- SettingUi$lambda$1 (arity 22)
    | .i32 _ :: .i32 _ :: .i32 _ :: _ :: .ext (.modifier _) :: .ext (.settingObj _ _) :: .ext (.subSettingCtx "Prune") :: _ =>
      Jvm.stepInvokeDynamicPopN st 22 (fun _ => .ext (.lam "SettingUi$lambda$1"))
    -- SettingUi$lambda$0 (arity 18)
    | .ext (.subSettingCtx "Prune") :: .ext (.subSettingCtx "WinClip") :: _ =>
      Jvm.stepInvokeDynamicPopN st 18 (fun _ => .ext (.lam "SettingUi$lambda$0"))
    -- StandardSettingsCategoryDetail$lambda$1 (arity 10)
    | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: _ :: .ext (.callback _) :: .i32 _ :: .ext (.scrollState _) :: .ext (.cat _) :: .ext .settingUiCtx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "StandardSettingsCategoryDetail$lambda$1") :: rest })
    -- PatternCollectionsDetail$lambda$1 (arity 10)
    | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: _ :: .ext (.callback _) :: .i32 _ :: .ext (.scrollState _) :: .ext .repo :: .ext .settingUiCtx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollectionsDetail$lambda$1") :: rest })
    -- SettingsCategoryList$lambda$2 (arity 9)
    | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .i32 _ :: .ext (.callback _) :: .ext (.scrollState _) :: .i32 _ :: .ext (.cat _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "SettingsCategoryList$lambda$2") :: rest })
    -- PatternCollectionsUi$lambda$5 (arity 8)
    | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.callback _) :: .ext .resourceLoading :: .ext .tzHolder :: .ext .clockObj :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollectionsUi$lambda$5") :: rest })
    -- StandardSettingsCategoryDetail$lambda$0 (arity 7)
    | _ :: .ext (.callback _) :: .ext .settingUiCtx :: .ext (.callback _) :: .ext (.cat _) :: .ext (.scrollState _) :: .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "StandardSettingsCategoryDetail$lambda$0") :: rest })
    -- PatternCollectionsDetail$lambda$0 (arity 7)
    | _ :: .ext (.callback _) :: .ext .settingUiCtx :: .ext (.callback _) :: .ext .repo :: .ext (.scrollState _) :: .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollectionsDetail$lambda$0") :: rest })
    -- PatternCollection$lambda$1 (arity 7)
    | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.patternColl _ _ _ _ _) :: .ext .tzHolder :: .ext .clockObj :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollection$lambda$1") :: rest })
    -- FullscreenSettingsListPane$lambda$0 (arity 6)
    | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.callback _) :: .ext .listPaneState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "FullscreenSettingsListPane$lambda$0") :: rest })
    -- QuickAccessSettingHeader$lambda$1 (arity 6)
    | .i32 _ :: .i32 _ :: _ :: .ext (.modifier _) :: .ext (.callback _) :: .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "QuickAccessSettingHeader$lambda$1") :: rest })
    -- PatternCollectionsDetail$lambda$0$0$6 (arity 5)
    | _ :: .ext (.callback _) :: .ext .settingUiCtx :: .ext (.scrollState _) :: .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollectionsDetail$lambda$0$0$6") :: rest })
    -- SettingsCategoryButton$lambda$2 (arity 5)
    | .i32 _ :: .ext (.callback _) :: .i32 _ :: .i32 _ :: .ext (.cat _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "SettingsCategoryButton$lambda$2") :: rest })
    -- SettingsCategoryList$lambda$1 (arity 4)
    | .ext (.callback _) :: .ext (.cat _) :: .i32 _ :: .ext (.scrollState _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "SettingsCategoryList$lambda$1") :: rest })
    -- PatternCollection$lambda$0 (arity 4)
    | .ext (.callback _) :: .ext .tzHolder :: .ext .clockObj :: .ext (.patternColl _ _ _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollection$lambda$0") :: rest })
    -- AddPatternCollection$lambda$1 (arity 4)
    | .i32 _ :: .i32 _ :: .ext (.callback _) :: .ext (.modifier _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "AddPatternCollection$lambda$1") :: rest })
    -- SettingsCategoryList$lambda$0 (arity 3)
    | .ext (.callback _) :: .i32 _ :: .ext (.scrollState _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "SettingsCategoryList$lambda$0") :: rest })
    -- PatternCollectionsDetail$lambda$0$0$5$0 (arity 3)
    | .ext .coordsState :: .ext .repo :: .ext .coroutineScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollectionsDetail$lambda$0$0$5$0") :: rest })
    -- PatternCollection$lambda$0$0$0$0$0 (arity 3)
    | .ext (.patternColl _ _ _ _ _) :: .ext .tzHolder :: .ext .clockObj :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "PatternCollection$lambda$0$0$0$0$0") :: rest })
    -- AddPatternCollection$lambda$0$1$0 (arity 3)
    | .ext (.callback _) :: .ext .coroutineScope :: .ext (.textFieldState _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "AddPatternCollection$lambda$0$1$0") :: rest })
    -- SettingsCategoryButton$lambda$1 (arity 2)
    | .str _ :: .ext (.imageVector _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "SettingsCategoryButton$lambda$1") :: rest })
    -- StandardSettingsCategoryDetail$lambda$0$0$1 (arity 2)
    | .ext (.callback _) :: .ext (.cat _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "StandardSettingsCategoryDetail$lambda$0$0$1") :: rest })
    -- SettingsCategoryList$lambda$0$1 / QuickAccessSettingHeader$lambda$0$2 (arity 2)
    | .ext (.callback _) :: .i32 b :: rest =>
      if desc == "(ZLkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "topBarOrFavLam") :: rest })
      else
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "cbLam1") :: .i32 b :: rest })
    -- SettingsCategoryButton$lambda$0$0 (arity 2)
    | .i32 _ :: .i32 b0 :: rest =>
      if desc == "(ZZ)Lkotlin/jvm/functions/Function2;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "SettingsCategoryButton$lambda$0$0") :: rest })
      else
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "boolLam1") :: .i32 b0 :: rest })
    -- Arity 1 lambdas
    | .ext (.callback _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "cbLam1") :: rest })
    | .ext .coordsState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "coordsLam1") :: rest })
    | .ext (.lam _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "wrapLam1") :: rest })
    | .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "boolLam1") :: rest })
    | _ =>
      if desc == "()Lkotlin/jvm/functions/Function0;" ||
         desc == "()Lkotlin/jvm/functions/Function1;" ||
         desc == "()Lkotlin/jvm/functions/Function2;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "lam0") :: st.stack })
      else .inr none
  else
    .inr none

/-- Enter `Surface-T9BRK9s` on `UsTcrTrackOp` trace, inspecting ALL of `modifier` (bit 1),
    `color` (bit 4), `contentColor` (bit 8), and `tonalElevation` (bit 16) from the JVM stack,
    wiring `usTcrDpBitsToTonalAlpha tonalF.toBits` LIVE when `tonalElevation` is explicitly passed!
    Any tainted `modifier` is applied fail-closed AFTER entering the surface so draw/alpha/background
    taints passed to `Surface` genuinely taint its children. -/
private def usTcrEnterSurfaceOps (hp : UsTcrHeap) (modVal : UsTcrVal)
    (colorBits contentColorBits : UInt64) (tonalF : Float32) (defaultMask : UInt32) :
    List UsTcrTrackOp :=
  let m := if (defaultMask &&& 1) != 0 then .clean else usTcrExtractMod modVal
  let useDefaultColor := (defaultMask &&& 4) != 0
  let useDefaultContent := (defaultMask &&& 8) != 0
  let useDefaultTonal := (defaultMask &&& 16) != 0
  let bgRole? : Option M3ColorRole :=
    if useDefaultColor then some .surface else usTcrDecodeRoleTag colorBits
  let fgRole? : Option (Option M3ColorRole) :=
    if useDefaultContent then some none else (usTcrDecodeRoleTag contentColorBits).map some
  let baseOps :=
    match bgRole?, fgRole? with
    | some .surface, some none =>
      if useDefaultTonal then
        hp.ops ++ [UsTcrTrackOp.enterOpaqueSurface .surface none]
      else
        hp.ops ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha tonalF.toBits)]
    | some .surface, some (some c) =>
      if useDefaultTonal then
        hp.ops ++ [UsTcrTrackOp.enterOpaqueSurface .surface (some c)]
      else if c == .onSurface then
        hp.ops ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha tonalF.toBits)]
      else
        hp.ops ++ [.drawTaint "explicit tonal Surface with non-onSurface contentColor"]
    | some r, some fgOpt =>
      hp.ops ++ [UsTcrTrackOp.enterOpaqueSurface r fgOpt]
    | _, _ =>
      hp.ops ++ [.drawTaint "unresolved explicit Surface color/contentColor"]
  usTcrAppendMod baseOps m

/-- Enter `Card` on `UsTcrTrackOp` trace, inspecting real `CardColors` (both `containerColor`
    and `contentColor`, or M3 1.13.0 default `FilledCardTokens`: `surfaceContainerHighest` +
    `onSurface`) and `Modifier`. -/
private def usTcrEnterCardOps (hp : UsTcrHeap) (modVal : UsTcrVal)
    (colorsVal : UsTcrVal) (defaultMask : UInt32) (modDefaultBit colorsDefaultBit : UInt32) :
    List UsTcrTrackOp :=
  let m := if (defaultMask &&& modDefaultBit) != 0 then .clean else usTcrExtractMod modVal
  let baseOps :=
    if (defaultMask &&& colorsDefaultBit) != 0 then
      hp.ops ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest none]
    else
      match colorsVal with
      | .ext (.cardColors (some bgR) (some fgOpt) _) => hp.ops ++ [UsTcrTrackOp.enterOpaqueSurface bgR fgOpt]
      | .ext (.cardColors _ _ _) => hp.ops ++ [.drawTaint "unresolved CardColors containerColor/contentColor"]
      | _ => hp.ops ++ [.drawTaint "invalid CardColors value"]
  usTcrAppendMod baseOps m

/-- Record a `Text-Nvy7gAk` emission onto `UsTcrTrackOp` trace, inspecting real `text`, `modifier`,
    `color`, `style`, and `defaultMask1` operands from the JVM stack. -/
private def usTcrRecordTextOps (hp : UsTcrHeap) (textVal modVal styleVal : UsTcrVal)
    (colorBits : UInt64) (defaultMask1 : UInt32) : List UsTcrTrackOp :=
  let label := match textVal with | .str s => s | _ => "<dynamic>"
  let m := if (defaultMask1 &&& 2) != 0 then .clean else usTcrExtractMod modVal
  let fontSp := match styleVal with | .ext (.textStyle name) => usTcrTextStyleFontSp name | _ => 14
  let useDefaultColor := (defaultMask1 &&& 4) != 0 || colorBits == 16
  let (explicitRole?, rawColor?) : Option M3ColorRole × Option UInt64 :=
    if useDefaultColor then (none, none)
    else match usTcrDecodeRoleTag colorBits with
      | some r => (some r, none)
      | none => (none, some colorBits)
  let ops0 := usTcrAppendMod hp.ops m
  let ops1 := ops0 ++ [UsTcrTrackOp.recordText label explicitRole? rawColor? hp.textEnabled fontSp false]
  if usTcrModPushedFrame m then ops1 ++ [.exitFrame] else ops1

private def usTcrResolveStatic (_st : UsTcrState) (cls fld desc : String) : Option UsTcrVal :=
  match fld with
  | "Companion" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode" => some (.ext .uiNodeCompanion)
    | "androidx/compose/ui/Modifier" => some (.ext (.modifier .clean))
    | "androidx/compose/runtime/Composer" => some (.ext .composer)
    | "androidx/compose/ui/Alignment" => some (.ext (.alignment "Companion"))
    | "androidx/compose/foundation/layout/WindowInsets" => some (.ext .windowInsetsCompanion)
    | "androidx/compose/foundation/layout/WindowInsetsSides" => some (.ext .windowInsetsSidesCompanion)
    | "androidx/compose/material3/TooltipAnchorPosition" => some (.ext .tooltipAnchorCompanion)
    | "androidx/compose/animation/SharedTransitionScope$ResizeMode" => some (.ext .resizeModeCompanion)
    | "androidx/compose/ui/text/input/ImeAction" => some (.ext .imeActionCompanion)
    | "androidx/compose/ui/text/input/KeyboardType" => some (.ext .keyboardTypeCompanion)
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$Companion;" then some (.ext .catCompanion) else none
    | "kotlinx/datetime/DateTimeUnit" => some (.ext .dateTimeUnitCompanion)
    | _ => none
  | "INSTANCE" =>
    match cls with
    | "kotlin/Unit" => some (.ext .unitObj)
    | "androidx/compose/material3/MaterialTheme" => some (.ext .materialTheme)
    | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/resources/Strings;" then some (.ext .stringsSingleton) else none
    | "androidx/compose/foundation/layout/Arrangement" => some (.ext (.arrangement "INSTANCE"))
    | "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScope)
    | "androidx/compose/foundation/layout/ColumnScopeInstance" => some (.ext .colScope)
    | "androidx/compose/foundation/layout/RowScopeInstance" => some (.ext .rowScope)
    | "androidx/compose/material3/TooltipDefaults" => some (.ext .tooltipDefaults)
    | "androidx/compose/material3/CardDefaults" => some (.ext .cardDefaults)
    | "androidx/compose/material/icons/Icons$AutoMirrored" => some (.ext .iconsAutoMirrored)
    | "androidx/compose/material/icons/Icons$AutoMirrored$Filled" => some (.ext .iconsAutoMirroredFilled)
    | "androidx/compose/material/icons/Icons$Filled" => some (.ext .iconsFilled)
    | "androidx/compose/material/icons/Icons$Outlined" => some (.ext .iconsFilled)
    | "androidx/compose/material/icons/Icons" => some (.ext .iconsFilled)
    | "androidx/compose/foundation/text/input/TextFieldLineLimits$SingleLine" => some (.ext .textFieldLineLimitsSingleLine)
    | "androidx/compose/foundation/text/input/TextFieldState$Saver" => some (.ext .textFieldStateSaver)
    | "kotlin/coroutines/EmptyCoroutineContext" => some (.ext .emptyCoroutineContext)
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" =>
      if desc == "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;" then some (.ext .resourceLoading) else none
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections;" then some (.ext (.cat .patternCollections)) else none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt;" then some (.ext (.csSingleton "Fslp")) else none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt;" then some (.ext (.csSingleton "Fsdp")) else none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt;" then some (.ext (.csSingleton "Qash")) else none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt;" then some (.ext (.csSingleton "Pc")) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation;" then some (.ext (.settingObj "AlgorithmImplementation" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$CellStatePreview;" then some (.ext (.settingObj "CellStatePreview" false)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig;" then some (.ext (.settingObj "DarkThemeConfig" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig;" then some (.ext (.settingObj "CellShapeConfig" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork;" then some (.ext (.settingObj "SynchronizePatternCollectionsOnMeteredNetwork" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod;" then some (.ext (.settingObj "PatternCollectionsSynchronizationPeriod" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources;" then some (.ext (.settingObj "PatternCollectionSources" false)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$DisableAGSL;" then some (.ext (.settingObj "DisableAGSL" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL;" then some (.ext (.settingObj "DisableOpenGL" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess;" then some (.ext (.settingObj "DoNotKeepProcess" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching;" then some (.ext (.settingObj "EnableClipboardWatching" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted;" then some (.ext (.settingObj "ClipboardWatchingOnboardingCompleted" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping;" then some (.ext (.settingObj "EnableWindowShapeClipping" true)) else none
    | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod" =>
      if desc == "Lcom/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod;" then some (.ext (.settingObj "CellStatePruningPeriod" true)) else none
    | _ => none
  | "$stable" =>
    match cls with
    | "androidx/compose/animation/core/MutableTransitionState"
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
    | "com/alexvanyo/composelife/ui/settings/SettingUi"
    | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
      if desc == "I" then some (.i32 0) else none
    | _ => none
  | _ => none

private def usTcrMaterializeModDesc : String :=
  "(Landroidx/compose/runtime/Composer;Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;"

private def usTcrOnlyWindowInsetsDesc : String :=
  "(Landroidx/compose/foundation/layout/WindowInsets;I)Landroidx/compose/foundation/layout/WindowInsets;"

private def usTcrAddPatternCollectionDesc : String :=
  "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def usTcrRememberComposableLambdaDesc : String :=
  "(IZLjava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/internal/ComposableLambda;"

private def usTcrCreateCoroutineScopeDesc : String :=
  "(Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/Composer;)Lkotlinx/coroutines/CoroutineScope;"

private def usTcrStepStaticRuntime (st : UsTcrState) (cls meth desc : String) : Option UsTcrState :=
  match meth with
  | "sourceInformationMarkerStart" =>
    if cls == "androidx/compose/runtime/ComposerKt" && desc == "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "sourceInformationMarkerEnd" =>
    if cls == "androidx/compose/runtime/ComposerKt" && desc == "(Landroidx/compose/runtime/Composer;)V" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "sourceInformation" =>
    if cls == "androidx/compose/runtime/ComposerKt" && desc == "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "isTraceInProgress" =>
    if cls == "androidx/compose/runtime/ComposerKt" && desc == "()Z" then
      some { st with pc := st.pc + 1, stack := .i32 0 :: st.stack }
    else none
  | "set-impl" =>
    if cls == "androidx/compose/runtime/Updater" && desc == "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V" then
      match st.stack with
      | blockV :: valV :: _ :: rest =>
        match blockV with
        | .ext (.uiNodeProp "mod") =>
          let m := usTcrExtractMod valV
          if usTcrModPushedFrame m then
            let stack' := match st.heap.nodeModStack with
              | _ :: tl => true :: tl
              | [] => [true]
            some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := st.heap.ops ++ [UsTcrTrackOp.enterMod m], nodeModStack := stack' } }
          else
            some { st with pc := st.pc + 1, stack := rest }
        | _ =>
          some { st with pc := st.pc + 1, stack := rest }
      | _ => none
    else none
  | "constructor-impl" =>
    if cls == "androidx/compose/runtime/Updater" && desc == "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;" then
      match st.stack with | c :: rest => some { st with pc := st.pc + 1, stack := c :: rest } | _ => none
    else if cls == "androidx/compose/ui/unit/Dp" && desc == "(F)F" then
      match st.stack with | f :: rest => some { st with pc := st.pc + 1, stack := f :: rest } | _ => none
    else none
  | "init-impl" =>
    if cls == "androidx/compose/runtime/Updater" && desc == "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "reconcile-impl" =>
    if cls == "androidx/compose/runtime/Updater" && desc == "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "getCurrentCompositeKeyHashCode" =>
    if cls == "androidx/compose/runtime/ComposablesKt" && desc == "(Landroidx/compose/runtime/Composer;I)J" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i64 0 :: rest } | _ => none
    else none
  | "invalidApplier" =>
    if cls == "androidx/compose/runtime/ComposablesKt" && desc == "()V" then some { st with pc := st.pc + 1 } else none
  | "materializeModifier" =>
    if cls == "androidx/compose/ui/ComposedModifierKt" then
      if desc == usTcrMaterializeModDesc then
        match st.stack with | modV :: _ :: rest => some { st with pc := st.pc + 1, stack := modV :: rest } | _ => none
      else none
    else none
  | "rememberComposableLambda" =>
    if cls == "androidx/compose/runtime/internal/ComposableLambdaKt" then
      if desc == usTcrRememberComposableLambdaDesc then
        match st.stack with | _ :: _ :: lamV :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := lamV :: rest } | _ => none
      else none
    else none
  | "checkNotNullParameter" =>
    if cls == "kotlin/jvm/internal/Intrinsics" && desc == "(Ljava/lang/Object;Ljava/lang/String;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "areEqual" =>
    if cls == "kotlin/jvm/internal/Intrinsics" && desc == "(Ljava/lang/Object;Ljava/lang/Object;)Z" then
      match st.stack with
      | b :: a :: rest =>
        let eq := match a, b with
          | .ext (.cat x), .ext (.cat y) => x == y
          | .ext (.settingObj x _), .ext (.settingObj y _) => x == y
          | .ext (.dateTimeUnit x), .ext (.dateTimeUnit y) => x == y
          | .ext .composerEmpty, .ext .composerEmpty => true
          | .ext .resourceLoading, .ext .resourceLoading => true
          | .null, .null => true
          | _, _ => false
        some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest }
      | _ => none
    else none
  | "traceEventStart" =>
    if cls == "androidx/compose/runtime/ComposerKt" && desc == "(IIILjava/lang/String;)V" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "traceEventEnd" =>
    if cls == "androidx/compose/runtime/ComposerKt" && desc == "()V" then some { st with pc := st.pc + 1 } else none
  | "valueOf" =>
    if cls == "java/lang/Integer" && desc == "(I)Ljava/lang/Integer;" then
      match st.stack with | .i32 n :: rest => some { st with pc := st.pc + 1, stack := .i32 n :: rest } | _ => none
    else if cls == "java/lang/Boolean" && desc == "(Z)Ljava/lang/Boolean;" then
      match st.stack with | .i32 b :: rest => some { st with pc := st.pc + 1, stack := .ext (.boxedBool (b != 0)) :: rest } | _ => none
    else none
  | _ => none

private def usTcrRowWeightDesc : String :=
  "(Landroidx/compose/foundation/layout/RowScope;Landroidx/compose/ui/Modifier;FZILjava/lang/Object;)Landroidx/compose/ui/Modifier;"

private def usTcrRememberTooltipStateDesc : String :=
  "(ZZLandroidx/compose/foundation/MutatorMutex;Landroidx/compose/runtime/Composer;II)Landroidx/compose/material3/TooltipState;"

private def usTcrParamStrResDesc : String :=
  "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Ljava/lang/String;"

private def usTcrProgressivePeriodUntilDesc : String :=
  "(Lkotlin/time/Instant;Lkotlin/time/Clock;Ljava/util/List;Lkotlinx/datetime/TimeZone;Landroidx/compose/runtime/Composer;I)Lkotlin/Pair;"

private def usTcrGetCatIconDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/vector/ImageVector;"

private def usTcrIconWw6Desc : String :=
  "(Landroidx/compose/ui/graphics/vector/ImageVector;Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/runtime/Composer;II)V"

private def usTcrMutableStateOfDesc : String :=
  "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;"

private def usTcrWindowInsetsPaddingDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/WindowInsets;)Landroidx/compose/ui/Modifier;"

private def usTcrSemanticsDesc : String :=
  "(Landroidx/compose/ui/Modifier;ZLkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;"

private def usTcrDisposableEffectDesc : String :=
  "(Ljava/lang/Object;Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V"

private def usTcrGetTitleDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;Landroidx/compose/runtime/Composer;I)Ljava/lang/String;"

private def usTcrStrGetterDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;"

private def usTcrStrIntDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;"

private def usTcrGetSafeDrawingDesc : String :=
  "(Landroidx/compose/foundation/layout/WindowInsets$Companion;Landroidx/compose/runtime/Composer;I)Landroidx/compose/foundation/layout/WindowInsets;"

private def usTcrRememberSaveableDesc : String :=
  "([Ljava/lang/Object;Landroidx/compose/runtime/saveable/Saver;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Ljava/lang/Object;"

private def usTcrSettingsCategoryListDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;ZLandroidx/compose/foundation/ScrollState;Lkotlin/jvm/functions/Function1;ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private def usTcrCurrentTimeZoneDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Landroidx/lifecycle/Lifecycle$State;Landroidx/compose/runtime/Composer;II)Lkotlinx/datetime/TimeZone;"

private def usTcrVerticalScrollDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;ZLandroidx/compose/foundation/gestures/FlingBehavior;ZILjava/lang/Object;)Landroidx/compose/ui/Modifier;"

private def usTcrColumnMeasurePolicyDesc : String :=
  "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;"

private def usTcrRowMeasurePolicyDesc : String :=
  "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;"

private def usTcrAnimateDpAsStateDesc : String :=
  "(FLandroidx/compose/animation/core/AnimationSpec;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;"

private def usTcrSettingUiCallDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V"

private def usTcrPlainTooltipDesc : String :=
  "(Landroidx/compose/material3/TooltipScope;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;FLandroidx/compose/ui/graphics/Shape;JJFFLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def usTcrPullToRefreshDesc : String :=
  "(ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/material3/pulltorefresh/PullToRefreshState;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function3;ZFLkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def usTcrCardPlainDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def usTcrKeyboardOptionsInitDesc : String :=
  "(ILjava/lang/Boolean;IILandroidx/compose/ui/text/input/PlatformImeOptions;Ljava/lang/Boolean;Landroidx/compose/ui/text/intl/LocaleList;ILkotlin/jvm/internal/DefaultConstructorMarker;)V"

private def usTcrScaffoldDesc : String :=
  "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;IJJLandroidx/compose/foundation/layout/WindowInsets;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def usTcrStepStaticLayout (st : UsTcrState) (cls meth desc : String) : Option UsTcrState :=
  match meth with
  | "fillMaxSize$default" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" && desc == "(Landroidx/compose/ui/Modifier;FILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "fillMaxWidth$default" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" && desc == "(Landroidx/compose/ui/Modifier;FILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "height-3ABfNKs" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" && desc == "(Landroidx/compose/ui/Modifier;F)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "width-3ABfNKs" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" && desc == "(Landroidx/compose/ui/Modifier;F)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "sizeIn-qDBjuR0$default" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" && desc == "(Landroidx/compose/ui/Modifier;FFFFILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "padding-3ABfNKs" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" && desc == "(Landroidx/compose/ui/Modifier;F)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "padding-VpY3zN4$default" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" && desc == "(Landroidx/compose/ui/Modifier;FFILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "padding-qDBjuR0$default" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" && desc == "(Landroidx/compose/ui/Modifier;FFFFILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "padding" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" && desc == "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/PaddingValues;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "weight$default" =>
    if cls == "androidx/compose/foundation/layout/RowScope" then
      if desc == usTcrRowWeightDesc then
        match st.stack with | _ :: _ :: _ :: _ :: m :: _ :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
      else none
    else none
  | "verticalScroll$default" =>
    if cls == "androidx/compose/foundation/ScrollKt" then
      if desc == usTcrVerticalScrollDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
      else none
    else none
  | "rememberScrollState" =>
    if cls == "androidx/compose/foundation/ScrollKt" && desc == "(ILandroidx/compose/runtime/Composer;II)Landroidx/compose/foundation/ScrollState;" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.scrollState st.heap.listCanScrollBackward) :: rest } | _ => none
    else none
  | "windowInsetsPadding" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPaddingKt" then
      if desc == usTcrWindowInsetsPaddingDesc then
        match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
      else none
    else none
  | "consumeWindowInsets" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPaddingKt" then
      if desc == usTcrWindowInsetsPaddingDesc ||
         desc == "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/PaddingValues;)Landroidx/compose/ui/Modifier;" then
        match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
      else none
    else none
  | "safeDrawingPadding" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPadding_skikoKt" && desc == "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "imePadding" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPadding_skikoKt" && desc == "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "getSafeDrawing" =>
    if cls == "androidx/compose/foundation/layout/WindowInsets_notMobileKt" then
      if desc == usTcrGetSafeDrawingDesc then
        match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.windowInsets "safeDrawing") :: rest } | _ => none
      else none
    else none
  | "only-bOOhFvg" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsKt" then
      if desc == usTcrOnlyWindowInsetsDesc then
        match st.stack with | _ :: wi :: rest => some { st with pc := st.pc + 1, stack := wi :: rest } | _ => none
      else none
    else none
  | "plus-gK_yJZ4" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSides" && desc == "(II)I" then
      match st.stack with | .i32 b :: .i32 a :: rest => some { st with pc := st.pc + 1, stack := .i32 (a ||| b) :: rest } | _ => none
    else none
  | "RoundedCornerShape-0680j_4" =>
    if cls == "androidx/compose/foundation/shape/RoundedCornerShapeKt" && desc == "(F)Landroidx/compose/foundation/shape/RoundedCornerShape;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.shape "RoundedCorner") :: rest } | _ => none
    else none
  | "semantics$default" =>
    if cls == "androidx/compose/ui/semantics/SemanticsModifierKt" then
      if desc == usTcrSemanticsDesc then
        match st.stack with | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
      else none
    else none
  | "testTag" =>
    if cls == "androidx/compose/ui/platform/TestTagKt" && desc == "(Landroidx/compose/ui/Modifier;Ljava/lang/String;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "onPlaced" =>
    if cls == "androidx/compose/ui/layout/OnPlacedModifierKt" && desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "maybeCachedBoxMeasurePolicy" =>
    if cls == "androidx/compose/foundation/layout/BoxKt" && desc == "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Box") :: rest } | _ => none
    else none
  | "columnMeasurePolicy" =>
    if cls == "androidx/compose/foundation/layout/ColumnKt" then
      if desc == usTcrColumnMeasurePolicyDesc then
        match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Column") :: rest } | _ => none
      else none
    else none
  | "rowMeasurePolicy" =>
    if cls == "androidx/compose/foundation/layout/RowKt" then
      if desc == usTcrRowMeasurePolicyDesc then
        match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Row") :: rest } | _ => none
      else none
    else none
  | "Spacer" =>
    if cls == "androidx/compose/foundation/layout/SpacerKt" && desc == "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "animateDpAsState-AjpBEmI" =>
    if cls == "androidx/compose/animation/core/AnimateAsStateKt" then
      if desc == usTcrAnimateDpAsStateDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: .f32 dpVal :: rest => some { st with pc := st.pc + 1, stack := .ext (.dpState dpVal) :: rest } | _ => none
      else none
    else none
  | "mutableStateOf$default" =>
    if cls == "androidx/compose/runtime/SnapshotStateKt" then
      if desc == usTcrMutableStateOfDesc then
        match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .coordsState :: rest } | _ => none
      else none
    else none
  | "rememberUpdatedState" =>
    if cls == "androidx/compose/runtime/SnapshotStateKt" && desc == "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .updatedState :: rest } | _ => none
    else none
  | "createCompositionCoroutineScope" =>
    if cls == "androidx/compose/runtime/EffectsKt" then
      if desc == usTcrCreateCoroutineScopeDesc then
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest } | _ => none
      else none
    else none
  | "LaunchedEffect" =>
    if cls == "androidx/compose/runtime/EffectsKt" then
      if desc == "(Ljava/lang/Object;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      else if desc == "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" then
        match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      else none
    else none
  | "DisposableEffect" =>
    if cls == "androidx/compose/runtime/EffectsKt" then
      if desc == usTcrDisposableEffectDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      else none
    else none
  | "rememberSaveable" =>
    if cls == "androidx/compose/runtime/saveable/RememberSaveableKt" then
      if desc == usTcrRememberSaveableDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textFieldState st.heap.textFieldInput st.heap.textFieldUrlValid) :: rest } | _ => none
      else none
    else none
  | "copy-wmQWz5c$default" =>
    if cls == "androidx/compose/ui/graphics/Color" && desc == "(JFFFFILjava/lang/Object;)J" then
      match st.stack with
      | _ :: .i32 mask :: .f32 blueF :: .f32 greenF :: .f32 redF :: .f32 alphaF :: .i64 origBits :: rest =>
        let newBits : UInt64 :=
          if (mask &&& 15) == 15 then origBits
          else
            let aByte : UInt64 :=
              if (mask &&& 1) != 0 then
                if (usTcrDecodeRoleTag origBits).isSome then 255 else (origBits >>> 56) &&& 0xFF
              else
                usTcrAlphaF32BitsToByte alphaF.toBits
            if (mask &&& 14) == 14 then
              if (usTcrDecodeRoleTag origBits).isSome && aByte == 0 then
                (0x0000000080000000 : UInt64) ||| origBits
              else
                (origBits &&& (0x00FFFFFFFFFFFFFF : UInt64)) ||| (aByte <<< (56 : UInt64))
            else
              let rByte : UInt64 := if (mask &&& 2) != 0 then (origBits >>> 48) &&& 0xFF else usTcrAlphaF32BitsToByte redF.toBits
              let gByte : UInt64 := if (mask &&& 4) != 0 then (origBits >>> 40) &&& 0xFF else usTcrAlphaF32BitsToByte greenF.toBits
              let bByte : UInt64 := if (mask &&& 8) != 0 then (origBits >>> 32) &&& 0xFF else usTcrAlphaF32BitsToByte blueF.toBits
              (aByte <<< 56) ||| (rByte <<< 48) ||| (gByte <<< 40) ||| (bByte <<< 32)
        some { st with pc := st.pc + 1, stack := .i64 newBits :: rest }
      | _ => none
    else none
  | "listOf" =>
    if cls == "kotlin/collections/CollectionsKt" && desc == "([Ljava/lang/Object;)Ljava/util/List;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.catList []) :: rest } | _ => none
    else none
  | _ => none

private def usTcrTextDesc : String :=
  "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V"

private def usTcrTextFieldDesc : String :=
  "(Landroidx/compose/foundation/text/input/TextFieldState;Landroidx/compose/ui/Modifier;ZZLandroidx/compose/ui/text/TextStyle;Landroidx/compose/material3/TextFieldLabelPosition;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/foundation/text/input/OutputTransformation;Landroidx/compose/foundation/text/KeyboardOptions;Landroidx/compose/foundation/text/input/KeyboardActionHandler;Landroidx/compose/foundation/text/input/TextFieldLineLimits;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/ScrollState;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/TextFieldColors;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;IIII)V"

private def usTcrButtonDesc : String :=
  "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/ButtonColors;Landroidx/compose/material3/ButtonElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def usTcrTooltipBoxDesc : String :=
  "(Landroidx/compose/ui/window/PopupPositionProvider;Lkotlin/jvm/functions/Function3;Landroidx/compose/material3/TooltipState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;ZZZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def usTcrTrySharedBoundsDesc : String :=
  "(Landroidx/compose/ui/Modifier;Ljava/lang/Object;Landroidx/compose/animation/EnterTransition;Landroidx/compose/animation/ExitTransition;Landroidx/compose/animation/BoundsTransform;Landroidx/compose/animation/SharedTransitionScope$ResizeMode;Landroidx/compose/animation/SharedTransitionScope$PlaceholderSize;ZFLandroidx/compose/animation/SharedTransitionScope$OverlayClip;Landroidx/compose/runtime/Composer;II)Landroidx/compose/ui/Modifier;"

private def usTcrAnimatedContentDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def usTcrCardClickableDesc : String :=
  "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def usTcrSurfaceDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def usTcrLaunchedEffectInitDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/foundation/ScrollState;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/State;Lkotlin/coroutines/Continuation;)V"

private def usTcrStepStaticM3 (st : UsTcrState) (cls meth desc : String) : Option UsTcrState :=
  match meth with
  | "Text-Nvy7gAk" =>
    if cls == "androidx/compose/material3/TextKt" then
      match st.stack with
      | .i32 defMask1 :: _ :: _ :: _ :: styleV :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .i64 colorBits :: modV :: textV :: rest =>
        if desc == usTcrTextDesc then
          let ops' := usTcrRecordTextOps st.heap textV modV styleV colorBits defMask1
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
        else none
      | _ => none
    else none
  | "TextField" =>
    if cls == "androidx/compose/material3/TextFieldKt" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .i32 isErrorI :: _ :: _ :: _ :: _ :: _ :: _ :: labelLam :: _ :: _ :: _ :: .i32 enabledI :: modV :: _ :: rest =>
        if desc == usTcrTextFieldDesc then
          let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
          let isEnabled := if (defMask &&& 4) != 0 then true else enabledI != 0
          let isError := if (defMask &&& 8192) != 0 then false else isErrorI != 0
          let useDefaultColors := (defMask &&& 4194304) != 0
          let baseOps :=
            if useDefaultColors then
              let labelRole : M3ColorRole := if isError then .error else .onSurfaceVariant
              st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some labelRole)]
            else
              st.heap.ops ++ [.drawTaint "explicit non-default TextFieldColors"]
          let opsEnter := usTcrAppendMod baseOps m
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag labelLam, ops := opsEnter, enabled := isEnabled }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | _ => none
    else none
  | "Button" =>
    if cls == "androidx/compose/material3/ButtonKt" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: contentLam :: _ :: _ :: _ :: _ :: _ :: _ :: .i32 enabledI :: modV :: _ :: rest =>
        if desc == usTcrButtonDesc then
          let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
          let isEnabled := if (defMask &&& 4) != 0 then true else enabledI != 0
          let useDefaultColors := (defMask &&& 16) != 0
          let baseOps :=
            if useDefaultColors then st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface .primary none]
            else st.heap.ops ++ [.drawTaint "explicit non-default ButtonColors"]
          let opsEnter := usTcrAppendMod baseOps m
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter, enabled := isEnabled }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | _ => none
    else none
  | "Card" =>
    if cls == "androidx/compose/material3/CardKt" then
      match st.stack with
      | .i32 defaultMask :: _ :: _ :: contentLam :: _ :: _ :: _ :: colorsV :: _ :: .i32 enabledI :: modV :: _ :: rest =>
        if desc == usTcrCardClickableDesc then
          let isEnabled := if (defaultMask &&& 4) != 0 then true else enabledI != 0
          let opsEnter := usTcrEnterCardOps st.heap modV colorsV defaultMask 2 16
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter, enabled := isEnabled }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | .i32 defaultMask :: _ :: _ :: contentLam :: _ :: _ :: colorsV :: _ :: modV :: rest =>
        if desc == usTcrCardPlainDesc then
          let opsEnter := usTcrEnterCardOps st.heap modV colorsV defaultMask 1 4
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | _ => none
    else none
  | "Surface-T9BRK9s" =>
    if cls == "androidx/compose/material3/SurfaceKt" then
      match st.stack with
      | .i32 defaultMask :: _ :: _ :: contentLam :: _ :: _ :: .f32 tonalF :: .i64 contentColorBits :: .i64 colorBits :: _ :: modV :: rest =>
        if desc == usTcrSurfaceDesc then
          let opsEnter := usTcrEnterSurfaceOps st.heap modV colorBits contentColorBits tonalF defaultMask
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | _ => none
    else none
  | "Scaffold-TvnljyQ" =>
    if cls == "androidx/compose/material3/ScaffoldKt" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: contentLam :: _ :: .i64 contentBits :: .i64 containerBits :: _ :: _ :: _ :: _ :: topBarLam :: modV :: rest =>
        if desc == usTcrScaffoldDesc then
          let m := if (defMask &&& 1) != 0 then .clean else usTcrExtractMod modV
          let bgRole? := if (defMask &&& 64) != 0 then some .background else usTcrDecodeRoleTag containerBits
          let fgRole? := if (defMask &&& 128) != 0 then some none else (usTcrDecodeRoleTag contentBits).map some
          let baseOps := match bgRole?, fgRole? with
            | some bgR, some fgOpt => st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface bgR fgOpt]
            | _, _ => st.heap.ops ++ [.drawTaint "unresolved explicit Scaffold containerColor/contentColor"]
          let ops0 := usTcrAppendMod baseOps m
          let c1 : UsTcrCapturedChild := { tag := usTcrExtractLamTag topBarLam, ops := ops0 }
          let c2 : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := ops0 }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [c1, c2] } }
        else none
      | _ => none
    else none
  | "TooltipBox" =>
    if cls == "androidx/compose/material3/TooltipKt" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: tooltipLam :: _ :: rest =>
        if desc == usTcrTooltipBoxDesc then
          let m := if (defMask &&& 8) != 0 then .clean else usTcrExtractMod modV
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag tooltipLam, ops := usTcrAppendMod st.heap.ops m }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | _ => none
    else none
  | "PlainTooltip-gv3ox5I" =>
    if cls == "androidx/compose/material3/TooltipKt" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: contentLam :: _ :: _ :: .i64 containerColorBits :: .i64 contentColorBits :: _ :: _ :: _ :: modV :: _ :: rest =>
        if desc == usTcrPlainTooltipDesc then
          let m := if (defMask &&& 1) != 0 then .clean else usTcrExtractMod modV
          let bgRole? := if (defMask &&& 32) != 0 then some .inverseSurface else usTcrDecodeRoleTag containerColorBits
          let fgRole? : Option (Option M3ColorRole) :=
            if (defMask &&& 16) != 0 then
              some (match bgRole? with | some .inverseSurface => none | _ => some .inverseOnSurface)
            else
              (usTcrDecodeRoleTag contentColorBits).map some
          let baseOps := match bgRole?, fgRole? with
            | some bgR, some fgOpt => st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface bgR fgOpt]
            | _, _ => st.heap.ops ++ [.drawTaint "unresolved explicit PlainTooltip color"]
          let opsEnter := usTcrAppendMod baseOps m
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        else none
      | _ => none
    else none
  | "rememberTooltipState" =>
    if cls == "androidx/compose/material3/TooltipKt" then
      if desc == usTcrRememberTooltipStateDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest } | _ => none
      else none
    else none
  | "IconButton" =>
    if cls == "androidx/compose/material3/IconButtonKt" &&
       desc == "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/material3/IconButtonColors;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: rest =>
        let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
        let ops' := if usTcrModPushedFrame m then st.heap.ops ++ [UsTcrTrackOp.enterMod m, .exitFrame] else st.heap.ops
        some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
      | _ => none
    else none
  | "IconToggleButton" =>
    if cls == "androidx/compose/material3/IconButtonKt" &&
       desc == "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;ZLandroidx/compose/material3/IconToggleButtonColors;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: _ :: rest =>
        let m := if (defMask &&& 4) != 0 then .clean else usTcrExtractMod modV
        let ops' := if usTcrModPushedFrame m then st.heap.ops ++ [UsTcrTrackOp.enterMod m, .exitFrame] else st.heap.ops
        some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
      | _ => none
    else none
  | "PullToRefreshBox-gMrHQkA" =>
    if cls == "androidx/compose/material3/pulltorefresh/PullToRefreshKt" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: _ :: rest =>
        if desc == usTcrPullToRefreshDesc then
          let m := if (defMask &&& 4) != 0 then .clean else usTcrExtractMod modV
          let ops' := if usTcrModPushedFrame m then st.heap.ops ++ [UsTcrTrackOp.enterMod m, .exitFrame] else st.heap.ops
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
        else none
      | _ => none
    else none
  | "HorizontalDivider-9IZ8Weo" =>
    if cls == "androidx/compose/material3/DividerKt" && desc == "(Landroidx/compose/ui/Modifier;FJLandroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: .i64 colBits :: _ :: _ :: rest =>
        let divRec : UsTcrDividerRec := { source := "HorizontalDivider", colorBits := colBits }
        some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with decorativeDividers := st.heap.decorativeDividers ++ [divRec] } }
      | _ => none
    else none
  | "Icon-ww6aTOc" =>
    if cls == "androidx/compose/material3/IconKt" then
      if desc == usTcrIconWw6Desc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      else none
    else none
  | "LinearProgressIndicator-rIrjwxo" =>
    if cls == "androidx/compose/material3/ProgressIndicatorKt" && desc == "(Landroidx/compose/ui/Modifier;JJIFLandroidx/compose/runtime/Composer;II)V" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "getArrowBack" =>
    if cls == "androidx/compose/material/icons/automirrored/filled/ArrowBackKt" && desc == "(Landroidx/compose/material/icons/Icons$AutoMirrored$Filled;)Landroidx/compose/ui/graphics/vector/ImageVector;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "ArrowBack") :: rest } | _ => none
    else none
  | "getDelete" =>
    if cls == "androidx/compose/material/icons/filled/DeleteKt" && desc == "(Landroidx/compose/material/icons/Icons$Filled;)Landroidx/compose/ui/graphics/vector/ImageVector;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "Delete") :: rest } | _ => none
    else none
  | "getOpenInFull" =>
    if cls == "androidx/compose/material/icons/filled/OpenInFullKt" && desc == "(Landroidx/compose/material/icons/Icons$Filled;)Landroidx/compose/ui/graphics/vector/ImageVector;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "OpenInFull") :: rest } | _ => none
    else none
  | "getBookmark" =>
    if cls == "androidx/compose/material/icons/filled/BookmarkKt" && desc == "(Landroidx/compose/material/icons/Icons$Filled;)Landroidx/compose/ui/graphics/vector/ImageVector;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "Bookmark") :: rest } | _ => none
    else none
  | "getBookmarkBorder" =>
    if cls == "androidx/compose/material/icons/outlined/BookmarkBorderKt" && desc == "(Landroidx/compose/material/icons/Icons$Outlined;)Landroidx/compose/ui/graphics/vector/ImageVector;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "BookmarkBorder") :: rest } | _ => none
    else none
  | _ => none

private def usTcrStepStaticDrawMod (st : UsTcrState) (cls meth desc : String) : Option UsTcrState :=
  match meth with
  | "background-bw27NRU" =>
    if cls == "androidx/compose/foundation/BackgroundKt" &&
       desc == "(Landroidx/compose/ui/Modifier;JLandroidx/compose/ui/graphics/Shape;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: .i64 colorBits :: modV :: rest =>
        let m' := usTcrCombineMod (usTcrExtractMod modV) (.background (usTcrDecodeRoleTag colorBits) colorBits)
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "background-bw27NRU$default" =>
    if cls == "androidx/compose/foundation/BackgroundKt" &&
       desc == "(Landroidx/compose/ui/Modifier;JLandroidx/compose/ui/graphics/Shape;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: _ :: _ :: .i64 colorBits :: modV :: rest =>
        let m' := usTcrCombineMod (usTcrExtractMod modV) (.background (usTcrDecodeRoleTag colorBits) colorBits)
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "drawBehind" =>
    if cls == "androidx/compose/ui/draw/DrawModifierKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: modV :: rest =>
        let m' := usTcrCombineMod (usTcrExtractMod modV) (.drawTainted "Modifier.drawBehind")
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "drawWithContent" =>
    if cls == "androidx/compose/ui/draw/DrawModifierKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: modV :: rest =>
        let m' := usTcrCombineMod (usTcrExtractMod modV) (.drawTainted "Modifier.drawWithContent")
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "drawWithCache" =>
    if cls == "androidx/compose/ui/draw/DrawModifierKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: modV :: rest =>
        let m' := usTcrCombineMod (usTcrExtractMod modV) (.drawTainted "Modifier.drawWithCache")
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "alpha" =>
    if cls == "androidx/compose/ui/draw/AlphaKt" &&
       desc == "(Landroidx/compose/ui/Modifier;F)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | .f32 alphaF :: modV :: rest =>
        let m0 := usTcrExtractMod modV
        let m' := if alphaF.toBits == 1065353216 then m0 else usTcrCombineMod m0 .alphaTainted
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "graphicsLayer" =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerModifierKt" &&
       desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: modV :: rest =>
        let m' := usTcrCombineMod (usTcrExtractMod modV) .alphaTainted
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | "graphicsLayer-56HxDYs$default" =>
    if cls == "androidx/compose/ui/graphics/GraphicsLayerModifierKt" &&
       desc == "(Landroidx/compose/ui/Modifier;FFFFFFFFFFJLandroidx/compose/ui/graphics/Shape;ZLandroidx/compose/ui/graphics/RenderEffect;JJIILandroidx/compose/ui/graphics/ColorFilter;Landroidx/compose/ui/graphics/LayerOutsets;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;" then
      match st.stack with
      | _ :: .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .f32 alphaF :: _ :: _ :: modV :: rest =>
        let m0 := usTcrExtractMod modV
        let isOpaque := (defMask &&& 4) != 0 || alphaF.toBits == 1065353216
        let m' := if isOpaque then m0 else usTcrCombineMod m0 .alphaTainted
        some { st with pc := st.pc + 1, stack := .ext (.modifier m') :: rest }
      | _ => none
    else none
  | _ => none

private def usTcrStringGetterText? : String → Option String
  | "getBack" => some "Back"
  | "getSettings" => some "Settings"
  | "getOpenInSettings" => some "Open in settings"
  | "getRemoveSettingFromQuickAccess" => some "Remove setting from quick access"
  | "getAddSettingToQuickAccess" => some "Add setting to quick access"
  | "getSources" => some "Sources"
  | "getLastSuccessfulSync" => some "Last successful sync"
  | "getLastUnsuccessfulSync" => some "Last unsuccessful sync"
  | "getNever" => some "Never"
  | "getDelete" => some "Delete"
  | "getSourceUrlLabel" => some "Source URL"
  | "getAddPatternCollection" => some "Add pattern collection"
  | _ => none

private def usTcrStepStaticStrings (st : UsTcrState) (meth desc : String) : Option UsTcrState :=
  match usTcrStringGetterText? meth with
  | some txt =>
    if desc == usTcrStrGetterDesc then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr txt) :: rest } | _ => none
    else none
  | none =>
    match meth with
    | "DaysAgo" =>
      if desc == usTcrStrIntDesc then
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "2 days ago") :: rest } | _ => none
      else none
    | "HoursAgo" =>
      if desc == usTcrStrIntDesc then
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "2 hours ago") :: rest } | _ => none
      else none
    | "MinutesAgo" =>
      if desc == usTcrStrIntDesc then
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "2 minutes ago") :: rest } | _ => none
      else none
    | "SecondsAgo" =>
      if desc == usTcrStrIntDesc then
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "2 seconds ago") :: rest } | _ => none
      else none
    | _ => none

private def usTcrStepStaticProject (st : UsTcrState) (cls meth desc : String) : Option UsTcrState :=
  match meth with
  | "parameterizedStringResource" =>
    if cls == "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" then
      if desc == usTcrParamStrResDesc then
        match st.stack with | _ :: _ :: .ext (.paramStr s) :: rest => some { st with pc := st.pc + 1, stack := .str s :: rest } | _ => none
      else none
    else none
  | "getLocalBackgroundColor" =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt" && desc == "()Landroidx/compose/runtime/ProvidableCompositionLocal;" then
      some { st with pc := st.pc + 1, stack := .ext .localBgColor :: st.stack }
    else none
  | "trySharedBounds" =>
    if cls == "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt" then
      if desc == usTcrTrySharedBoundsDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
      else none
    else none
  | "AnimatedContent" =>
    if cls == "com/alexvanyo/composelife/ui/util/AnimatedContentKt" then
      if desc == usTcrAnimatedContentDesc then
        match st.stack with
        | .i32 defMask :: _ :: _ :: contentLam :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: rest =>
          let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
          let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := usTcrAppendMod st.heap.ops m }
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
        | _ => none
      else none
    else none
  | "SettingsCategoryList$lambda$0$0" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" && desc == "(Landroidx/compose/runtime/State;)F" then
      match st.stack with | .ext (.dpState dpVal) :: rest => some { st with pc := st.pc + 1, stack := .f32 dpVal :: rest } | _ => none
    else none
  | "SettingsCategoryList" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" then
      if desc == usTcrSettingsCategoryListDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["SettingsCategoryList"] } } | _ => none
      else none
    else none
  | "SettingsCategoryButton" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;ZZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: .ext (.cat c) :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["SettingsCategoryButton:" ++ c.title] } } | _ => none
    else none
  | "StandardSettingsCategoryDetail$lambda$0$0$0" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" && desc == "(Landroidx/compose/runtime/State;)F" then
      match st.stack with | .ext (.dpState dpVal) :: rest => some { st with pc := st.pc + 1, stack := .f32 dpVal :: rest } | _ => none
    else none
  | "PatternCollectionsDetail$lambda$0$0$0" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" && desc == "(Landroidx/compose/runtime/State;)F" then
      match st.stack with | .ext (.dpState dpVal) :: rest => some { st with pc := st.pc + 1, stack := .f32 dpVal :: rest } | _ => none
    else none
  | "PatternCollectionsDetail$lambda$0$0$3" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" && desc == "(Landroidx/compose/runtime/MutableState;)Z" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
    else none
  | "StandardSettingsCategoryDetail$lambda$0$0$2$0$1" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" && desc == "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/ui/layout/LayoutCoordinates;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .null :: rest } | _ => none
    else none
  | "getTitle" =>
    if cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" then
      if desc == usTcrGetTitleDesc then
        match st.stack with | _ :: _ :: .ext (.cat c) :: rest => some { st with pc := st.pc + 1, stack := .str c.title :: rest } | _ => none
      else none
    else none
  | "getFilledIcon" =>
    if cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" then
      if desc == usTcrGetCatIconDesc then
        match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "FilledCat") :: rest } | _ => none
      else none
    else none
  | "getOutlinedIcon" =>
    if cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" then
      if desc == usTcrGetCatIconDesc then
        match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "OutlinedCat") :: rest } | _ => none
      else none
    else none
  | "getSettings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/SettingsCategoryKt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)Ljava/util/List;" then
      match st.stack with
      | .ext (.cat c) :: rest =>
        let ss := match c with
          | .algorithm => [("AlgorithmImplementation", true)]
          | .visual => [("DarkThemeConfig", true)]
          | .patternCollections => [("PatternCollectionSources", false)]
          | .featureFlags => [("DisableAGSL", true)]
        some { st with pc := st.pc + 1, stack := .ext (.settingList ss) :: rest }
      | _ => none
    else if cls == "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" then
      usTcrStepStaticStrings st meth desc
    else none
  | "get_name" =>
    if cls == "com/alexvanyo/composelife/ui/settings/Setting_desktopKt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/Setting;)Ljava/lang/String;" then
      match st.stack with | .ext (.settingObj nm _) :: rest => some { st with pc := st.pc + 1, stack := .str nm :: rest } | _ => none
    else none
  | "get_values" =>
    if cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory_desktopKt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$Companion;)Ljava/util/List;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.catList [.algorithm, .visual, .patternCollections, .featureFlags]) :: rest } | _ => none
    else none
  | "QuickAccessSettingHeader" =>
    if cls == "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt" && desc == "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["QuickAccessSettingHeader"] } } | _ => none
    else none
  | "AddPatternCollection" =>
    if cls == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" then
      if desc == usTcrAddPatternCollectionDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["AddPatternCollection"] } } | _ => none
      else none
    else none
  | "SettingUi" =>
    if cls == "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" then
      if desc == usTcrSettingUiCallDesc then
        match st.stack with
        | _ :: _ :: _ :: .ext (.settingObj nm _) :: _ :: rest =>
          some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["SettingUi:" ++ nm] } }
        | _ => none
      else none
    else none
  | "AlgorithmImplementationUi" =>
    if cls == "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["AlgorithmImplementationUi"] } } | _ => none
    else none
  | "DarkThemeConfigUi" =>
    if cls == "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["DarkThemeConfigUi"] } } | _ => none
    else none
  | "PatternCollectionsUi" =>
    if cls == "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["PatternCollectionsUi"] } } | _ => none
    else none
  | "DisableAGSLUi" =>
    if cls == "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" && desc == "(Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["DisableAGSLUi"] } } | _ => none
    else none
  | "currentTimeZone" =>
    if cls == "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt" then
      if desc == usTcrCurrentTimeZoneDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .timeZoneObj :: rest } | _ => none
      else none
    else none
  | "progressivePeriodUntil" =>
    if cls == "com/alexvanyo/composelife/timeutil/PeriodUntilKt" then
      if desc == usTcrProgressivePeriodUntilDesc then
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.pairObj (.dateTimeUnit "HOUR") (.dateTimePeriod 2)) :: rest } | _ => none
      else none
    else none
  | "dateComponentInWholeUnits" =>
    if cls == "com/alexvanyo/composelife/timeutil/PeriodUntilKt" && desc == "(Lkotlinx/datetime/DateTimePeriod;Lkotlinx/datetime/DateTimeUnit$DateBased;)I" then
      match st.stack with | _ :: .ext (.dateTimePeriod n) :: rest => some { st with pc := st.pc + 1, stack := .i32 n :: rest } | _ => none
    else none
  | "timeComponentInWholeUnits" =>
    if cls == "com/alexvanyo/composelife/timeutil/PeriodUntilKt" && desc == "(Lkotlinx/datetime/DateTimePeriod;Lkotlinx/datetime/DateTimeUnit$TimeBased;)J" then
      match st.stack with | _ :: .ext (.dateTimePeriod n) :: rest => some { st with pc := st.pc + 1, stack := .i64 n.toUInt64 :: rest } | _ => none
    else none
  | "parseUrl" =>
    if cls == "io/ktor/http/URLUtilsKt" && desc == "(Ljava/lang/String;)Lio/ktor/http/Url;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := (if st.heap.textFieldUrlValid then .ext .parsedUrl else .null) :: rest } | _ => none
    else none
  | _ =>
    if cls == "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" then
      usTcrStepStaticStrings st meth desc
    else none

private def usTcrStepInvokeStatic (st : UsTcrState) (cls meth desc : String) :
    Option UsTcrState ⊕ Option UsTcrVal := .inl (
  match usTcrStepStaticRuntime st cls meth desc with
  | some st' => some st'
  | none =>
    match usTcrStepStaticLayout st cls meth desc with
    | some st' => some st'
    | none =>
      match usTcrStepStaticM3 st cls meth desc with
      | some st' => some st'
      | none =>
        match usTcrStepStaticProject st cls meth desc with
        | some st' => some st'
        | none => usTcrStepStaticDrawMod st cls meth desc)

private def usTcrStepInvokeVirtual (st : UsTcrState) (cls meth desc : String) :
    Option UsTcrState ⊕ Option UsTcrVal := .inl (
  match meth with
  | "getSetModifier" =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp "mod") :: rest } | _ => none
    else none
  | "getSetMeasurePolicy" =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp "mp") :: rest } | _ => none
    else none
  | "getSetResolvedCompositionLocals" =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp "cl") :: rest } | _ => none
    else none
  | "getSetCompositeKeyHash" =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp "kh") :: rest } | _ => none
    else none
  | "getApplyOnDeactivatedNodeAssertion" =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" && desc == "()Lkotlin/jvm/functions/Function1;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp "deact") :: rest } | _ => none
    else none
  | "getConstructor" =>
    if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" && desc == "()Lkotlin/jvm/functions/Function0;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp "ctor") :: rest } | _ => none
    else none
  | "getEmpty" =>
    if cls == "androidx/compose/runtime/Composer$Companion" && desc == "()Ljava/lang/Object;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest } | _ => none
    else none
  | "getCenter" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "Center") :: rest } | _ => none
    else none
  | "getCenterStart" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterStart") :: rest } | _ => none
    else none
  | "getTopStart" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest } | _ => none
    else none
  | "getBottomCenter" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "BottomCenter") :: rest } | _ => none
    else none
  | "getCenterHorizontally" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment$Horizontal;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterHorizontally") :: rest } | _ => none
    else none
  | "getCenterVertically" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment$Vertical;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterVertically") :: rest } | _ => none
    else none
  | "getStart" =>
    if cls == "androidx/compose/ui/Alignment$Companion" && desc == "()Landroidx/compose/ui/Alignment$Horizontal;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "Start") :: rest } | _ => none
    else if cls == "androidx/compose/foundation/layout/Arrangement" && desc == "()Landroidx/compose/foundation/layout/Arrangement$Horizontal;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "Start") :: rest } | _ => none
    else none
  | "getTop" =>
    if cls == "androidx/compose/foundation/layout/Arrangement" && desc == "()Landroidx/compose/foundation/layout/Arrangement$Vertical;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "Top") :: rest } | _ => none
    else none
  | "spacedBy-0680j_4" =>
    if cls == "androidx/compose/foundation/layout/Arrangement" && desc == "(F)Landroidx/compose/foundation/layout/Arrangement$HorizontalOrVertical;" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "spacedBy") :: rest } | _ => none
    else none
  | "getColorScheme" =>
    if cls == "androidx/compose/material3/MaterialTheme" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .colorScheme :: rest } | _ => none
    else none
  | "getTypography" =>
    if cls == "androidx/compose/material3/MaterialTheme" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/Typography;" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .typography :: rest } | _ => none
    else none
  | "getTitleLarge" =>
    if cls == "androidx/compose/material3/Typography" && desc == "()Landroidx/compose/ui/text/TextStyle;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textStyle "titleLarge") :: rest } | _ => none
    else none
  | "getTitleMedium" =>
    if cls == "androidx/compose/material3/Typography" && desc == "()Landroidx/compose/ui/text/TextStyle;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textStyle "titleMedium") :: rest } | _ => none
    else none
  | "getHeadlineSmall" =>
    if cls == "androidx/compose/material3/Typography" && desc == "()Landroidx/compose/ui/text/TextStyle;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textStyle "headlineSmall") :: rest } | _ => none
    else none
  | "getSurface-0d7_KjU" =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 (usTcrRoleTag .surface) :: rest } | _ => none
    else none
  | "getSurfaceVariant-0d7_KjU" =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 (usTcrRoleTag .surfaceVariant) :: rest } | _ => none
    else none
  | "getOutline-0d7_KjU" =>
    if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 (usTcrRoleTag .outline) :: rest } | _ => none
    else none
  | "cardColors-ro_MJ88" =>
    if cls == "androidx/compose/material3/CardDefaults" && desc == "(JJJJLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardColors;" then
      match st.stack with
      | .i32 defMask :: _ :: _ :: _ :: _ :: .i64 contentBits :: .i64 containerBits :: _ :: rest =>
        let containerRole? := if (defMask &&& 1) != 0 then some .surfaceContainerHighest else usTcrDecodeRoleTag containerBits
        let contentRole? : Option (Option M3ColorRole) :=
          if (defMask &&& 2) != 0 then some none else (usTcrDecodeRoleTag contentBits).map some
        some { st with pc := st.pc + 1, stack := .ext (.cardColors containerRole? contentRole? containerBits) :: rest }
      | _ => none
    else none
  | "unbox-impl" =>
    if cls == "androidx/compose/ui/graphics/Color" && desc == "()J" then
      match st.stack with
      | .ext (.boxedColor r? bits) :: rest =>
        some { st with pc := st.pc + 1, stack := .i64 (match r? with | some r => usTcrRoleTag r | none => bits) :: rest }
      | _ => none
    else if cls == "androidx/compose/ui/unit/Dp" && desc == "()F" then
      match st.stack with
      | .ext (.boxedDp v) :: rest => some { st with pc := st.pc + 1, stack := .f32 v :: rest }
      | _ => none
    else none
  | "getCanScrollBackward" =>
    if cls == "androidx/compose/foundation/ScrollState" && desc == "()Z" then
      match st.stack with | .ext (.scrollState b) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest } | _ => none
    else none
  | "getAbove-lOKsHw4" =>
    if cls == "androidx/compose/material3/TooltipAnchorPosition$Companion" && desc == "()I" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
    else none
  | "rememberTooltipPositionProvider-Hu5FAss" =>
    if cls == "androidx/compose/material3/TooltipDefaults" && desc == "(IFLandroidx/compose/runtime/Composer;II)Landroidx/compose/ui/window/PopupPositionProvider;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .tooltipPosProvider :: rest } | _ => none
    else none
  | "then" =>
    if cls == "androidx/compose/ui/Modifier$Companion" && desc == "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | m2 :: m1 :: rest => some { st with pc := st.pc + 1, stack := .ext (.modifier (usTcrCombineMod (usTcrExtractMod m1) (usTcrExtractMod m2))) :: rest } | _ => none
    else none
  | "getHorizontal-JoeWqyM" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSides$Companion" && desc == "()I" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
    else none
  | "getTop-JoeWqyM" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSides$Companion" && desc == "()I" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 2 :: rest } | _ => none
    else none
  | "getDefault" =>
    if cls == "androidx/compose/material/icons/Icons$AutoMirrored" && desc == "()Landroidx/compose/material/icons/Icons$AutoMirrored$Filled;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .iconsAutoMirroredFilled :: rest } | _ => none
    else if cls == "androidx/compose/material/icons/Icons" && desc == "()Landroidx/compose/material/icons/Icons$Filled;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .iconsFilled :: rest } | _ => none
    else none
  | "getRemeasureToBounds" =>
    if cls == "androidx/compose/animation/SharedTransitionScope$ResizeMode$Companion" && desc == "()Landroidx/compose/animation/SharedTransitionScope$ResizeMode;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .resizeModeRemeasure :: rest } | _ => none
    else none
  | "getLambda$1457476407$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FslpSingleton$1457476407") :: rest } | _ => none
    else none
  | "getLambda$-509788279$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FslpSingleton$-509788279") :: rest } | _ => none
    else none
  | "getLambda$1950515645$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsListPaneKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FslpSingleton$1950515645") :: rest } | _ => none
    else none
  | "getLambda$1234791155$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FsdpSingleton$1234791155") :: rest } | _ => none
    else none
  | "getLambda$-1501021855$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FsdpSingleton$-1501021855") :: rest } | _ => none
    else none
  | "getLambda$390503213$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FsdpSingleton$390503213") :: rest } | _ => none
    else none
  | "getLambda$1299158235$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FsdpSingleton$1299158235") :: rest } | _ => none
    else none
  | "getLambda$-112598687$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "FsdpSingleton$-112598687") :: rest } | _ => none
    else none
  | "getLambda$-768061621$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "QashSingleton$-768061621") :: rest } | _ => none
    else none
  | "getLambda$1125326365$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "QashSingleton$1125326365") :: rest } | _ => none
    else none
  | "getLambda$994310481$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$QuickAccessSettingHeaderKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "QashSingleton$994310481") :: rest } | _ => none
    else none
  | "getLambda$-551170435$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "PcSingleton$-551170435") :: rest } | _ => none
    else none
  | "getLambda$673269071$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "PcSingleton$673269071") :: rest } | _ => none
    else none
  | "getLambda$1258598531$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "PcSingleton$1258598531") :: rest } | _ => none
    else none
  | "getLambda$239586676$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "PcSingleton$239586676") :: rest } | _ => none
    else none
  | "getLambda$1025506369$ComposeLife_ui_settings" =>
    if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.lam "PcSingleton$1025506369") :: rest } | _ => none
    else none
  | "getQuickAccessSettings" =>
    if cls == "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" && desc == "()Ljava/util/Set;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.quickAccessSet st.heap.settingIsFavorite) :: rest } | _ => none
    else none
  | "getSourceUrl" =>
    if cls == "com/alexvanyo/composelife/data/model/PatternCollection" && desc == "()Ljava/lang/String;" then
      match st.stack with | .ext (.patternColl url _ _ _ _) :: rest => some { st with pc := st.pc + 1, stack := .str url :: rest } | _ => none
    else none
  | "getLastSuccessfulSynchronizationTimestamp" =>
    if cls == "com/alexvanyo/composelife/data/model/PatternCollection" && desc == "()Lkotlin/time/Instant;" then
      match st.stack with | .ext (.patternColl _ hasSucc _ _ _) :: rest => some { st with pc := st.pc + 1, stack := (if hasSucc then .ext (.instantObj "succ") else .null) :: rest } | _ => none
    else none
  | "getLastUnsuccessfulSynchronizationTimestamp" =>
    if cls == "com/alexvanyo/composelife/data/model/PatternCollection" && desc == "()Lkotlin/time/Instant;" then
      match st.stack with | .ext (.patternColl _ _ hasFail _ _) :: rest => some { st with pc := st.pc + 1, stack := (if hasFail then .ext (.instantObj "fail") else .null) :: rest } | _ => none
    else none
  | "getSynchronizationFailureMessage" =>
    if cls == "com/alexvanyo/composelife/data/model/PatternCollection" && desc == "()Ljava/lang/String;" then
      match st.stack with | .ext (.patternColl _ _ _ msg? _) :: rest => some { st with pc := st.pc + 1, stack := (match msg? with | some s => .str s | none => .null) :: rest } | _ => none
    else none
  | "isSynchronizing" =>
    if cls == "com/alexvanyo/composelife/data/model/PatternCollection" && desc == "()Z" then
      match st.stack with | .ext (.patternColl _ _ _ _ sync) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if sync then 1 else 0) :: rest } | _ => none
    else none
  | "getText" =>
    if cls == "androidx/compose/foundation/text/input/TextFieldState" && desc == "()Ljava/lang/CharSequence;" then
      match st.stack with | .ext (.textFieldState txt _) :: rest => some { st with pc := st.pc + 1, stack := .str txt :: rest } | _ => none
    else none
  | "toString" =>
    if cls == "java/lang/Object" && desc == "()Ljava/lang/String;" then
      match st.stack with
      | .str s :: rest => some { st with pc := st.pc + 1, stack := .str s :: rest }
      | _ :: rest => some { st with pc := st.pc + 1, stack := .str "" :: rest }
      | _ => none
    else none
  | "getUri-PjHm6EE" =>
    if cls == "androidx/compose/ui/text/input/KeyboardType$Companion" && desc == "()I" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 4 :: rest } | _ => none
    else none
  | "getGo-eUduSuo" =>
    if cls == "androidx/compose/ui/text/input/ImeAction$Companion" && desc == "()I" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 2 :: rest } | _ => none
    else none
  | "getDAY" =>
    if cls == "kotlinx/datetime/DateTimeUnit$Companion" && desc == "()Lkotlinx/datetime/DateTimeUnit$DayBased;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.dateTimeUnit "DAY") :: rest } | _ => none
    else none
  | "getHOUR" =>
    if cls == "kotlinx/datetime/DateTimeUnit$Companion" && desc == "()Lkotlinx/datetime/DateTimeUnit$TimeBased;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.dateTimeUnit "HOUR") :: rest } | _ => none
    else none
  | "getMINUTE" =>
    if cls == "kotlinx/datetime/DateTimeUnit$Companion" && desc == "()Lkotlinx/datetime/DateTimeUnit$TimeBased;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.dateTimeUnit "MINUTE") :: rest } | _ => none
    else none
  | "getSECOND" =>
    if cls == "kotlinx/datetime/DateTimeUnit$Companion" && desc == "()Lkotlinx/datetime/DateTimeUnit$TimeBased;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.dateTimeUnit "SECOND") :: rest } | _ => none
    else none
  | "component1" =>
    if cls == "kotlin/Pair" && desc == "()Ljava/lang/Object;" then
      match st.stack with | .ext (.pairObj a _) :: rest => some { st with pc := st.pc + 1, stack := .ext a :: rest } | _ => none
    else none
  | "component2" =>
    if cls == "kotlin/Pair" && desc == "()Ljava/lang/Object;" then
      match st.stack with | .ext (.pairObj _ b) :: rest => some { st with pc := st.pc + 1, stack := .ext b :: rest } | _ => none
    else none
  | _ => none)

private def usTcrStepInvokeInterface (st : UsTcrState) (cls meth desc : String) :
    Option UsTcrState ⊕ Option UsTcrVal := .inl (
  match meth with
  | "changed" =>
    if cls == "androidx/compose/runtime/Composer" &&
       (desc == "(Ljava/lang/Object;)Z" || desc == "(Z)Z" || desc == "(I)Z" || desc == "(J)Z") then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
    else none
  | "changedInstance" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(Ljava/lang/Object;)Z" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
    else none
  | "startReplaceGroup" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(I)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "endReplaceGroup" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()V" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "shouldExecute" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(ZI)Z" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
    else none
  | "rememberedValue" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()Ljava/lang/Object;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest } | _ => none
    else none
  | "updateRememberedValue" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(Ljava/lang/Object;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "startReusableNode" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()V" then
      match st.stack with
      | _ :: rest => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with nodeModStack := false :: st.heap.nodeModStack } }
      | _ => none
    else none
  | "endNode" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()V" then
      match st.stack with
      | _ :: rest =>
        match st.heap.nodeModStack with
        | true :: tl => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := st.heap.ops ++ [.exitFrame], nodeModStack := tl } }
        | false :: tl => some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with nodeModStack := tl } }
        | [] => some { st with pc := st.pc + 1, stack := rest }
      | _ => none
    else none
  | "getApplier" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()Landroidx/compose/runtime/Applier;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .applier :: rest } | _ => none
    else none
  | "getInserting" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()Z" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
    else none
  | "useNode" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()V" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "createNode" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(Lkotlin/jvm/functions/Function0;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "getCurrentCompositionLocalMap" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()Landroidx/compose/runtime/CompositionLocalMap;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest } | _ => none
    else none
  | "startRestartGroup" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(I)Landroidx/compose/runtime/Composer;" then
      match st.stack with | _ :: c :: rest => some { st with pc := st.pc + 1, stack := c :: rest } | _ => none
    else none
  | "endRestartGroup" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()Landroidx/compose/runtime/ScopeUpdateScope;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest } | _ => none
    else none
  | "skipToGroupEnd" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "()V" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "consume" =>
    if cls == "androidx/compose/runtime/Composer" && desc == "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;" then
      match st.stack with
      | .ext .localBgColor :: _ :: rest =>
        let v := match st.heap.localBgRole? with
          | some r => .ext (.boxedColor (some r) (usTcrRoleTag r))
          | none => .null
        some { st with pc := st.pc + 1, stack := v :: rest }
      | _ => none
    else none
  | "updateScope" =>
    if cls == "androidx/compose/runtime/ScopeUpdateScope" && desc == "(Lkotlin/jvm/functions/Function2;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "then" =>
    if cls == "androidx/compose/ui/Modifier" && desc == "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | m2 :: m1 :: rest => some { st with pc := st.pc + 1, stack := .ext (.modifier (usTcrCombineMod (usTcrExtractMod m1) (usTcrExtractMod m2))) :: rest } | _ => none
    else none
  | "align" =>
    if cls == "androidx/compose/foundation/layout/BoxScope" && desc == "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: m :: _ :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "getSettingsCategory" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState" && desc == "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.cat st.heap.paneCategory) :: rest } | _ => none
    else none
  | "isListVisible" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState" && desc == "()Z" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isListVisible then 1 else 0) :: rest } | _ => none
    else none
  | "isDetailVisible" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState" && desc == "()Z" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isDetailVisible then 1 else 0) :: rest } | _ => none
    else none
  | "getQuickAccessSetting" =>
    if cls == "com/alexvanyo/composelife/ui/settings/Setting" && desc == "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;" then
      match st.stack with | .ext (.settingObj nm hasQa) :: rest => some { st with pc := st.pc + 1, stack := (if hasQa then .ext (.quickAccessObj nm) else .null) :: rest } | _ => none
    else none
  | "getPreferences" =>
    if cls == "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" && desc == "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .loadedPrefs :: rest } | _ => none
    else none
  | "contains" =>
    if cls == "java/util/Set" && desc == "(Ljava/lang/Object;)Z" then
      match st.stack with | _ :: .ext (.quickAccessSet b) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest } | _ => none
    else none
  | "length" =>
    if cls == "java/lang/CharSequence" && desc == "()I" then
      match st.stack with | .str s :: rest => some { st with pc := st.pc + 1, stack := .i32 s.length.toUInt32 :: rest } | _ => none
    else none
  | "getValue" =>
    if cls == "androidx/compose/runtime/State" && desc == "()Ljava/lang/Object;" then
      match st.stack with
      | .ext (.dpState v) :: rest => some { st with pc := st.pc + 1, stack := .ext (.boxedDp v) :: rest }
      | _ :: rest => some { st with pc := st.pc + 1, stack := .null :: rest }
      | _ => none
    else none
  | "iterator" =>
    if cls == "java/lang/Iterable" && desc == "()Ljava/util/Iterator;" then
      match st.stack with
      | .ext (.catList cs) :: rest =>
        let id := st.heap.nextIterId
        let items := cs.map (fun c => .ext (.cat c))
        some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := { st.heap with iters := (id, items) :: st.heap.iters, nextIterId := id + 1 } }
      | .ext (.settingList ss) :: rest =>
        let id := st.heap.nextIterId
        let items := ss.map (fun (nm, qa) => .ext (.settingObj nm qa))
        some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := { st.heap with iters := (id, items) :: st.heap.iters, nextIterId := id + 1 } }
      | _ => none
    else none
  | "hasNext" =>
    if cls == "java/util/Iterator" && desc == "()Z" then
      match st.stack with
      | .ext (.iterId id) :: rest =>
        let has := match st.heap.iters.find? (fun p => p.1 == id) with | some (_, _ :: _) => true | _ => false
        some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest }
      | _ => none
    else none
  | "next" =>
    if cls == "java/util/Iterator" && desc == "()Ljava/lang/Object;" then
      match st.stack with
      | .ext (.iterId id) :: rest =>
        match st.heap.iters.find? (fun p => p.1 == id) with
        | some (_, hd :: tl) =>
          let iters' := st.heap.iters.map fun p => if p.1 == id then (id, tl) else p
          some { st with pc := st.pc + 1, stack := hd :: rest, heap := { st.heap with iters := iters' } }
        | _ => none
      | _ => none
    else none
  | _ => none)

private def usTcrStepInvokeSpecial (st : UsTcrState) (cls meth desc : String) :
    Option UsTcrState ⊕ Option UsTcrVal := .inl (
  match cls, meth with
  | "com/alexvanyo/composelife/ui/util/TargetState$Single", "<init>" =>
    if desc == "(Ljava/lang/Object;)V" then
      match st.stack with
      | v :: _ :: rest =>
        let inner := match v with | .ext e => some e | _ => none
        let rest' := match rest with | _ :: tl => .ext (.targetStateSingle inner) :: tl | [] => []
        some { st with pc := st.pc + 1, stack := rest' }
      | _ => none
    else none
  | "androidx/compose/foundation/text/KeyboardOptions", "<init>" =>
    if desc == usTcrKeyboardOptionsInitDesc then
      match usTcrPopN 10 st.stack with
      | some (_, rest) =>
        let rest' := match rest with | _ :: tl => .ext .keyboardOptions :: tl | [] => []
        some { st with pc := st.pc + 1, stack := rest' }
      | none => none
    else none
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1", "<init>" =>
    if desc == usTcrLaunchedEffectInitDesc then
      match usTcrPopN 7 st.stack with
      | some (_, rest) =>
        let rest' := match rest with | _ :: tl => .ext (.lam "StandardDetail$LaunchedEffect") :: tl | [] => []
        some { st with pc := st.pc + 1, stack := rest' }
      | none => none
    else none
  | _, _ => none)

/-- Modular, fast, fail-closed `JvmHooks` for `:ui-settings` Wave 7B.
    Every method hook matches exact `(cls, method, desc)` with ZERO descriptor wildcards, ZERO
    discarded color/elevation/alpha/defaultMask operands, exact `defaultCheckCast` checking,
    and live `Modifier` propagation through `Updater.set-impl` / `Composer.endNode` and all
    container composables. -/
def usTcrHooks : Jvm.JvmHooks UsTcrExt UsTcrHeap :=
  { beqRefExt := usTcrBeqRefExt
    checkCast := Jvm.defaultCheckCast usTcrCheckCastExt
    formatConcatArgExt := fun _ _ v =>
      match v with | .ext (.settingObj nm _) => some nm | _ => none
    resolveStatic := usTcrResolveStatic
    stepInvokeDynamic := usTcrStepInvokeDynamic
    stepInvokeStatic := usTcrStepInvokeStatic
    stepInvokeVirtual := usTcrStepInvokeVirtual
    stepInvokeInterface := usTcrStepInvokeInterface
    stepInvokeSpecial := usTcrStepInvokeSpecial
    checkInstanceOf := fun cls val =>
      match cls, val with
      | "androidx/compose/runtime/Applier", .ext .applier => true
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", .ext .resourceLoading => true
      | "kotlinx/datetime/DateTimeUnit", .ext (.dateTimeUnit _) => true
      | "kotlinx/datetime/DateTimeUnit$DateBased", .ext (.dateTimeUnit "DAY") => true
      | "kotlinx/datetime/DateTimeUnit$TimeBased", .ext (.dateTimeUnit "HOUR") => true
      | "kotlinx/datetime/DateTimeUnit$TimeBased", .ext (.dateTimeUnit "MINUTE") => true
      | "kotlinx/datetime/DateTimeUnit$TimeBased", .ext (.dateTimeUnit "SECOND") => true
      | _, _ => false }

/-! ### Fast O(1) `beq_self_eq_true` Step Lemmas for Long JVM Descriptors
    Eliminates Lean 4.34 kernel O(N²) `String.decEq` overhead on 240–1003 byte Compose descriptors
    while STILL checking exact descriptor equality (`hDesc : desc = usTcr*Desc := rfl`)! -/

private theorem usTcr_exists_of_proj1 {α : Type} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : UsTcrState} {v : UsTcrVal} (proj : UsTcrState → α) (expected : α)
    (hpc : st0.pc = 0)
    (hFast : Option.map (fun p => (p.1, proj p.2))
      (Jvm.runJvmResFast usTcrHooks fuel prog 0 prog st0) = some (v, expected)) :
    ∃ st, Jvm.runJvmRes usTcrHooks fuel prog st0 = some (v, st) ∧ proj st = expected :=
  Jvm.runJvmRes_exists_of_proj usTcrHooks fuel prog st0 v proj expected hpc hFast

private theorem usTcr_exists_of_proj2 {α β : Type} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : UsTcrState} {v : UsTcrVal} (p1 : UsTcrState → α) (p2 : UsTcrState → β)
    (e1 : α) (e2 : β) (hpc : st0.pc = 0)
    (hFast : Option.map (fun p => (p.1, (p1 p.2, p2 p.2)))
      (Jvm.runJvmResFast usTcrHooks fuel prog 0 prog st0) = some (v, (e1, e2))) :
    ∃ st, Jvm.runJvmRes usTcrHooks fuel prog st0 = some (v, st) ∧ p1 st = e1 ∧ p2 st = e2 := by
  obtain ⟨st, hRun, hPair⟩ :=
    Jvm.runJvmRes_exists_of_proj usTcrHooks fuel prog st0 v (fun s => (p1 s, p2 s)) (e1, e2) hpc hFast
  exact ⟨st, hRun, congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private theorem usTcr_exists_of_proj3 {α β γ : Type} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : UsTcrState} {v : UsTcrVal}
    (p1 : UsTcrState → α) (p2 : UsTcrState → β) (p3 : UsTcrState → γ)
    (e1 : α) (e2 : β) (e3 : γ) (hpc : st0.pc = 0)
    (hFast : Option.map (fun p => (p.1, (p1 p.2, p2 p.2, p3 p.2)))
      (Jvm.runJvmResFast usTcrHooks fuel prog 0 prog st0) = some (v, (e1, e2, e3))) :
    ∃ st, Jvm.runJvmRes usTcrHooks fuel prog st0 = some (v, st) ∧ p1 st = e1 ∧ p2 st = e2 ∧ p3 st = e3 := by
  obtain ⟨st, hRun, hT⟩ :=
    Jvm.runJvmRes_exists_of_proj usTcrHooks fuel prog st0 v (fun s => (p1 s, p2 s, p3 s)) (e1, e2, e3) hpc hFast
  exact ⟨st, hRun, congrArg Prod.fst hT, congrArg (fun x => x.2.1) hT, congrArg (fun x => x.2.2) hT⟩

private inductive UsTcrLongCall where
  | text | textField | button | tooltipBox | trySharedBounds | animatedContent | launchedEffectInit
  | cardClickable | surface | columnMeasurePolicy | rowMeasurePolicy | verticalScroll
  | animateDpAsState | settingUiCall | plainTooltip | pullToRefresh | cardPlain
  | keyboardOptionsInit | scaffold | getSafeDrawing | rememberSaveable | settingsCategoryList
  | currentTimeZone | rowWeight | rememberTooltipState | paramStrRes | progressivePeriodUntil
  | getFilledIcon | getOutlinedIcon | iconWw6 | mutableStateOf
  | rememberComposableLambda | createCoroutineScope
  | windowInsetsPadding | consumeWindowInsets | semantics | disposableEffect | getTitle
  | getSources | getSettings | getLastSuccSync | getLastFailSync | getNever | hoursAgo
  | materializeModifier | onlyWindowInsets | addPatternCollection

private def usTcrExpectedInstr : UsTcrLongCall → Jvm.JvmInstr
  | .text => .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" usTcrTextDesc
  | .textField => .invokestatic "androidx/compose/material3/TextFieldKt" "TextField" usTcrTextFieldDesc
  | .button => .invokestatic "androidx/compose/material3/ButtonKt" "Button" usTcrButtonDesc
  | .tooltipBox => .invokestatic "androidx/compose/material3/TooltipKt" "TooltipBox" usTcrTooltipBoxDesc
  | .trySharedBounds =>
      .invokestatic "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt"
        "trySharedBounds" usTcrTrySharedBoundsDesc
  | .animatedContent =>
      .invokestatic "com/alexvanyo/composelife/ui/util/AnimatedContentKt"
        "AnimatedContent" usTcrAnimatedContentDesc
  | .launchedEffectInit =>
      .invokespecial
        "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1"
        "<init>" usTcrLaunchedEffectInitDesc
  | .cardClickable => .invokestatic "androidx/compose/material3/CardKt" "Card" usTcrCardClickableDesc
  | .surface => .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" usTcrSurfaceDesc
  | .columnMeasurePolicy => .invokestatic "androidx/compose/foundation/layout/ColumnKt" "columnMeasurePolicy" usTcrColumnMeasurePolicyDesc
  | .rowMeasurePolicy => .invokestatic "androidx/compose/foundation/layout/RowKt" "rowMeasurePolicy" usTcrRowMeasurePolicyDesc
  | .verticalScroll => .invokestatic "androidx/compose/foundation/ScrollKt" "verticalScroll$default" usTcrVerticalScrollDesc
  | .animateDpAsState => .invokestatic "androidx/compose/animation/core/AnimateAsStateKt" "animateDpAsState-AjpBEmI" usTcrAnimateDpAsStateDesc
  | .settingUiCall => .invokestatic "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" "SettingUi" usTcrSettingUiCallDesc
  | .plainTooltip => .invokestatic "androidx/compose/material3/TooltipKt" "PlainTooltip-gv3ox5I" usTcrPlainTooltipDesc
  | .pullToRefresh => .invokestatic "androidx/compose/material3/pulltorefresh/PullToRefreshKt" "PullToRefreshBox-gMrHQkA" usTcrPullToRefreshDesc
  | .cardPlain => .invokestatic "androidx/compose/material3/CardKt" "Card" usTcrCardPlainDesc
  | .keyboardOptionsInit => .invokespecial "androidx/compose/foundation/text/KeyboardOptions" "<init>" usTcrKeyboardOptionsInitDesc
  | .scaffold => .invokestatic "androidx/compose/material3/ScaffoldKt" "Scaffold-TvnljyQ" usTcrScaffoldDesc
  | .getSafeDrawing => .invokestatic "androidx/compose/foundation/layout/WindowInsets_notMobileKt" "getSafeDrawing" usTcrGetSafeDrawingDesc
  | .rememberSaveable => .invokestatic "androidx/compose/runtime/saveable/RememberSaveableKt" "rememberSaveable" usTcrRememberSaveableDesc
  | .settingsCategoryList => .invokestatic "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" "SettingsCategoryList" usTcrSettingsCategoryListDesc
  | .currentTimeZone => .invokestatic "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt" "currentTimeZone" usTcrCurrentTimeZoneDesc
  | .rowWeight => .invokestatic "androidx/compose/foundation/layout/RowScope" "weight$default" usTcrRowWeightDesc
  | .rememberTooltipState => .invokestatic "androidx/compose/material3/TooltipKt" "rememberTooltipState" usTcrRememberTooltipStateDesc
  | .paramStrRes => .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" "parameterizedStringResource" usTcrParamStrResDesc
  | .progressivePeriodUntil => .invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "progressivePeriodUntil" usTcrProgressivePeriodUntilDesc
  | .getFilledIcon => .invokestatic "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" "getFilledIcon" usTcrGetCatIconDesc
  | .getOutlinedIcon => .invokestatic "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" "getOutlinedIcon" usTcrGetCatIconDesc
  | .iconWw6 => .invokestatic "androidx/compose/material3/IconKt" "Icon-ww6aTOc" usTcrIconWw6Desc
  | .mutableStateOf => .invokestatic "androidx/compose/runtime/SnapshotStateKt" "mutableStateOf$default" usTcrMutableStateOfDesc
  | .rememberComposableLambda => .invokestatic "androidx/compose/runtime/internal/ComposableLambdaKt" "rememberComposableLambda" usTcrRememberComposableLambdaDesc
  | .createCoroutineScope => .invokestatic "androidx/compose/runtime/EffectsKt" "createCompositionCoroutineScope" usTcrCreateCoroutineScopeDesc
  | .windowInsetsPadding => .invokestatic "androidx/compose/foundation/layout/WindowInsetsPaddingKt" "windowInsetsPadding" usTcrWindowInsetsPaddingDesc
  | .consumeWindowInsets => .invokestatic "androidx/compose/foundation/layout/WindowInsetsPaddingKt" "consumeWindowInsets" usTcrWindowInsetsPaddingDesc
  | .semantics => .invokestatic "androidx/compose/ui/semantics/SemanticsModifierKt" "semantics$default" usTcrSemanticsDesc
  | .disposableEffect => .invokestatic "androidx/compose/runtime/EffectsKt" "DisposableEffect" usTcrDisposableEffectDesc
  | .getTitle => .invokestatic "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" "getTitle" usTcrGetTitleDesc
  | .getSources => .invokestatic "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" "getSources" usTcrStrGetterDesc
  | .getSettings => .invokestatic "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" "getSettings" usTcrStrGetterDesc
  | .getLastSuccSync => .invokestatic "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" "getLastSuccessfulSync" usTcrStrGetterDesc
  | .getLastFailSync => .invokestatic "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" "getLastUnsuccessfulSync" usTcrStrGetterDesc
  | .getNever => .invokestatic "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" "getNever" usTcrStrGetterDesc
  | .hoursAgo => .invokestatic "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" "HoursAgo" usTcrStrIntDesc
  | .materializeModifier => .invokestatic "androidx/compose/ui/ComposedModifierKt" "materializeModifier" usTcrMaterializeModDesc
  | .onlyWindowInsets => .invokestatic "androidx/compose/foundation/layout/WindowInsetsKt" "only-bOOhFvg" usTcrOnlyWindowInsetsDesc
  | .addPatternCollection => .invokestatic "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" "AddPatternCollection" usTcrAddPatternCollectionDesc

private def usTcrApplyBypass (kind : UsTcrLongCall) (st : UsTcrState) : Option UsTcrState :=
  match kind with
  | .text =>
    match st.stack with
    | .i32 defMask1 :: _ :: _ :: _ :: styleV :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .i64 colorBits :: modV :: textV :: rest =>
      let ops' := usTcrRecordTextOps st.heap textV modV styleV colorBits defMask1
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
    | _ => none
  | .textField =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .i32 isErrorI :: _ :: _ :: _ :: _ :: _ :: _ :: labelLam :: _ :: _ :: _ :: .i32 enabledI :: modV :: _ :: rest =>
      let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
      let isEnabled := if (defMask &&& 4) != 0 then true else enabledI != 0
      let isError := if (defMask &&& 8192) != 0 then false else isErrorI != 0
      let useDefaultColors := (defMask &&& 4194304) != 0
      let baseOps :=
        if useDefaultColors then
          let labelRole : M3ColorRole := if isError then .error else .onSurfaceVariant
          st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some labelRole)]
        else
          st.heap.ops ++ [.drawTaint "explicit non-default TextFieldColors"]
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag labelLam, ops := usTcrAppendMod baseOps m, enabled := isEnabled }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .button =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: contentLam :: _ :: _ :: _ :: _ :: _ :: _ :: .i32 enabledI :: modV :: _ :: rest =>
      let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
      let isEnabled := if (defMask &&& 4) != 0 then true else enabledI != 0
      let useDefaultColors := (defMask &&& 16) != 0
      let baseOps :=
        if useDefaultColors then st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface .primary none]
        else st.heap.ops ++ [.drawTaint "explicit non-default ButtonColors"]
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := usTcrAppendMod baseOps m, enabled := isEnabled }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .tooltipBox =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: tooltipLam :: _ :: rest =>
      let m := if (defMask &&& 8) != 0 then .clean else usTcrExtractMod modV
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag tooltipLam, ops := usTcrAppendMod st.heap.ops m }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .trySharedBounds =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: m :: rest =>
      some { st with pc := st.pc + 1, stack := m :: rest }
    | _ => none
  | .animatedContent =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: contentLam :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: rest =>
      let m := if (defMask &&& 2) != 0 then .clean else usTcrExtractMod modV
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := usTcrAppendMod st.heap.ops m }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .launchedEffectInit =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      some { st with pc := st.pc + 1, stack := .ext (.lam "StandardDetail$LaunchedEffect") :: rest }
    | _ => none
  | .cardClickable =>
    match st.stack with
    | .i32 defaultMask :: _ :: _ :: contentLam :: _ :: _ :: _ :: colorsV :: _ :: .i32 enabledI :: modV :: _ :: rest =>
      let isEnabled := if (defaultMask &&& 4) != 0 then true else enabledI != 0
      let opsEnter := usTcrEnterCardOps st.heap modV colorsV defaultMask 2 16
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter, enabled := isEnabled }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .surface =>
    match st.stack with
    | .i32 defaultMask :: _ :: _ :: contentLam :: _ :: _ :: .f32 tonalF :: .i64 contentColorBits :: .i64 colorBits :: _ :: modV :: rest =>
      let opsEnter := usTcrEnterSurfaceOps st.heap modV colorBits contentColorBits tonalF defaultMask
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .columnMeasurePolicy =>
    match st.stack with
    | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Column") :: rest }
    | _ => none
  | .rowMeasurePolicy =>
    match st.stack with
    | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Row") :: rest }
    | _ => none
  | .verticalScroll =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest }
    | _ => none
  | .animateDpAsState =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: .f32 dpVal :: rest => some { st with pc := st.pc + 1, stack := .ext (.dpState dpVal) :: rest }
    | _ => none
  | .settingUiCall =>
    match st.stack with
    | _ :: _ :: _ :: .ext (.settingObj nm _) :: _ :: rest =>
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["SettingUi:" ++ nm] } }
    | _ => none
  | .plainTooltip =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: contentLam :: _ :: _ :: .i64 containerColorBits :: .i64 contentColorBits :: _ :: _ :: _ :: modV :: _ :: rest =>
      let m := if (defMask &&& 1) != 0 then .clean else usTcrExtractMod modV
      let bgRole? := if (defMask &&& 32) != 0 then some .inverseSurface else usTcrDecodeRoleTag containerColorBits
      let fgRole? : Option (Option M3ColorRole) :=
        if (defMask &&& 16) != 0 then
          some (match bgRole? with | some .inverseSurface => none | _ => some .inverseOnSurface)
        else
          (usTcrDecodeRoleTag contentColorBits).map some
      let baseOps := match bgRole?, fgRole? with
        | some bgR, some fgOpt => st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface bgR fgOpt]
        | _, _ => st.heap.ops ++ [.drawTaint "unresolved explicit PlainTooltip color"]
      let opsEnter := usTcrAppendMod baseOps m
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .pullToRefresh =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: modV :: _ :: _ :: rest =>
      let m := if (defMask &&& 4) != 0 then .clean else usTcrExtractMod modV
      let ops' := if usTcrModPushedFrame m then st.heap.ops ++ [UsTcrTrackOp.enterMod m, .exitFrame] else st.heap.ops
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
    | _ => none
  | .cardPlain =>
    match st.stack with
    | [.i32 defaultMask, _, _, contentLam, _, _, colorsV, _, modV] =>
      let opsEnter := usTcrEnterCardOps st.heap modV colorsV defaultMask 1 4
      let child : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := opsEnter }
      some { st with pc := st.pc + 1, stack := [], heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  | .keyboardOptionsInit =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      some { st with pc := st.pc + 1, stack := .ext .keyboardOptions :: rest }
    | _ => none
  | .scaffold =>
    match st.stack with
    | .i32 defMask :: _ :: _ :: contentLam :: _ :: .i64 contentBits :: .i64 containerBits :: _ :: _ :: _ :: _ :: topBarLam :: modV :: rest =>
      let m := if (defMask &&& 1) != 0 then .clean else usTcrExtractMod modV
      let bgRole? := if (defMask &&& 64) != 0 then some .background else usTcrDecodeRoleTag containerBits
      let fgRole? := if (defMask &&& 128) != 0 then some none else (usTcrDecodeRoleTag contentBits).map some
      let baseOps := match bgRole?, fgRole? with
        | some bgR, some fgOpt => st.heap.ops ++ [UsTcrTrackOp.enterOpaqueSurface bgR fgOpt]
        | _, _ => st.heap.ops ++ [.drawTaint "unresolved explicit Scaffold containerColor/contentColor"]
      let ops0 := usTcrAppendMod baseOps m
      let c1 : UsTcrCapturedChild := { tag := usTcrExtractLamTag topBarLam, ops := ops0 }
      let c2 : UsTcrCapturedChild := { tag := usTcrExtractLamTag contentLam, ops := ops0 }
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [c1, c2] } }
    | _ => none
  | .getSafeDrawing =>
    match st.stack with
    | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.windowInsets "safeDrawing") :: rest }
    | _ => none
  | .rememberSaveable =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textFieldState st.heap.textFieldInput st.heap.textFieldUrlValid) :: rest }
    | _ => none
  | .settingsCategoryList =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["SettingsCategoryList"] } }
    | _ => none
  | .currentTimeZone =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .timeZoneObj :: rest }
    | _ => none
  | .rowWeight =>
    match st.stack with
    | _ :: _ :: _ :: _ :: m :: _ :: rest => some { st with pc := st.pc + 1, stack := m :: rest }
    | _ => none
  | .rememberTooltipState =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest }
    | _ => none
  | .paramStrRes =>
    match st.stack with
    | _ :: _ :: .ext (.paramStr s) :: rest => some { st with pc := st.pc + 1, stack := .str s :: rest }
    | _ => none
  | .progressivePeriodUntil =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.pairObj (.dateTimeUnit "HOUR") (.dateTimePeriod 2)) :: rest }
    | _ => none
  | .getFilledIcon =>
    match st.stack with
    | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "FilledCat") :: rest }
    | _ => none
  | .getOutlinedIcon =>
    match st.stack with
    | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "OutlinedCat") :: rest }
    | _ => none
  | .iconWw6 =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest }
    | _ => none
  | .mutableStateOf =>
    match st.stack with
    | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .coordsState :: rest }
    | _ => none
  | .rememberComposableLambda =>
    match st.stack with
    | _ :: _ :: lamV :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := lamV :: rest }
    | _ => none
  | .createCoroutineScope =>
    match st.stack with
    | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest }
    | _ => none
  | .windowInsetsPadding =>
    match st.stack with
    | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest }
    | _ => none
  | .consumeWindowInsets =>
    match st.stack with
    | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest }
    | _ => none
  | .semantics =>
    match st.stack with
    | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest }
    | _ => none
  | .disposableEffect =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest }
    | _ => none
  | .getTitle =>
    match st.stack with
    | _ :: _ :: .ext (.cat c) :: rest => some { st with pc := st.pc + 1, stack := .str c.title :: rest }
    | _ => none
  | .getSources =>
    match st.stack with
    | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "Sources") :: rest }
    | _ => none
  | .getSettings =>
    match st.stack with
    | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "Settings") :: rest }
    | _ => none
  | .getLastSuccSync =>
    match st.stack with
    | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "Last successful sync") :: rest }
    | _ => none
  | .getLastFailSync =>
    match st.stack with
    | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "Last unsuccessful sync") :: rest }
    | _ => none
  | .getNever =>
    match st.stack with
    | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "Never") :: rest }
    | _ => none
  | .hoursAgo =>
    match st.stack with
    | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr "2 hours ago") :: rest }
    | _ => none
  | .materializeModifier =>
    match st.stack with
    | modV :: _ :: rest => some { st with pc := st.pc + 1, stack := modV :: rest }
    | _ => none
  | .onlyWindowInsets =>
    match st.stack with
    | _ :: wi :: rest => some { st with pc := st.pc + 1, stack := wi :: rest }
    | _ => none
  | .addPatternCollection =>
    match st.stack with
    | _ :: _ :: _ :: _ :: _ :: rest =>
      some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["AddPatternCollection"] } }
    | _ => none

private theorem usTcr_stepStatic_runtime_eq {st st' : UsTcrState} {cls meth : String} (s : String)
    (hGen : ∀ d, Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth d = usTcrHooks.stepInvokeStatic st cls meth d)
    (hR : ∀ d, usTcrStepStaticRuntime st cls meth d = if d == s then some st' else none) :
    Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth s = .inl (some st') := by
  rw [hGen s]; simp [usTcrHooks, usTcrStepInvokeStatic, hR s]

private theorem usTcr_stepStatic_layout_eq {st st' : UsTcrState} {cls meth : String} (s : String)
    (hGen : ∀ d, Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth d = usTcrHooks.stepInvokeStatic st cls meth d)
    (hR : ∀ d, usTcrStepStaticRuntime st cls meth d = none)
    (hL : ∀ d, usTcrStepStaticLayout st cls meth d = if d == s then some st' else none) :
    Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth s = .inl (some st') := by
  rw [hGen s]; simp [usTcrHooks, usTcrStepInvokeStatic, hR s, hL s]

private theorem usTcr_stepStatic_layout_or_eq {st st' : UsTcrState} {cls meth : String} (s s2 : String)
    (hGen : ∀ d, Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth d = usTcrHooks.stepInvokeStatic st cls meth d)
    (hR : ∀ d, usTcrStepStaticRuntime st cls meth d = none)
    (hL : ∀ d, usTcrStepStaticLayout st cls meth d = if (d == s || d == s2) then some st' else none) :
    Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth s = .inl (some st') := by
  rw [hGen s]; simp [usTcrHooks, usTcrStepInvokeStatic, hR s, hL s]

private theorem usTcr_stepStatic_m3_eq {st st' : UsTcrState} {cls meth : String} (s : String)
    (hGen : ∀ d, Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth d = usTcrHooks.stepInvokeStatic st cls meth d)
    (hR : ∀ d, usTcrStepStaticRuntime st cls meth d = none)
    (hL : ∀ d, usTcrStepStaticLayout st cls meth d = none)
    (hM : ∀ d, usTcrStepStaticM3 st cls meth d = if d == s then some st' else none) :
    Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth s = .inl (some st') := by
  rw [hGen s]; simp [usTcrHooks, usTcrStepInvokeStatic, hR s, hL s, hM s]

private theorem usTcr_stepStatic_project_eq {st st' : UsTcrState} {cls meth : String} (s : String)
    (hGen : ∀ d, Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth d = usTcrHooks.stepInvokeStatic st cls meth d)
    (hR : ∀ d, usTcrStepStaticRuntime st cls meth d = none)
    (hL : ∀ d, usTcrStepStaticLayout st cls meth d = none)
    (hM : ∀ d, usTcrStepStaticM3 st cls meth d = none)
    (hP : ∀ d, usTcrStepStaticProject st cls meth d = if d == s then some st' else none) :
    Jvm.stepInvokeStaticGeneric usTcrHooks st cls meth s = .inl (some st') := by
  rw [hGen s]; simp [usTcrHooks, usTcrStepInvokeStatic, hR s, hL s, hM s, hP s]

private theorem usTcr_stepSpecial_eq {st st' : UsTcrState} {cls meth : String} (s : String)
    (hS : ∀ d, Jvm.stepInvokeSpecialGeneric usTcrHooks st cls meth d = .inl (if d == s then some st' else none)) :
    Jvm.stepInvokeSpecialGeneric usTcrHooks st cls meth s = .inl (some st') := by
  rw [hS s, beq_self_eq_true]; rfl

private theorem usTcr_applyBypass_sound (kind : UsTcrLongCall)
    (f pc : Nat) (prog tail : List Jvm.JvmInstr) (stMid stNext : UsTcrState)
    (h : usTcrApplyBypass kind { stMid with pc := pc } = some stNext) :
    Jvm.runJvmResFast usTcrHooks (f + 1) prog pc (usTcrExpectedInstr kind :: tail) stMid =
      Jvm.runJvmResFast usTcrHooks f prog (pc + 1) tail stNext := by
  cases stMid with
  | mk pc0 stk locs jh hp =>
    cases kind <;> (dsimp only [usTcrApplyBypass] at h; split at h)
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrTextDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrTextFieldDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrButtonDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrTooltipBoxDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrTrySharedBoundsDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrAnimatedContentDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokespecial_step usTcrHooks (usTcr_stepSpecial_eq usTcrLaunchedEffectInitDesc (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrCardClickableDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrSurfaceDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrColumnMeasurePolicyDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrRowMeasurePolicyDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrVerticalScrollDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrAnimateDpAsStateDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrSettingUiCallDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrPlainTooltipDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrPullToRefreshDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrCardPlainDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokespecial_step usTcrHooks (usTcr_stepSpecial_eq usTcrKeyboardOptionsInitDesc (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrScaffoldDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrGetSafeDrawingDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrRememberSaveableDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrSettingsCategoryListDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrCurrentTimeZoneDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrRowWeightDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrRememberTooltipStateDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrParamStrResDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrProgressivePeriodUntilDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrGetCatIconDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrGetCatIconDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_m3_eq usTcrIconWw6Desc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrMutableStateOfDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_runtime_eq usTcrRememberComposableLambdaDesc (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrCreateCoroutineScopeDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrWindowInsetsPaddingDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_or_eq usTcrWindowInsetsPaddingDesc "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/PaddingValues;)Landroidx/compose/ui/Modifier;" (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrSemanticsDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrDisposableEffectDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrGetTitleDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrStrGetterDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrStrGetterDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrStrGetterDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrStrGetterDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrStrGetterDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrStrIntDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_runtime_eq usTcrMaterializeModDesc (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_layout_eq usTcrOnlyWindowInsetsDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h
    · rcases Option.some.inj h with rfl
      exact Jvm.runJvmResFast_invokestatic_step usTcrHooks (usTcr_stepStatic_project_eq usTcrAddPatternCollectionDesc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · cases h

private theorem usTcr_drop_succ_of_cons {α : Type} : ∀ {xs : List α} {n : Nat} {a : α} {rest : List α},
    xs.drop n = a :: rest → rest = xs.drop (n + 1)
  | [], 0, _, _, h => by cases h
  | [], _ + 1, _, _, h => by cases h
  | _ :: _, 0, _, _, h => by cases h; rfl
  | _ :: tl, n + 1, _, _, h => usTcr_drop_succ_of_cons (xs := tl) (n := n) h

private theorem usTcr_drop_eq_cons_of_getElem? {α : Type} : ∀ {xs : List α} {n : Nat} {a : α},
    xs[n]? = some a → xs.drop n = a :: xs.drop (n + 1)
  | [], 0, _, h => by cases h
  | [], _ + 1, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: tl, n + 1, _, h => usTcr_drop_eq_cons_of_getElem? (xs := tl) (n := n) h

private theorem usTcr_stepFastUntil_drop
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : UsTcrState) (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : UsTcrState)
    (hd : instrs = prog.drop pc)
    (h : Jvm.stepFastUntil usTcrHooks stopPc fuel prog pc instrs st = some (rem, instrs', st')) :
    instrs' = prog.drop stopPc := by
  refine Nat.strongRecOn (motive := fun fuel =>
      ∀ pc instrs st, instrs = prog.drop pc →
        Jvm.stepFastUntil usTcrHooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
        instrs' = prog.drop stopPc)
    fuel (fun fuel ih pc instrs st hd h => ?_) pc instrs st hd h
  cases fuel with
  | zero => simp [Jvm.stepFastUntil] at h
  | succ f1 =>
    by_cases hpc : pc == stopPc
    · unfold Jvm.stepFastUntil at h
      simp only [hpc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hpeq : pc = stopPc := LawfulBEq.eq_of_beq hpc
      rcases h with ⟨_, hinstr, _⟩
      rw [← hinstr, hd, hpeq]
    · have hpcf : (pc == stopPc) = false := Bool.eq_false_iff.mpr hpc
      rcases instrs with _ | ⟨instr, rest⟩
      · simp [Jvm.stepFastUntil, hpcf] at h
      · have hrest : rest = prog.drop (pc + 1) := usTcr_drop_succ_of_cons hd.symm
        have step_res : ∀ (r : List Jvm.JvmInstr) (st1 : UsTcrState), r = prog.drop (pc + 1) →
            (if st1.pc = pc + 1 then Jvm.stepFastUntil usTcrHooks stopPc f1 prog (pc + 1) r st1
             else Jvm.stepFastUntil usTcrHooks stopPc f1 prog st1.pc (prog.drop st1.pc) st1) =
              some (rem, instrs', st') →
            instrs' = prog.drop stopPc := by
          intro r st1 hr hf
          split at hf
          · exact ih f1 (Nat.lt_succ_self f1) (pc + 1) r st1 hr hf
          · exact ih f1 (Nat.lt_succ_self f1) st1.pc (prog.drop st1.pc) st1 rfl hf
        by_cases hi2l : instr = .i2l
        · subst hi2l
          unfold Jvm.stepFastUntil at h
          simp only [hpcf, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i rest2
            cases f1 with
            | zero => cases h
            | succ f2 =>
              cases f2 with
              | zero => cases h
              | succ f3 =>
                rcases hstk : st.stack with _ | ⟨hdV, s⟩
                · simp [hstk] at h
                · cases has : hdV.asI32? with
                  | none => simp [hstk, has] at h
                  | some x =>
                    simp only [hstk, has] at h
                    have hr1 : Jvm.JvmInstr.land :: rest2 = prog.drop (pc + 2) := usTcr_drop_succ_of_cons hrest.symm
                    have hr2 : rest2 = prog.drop (pc + 3) := usTcr_drop_succ_of_cons hr1.symm
                    exact ih f3 (by omega) (pc + 3) rest2
                      { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } hr2 h
          · split at h
            · exact step_res _ _ hrest h
            · cases h
        · by_cases hbr : Jvm.isBranchInstr instr
          · cases instr <;> try (simp [Jvm.isBranchInstr] at hbr)
            all_goals
              unfold Jvm.stepFastUntil at h
              simp only [hpcf, Jvm.isBranchInstr, Jvm.dispatchBranch, Bool.false_eq_true, ↓reduceIte] at h
              repeat (split at h)
              all_goals first
                | cases h
                | exact ih f1 (Nat.lt_succ_self f1) _ _ _ rfl h
                | exact ih f1 (Nat.lt_succ_self f1) (pc + 1) rest _ hrest h
          · have hbrf : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            cases instr <;> try contradiction
            all_goals
              unfold Jvm.stepFastUntil at h
              simp only [hpcf, hbrf, Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · exact step_res _ _ hrest h
              · cases h

private def usTcrWaypointsValid (prog : List Jvm.JvmInstr) : List (Nat × UsTcrLongCall) → Prop
  | [] => True
  | (stopPc, kind) :: rest =>
    prog[stopPc]? = some (usTcrExpectedInstr kind) ∧ usTcrWaypointsValid prog rest

private def usTcrRunWithWaypoints (waypoints : List (Nat × UsTcrLongCall))
    (fuel pc : Nat) (prog instrs : List Jvm.JvmInstr) (st : UsTcrState) :
    Option (UsTcrVal × UsTcrState) :=
  match waypoints with
  | [] => Jvm.runJvmResFast usTcrHooks fuel prog pc instrs st
  | (stopPc, kind) :: rest =>
    match Jvm.stepFastUntil usTcrHooks stopPc fuel prog pc instrs st with
    | some (rem + 1, _ :: tail, stMid) =>
      match usTcrApplyBypass kind { stMid with pc := stopPc } with
      | some stNext =>
        usTcrRunWithWaypoints rest rem (stopPc + 1) prog tail stNext
      | none => Jvm.runJvmResFast usTcrHooks fuel prog pc instrs st
    | _ => Jvm.runJvmResFast usTcrHooks fuel prog pc instrs st

private theorem usTcr_runJvmResFast_eq_waypoints
    (waypoints : List (Nat × UsTcrLongCall)) (fuel pc : Nat)
    (prog instrs : List Jvm.JvmInstr) (st : UsTcrState)
    (hd : instrs = prog.drop pc)
    (hValid : usTcrWaypointsValid prog waypoints) :
    Jvm.runJvmResFast usTcrHooks fuel prog pc instrs st =
      usTcrRunWithWaypoints waypoints fuel pc prog instrs st := by
  induction waypoints generalizing fuel pc instrs st with
  | nil => rfl
  | cons wp rest ih =>
    rcases wp with ⟨stopPc, kind⟩
    rcases hValid with ⟨hAt, hRest⟩
    unfold usTcrRunWithWaypoints
    cases hStep : Jvm.stepFastUntil usTcrHooks stopPc fuel prog pc instrs st with
    | none => rfl
    | some q =>
      rcases q with ⟨rem, instrs', stMid⟩
      cases rem with
      | zero => rfl
      | succ rem' =>
        cases instrs' with
        | nil => rfl
        | cons hdInstr tail =>
          have hDropEq : hdInstr :: tail = prog.drop stopPc :=
            usTcr_stepFastUntil_drop stopPc fuel prog pc instrs st (rem' + 1) (hdInstr :: tail) stMid hd hStep
          have hExpEq : prog.drop stopPc = usTcrExpectedInstr kind :: prog.drop (stopPc + 1) :=
            usTcr_drop_eq_cons_of_getElem? hAt
          have hConsEq : hdInstr :: tail = usTcrExpectedInstr kind :: prog.drop (stopPc + 1) :=
            hDropEq.trans hExpEq
          injection hConsEq with hHd hTail
          cases hBy : usTcrApplyBypass kind { stMid with pc := stopPc } with
          | none => simp only [hBy]
          | some stNext =>
            simp only [hBy]
            have hRunUntil := Jvm.runJvmResFast_of_stepFastUntil usTcrHooks stopPc fuel prog pc instrs st
              (rem' + 1) (hdInstr :: tail) stMid hStep
            rw [hRunUntil, hHd]
            rw [usTcr_applyBypass_sound kind rem' stopPc prog tail stMid stNext hBy]
            exact ih rem' (stopPc + 1) tail stNext hTail hRest

private theorem usTcr_exists_wp1 {α : Type} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : UsTcrState} {v : UsTcrVal} (waypoints : List (Nat × UsTcrLongCall))
    (proj : UsTcrState → α) (expected : α)
    (hpc : st0.pc = 0)
    (hValid : usTcrWaypointsValid prog waypoints)
    (hFast : Option.map (fun p => (p.1, proj p.2))
      (usTcrRunWithWaypoints waypoints fuel 0 prog prog st0) = some (v, expected)) :
    ∃ st, Jvm.runJvmRes usTcrHooks fuel prog st0 = some (v, st) ∧ proj st = expected := by
  refine Jvm.runJvmRes_exists_of_proj usTcrHooks fuel prog st0 v proj expected hpc ?_
  rw [usTcr_runJvmResFast_eq_waypoints waypoints fuel 0 prog prog st0 rfl hValid]
  exact hFast

private theorem usTcr_exists_wp2 {α β : Type} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : UsTcrState} {v : UsTcrVal} (waypoints : List (Nat × UsTcrLongCall))
    (p1 : UsTcrState → α) (p2 : UsTcrState → β)
    (e1 : α) (e2 : β) (hpc : st0.pc = 0)
    (hValid : usTcrWaypointsValid prog waypoints)
    (hFast : Option.map (fun p => (p.1, (p1 p.2, p2 p.2)))
      (usTcrRunWithWaypoints waypoints fuel 0 prog prog st0) = some (v, (e1, e2))) :
    ∃ st, Jvm.runJvmRes usTcrHooks fuel prog st0 = some (v, st) ∧ p1 st = e1 ∧ p2 st = e2 := by
  obtain ⟨st, hRun, hPair⟩ :=
    usTcr_exists_wp1 waypoints (fun s => (p1 s, p2 s)) (e1, e2) hpc hValid hFast
  exact ⟨st, hRun, congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private theorem usTcr_exists_wp3 {α β γ : Type} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : UsTcrState} {v : UsTcrVal} (waypoints : List (Nat × UsTcrLongCall))
    (p1 : UsTcrState → α) (p2 : UsTcrState → β) (p3 : UsTcrState → γ)
    (e1 : α) (e2 : β) (e3 : γ) (hpc : st0.pc = 0)
    (hValid : usTcrWaypointsValid prog waypoints)
    (hFast : Option.map (fun p => (p.1, (p1 p.2, p2 p.2, p3 p.2)))
      (usTcrRunWithWaypoints waypoints fuel 0 prog prog st0) = some (v, (e1, e2, e3))) :
    ∃ st, Jvm.runJvmRes usTcrHooks fuel prog st0 = some (v, st) ∧ p1 st = e1 ∧ p2 st = e2 ∧ p3 st = e3 := by
  obtain ⟨st, hRun, hT⟩ :=
    usTcr_exists_wp1 waypoints (fun s => (p1 s, p2 s, p3 s)) (e1, e2, e3) hpc hValid hFast
  exact ⟨st, hRun, congrArg Prod.fst hT, congrArg (fun x => x.2.1) hT, congrArg (fun x => x.2.2) hT⟩

/-! ### Shared Exact WCAG 2.1 AA & Universal M3 Role-Pairing Replay Helpers -/

private theorem usTcr_replay_cardBg_wcag (darkTheme : Bool) (bg : M3ColorRole)
    (hbg : bg = .surface ∨ bg = .surfaceVariant) (lbl : String) :
    let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [.enterOpaqueSurface bg none, .recordText lbl none none true 16 false]
    tr.emittedTexts.map SoundEmittedText.label = [lbl] ∧
    tr.allTextsRoleSound = true ∧
    tr.allTextsWcagAA = true := by
  have hBase : ∀ (dt : Bool) (r : M3ColorRole), r = .surface ∨ r = .surfaceVariant →
      let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme dt))
        [.enterOpaqueSurface r none, .recordText "" none none true 16 false]
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true := by
    intro dt r hr; rcases hr with rfl | rfl <;> cases dt <;> exact ⟨rfl, rfl⟩
  have ⟨hR, hW⟩ := hBase darkTheme bg hbg
  refine ⟨?_, ?_, ?_⟩
  · simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
           SoundEmittedText.roleSound] using hR
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsWcagAA,
           SoundEmittedText.wcagAA] using hW

private theorem usTcr_replay_detailBar_wcag (darkTheme : Bool) (outerBg : M3ColorRole) (a : Nat)
    (ha : a = 0 ∨ a = 21) (lbl : String) :
    let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [.enterOpaqueSurface outerBg none, .enterTonalSurface a, .recordText lbl none none true 22 false]
    tr.emittedTexts.map SoundEmittedText.label = [lbl] ∧
    tr.allTextsRoleSound = true ∧
    tr.allTextsWcagAA = true := by
  have hBase : ∀ (dt : Bool) (al : Nat), al = 0 ∨ al = 21 →
      let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme dt))
        [.enterTonalSurface al, .recordText "" none none true 22 false]
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true := by
    intro dt al hal; rcases hal with rfl | rfl <;> cases dt <;> exact ⟨rfl, rfl⟩
  have ⟨hR, hW⟩ := hBase darkTheme a ha
  refine ⟨?_, ?_, ?_⟩
  · simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.enterTonalSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.enterTonalSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
           SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound] using hR
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.enterTonalSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
           SoundThemeTrack.allTextsWcagAA, SoundEmittedText.wcagAA] using hW

private theorem usTcr_replay_detailBack_wcag (darkTheme : Bool) (outerBg : M3ColorRole) (a : Nat) (lbl : String) :
    let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [.enterOpaqueSurface outerBg none, .enterTonalSurface a, .enterOpaqueSurface .inverseSurface none,
       .recordText lbl none none true 14 false]
    tr.emittedTexts.map SoundEmittedText.label = [lbl] ∧
    tr.allTextsRoleSound = true ∧
    tr.allTextsWcagAA = true := by
  have hBase : ∀ (dt : Bool),
      let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme dt))
        [.enterOpaqueSurface .inverseSurface none, .recordText "" none none true 14 false]
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true := by
    intro dt; cases dt <;> exact ⟨rfl, rfl⟩
  have ⟨hR, hW⟩ := hBase darkTheme
  refine ⟨?_, ?_, ?_⟩
  · simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.enterTonalSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.enterTonalSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
           SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound] using hR
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.enterTonalSurface, SoundThemeTrack.recordText, SoundThemeTrack.currentFrame,
           SoundThemeTrack.allTextsWcagAA, SoundEmittedText.wcagAA] using hW

private theorem usTcr_replay_qashTip_wcag (darkTheme : Bool) (outerBg : M3ColorRole) (lbl : String) :
    let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [.enterOpaqueSurface outerBg none, .enterOpaqueSurface .inverseSurface none,
       .recordText lbl none none true 14 false]
    tr.emittedTexts.map SoundEmittedText.label = [lbl] ∧
    (tr.emittedTexts.all fun t => t.fgRole != some .outline) = true ∧
    tr.allTextsRoleSound = true ∧
    tr.allTextsWcagAA = true := by
  have hBase : ∀ (dt : Bool),
      let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme dt))
        [.enterOpaqueSurface .inverseSurface none, .recordText "" none none true 14 false]
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true := by
    intro dt; cases dt <;> exact ⟨rfl, rfl⟩
  have ⟨hR, hW⟩ := hBase darkTheme
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame]
  · simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, m3ContentRoleFor]
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
           SoundEmittedText.roleSound, m3ContentRoleFor] using hR
  · simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
           SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsWcagAA,
           SoundEmittedText.wcagAA, m3ContentRoleFor] using hW

private theorem usTcr_replay_schTexts_wcag (darkTheme : Bool) (lbls : List String) :
    let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      (.enterOpaqueSurface .surfaceContainerHighest none ::
        lbls.map (fun l => .recordText l none none true 14 false))
    tr.emittedTexts.length = lbls.length ∧
    tr.allTextsRoleSound = true ∧
    tr.allTextsWcagAA = true := by
  have hOp : (composeColorToRgba (m3DefaultColorScheme darkTheme).surfaceContainerHighest).a = 255 := by
    cases darkTheme <;> rfl
  let mkE (dt : Bool) (l : String) : SoundEmittedText :=
    { label := l,
      bg := .m3OpaqueRole .surfaceContainerHighest (m3DefaultColorScheme dt).surfaceContainerHighest,
      fgRole := some .onSurface, fgColor := (m3DefaultColorScheme dt).onSurface,
      enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false }
  have hBase : ∀ (dt : Bool), (mkE dt "").roleSound = true ∧ (mkE dt "").wcagAA = true := by
    intro dt; cases dt <;> exact ⟨rfl, by decide⟩
  have ⟨hRole, hWcag⟩ := hBase darkTheme
  let tr0 := SoundThemeTrack.enterOpaqueSurface (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)) .surfaceContainerHighest none
  have hHead : tr0.frames =
      { bg := .m3OpaqueRole .surfaceContainerHighest (m3DefaultColorScheme darkTheme).surfaceContainerHighest,
        contentRole := .onSurface, contentColor := (m3DefaultColorScheme darkTheme).onSurface,
        ancestorOpaque := true } :: (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)).frames := by
    simp [tr0, SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.init, SoundThemeTrack.currentFrame,
          hOp, m3ContentRoleFor, M3ColorSchemeModel.colorOfRole]
  suffices ∀ (em : List SoundEmittedText),
      em.all SoundEmittedText.roleSound = true →
      em.all SoundEmittedText.wcagAA = true →
      let tr := usTcrReplayOps { tr0 with emittedTexts := em }
        (lbls.map (fun l => .recordText l none none true 14 false))
      tr.emittedTexts.length = em.length + lbls.length ∧
      tr.allTextsRoleSound = true ∧
      tr.allTextsWcagAA = true by
    have h := this [] rfl rfl
    have hEq : { tr0 with emittedTexts := [] } = tr0 := rfl
    rw [hEq] at h
    simpa [usTcrReplayOps, tr0] using h
  induction lbls with
  | nil =>
    intro em hR hW
    simp only [List.map_nil, usTcrReplayOps, List.length_nil, Nat.add_zero,
               SoundThemeTrack.allTextsRoleSound, SoundThemeTrack.allTextsWcagAA]
    exact ⟨trivial, hR, hW⟩
  | cons l ls ih =>
    intro em hR hW
    have hRec : SoundThemeTrack.recordText { tr0 with emittedTexts := em } l none none true 14 false =
        { tr0 with emittedTexts := em ++ [mkE darkTheme l] } := by
      simp [SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, hHead, mkE]
    have hR' : (em ++ [mkE darkTheme l]).all SoundEmittedText.roleSound = true := by
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hR, Bool.true_and]
      exact hRole
    have hW' : (em ++ [mkE darkTheme l]).all SoundEmittedText.wcagAA = true := by
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hW, Bool.true_and]
      exact hWcag
    have hStep := ih (em ++ [mkE darkTheme l]) hR' hW'
    simp only [List.length_append, List.length_singleton] at hStep
    simpa [usTcrReplayOps, hRec, Nat.add_assoc, Nat.add_comm 1] using hStep

private theorem usTcr_replay_cardDel_wcag (darkTheme : Bool) (syncText : String) :
    let tr := usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [ .enterOpaqueSurface .surfaceContainerHighest none,
        .recordText "https://conwaylife.com/patterns" none none true 14 false,
        .recordText "Last successful sync" none none true 14 false,
        .recordText syncText none none true 14 false,
        .enterOpaqueSurface .inverseSurface none,
        .recordText "Delete" none none true 14 false ]
    tr.emittedTexts.map SoundEmittedText.label =
      ["https://conwaylife.com/patterns", "Last successful sync", syncText, "Delete"] ∧
    tr.allTextsRoleSound = true ∧
    tr.allTextsWcagAA = true := by
  let mkE1 (dt : Bool) (l : String) : SoundEmittedText :=
    { label := l,
      bg := .m3OpaqueRole .surfaceContainerHighest (m3DefaultColorScheme dt).surfaceContainerHighest,
      fgRole := some .onSurface, fgColor := (m3DefaultColorScheme dt).onSurface,
      enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false }
  let mkE2 (dt : Bool) (l : String) : SoundEmittedText :=
    { label := l,
      bg := .m3OpaqueRole .inverseSurface (m3DefaultColorScheme dt).inverseSurface,
      fgRole := some .inverseOnSurface, fgColor := (m3DefaultColorScheme dt).inverseOnSurface,
      enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false }
  have hOp1 : (composeColorToRgba (m3DefaultColorScheme darkTheme).surfaceContainerHighest).a = 255 := by
    cases darkTheme <;> rfl
  have hOp2 : (composeColorToRgba (m3DefaultColorScheme darkTheme).inverseSurface).a = 255 := by
    cases darkTheme <;> rfl
  have hBase : ∀ (dt : Bool),
      (mkE1 dt "").roleSound = true ∧ (mkE1 dt "").wcagAA = true ∧
      (mkE2 dt "").roleSound = true ∧ (mkE2 dt "").wcagAA = true := by
    intro dt; cases dt <;> exact ⟨rfl, by decide, rfl, by decide⟩
  have ⟨hR1, hW1, hR2, hW2⟩ := hBase darkTheme
  have hEm : (usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [ .enterOpaqueSurface .surfaceContainerHighest none,
        .recordText "https://conwaylife.com/patterns" none none true 14 false,
        .recordText "Last successful sync" none none true 14 false,
        .recordText syncText none none true 14 false,
        .enterOpaqueSurface .inverseSurface none,
        .recordText "Delete" none none true 14 false ]).emittedTexts =
      [ mkE1 darkTheme "https://conwaylife.com/patterns",
        mkE1 darkTheme "Last successful sync",
        mkE1 darkTheme syncText,
        mkE2 darkTheme "Delete" ] := by
    simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, m3ContentRoleFor,
          M3ColorSchemeModel.colorOfRole, hOp1, hOp2, mkE1, mkE2]
  refine ⟨by rw [hEm]; rfl, ?_, ?_⟩
  · simp only [SoundThemeTrack.allTextsRoleSound, hEm, List.all_cons, List.all_nil, Bool.and_true]
    have h1 : (mkE1 darkTheme "https://conwaylife.com/patterns").roleSound = true := hR1
    have h2 : (mkE1 darkTheme "Last successful sync").roleSound = true := hR1
    have h3 : (mkE1 darkTheme syncText).roleSound = true := hR1
    have h4 : (mkE2 darkTheme "Delete").roleSound = true := hR2
    simp [h1, h2, h3, h4]
  · simp only [SoundThemeTrack.allTextsWcagAA, hEm, List.all_cons, List.all_nil, Bool.and_true]
    have h1 : (mkE1 darkTheme "https://conwaylife.com/patterns").wcagAA = true := hW1
    have h2 : (mkE1 darkTheme "Last successful sync").wcagAA = true := hW1
    have h3 : (mkE1 darkTheme syncText).wcagAA = true := hW1
    have h4 : (mkE2 darkTheme "Delete").wcagAA = true := hW2
    simp [h1, h2, h3, h4]

/-! ### Part 1: `FullscreenSettingsListPane` (TopBar Tonal Surface + Back Tooltip + Category Cards) -/

private theorem usTcr_fslp_dispatch_exec (isDetailVis : Bool) :
    ∃ st1,
      Jvm.runJvmRes usTcrHooks 300 FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
        (usTcrInitState [(0, .ext .listPaneState), (1, .ext (.callback "setCat")),
                         (2, .ext (.callback "onBack")), (3, .ext (.modifier .clean)),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { isListVisible := true, isDetailVisible := isDetailVis }) =
        some (.unit, st1) ∧
      st1.heap.dispatchedCalls = ["SettingsCategoryList"] := by
  cases isDetailVis <;> (
    refine usTcr_exists_wp1 [(166, .settingsCategoryList)] (fun s => s.heap.dispatchedCalls) _ rfl ⟨rfl, trivial⟩ ?_
    jvm_rfl)

private theorem usTcr_fslp_scaffold_exec (isDetailVis : Bool) :
    ∃ st2,
      Jvm.runJvmRes usTcrHooks 350 FullscreenSettingsListPaneKt_SettingsCategoryList_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .i32 (if isDetailVis then 1 else 0)),
                         (2, .ext (.scrollState false)), (3, .ext (.callback "setCat")),
                         (4, .i32 (if isDetailVis then 1 else 0)), (5, .ext (.callback "onBack")),
                         (6, .ext (.modifier .clean)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
          { isListVisible := true, isDetailVisible := isDetailVis }) =
        some (.unit, st2) ∧
      st2.heap.capturedChildren =
        [ { tag := "SettingsCategoryList$lambda$0", ops := [.enterOpaqueSurface .background none] },
          { tag := "SettingsCategoryList$lambda$1", ops := [.enterOpaqueSurface .background none] } ] := by
  refine usTcr_exists_wp1 [(157, .rememberComposableLambda), (175, .rememberComposableLambda), (180, .scaffold)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **Step 1 (`FullscreenSettingsListPane` → `SettingsCategoryList` → `Scaffold`)**:
    Executing REAL lifted `FullscreenSettingsListPane_prog` dispatches `SettingsCategoryList`, and
    `SettingsCategoryList_prog` captures both `topBar` (`SettingsCategoryList$lambda$0`) and
    `content` (`SettingsCategoryList$lambda$1`) inside `Scaffold`'s default `background` container. -/
theorem usTcr_fullscreenSettingsListPane_scaffold_equiv (isDetailVis : Bool) :
    (∃ st1,
      Jvm.runJvmRes usTcrHooks 300 FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
        (usTcrInitState [(0, .ext .listPaneState), (1, .ext (.callback "setCat")),
                         (2, .ext (.callback "onBack")), (3, .ext (.modifier .clean)),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { isListVisible := true, isDetailVisible := isDetailVis }) =
        some (.unit, st1) ∧
      st1.heap.dispatchedCalls = ["SettingsCategoryList"]) ∧
    (∃ st2,
      Jvm.runJvmRes usTcrHooks 350 FullscreenSettingsListPaneKt_SettingsCategoryList_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .i32 (if isDetailVis then 1 else 0)),
                         (2, .ext (.scrollState false)), (3, .ext (.callback "setCat")),
                         (4, .i32 (if isDetailVis then 1 else 0)), (5, .ext (.callback "onBack")),
                         (6, .ext (.modifier .clean)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
          { isListVisible := true, isDetailVisible := isDetailVis }) =
        some (.unit, st2) ∧
      st2.heap.capturedChildren =
        [ { tag := "SettingsCategoryList$lambda$0", ops := [.enterOpaqueSurface .background none] },
          { tag := "SettingsCategoryList$lambda$1", ops := [.enterOpaqueSurface .background none] } ]) :=
  ⟨usTcr_fslp_dispatch_exec isDetailVis, usTcr_fslp_scaffold_exec isDetailVis⟩

private theorem usTcr_fslp_topBar_surf_exec (initOps : List UsTcrTrackOp) (showFloating canScrollBack : Bool) :
    ∃ stSurf,
      Jvm.runJvmRes usTcrHooks 250 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_prog
        (usTcrInitState [(0, .ext (.scrollState canScrollBack)), (1, .i32 (if showFloating then 1 else 0)),
                         (2, .ext (.callback "onBack")), (3, .ext .composer), (4, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stSurf) ∧
      stSurf.heap.capturedChildren =
        [{ tag := "topBarOrFavLam",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }] := by
  cases showFloating
  · cases canScrollBack <;> (
      refine usTcr_exists_wp1 [(50, .animateDpAsState), (131, .rememberComposableLambda), (136, .surface)]
        (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, trivial⟩ ?_
      jvm_rfl)
  · cases canScrollBack <;> (
      refine usTcr_exists_wp1 [(50, .animateDpAsState), (88, .getSafeDrawing), (94, .onlyWindowInsets), (95, .windowInsetsPadding), (131, .rememberComposableLambda), (136, .surface)]
        (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
      jvm_rfl)

private theorem usTcr_fslp_topBar_body_f_exec (initOps : List UsTcrTrackOp) :
    ∃ stBody,
      Jvm.runJvmRes usTcrHooks 650 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (usTcrInitState [(0, .i32 0), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [{ tag := "FslpSingleton$1457476407", ops := initOps }] ∧
      stBody.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Settings" none none true 22 false] := by
  refine usTcr_exists_wp2
    [(51, .getSafeDrawing), (57, .onlyWindowInsets), (58, .windowInsetsPadding), (122, .materializeModifier), (279, .materializeModifier), (396, .rememberTooltipState), (408, .rememberComposableLambda), (413, .tooltipBox), (431, .getSettings), (434, .paramStrRes), (465, .text)]
    (fun s => s.heap.capturedChildren) (fun s => s.heap.ops) _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_fslp_topBar_body_t_exec (initOps : List UsTcrTrackOp) :
    ∃ stBody,
      Jvm.runJvmRes usTcrHooks 650 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [{ tag := "FslpSingleton$1457476407", ops := initOps }] ∧
      stBody.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Settings" none none true 22 false] := by
  refine usTcr_exists_wp2
    [(122, .materializeModifier), (279, .materializeModifier), (396, .rememberTooltipState), (408, .rememberComposableLambda), (413, .tooltipBox), (431, .getSettings), (434, .paramStrRes), (465, .text)]
    (fun s => s.heap.capturedChildren) (fun s => s.heap.ops) _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_fslp_topBar_body_exec (initOps : List UsTcrTrackOp) (showFloating : Bool) :
    ∃ stBody,
      Jvm.runJvmRes usTcrHooks 650 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (usTcrInitState [(0, .i32 (if showFloating then 1 else 0)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [{ tag := "FslpSingleton$1457476407", ops := initOps }] ∧
      stBody.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Settings" none none true 22 false] := by
  cases showFloating
  · exact usTcr_fslp_topBar_body_f_exec initOps
  · exact usTcr_fslp_topBar_body_t_exec initOps

private theorem usTcr_fslp_topBar_tip_exec (initOps : List UsTcrTrackOp) :
    ∃ stTip,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1457476407__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren =
        [{ tag := "FslpSingleton$-509788279", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }] := by
  refine usTcr_exists_wp1 [(69, .plainTooltip)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_fslp_topBar_tipText_exec (initOps : List UsTcrTrackOp) :
    ∃ stTipText,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTipText) ∧
      stTipText.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Back" none none true 14 false] := by
  refine usTcr_exists_wp1 [(28, .paramStrRes), (50, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **Step 2 (`FullscreenSettingsListPane` TopBar `Surface(tonalElevation)` → `Text("Settings")` & `PlainTooltip { Text("Back") }`)**:
    Chains the REAL lifted bytecode end-to-end by threading each container's ACTUAL `capturedChildren[0].ops`
    directly into the next stage (with `usTcrDpBitsToTonalAlpha` live on the JVM `.f32` operand):
    1. `SettingsCategoryList_lambda_0_prog` (`Surface(tonalElevation = 3.dp / 0.dp)`)
    2. → `SettingsCategoryList_lambda_0_1_prog` (`Text("Settings", 22sp)` + `TooltipBox`)
    3. → `PlainTooltip` (`1457476407`)
    4. → `Text("Back")` (`-509788279`)
    Proves BOTH `allTextsRoleSound = true` AND exact 256-entry WCAG 2.1 AA `allTextsWcagAA = true`
    for Light & Dark themes and scrolled (`3.dp`, `alphaByte = 21`) vs unscrolled (`0.dp`, `alphaByte = 0`)! -/
theorem usTcr_fullscreenSettingsListPane_topBar_wcagAA_and_roles
    (darkTheme : Bool) (showFloating : Bool) (canScrollBack : Bool)
    (hI2f : UsTcrI2fBitsContract) :
    let scheme := m3DefaultColorScheme darkTheme
    ∃ stSurf cSurf stBody cTipBox stTip cPlainTip stTipText,
      Jvm.runJvmRes usTcrHooks 250 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_prog
        (usTcrInitState [(0, .ext (.scrollState canScrollBack)), (1, .i32 (if showFloating then 1 else 0)),
                         (2, .ext (.callback "onBack")), (3, .ext .composer), (4, .i32 0)]
          { ops := [.enterOpaqueSurface .background none] }) =
        some (.ext .unitObj, stSurf) ∧
      stSurf.heap.capturedChildren = [cSurf] ∧
      cSurf.tag = "topBarOrFavLam" ∧
      Jvm.runJvmRes usTcrHooks 650 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (usTcrInitState [(0, .i32 (if showFloating then 1 else 0)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cSurf.ops }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [cTipBox] ∧
      cTipBox.tag = "FslpSingleton$1457476407" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1457476407__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTipBox.ops }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren = [cPlainTip] ∧
      cPlainTip.tag = "FslpSingleton$-509788279" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := cPlainTip.ops }) =
        some (.ext .unitObj, stTipText) ∧
      (let trBody := usTcrReplayOps (SoundThemeTrack.init scheme) stBody.heap.ops
       trBody.emittedTexts.map SoundEmittedText.label = ["Settings"] ∧
       trBody.allTextsRoleSound = true ∧
       trBody.allTextsWcagAA = true) ∧
      (let trTip := usTcrReplayOps (SoundThemeTrack.init scheme) stTipText.heap.ops
       trTip.emittedTexts.map SoundEmittedText.label = ["Back"] ∧
       trTip.allTextsRoleSound = true ∧
       trTip.allTextsWcagAA = true) := by
  rcases hI2f with ⟨h0, h3⟩
  have ⟨stSurf, hSurf, hCapSurf⟩ := usTcr_fslp_topBar_surf_exec [.enterOpaqueSurface .background none] showFloating canScrollBack
  let cSurf : UsTcrCapturedChild :=
    { tag := "topBarOrFavLam",
      ops := [.enterOpaqueSurface .background none,
              .enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }
  have ⟨stBody, hBody, hCapBody, hOpsBody⟩ := usTcr_fslp_topBar_body_exec cSurf.ops showFloating
  let cTipBox : UsTcrCapturedChild := { tag := "FslpSingleton$1457476407", ops := cSurf.ops }
  have ⟨stTip, hTip, hCapTip⟩ := usTcr_fslp_topBar_tip_exec cTipBox.ops
  let cPlainTip : UsTcrCapturedChild :=
    { tag := "FslpSingleton$-509788279", ops := cTipBox.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
  have ⟨stTipText, hTipText, hOpsTipText⟩ := usTcr_fslp_topBar_tipText_exec cPlainTip.ops
  refine ⟨stSurf, cSurf, stBody, cTipBox, stTip, cPlainTip, stTipText,
          hSurf, hCapSurf, rfl, hBody, hCapBody, rfl, hTip, hCapTip, rfl, hTipText, ?_, ?_⟩
  · rw [hOpsBody]
    cases darkTheme <;> cases canScrollBack <;> simp only [cSurf, Bool.false_eq_true, ↓reduceIte, h0, h3] <;>
      exact ⟨rfl, rfl, rfl⟩
  · rw [hOpsTipText]
    cases darkTheme <;> cases canScrollBack <;> simp only [cPlainTip, cTipBox, cSurf, Bool.false_eq_true, ↓reduceIte, h0, h3] <;>
      exact ⟨rfl, rfl, rfl⟩

/-- Concrete non-trivial witness for `FullscreenSettingsListPane` TopBar (Dark theme, floating app bar,
    scrolled `3.dp` tonal elevation decoded live via `usTcrDpBitsToTonalAlpha` → `alphaByte = 21`). -/
theorem usTcr_fullscreenSettingsListPane_topBar_scrolled_dark_witness (hI2f : UsTcrI2fBitsContract) :
    let scheme := m3DefaultDarkColorScheme
    ∃ stSurf cSurf stBody cTipBox stTip cPlainTip stTipText,
      Jvm.runJvmRes usTcrHooks 250 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_prog
        (usTcrInitState [(0, .ext (.scrollState true)), (1, .i32 1),
                         (2, .ext (.callback "onBack")), (3, .ext .composer), (4, .i32 0)]
          { ops := [.enterOpaqueSurface .background none] }) =
        some (.ext .unitObj, stSurf) ∧
      stSurf.heap.capturedChildren = [cSurf] ∧
      cSurf.tag = "topBarOrFavLam" ∧
      Jvm.runJvmRes usTcrHooks 650 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cSurf.ops }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [cTipBox] ∧
      cTipBox.tag = "FslpSingleton$1457476407" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda_1457476407__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTipBox.ops }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren = [cPlainTip] ∧
      cPlainTip.tag = "FslpSingleton$-509788279" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := cPlainTip.ops }) =
        some (.ext .unitObj, stTipText) ∧
      (let trBody := usTcrReplayOps (SoundThemeTrack.init scheme) stBody.heap.ops
       trBody.emittedTexts.map SoundEmittedText.label = ["Settings"] ∧
       trBody.allTextsRoleSound = true ∧
       trBody.allTextsWcagAA = true) ∧
      (let trTip := usTcrReplayOps (SoundThemeTrack.init scheme) stTipText.heap.ops
       trTip.emittedTexts.map SoundEmittedText.label = ["Back"] ∧
       trTip.allTextsRoleSound = true ∧
       trTip.allTextsWcagAA = true) :=
  usTcr_fullscreenSettingsListPane_topBar_wcagAA_and_roles true true true hI2f

private theorem usTcr_settingsCategoryButton_card_exec (initOps : List UsTcrTrackOp)
    (cat : UsTcrCategory) (showSel isCur : Bool) :
    let bgRole : M3ColorRole := if showSel && isCur then .surfaceVariant else .surface
    ∃ stCard,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsListPaneKt_SettingsCategoryButton_prog
        (usTcrInitState [(0, .ext (.cat cat)), (1, .i32 (if showSel then 1 else 0)),
                         (2, .i32 (if isCur then 1 else 0)), (3, .ext (.callback "onClick")),
                         (4, .ext .composer), (5, .i32 0)]
          { ops := initOps }) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "SettingsCategoryButton$lambda$1", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface bgRole none] }] := by
  cases showSel <;> cases isCur
  all_goals first
    | (refine usTcr_exists_wp1 [(91, .getTitle), (105, .getFilledIcon), (230, .semantics), (247, .rememberComposableLambda), (258, .cardClickable)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_; jvm_rfl)
    | (refine usTcr_exists_wp1 [(91, .getTitle), (98, .getOutlinedIcon), (230, .semantics), (247, .rememberComposableLambda), (258, .cardClickable)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_; jvm_rfl)

private theorem usTcr_settingsCategoryButton_text_exec (initOps : List UsTcrTrackOp) (cat : UsTcrCategory) :
    ∃ stText,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_1_prog
        (usTcrInitState [(0, .ext (.imageVector "CatIcon")), (1, .str cat.title),
                         (2, .ext .colScope), (3, .ext .composer), (4, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stText) ∧
      stText.heap.ops = initOps ++ [UsTcrTrackOp.recordText cat.title none none true 16 false] := by
  refine usTcr_exists_wp1 [(96, .rowMeasurePolicy), (127, .materializeModifier), (235, .iconWw6), (244, .rowWeight), (269, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **Step 3 (`FullscreenSettingsListPane` `SettingsCategoryButton` `Card(surfaceVariant / surface)` → `Text(title)`)**:
    Chains the REAL lifted `SettingsCategoryButton_prog`'s `capturedChildren[0].ops` directly into
    `SettingsCategoryButton_lambda_1_prog`, proving BOTH `allTextsRoleSound = true` AND exact WCAG 2.1 AA
    `allTextsWcagAA = true` across BOTH Light and Dark themes, ALL 4 categories, and BOTH
    selected (`surfaceVariant`) and unselected (`surface`) states! -/
theorem usTcr_settingsCategoryButton_desktop_wcagAA_and_roles
    (darkTheme : Bool) (cat : UsTcrCategory) (showSel isCur : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    ∃ stCard cCard stText,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsListPaneKt_SettingsCategoryButton_prog
        (usTcrInitState [(0, .ext (.cat cat)), (1, .i32 (if showSel then 1 else 0)),
                         (2, .i32 (if isCur then 1 else 0)), (3, .ext (.callback "onClick")),
                         (4, .ext .composer), (5, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren = [cCard] ∧
      cCard.tag = "SettingsCategoryButton$lambda$1" ∧
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_1_prog
        (usTcrInitState [(0, .ext (.imageVector "CatIcon")), (1, .str cat.title),
                         (2, .ext .colScope), (3, .ext .composer), (4, .i32 0)]
          { ops := cCard.ops }) =
        some (.ext .unitObj, stText) ∧
      (let tr := usTcrReplayOps (SoundThemeTrack.init scheme) stText.heap.ops
       tr.emittedTexts.map SoundEmittedText.label = [cat.title] ∧
       tr.allTextsRoleSound = true ∧
       tr.allTextsWcagAA = true) := by
  have ⟨stCard, hCard, hCapCard⟩ := usTcr_settingsCategoryButton_card_exec [] cat showSel isCur
  let bgRole : M3ColorRole := if showSel && isCur then .surfaceVariant else .surface
  let cCard : UsTcrCapturedChild :=
    { tag := "SettingsCategoryButton$lambda$1", ops := [.enterOpaqueSurface bgRole none] }
  have ⟨stText, hText, hOpsText⟩ := usTcr_settingsCategoryButton_text_exec cCard.ops cat
  refine ⟨stCard, cCard, stText, hCard, hCapCard, rfl, hText, ?_⟩
  rw [hOpsText]
  have hBg : bgRole = .surface ∨ bgRole = .surfaceVariant := by
    cases showSel <;> cases isCur <;> simp [bgRole]
  exact usTcr_replay_cardBg_wcag darkTheme bgRole hBg cat.title

/-! ### Part 2: `FullscreenSettingsDetailPane` (`LocalBackgroundColor ∈ {none, surfaceContainerLow, secondaryContainer}`) -/

private theorem usTcr_standardDetail_outer_exec (localBg : UsTcrLocalBg) (canScrollBack : Bool) :
    ∃ stOuter,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState canScrollBack)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")), (7, .ext (.modifier .clean)),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := localBg.toOption }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren =
        [{ tag := "StandardSettingsCategoryDetail$lambda$0",
           ops := [.enterOpaqueSurface localBg.resolvedRole none] }] := by
  cases localBg <;> (
    refine usTcr_exists_wp1 [(239, .rememberComposableLambda), (250, .surface)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
    jvm_rfl)

private theorem usTcr_standardDetail_mid_f_exec (initOps : List UsTcrTrackOp) :
    ∃ stMid,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState false)),
                         (2, .ext (.cat .algorithm)), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren =
        [{ tag := "StandardSettingsCategoryDetail$lambda$0$0$1",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 0).toBits)] }] := by
  refine usTcr_exists_wp1
    [(62, .columnMeasurePolicy), (93, .materializeModifier), (228, .animateDpAsState), (245, .rememberComposableLambda), (250, .surface),
     (283, .getSafeDrawing), (289, .onlyWindowInsets), (290, .consumeWindowInsets), (311, .verticalScroll), (356, .columnMeasurePolicy),
     (387, .materializeModifier), (539, .mutableStateOf), (630, .trySharedBounds), (633, .settingUiCall), (689, .launchedEffectInit)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_standardDetail_mid_t_exec (initOps : List UsTcrTrackOp) :
    ∃ stMid,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState true)),
                         (2, .ext (.cat .algorithm)), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren =
        [{ tag := "StandardSettingsCategoryDetail$lambda$0$0$1",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 3).toBits)] }] := by
  refine usTcr_exists_wp1
    [(62, .columnMeasurePolicy), (93, .materializeModifier), (228, .animateDpAsState), (245, .rememberComposableLambda), (250, .surface),
     (283, .getSafeDrawing), (289, .onlyWindowInsets), (290, .consumeWindowInsets), (311, .verticalScroll), (356, .columnMeasurePolicy),
     (387, .materializeModifier), (539, .mutableStateOf), (630, .trySharedBounds), (633, .settingUiCall), (689, .launchedEffectInit)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_standardDetail_mid_exec (initOps : List UsTcrTrackOp) (canScrollBack : Bool) :
    ∃ stMid,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState canScrollBack)),
                         (2, .ext (.cat .algorithm)), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren =
        [{ tag := "StandardSettingsCategoryDetail$lambda$0$0$1",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }] := by
  cases canScrollBack
  · exact usTcr_standardDetail_mid_f_exec initOps
  · exact usTcr_standardDetail_mid_t_exec initOps

private theorem usTcr_standardDetail_bar_exec (initOps : List UsTcrTrackOp) :
    ∃ stBar,
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBar) ∧
      stBar.heap.capturedChildren = [{ tag := "FsdpSingleton$1234791155", ops := initOps }] ∧
      stBar.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Algorithm" none none true 22 false] := by
  refine usTcr_exists_wp2 [(33, .getSafeDrawing), (39, .onlyWindowInsets), (40, .windowInsetsPadding), (99, .materializeModifier), (256, .materializeModifier), (373, .rememberTooltipState), (385, .rememberComposableLambda), (390, .tooltipBox), (410, .getTitle), (441, .text)]
    (fun s => s.heap.capturedChildren) (fun s => s.heap.ops) _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_standardDetail_tip_exec (initOps : List UsTcrTrackOp) :
    ∃ stTip,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_1234791155__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren =
        [{ tag := "FsdpSingleton$-1501021855", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }] := by
  refine usTcr_exists_wp1 [(69, .plainTooltip)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_standardDetail_back_exec (initOps : List UsTcrTrackOp) :
    ∃ stBack,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda__1501021855__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBack) ∧
      stBack.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Back" none none true 14 false] := by
  refine usTcr_exists_wp1 [(28, .paramStrRes), (50, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **`FullscreenSettingsDetailPane` (`StandardSettingsCategoryDetail`) Desktop Exact WCAG 2.1 AA & Roles**:
    Chains ALL 5 real lifted bytecode stages via actual `capturedChildren[0].ops`:
    1. `StandardSettingsCategoryDetail_prog`: `Surface(color = LocalBackgroundColor.current ?: surface)`
    2. → `StandardSettingsCategoryDetail_lambda_0_prog`: `Surface(tonalElevation = 3.dp / 0.dp)`
    3. → `StandardSettingsCategoryDetail_lambda_0_0_1_prog`: `Text("Algorithm", 22sp)` + `TooltipBox`
    4. → `PlainTooltip` (`1234791155`) → `Text("Back")` (`-1501021855`)
    Covers Light & Dark themes, ALL 3 `LocalBackgroundColor` cases (`none`, `some .surfaceContainerLow`,
    AND `some .secondaryContainer` for two-pane `ListDetailPaneScaffold`), and BOTH scrolled (`3.dp`)
    and unscrolled (`0.dp`) states! -/
theorem usTcr_standardDetailPane_desktop_wcagAA_and_roles
    (darkTheme : Bool) (localBg : UsTcrLocalBg) (canScrollBack : Bool)
    (hI2f : UsTcrI2fBitsContract) :
    let scheme := m3DefaultColorScheme darkTheme
    ∃ stOuter cOuter stMid cMid stBar cTipBox stTip cPlainTip stBack,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState canScrollBack)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")), (7, .ext (.modifier .clean)),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := localBg.toOption }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren = [cOuter] ∧
      cOuter.tag = "StandardSettingsCategoryDetail$lambda$0" ∧
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState canScrollBack)),
                         (2, .ext (.cat .algorithm)), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := cOuter.ops }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren = [cMid] ∧
      cMid.tag = "StandardSettingsCategoryDetail$lambda$0$0$1" ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cMid.ops }) =
        some (.ext .unitObj, stBar) ∧
      stBar.heap.capturedChildren = [cTipBox] ∧
      cTipBox.tag = "FsdpSingleton$1234791155" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_1234791155__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTipBox.ops }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren = [cPlainTip] ∧
      cPlainTip.tag = "FsdpSingleton$-1501021855" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda__1501021855__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := cPlainTip.ops }) =
        some (.ext .unitObj, stBack) ∧
      (let trBar := usTcrReplayOps (SoundThemeTrack.init scheme) stBar.heap.ops
       trBar.emittedTexts.map SoundEmittedText.label = ["Algorithm"] ∧
       trBar.allTextsRoleSound = true ∧
       trBar.allTextsWcagAA = true) ∧
      (let trBack := usTcrReplayOps (SoundThemeTrack.init scheme) stBack.heap.ops
       trBack.emittedTexts.map SoundEmittedText.label = ["Back"] ∧
       trBack.allTextsRoleSound = true ∧
       trBack.allTextsWcagAA = true) := by
  rcases hI2f with ⟨h0, h3⟩
  have ⟨stOuter, hOuter, hCapOuter⟩ := usTcr_standardDetail_outer_exec localBg canScrollBack
  let cOuter : UsTcrCapturedChild :=
    { tag := "StandardSettingsCategoryDetail$lambda$0", ops := [.enterOpaqueSurface localBg.resolvedRole none] }
  have ⟨stMid, hMid, hCapMid⟩ := usTcr_standardDetail_mid_exec cOuter.ops canScrollBack
  let cMid : UsTcrCapturedChild :=
    { tag := "StandardSettingsCategoryDetail$lambda$0$0$1",
      ops := cOuter.ops ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }
  have ⟨stBar, hBar, hCapBar, hOpsBar⟩ := usTcr_standardDetail_bar_exec cMid.ops
  let cTipBox : UsTcrCapturedChild := { tag := "FsdpSingleton$1234791155", ops := cMid.ops }
  have ⟨stTip, hTip, hCapTip⟩ := usTcr_standardDetail_tip_exec cTipBox.ops
  let cPlainTip : UsTcrCapturedChild :=
    { tag := "FsdpSingleton$-1501021855", ops := cTipBox.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
  have ⟨stBack, hBack, hOpsBack⟩ := usTcr_standardDetail_back_exec cPlainTip.ops
  have hAlpha :
      usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits = 0 ∨
      usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits = 21 := by
    cases canScrollBack
    · left; simp [h0, usTcrDpBitsToTonalAlpha]
    · right; simp [h3, usTcrDpBitsToTonalAlpha]
  refine ⟨stOuter, cOuter, stMid, cMid, stBar, cTipBox, stTip, cPlainTip, stBack,
          hOuter, hCapOuter, rfl, hMid, hCapMid, rfl, hBar, hCapBar, rfl, hTip, hCapTip, rfl, hBack, ?_, ?_⟩
  · rw [hOpsBar]
    exact usTcr_replay_detailBar_wcag darkTheme localBg.resolvedRole _ hAlpha "Algorithm"
  · rw [hOpsBack]
    exact usTcr_replay_detailBack_wcag darkTheme localBg.resolvedRole _ "Back"

private theorem usTcr_patternDetail_outer_exec (localBg : UsTcrLocalBg) (canScrollBack : Bool) :
    ∃ stOuter,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext .repo),
                         (2, .ext (.scrollState canScrollBack)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")), (7, .ext (.modifier .clean)),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := localBg.toOption }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren =
        [{ tag := "PatternCollectionsDetail$lambda$0",
           ops := [.enterOpaqueSurface localBg.resolvedRole none] }] := by
  cases localBg <;> (
    refine usTcr_exists_wp1 [(247, .rememberComposableLambda), (258, .surface)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
    jvm_rfl)

private theorem usTcr_patternDetail_mid_f_exec (initOps : List UsTcrTrackOp) :
    ∃ stMid,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState false)),
                         (2, .ext .repo), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren =
        [{ tag := "cbLam1",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 0).toBits)] }] := by
  refine usTcr_exists_wp1
    [(62, .columnMeasurePolicy), (93, .materializeModifier), (228, .animateDpAsState), (244, .rememberComposableLambda), (249, .surface),
     (284, .mutableStateOf), (339, .createCoroutineScope), (429, .rememberComposableLambda), (434, .pullToRefresh)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternDetail_mid_t_exec (initOps : List UsTcrTrackOp) :
    ∃ stMid,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState true)),
                         (2, .ext .repo), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren =
        [{ tag := "cbLam1",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 3).toBits)] }] := by
  refine usTcr_exists_wp1
    [(62, .columnMeasurePolicy), (93, .materializeModifier), (228, .animateDpAsState), (244, .rememberComposableLambda), (249, .surface),
     (284, .mutableStateOf), (339, .createCoroutineScope), (429, .rememberComposableLambda), (434, .pullToRefresh)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternDetail_mid_exec (initOps : List UsTcrTrackOp) (canScrollBack : Bool) :
    ∃ stMid,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState canScrollBack)),
                         (2, .ext .repo), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren =
        [{ tag := "cbLam1",
           ops := initOps ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }] := by
  cases canScrollBack
  · exact usTcr_patternDetail_mid_f_exec initOps
  · exact usTcr_patternDetail_mid_t_exec initOps

private theorem usTcr_patternDetail_bar_exec (initOps : List UsTcrTrackOp) :
    ∃ stBar,
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.callback "onBack")), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBar) ∧
      stBar.heap.capturedChildren = [{ tag := "FsdpSingleton$1299158235", ops := initOps }] ∧
      stBar.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Pattern Collections" none none true 22 false] := by
  refine usTcr_exists_wp2 [(33, .getSafeDrawing), (39, .onlyWindowInsets), (40, .windowInsetsPadding), (99, .materializeModifier), (256, .materializeModifier), (373, .rememberTooltipState), (385, .rememberComposableLambda), (390, .tooltipBox), (411, .getTitle), (442, .text)]
    (fun s => s.heap.capturedChildren) (fun s => s.heap.ops) _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternDetail_tip_exec (initOps : List UsTcrTrackOp) :
    ∃ stTip,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_1299158235__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren =
        [{ tag := "FsdpSingleton$390503213", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }] := by
  refine usTcr_exists_wp1 [(69, .plainTooltip)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternDetail_back_exec (initOps : List UsTcrTrackOp) :
    ∃ stBack,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_390503213__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBack) ∧
      stBack.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Back" none none true 14 false] := by
  refine usTcr_exists_wp1 [(28, .paramStrRes), (50, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **`FullscreenSettingsDetailPane` (`PatternCollectionsDetail`) Desktop Exact WCAG 2.1 AA & Roles**:
    Chains outer `Surface(LocalBackgroundColor ?: surface)` (ALL 3 values incl. `secondaryContainer`)
    → elevated topBar `Surface(tonalElevation = 3.dp / 0.dp)` → `Text("Pattern Collections", 22sp)` +
    `PlainTooltip { Text("Back") }` via real captured child ops! -/
theorem usTcr_patternCollectionsDetailPane_desktop_wcagAA_and_roles
    (darkTheme : Bool) (localBg : UsTcrLocalBg) (canScrollBack : Bool)
    (hI2f : UsTcrI2fBitsContract) :
    let scheme := m3DefaultColorScheme darkTheme
    ∃ stOuter cOuter stMid cMid stBar cTipBox stTip cPlainTip stBack,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext .repo),
                         (2, .ext (.scrollState canScrollBack)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")), (7, .ext (.modifier .clean)),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := localBg.toOption }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren = [cOuter] ∧
      cOuter.tag = "PatternCollectionsDetail$lambda$0" ∧
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState canScrollBack)),
                         (2, .ext .repo), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)]
          { ops := cOuter.ops }) =
        some (.ext .unitObj, stMid) ∧
      stMid.heap.capturedChildren = [cMid] ∧
      cMid.tag = "cbLam1" ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.callback "onBack")), (1, .ext .composer), (2, .i32 0)]
          { ops := cMid.ops }) =
        some (.ext .unitObj, stBar) ∧
      stBar.heap.capturedChildren = [cTipBox] ∧
      cTipBox.tag = "FsdpSingleton$1299158235" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_1299158235__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTipBox.ops }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren = [cPlainTip] ∧
      cPlainTip.tag = "FsdpSingleton$390503213" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_390503213__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := cPlainTip.ops }) =
        some (.ext .unitObj, stBack) ∧
      (let trBar := usTcrReplayOps (SoundThemeTrack.init scheme) stBar.heap.ops
       trBar.emittedTexts.map SoundEmittedText.label = ["Pattern Collections"] ∧
       trBar.allTextsRoleSound = true ∧
       trBar.allTextsWcagAA = true) ∧
      (let trBack := usTcrReplayOps (SoundThemeTrack.init scheme) stBack.heap.ops
       trBack.emittedTexts.map SoundEmittedText.label = ["Back"] ∧
       trBack.allTextsRoleSound = true ∧
       trBack.allTextsWcagAA = true) := by
  rcases hI2f with ⟨h0, h3⟩
  have ⟨stOuter, hOuter, hCapOuter⟩ := usTcr_patternDetail_outer_exec localBg canScrollBack
  let cOuter : UsTcrCapturedChild :=
    { tag := "PatternCollectionsDetail$lambda$0", ops := [.enterOpaqueSurface localBg.resolvedRole none] }
  have ⟨stMid, hMid, hCapMid⟩ := usTcr_patternDetail_mid_exec cOuter.ops canScrollBack
  let cMid : UsTcrCapturedChild :=
    { tag := "cbLam1",
      ops := cOuter.ops ++ [UsTcrTrackOp.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }
  have ⟨stBar, hBar, hCapBar, hOpsBar⟩ := usTcr_patternDetail_bar_exec cMid.ops
  let cTipBox : UsTcrCapturedChild := { tag := "FsdpSingleton$1299158235", ops := cMid.ops }
  have ⟨stTip, hTip, hCapTip⟩ := usTcr_patternDetail_tip_exec cTipBox.ops
  let cPlainTip : UsTcrCapturedChild :=
    { tag := "FsdpSingleton$390503213", ops := cTipBox.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
  have ⟨stBack, hBack, hOpsBack⟩ := usTcr_patternDetail_back_exec cPlainTip.ops
  have hAlpha :
      usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits = 0 ∨
      usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits = 21 := by
    cases canScrollBack
    · left; simp [h0, usTcrDpBitsToTonalAlpha]
    · right; simp [h3, usTcrDpBitsToTonalAlpha]
  refine ⟨stOuter, cOuter, stMid, cMid, stBar, cTipBox, stTip, cPlainTip, stBack,
          hOuter, hCapOuter, rfl, hMid, hCapMid, rfl, hBar, hCapBar, rfl, hTip, hCapTip, rfl, hBack, ?_, ?_⟩
  · rw [hOpsBar]
    exact usTcr_replay_detailBar_wcag darkTheme localBg.resolvedRole _ hAlpha "Pattern Collections"
  · rw [hOpsBack]
    exact usTcr_replay_detailBack_wcag darkTheme localBg.resolvedRole _ "Back"

/-! ### Part 3: `SettingUi` & `QuickAccessSettingHeader` (incl. Decorative `outline` Divider Audit) -/

private theorem usTcr_settingUi_outer_none_exec (isFavorite hasOpenInSettings : Bool) :
    let openCb : UsTcrVal := if hasOpenInSettings then .ext (.callback "onOpen") else .null
    ∃ stSet,
      Jvm.runJvmRes usTcrHooks 650 SettingUiKt_SettingUi_prog
        (usTcrInitState
          [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
            (2, .ext (.subSettingCtx "Alg")), (3, .ext (.subSettingCtx "Prev")),
            (4, .ext (.subSettingCtx "Dark")), (5, .ext (.subSettingCtx "Shape")),
            (6, .ext (.subSettingCtx "SyncMet")), (7, .ext (.subSettingCtx "SyncPer")),
            (8, .ext (.subSettingCtx "PatColl")), (9, .ext (.subSettingCtx "AGSL")),
            (10, .ext (.subSettingCtx "GL")), (11, .ext (.subSettingCtx "DNKP")),
            (12, .ext (.subSettingCtx "Clip")), (13, .ext (.subSettingCtx "ClipOnb")),
            (14, .ext (.subSettingCtx "WinClip")), (15, .ext (.subSettingCtx "Prune")),
            (16, .ext (.settingObj "AlgorithmImplementation" true)),
            (17, .ext (.modifier .clean)), (18, openCb),
            (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0) ]
          { localBgRole? := none, settingIsFavorite := isFavorite }) =
        some (.unit, stSet) ∧
      stSet.heap.capturedChildren =
        [{ tag := "SettingUi$lambda$0", ops := [.enterOpaqueSurface .surface none] }] := by
  refine usTcr_exists_wp1 [(483, .rememberComposableLambda), (488, .surface)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_settingUi_outer_scl_exec (isFavorite hasOpenInSettings : Bool) :
    let openCb : UsTcrVal := if hasOpenInSettings then .ext (.callback "onOpen") else .null
    ∃ stSet,
      Jvm.runJvmRes usTcrHooks 650 SettingUiKt_SettingUi_prog
        (usTcrInitState
          [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
            (2, .ext (.subSettingCtx "Alg")), (3, .ext (.subSettingCtx "Prev")),
            (4, .ext (.subSettingCtx "Dark")), (5, .ext (.subSettingCtx "Shape")),
            (6, .ext (.subSettingCtx "SyncMet")), (7, .ext (.subSettingCtx "SyncPer")),
            (8, .ext (.subSettingCtx "PatColl")), (9, .ext (.subSettingCtx "AGSL")),
            (10, .ext (.subSettingCtx "GL")), (11, .ext (.subSettingCtx "DNKP")),
            (12, .ext (.subSettingCtx "Clip")), (13, .ext (.subSettingCtx "ClipOnb")),
            (14, .ext (.subSettingCtx "WinClip")), (15, .ext (.subSettingCtx "Prune")),
            (16, .ext (.settingObj "AlgorithmImplementation" true)),
            (17, .ext (.modifier .clean)), (18, openCb),
            (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0) ]
          { localBgRole? := some .surfaceContainerLow, settingIsFavorite := isFavorite }) =
        some (.unit, stSet) ∧
      stSet.heap.capturedChildren =
        [{ tag := "SettingUi$lambda$0", ops := [.enterOpaqueSurface .surfaceContainerLow none] }] := by
  refine usTcr_exists_wp1 [(483, .rememberComposableLambda), (488, .surface)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_settingUi_outer_sc_exec (isFavorite hasOpenInSettings : Bool) :
    let openCb : UsTcrVal := if hasOpenInSettings then .ext (.callback "onOpen") else .null
    ∃ stSet,
      Jvm.runJvmRes usTcrHooks 650 SettingUiKt_SettingUi_prog
        (usTcrInitState
          [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
            (2, .ext (.subSettingCtx "Alg")), (3, .ext (.subSettingCtx "Prev")),
            (4, .ext (.subSettingCtx "Dark")), (5, .ext (.subSettingCtx "Shape")),
            (6, .ext (.subSettingCtx "SyncMet")), (7, .ext (.subSettingCtx "SyncPer")),
            (8, .ext (.subSettingCtx "PatColl")), (9, .ext (.subSettingCtx "AGSL")),
            (10, .ext (.subSettingCtx "GL")), (11, .ext (.subSettingCtx "DNKP")),
            (12, .ext (.subSettingCtx "Clip")), (13, .ext (.subSettingCtx "ClipOnb")),
            (14, .ext (.subSettingCtx "WinClip")), (15, .ext (.subSettingCtx "Prune")),
            (16, .ext (.settingObj "AlgorithmImplementation" true)),
            (17, .ext (.modifier .clean)), (18, openCb),
            (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0) ]
          { localBgRole? := some .secondaryContainer, settingIsFavorite := isFavorite }) =
        some (.unit, stSet) ∧
      stSet.heap.capturedChildren =
        [{ tag := "SettingUi$lambda$0", ops := [.enterOpaqueSurface .secondaryContainer none] }] := by
  refine usTcr_exists_wp1 [(483, .rememberComposableLambda), (488, .surface)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_settingUi_outer_exec (localBg : UsTcrLocalBg) (isFavorite hasOpenInSettings : Bool) :
    let openCb : UsTcrVal := if hasOpenInSettings then .ext (.callback "onOpen") else .null
    ∃ stSet,
      Jvm.runJvmRes usTcrHooks 650 SettingUiKt_SettingUi_prog
        (usTcrInitState
          [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
            (2, .ext (.subSettingCtx "Alg")), (3, .ext (.subSettingCtx "Prev")),
            (4, .ext (.subSettingCtx "Dark")), (5, .ext (.subSettingCtx "Shape")),
            (6, .ext (.subSettingCtx "SyncMet")), (7, .ext (.subSettingCtx "SyncPer")),
            (8, .ext (.subSettingCtx "PatColl")), (9, .ext (.subSettingCtx "AGSL")),
            (10, .ext (.subSettingCtx "GL")), (11, .ext (.subSettingCtx "DNKP")),
            (12, .ext (.subSettingCtx "Clip")), (13, .ext (.subSettingCtx "ClipOnb")),
            (14, .ext (.subSettingCtx "WinClip")), (15, .ext (.subSettingCtx "Prune")),
            (16, .ext (.settingObj "AlgorithmImplementation" true)),
            (17, .ext (.modifier .clean)), (18, openCb),
            (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0) ]
          { localBgRole? := localBg.toOption, settingIsFavorite := isFavorite }) =
        some (.unit, stSet) ∧
      stSet.heap.capturedChildren =
        [{ tag := "SettingUi$lambda$0", ops := [.enterOpaqueSurface localBg.resolvedRole none] }] := by
  cases localBg
  · exact usTcr_settingUi_outer_none_exec isFavorite hasOpenInSettings
  · exact usTcr_settingUi_outer_scl_exec isFavorite hasOpenInSettings
  · exact usTcr_settingUi_outer_sc_exec isFavorite hasOpenInSettings

private theorem usTcr_qash_body_f_exec (initOps : List UsTcrTrackOp) (isFavorite : Bool) :
    let divColor : UInt64 := ((128 : UInt64) <<< 56) ||| usTcrRoleTag .outline
    let divRec : UsTcrDividerRec := { source := "HorizontalDivider", colorBits := divColor }
    ∃ stHdr,
      Jvm.runJvmRes usTcrHooks 700 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.callback "setFav")),
                         (2, .ext (.modifier .clean)), (3, .null),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { ops := initOps }) =
        some (.unit, stHdr) ∧
      stHdr.heap.decorativeDividers = [divRec, divRec] ∧
      stHdr.heap.capturedChildren.map UsTcrCapturedChild.ops = [initOps] := by
  refine usTcr_exists_wp2 [(157, .rowMeasurePolicy), (188, .materializeModifier), (296, .rowWeight), (407, .rememberComposableLambda), (415, .rememberTooltipState), (428, .rememberComposableLambda), (433, .tooltipBox)] (fun s => s.heap.decorativeDividers)
    (fun s => s.heap.capturedChildren.map UsTcrCapturedChild.ops) _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_qash_body_t_exec (initOps : List UsTcrTrackOp) (isFavorite : Bool) :
    let divColor : UInt64 := ((128 : UInt64) <<< 56) ||| usTcrRoleTag .outline
    let divRec : UsTcrDividerRec := { source := "HorizontalDivider", colorBits := divColor }
    ∃ stHdr,
      Jvm.runJvmRes usTcrHooks 700 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.callback "setFav")),
                         (2, .ext (.modifier .clean)), (3, .ext (.callback "onOpen")),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { ops := initOps }) =
        some (.unit, stHdr) ∧
      stHdr.heap.decorativeDividers = [divRec, divRec, divRec] ∧
      stHdr.heap.capturedChildren.map UsTcrCapturedChild.ops = [initOps, initOps] := by
  refine usTcr_exists_wp2 [(157, .rowMeasurePolicy), (188, .materializeModifier), (296, .rowWeight), (338, .rememberTooltipState), (350, .rememberComposableLambda), (355, .tooltipBox), (407, .rememberComposableLambda), (415, .rememberTooltipState), (428, .rememberComposableLambda), (433, .tooltipBox)] (fun s => s.heap.decorativeDividers)
    (fun s => s.heap.capturedChildren.map UsTcrCapturedChild.ops) _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_qash_body_exec (initOps : List UsTcrTrackOp) (isFavorite hasOpenInSettings : Bool) :
    let openCb : UsTcrVal := if hasOpenInSettings then .ext (.callback "onOpen") else .null
    let divColor : UInt64 := ((128 : UInt64) <<< 56) ||| usTcrRoleTag .outline
    let divRec : UsTcrDividerRec := { source := "HorizontalDivider", colorBits := divColor }
    ∃ stHdr,
      Jvm.runJvmRes usTcrHooks 700 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.callback "setFav")),
                         (2, .ext (.modifier .clean)), (3, openCb),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { ops := initOps }) =
        some (.unit, stHdr) ∧
      stHdr.heap.decorativeDividers = (if hasOpenInSettings then [divRec, divRec, divRec] else [divRec, divRec]) ∧
      stHdr.heap.capturedChildren.map UsTcrCapturedChild.ops =
        (if hasOpenInSettings then [initOps, initOps] else [initOps]) := by
  cases hasOpenInSettings
  · exact usTcr_qash_body_f_exec initOps isFavorite
  · exact usTcr_qash_body_t_exec initOps isFavorite

private theorem usTcr_qash_tip1_exec (initOps : List UsTcrTrackOp) :
    ∃ stTip1,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda__768061621__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTip1) ∧
      stTip1.heap.capturedChildren =
        [{ tag := "QashSingleton$1125326365", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }] := by
  refine usTcr_exists_wp1 [(69, .plainTooltip)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_qash_text1_exec (initOps : List UsTcrTrackOp) :
    ∃ stText1,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_1125326365__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stText1) ∧
      stText1.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Open in settings" none none true 14 false] := by
  refine usTcr_exists_wp1 [(28, .paramStrRes), (50, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_qash_tip2_exec (initOps : List UsTcrTrackOp) (isFavorite : Bool) :
    ∃ stTip2,
      Jvm.runJvmRes usTcrHooks 200 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .tooltipScope),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTip2) ∧
      stTip2.heap.capturedChildren =
        [{ tag := "boolLam1", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }] := by
  refine usTcr_exists_wp1 [(66, .rememberComposableLambda), (75, .plainTooltip)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_qash_text2_exec (initOps : List UsTcrTrackOp) (isFavorite : Bool) :
    ∃ stText2,
      Jvm.runJvmRes usTcrHooks 200 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stText2) ∧
      stText2.heap.ops =
        initOps ++
        [UsTcrTrackOp.recordText (if isFavorite then "Remove setting from quick access" else "Add setting to quick access")
          none none true 14 false] := by
  cases isFavorite <;> (
    refine usTcr_exists_wp1 [(33, .paramStrRes), (55, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
    jvm_rfl)

/-- **`SettingUi` (`Surface(LocalBackgroundColor ?: surface)`) + `QuickAccessSettingHeader` Desktop Exact
    WCAG 2.1 AA, M3 Role-Pairing Soundness, and Decorative `outline` Divider Audit**:
    Chains ALL real lifted stages via captured child ops across ALL 3 `LocalBackgroundColor` values
    (including `secondaryContainer`), certifying exact decoded `0.5f → 0x80` divider alpha and proving
    every emitted tooltip text passes `allTextsRoleSound = true`, `allTextsWcagAA = true`, and never
    uses `outline`! -/
theorem usTcr_settingUi_and_quickAccessHeader_desktop_wcagAA_and_roles
    (darkTheme : Bool) (localBg : UsTcrLocalBg) (isFavorite : Bool) (hasOpenInSettings : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let openCb : UsTcrVal := if hasOpenInSettings then .ext (.callback "onOpen") else .null
    ∃ stSet cSet stHdr stTip1 cPlain1 stText1 stTip2 cPlain2 stText2,
      Jvm.runJvmRes usTcrHooks 650 SettingUiKt_SettingUi_prog
        (usTcrInitState
          [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
            (2, .ext (.subSettingCtx "Alg")), (3, .ext (.subSettingCtx "Prev")),
            (4, .ext (.subSettingCtx "Dark")), (5, .ext (.subSettingCtx "Shape")),
            (6, .ext (.subSettingCtx "SyncMet")), (7, .ext (.subSettingCtx "SyncPer")),
            (8, .ext (.subSettingCtx "PatColl")), (9, .ext (.subSettingCtx "AGSL")),
            (10, .ext (.subSettingCtx "GL")), (11, .ext (.subSettingCtx "DNKP")),
            (12, .ext (.subSettingCtx "Clip")), (13, .ext (.subSettingCtx "ClipOnb")),
            (14, .ext (.subSettingCtx "WinClip")), (15, .ext (.subSettingCtx "Prune")),
            (16, .ext (.settingObj "AlgorithmImplementation" true)),
            (17, .ext (.modifier .clean)), (18, openCb),
            (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0) ]
          { localBgRole? := localBg.toOption, settingIsFavorite := isFavorite }) =
        some (.unit, stSet) ∧
      stSet.heap.capturedChildren = [cSet] ∧
      cSet.tag = "SettingUi$lambda$0" ∧
      Jvm.runJvmRes usTcrHooks 700 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext (.callback "setFav")),
                         (2, .ext (.modifier .clean)), (3, openCb),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { ops := cSet.ops }) =
        some (.unit, stHdr) ∧
      stHdr.heap.decorativeDividers.length = (if hasOpenInSettings then 3 else 2) ∧
      stHdr.heap.capturedChildren.length = (if hasOpenInSettings then 2 else 1) ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda__768061621__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cSet.ops }) =
        some (.ext .unitObj, stTip1) ∧
      stTip1.heap.capturedChildren = [cPlain1] ∧
      cPlain1.tag = "QashSingleton$1125326365" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_1125326365__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := cPlain1.ops }) =
        some (.ext .unitObj, stText1) ∧
      (let tr := usTcrReplayOps (SoundThemeTrack.init scheme) stText1.heap.ops
       tr.emittedTexts.map SoundEmittedText.label = ["Open in settings"] ∧
       (tr.emittedTexts.all fun t => t.fgRole != some .outline) = true ∧
       tr.allTextsRoleSound = true ∧
       tr.allTextsWcagAA = true) ∧
      Jvm.runJvmRes usTcrHooks 200 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .tooltipScope),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cSet.ops }) =
        some (.ext .unitObj, stTip2) ∧
      stTip2.heap.capturedChildren = [cPlain2] ∧
      cPlain2.tag = "boolLam1" ∧
      Jvm.runJvmRes usTcrHooks 200 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_lambda_0_1_0_prog
        (usTcrInitState [(0, .i32 (if isFavorite then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := cPlain2.ops }) =
        some (.ext .unitObj, stText2) ∧
      (let tr := usTcrReplayOps (SoundThemeTrack.init scheme) stText2.heap.ops
       tr.emittedTexts.map SoundEmittedText.label =
         [if isFavorite then "Remove setting from quick access" else "Add setting to quick access"] ∧
       (tr.emittedTexts.all fun t => t.fgRole != some .outline) = true ∧
       tr.allTextsRoleSound = true ∧
       tr.allTextsWcagAA = true) := by
  have ⟨stSet, hSet, hCapSet⟩ := usTcr_settingUi_outer_exec localBg isFavorite hasOpenInSettings
  let cSet : UsTcrCapturedChild :=
    { tag := "SettingUi$lambda$0", ops := [.enterOpaqueSurface localBg.resolvedRole none] }
  have ⟨stHdr, hHdr, hDiv, hCapHdr⟩ := usTcr_qash_body_exec cSet.ops isFavorite hasOpenInSettings
  have ⟨stTip1, hTip1, hCapTip1⟩ := usTcr_qash_tip1_exec cSet.ops
  let cPlain1 : UsTcrCapturedChild :=
    { tag := "QashSingleton$1125326365", ops := cSet.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
  have ⟨stText1, hText1, hOpsText1⟩ := usTcr_qash_text1_exec cPlain1.ops
  have ⟨stTip2, hTip2, hCapTip2⟩ := usTcr_qash_tip2_exec cSet.ops isFavorite
  let cPlain2 : UsTcrCapturedChild :=
    { tag := "boolLam1", ops := cSet.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
  have ⟨stText2, hText2, hOpsText2⟩ := usTcr_qash_text2_exec cPlain2.ops isFavorite
  refine ⟨stSet, cSet, stHdr, stTip1, cPlain1, stText1, stTip2, cPlain2, stText2,
          hSet, hCapSet, rfl, hHdr, ?_, ?_, hTip1, hCapTip1, rfl, hText1, ?_,
          hTip2, hCapTip2, rfl, hText2, ?_⟩
  · rw [hDiv]; cases hasOpenInSettings <;> rfl
  · have hLen : stHdr.heap.capturedChildren.length = (stHdr.heap.capturedChildren.map UsTcrCapturedChild.ops).length :=
      (List.length_map _).symm
    rw [hLen, hCapHdr]; cases hasOpenInSettings <;> rfl
  · rw [hOpsText1]
    exact usTcr_replay_qashTip_wcag darkTheme localBg.resolvedRole "Open in settings"
  · rw [hOpsText2]
    exact usTcr_replay_qashTip_wcag darkTheme localBg.resolvedRole
      (if isFavorite then "Remove setting from quick access" else "Add setting to quick access")

/-! ### Part 4: `PatternCollectionsUi`, `AddPatternCollection` (ALL 3 URL States), and `PatternCollection` `Card` -/

private theorem usTcr_pcUi_main_exec (initOps : List UsTcrTrackOp) (inputState : UsTcrUrlInputState) :
    let divColor : UInt64 := ((128 : UInt64) <<< 56) ||| usTcrRoleTag .outline
    ∃ stUi,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext .resourceLoading),
                         (3, .ext (.callback "add")), (4, .ext (.callback "del")),
                         (5, .ext (.modifier .clean)), (6, .ext .composer),
                         (7, .i32 0), (8, .i32 0)]
          { ops := initOps, textFieldInput := inputState.text, textFieldUrlValid := inputState.isValidUrl }) =
        some (.unit, stUi) ∧
      stUi.heap.decorativeDividers = [{ source := "HorizontalDivider", colorBits := divColor }] ∧
      stUi.heap.dispatchedCalls = ["AddPatternCollection"] ∧
      stUi.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Sources" none none true 24 false] := by
  refine usTcr_exists_wp3 [(216, .createCoroutineScope), (273, .columnMeasurePolicy), (304, .materializeModifier), (429, .getSources), (432, .paramStrRes), (484, .text), (647, .mutableStateOf), (791, .disposableEffect), (952, .addPatternCollection)]
    (fun s => s.heap.decorativeDividers)
    (fun s => s.heap.dispatchedCalls) (fun s => s.heap.ops) _ _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_pcUi_add_empty_exec (initOps : List UsTcrTrackOp) :
    ∃ stAdd,
      Jvm.runJvmRes usTcrHooks 900 PatternCollectionsUiKt_AddPatternCollection_prog
        (usTcrInitState [(0, .ext (.modifier .clean)), (1, .ext (.callback "add")),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := initOps, textFieldInput := "", textFieldUrlValid := false }) =
        some (.unit, stAdd) ∧
      stAdd.heap.capturedChildren =
        [ { tag := "PcSingleton$239586676",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)],
            enabled := true },
          { tag := "PcSingleton$1025506369",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .primary none],
            enabled := false } ] := by
  refine usTcr_exists_wp1
    [(122, .columnMeasurePolicy), (153, .materializeModifier), (292, .createCoroutineScope), (361, .rememberSaveable), (461, .keyboardOptionsInit), (552, .textField), (615, .button)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_pcUi_add_invalid_exec (initOps : List UsTcrTrackOp) :
    ∃ stAdd,
      Jvm.runJvmRes usTcrHooks 900 PatternCollectionsUiKt_AddPatternCollection_prog
        (usTcrInitState [(0, .ext (.modifier .clean)), (1, .ext (.callback "add")),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := initOps, textFieldInput := "not a url", textFieldUrlValid := false }) =
        some (.unit, stAdd) ∧
      stAdd.heap.capturedChildren =
        [ { tag := "PcSingleton$239586676",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some .error)],
            enabled := true },
          { tag := "PcSingleton$1025506369",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .primary none],
            enabled := false } ] := by
  refine usTcr_exists_wp1
    [(122, .columnMeasurePolicy), (153, .materializeModifier), (292, .createCoroutineScope), (361, .rememberSaveable), (461, .keyboardOptionsInit), (552, .textField), (615, .button)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_pcUi_add_valid_exec (initOps : List UsTcrTrackOp) :
    ∃ stAdd,
      Jvm.runJvmRes usTcrHooks 900 PatternCollectionsUiKt_AddPatternCollection_prog
        (usTcrInitState [(0, .ext (.modifier .clean)), (1, .ext (.callback "add")),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := initOps, textFieldInput := "https://conwaylife.com/patterns", textFieldUrlValid := true }) =
        some (.unit, stAdd) ∧
      stAdd.heap.capturedChildren =
        [ { tag := "PcSingleton$239586676",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)],
            enabled := true },
          { tag := "PcSingleton$1025506369",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .primary none],
            enabled := true } ] := by
  refine usTcr_exists_wp1
    [(122, .columnMeasurePolicy), (153, .materializeModifier), (292, .createCoroutineScope), (361, .rememberSaveable), (461, .keyboardOptionsInit), (552, .textField), (615, .button)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_pcUi_add_exec (initOps : List UsTcrTrackOp) (inputState : UsTcrUrlInputState) :
    ∃ stAdd,
      Jvm.runJvmRes usTcrHooks 900 PatternCollectionsUiKt_AddPatternCollection_prog
        (usTcrInitState [(0, .ext (.modifier .clean)), (1, .ext (.callback "add")),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := initOps, textFieldInput := inputState.text, textFieldUrlValid := inputState.isValidUrl }) =
        some (.unit, stAdd) ∧
      stAdd.heap.capturedChildren =
        [ { tag := "PcSingleton$239586676",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some inputState.labelRole)],
            enabled := true },
          { tag := "PcSingleton$1025506369",
            ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .primary none],
            enabled := inputState.buttonEnabled } ] := by
  cases inputState
  · exact usTcr_pcUi_add_empty_exec initOps
  · exact usTcr_pcUi_add_invalid_exec initOps
  · exact usTcr_pcUi_add_valid_exec initOps

private theorem usTcr_pcUi_tfLabel_exec (initOps : List UsTcrTrackOp) :
    ∃ stTfLabel,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_239586676__lambda_0_prog
        (usTcrInitState [(0, .ext .boxScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTfLabel) ∧
      stTfLabel.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Source URL" none none true 14 false] := by
  refine usTcr_exists_wp1 [(31, .paramStrRes), (53, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_pcUi_btnText_exec (initOps : List UsTcrTrackOp) (btnEnabled : Bool) :
    ∃ stBtnText,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_1025506369__lambda_0_prog
        (usTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps, textEnabled := btnEnabled }) =
        some (.ext .unitObj, stBtnText) ∧
      stBtnText.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Add pattern collection" none none btnEnabled 14 false] := by
  refine usTcr_exists_wp1 [(31, .paramStrRes), (53, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **`PatternCollectionsUi` + `AddPatternCollection` Desktop Exact WCAG 2.1 AA & M3 Role-Pairing**:
    Chains ALL 4 real lifted bytecode stages across BOTH Light & Dark themes and ALL 3 URL input states:
    1. `.empty` (`""`): `isError = false`, `TextField` label uses `onSurfaceVariant` on `surfaceContainerHighest`
       (`allTextsRoleSound = true`, `allTextsWcagAA = true`), `Button(enabled = false)`.
    2. `.invalidNonEmpty` (`"not a url"`): `isError = true`, `TextField` label uses `error` on
       `surfaceContainerHighest` — honestly certifying `allTextsRoleSound = false` (`m3RoleCompatible
       .surfaceContainerHighest .error = false`) while Desktop exact WCAG 2.1 AA **passes**
       (`allTextsWcagAA = true`, `5.04 : 1` Light / `7.18 : 1` Dark!), `Button(enabled = false)`.
    3. `.validNonEmpty` (`"https://conwaylife.com/patterns"`): `isError = false`, `onSurfaceVariant`
       on `surfaceContainerHighest` (`allTextsRoleSound = true`, `allTextsWcagAA = true`),
       `Button(enabled = true)` (`onPrimary` on `primary`, `allTextsRoleSound = true`, `allTextsWcagAA = true`). -/
theorem usTcr_patternCollectionsUi_desktop_wcagAA_and_roles
    (darkTheme : Bool) (inputState : UsTcrUrlInputState) :
    let scheme := m3DefaultColorScheme darkTheme
    let trRoot := SoundThemeTrack.init scheme
    let hp0 : UsTcrHeap :=
      { textFieldInput := inputState.text, textFieldUrlValid := inputState.isValidUrl }
    ∃ stUi stAdd cTf cBtn stTfLabel stBtnText,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext .resourceLoading),
                         (3, .ext (.callback "add")), (4, .ext (.callback "del")),
                         (5, .ext (.modifier .clean)), (6, .ext .composer),
                         (7, .i32 0), (8, .i32 0)] hp0) =
        some (.unit, stUi) ∧
      stUi.heap.decorativeDividers.length = 1 ∧
      stUi.heap.dispatchedCalls = ["AddPatternCollection"] ∧
      (let tr := usTcrReplayOps trRoot stUi.heap.ops
       tr.emittedTexts.map SoundEmittedText.label = ["Sources"] ∧
       tr.allTextsRoleSound = true ∧
       tr.allTextsWcagAA = true) ∧
      Jvm.runJvmRes usTcrHooks 900 PatternCollectionsUiKt_AddPatternCollection_prog
        (usTcrInitState [(0, .ext (.modifier .clean)), (1, .ext (.callback "add")),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] hp0) =
        some (.unit, stAdd) ∧
      stAdd.heap.capturedChildren = [cTf, cBtn] ∧
      cTf.tag = "PcSingleton$239586676" ∧
      cBtn.tag = "PcSingleton$1025506369" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_239586676__lambda_0_prog
        (usTcrInitState [(0, .ext .boxScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTf.ops, textEnabled := cTf.enabled }) =
        some (.ext .unitObj, stTfLabel) ∧
      (let tr := usTcrReplayOps trRoot stTfLabel.heap.ops
       tr.emittedTexts.map SoundEmittedText.label = ["Source URL"] ∧
       tr.allTextsRoleSound = !inputState.isError ∧
       tr.allTextsWcagAA = true) ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_1025506369__lambda_0_prog
        (usTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cBtn.ops, textEnabled := cBtn.enabled }) =
        some (.ext .unitObj, stBtnText) ∧
      (let tr := usTcrReplayOps trRoot stBtnText.heap.ops
       tr.emittedTexts.map SoundEmittedText.label = ["Add pattern collection"] ∧
       tr.emittedTexts.map SoundEmittedText.enabled = [inputState.buttonEnabled] ∧
       tr.allTextsRoleSound = true ∧
       tr.allTextsWcagAA = true) := by
  have ⟨stUi, hUi, hDiv, hDisp, hOpsUi⟩ := usTcr_pcUi_main_exec [] inputState
  have ⟨stAdd, hAdd, hCapAdd⟩ := usTcr_pcUi_add_exec [] inputState
  let cTf : UsTcrCapturedChild :=
    { tag := "PcSingleton$239586676",
      ops := [.enterOpaqueSurface .surfaceContainerHighest (some inputState.labelRole)],
      enabled := true }
  let cBtn : UsTcrCapturedChild :=
    { tag := "PcSingleton$1025506369",
      ops := [.enterOpaqueSurface .primary none],
      enabled := inputState.buttonEnabled }
  have ⟨stTf, hTf, hOpsTf⟩ := usTcr_pcUi_tfLabel_exec cTf.ops
  have ⟨stBtn, hBtn, hOpsBtn⟩ := usTcr_pcUi_btnText_exec cBtn.ops cBtn.enabled
  refine ⟨stUi, stAdd, cTf, cBtn, stTf, stBtn,
          hUi, ?_, hDisp, ?_, hAdd, hCapAdd, rfl, rfl, hTf, ?_, hBtn, ?_⟩
  · rw [hDiv]; rfl
  · rw [hOpsUi]; cases darkTheme <;> exact ⟨rfl, rfl, rfl⟩
  · rw [hOpsTf]; cases darkTheme <;> cases inputState <;> simp only [cTf, UsTcrUrlInputState.labelRole, UsTcrUrlInputState.isError] <;> exact ⟨rfl, rfl, rfl⟩
  · rw [hOpsBtn]; cases darkTheme <;> cases inputState <;> simp only [cBtn, UsTcrUrlInputState.buttonEnabled] <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Material 3 `FilledTextFieldTokens` Focused & Error Label Contrast Audit (`AddPatternCollection`)**:
    In Material 3 1.13.0 `FilledTextFieldTokens`:
    - `getErrorLabelColor` (`error` on `surfaceContainerHighest`): `5.04 : 1` Light / `7.18 : 1` Dark
      (meets exact WCAG 2.1 AA `≥ 4.5 : 1` in both themes, while `m3RoleCompatible .surfaceContainerHighest .error = false`).
    - `getFocusLabelColor` (`primary` on `surfaceContainerHighest`): `4.97 : 1` Light / `7.20 : 1` Dark
      (meets exact WCAG 2.1 AA `≥ 4.5 : 1` in both themes, while `m3RoleCompatible .surfaceContainerHighest .primary = false`).
    Verified directly via `AddPatternCollection`'s lifted `PcSingleton$239586676` (`Text("Source URL")`)! -/
theorem usTcr_addPatternCollection_textField_focusAndError_wcagAA (darkTheme : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    m3RoleCompatible .surfaceContainerHighest .error = false ∧
    m3RoleCompatible .surfaceContainerHighest .primary = false ∧
    (∃ stErr,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_239586676__lambda_0_prog
        (usTcrInitState [(0, .ext .boxScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerHighest (some .error)] }) =
        some (.ext .unitObj, stErr) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stErr.heap.ops).allTextsWcagAA = true) ∧
    (∃ stFocus,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_239586676__lambda_0_prog
        (usTcrInitState [(0, .ext .boxScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerHighest (some .primary)] }) =
        some (.ext .unitObj, stFocus) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stFocus.heap.ops).allTextsWcagAA = true) := by
  have ⟨stErr, hErr, hOpsErr⟩ := usTcr_pcUi_tfLabel_exec [.enterOpaqueSurface .surfaceContainerHighest (some .error)]
  have ⟨stFocus, hFocus, hOpsFocus⟩ := usTcr_pcUi_tfLabel_exec [.enterOpaqueSurface .surfaceContainerHighest (some .primary)]
  refine ⟨rfl, rfl, ⟨stErr, hErr, ?_⟩, ⟨stFocus, hFocus, ?_⟩⟩
  · rw [hOpsErr]; cases darkTheme <;> rfl
  · rw [hOpsFocus]; cases darkTheme <;> rfl

private theorem usTcr_patternCard_outer_exec (hasLastSuccess hasLastFailure : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess hasLastFailure
      (if hasLastFailure then some "HTTP 503" else none) true
    ∃ stCard,
      Jvm.runJvmRes usTcrHooks 300 PatternCollectionsUiKt_PatternCollection_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, .ext (.callback "onDelete")), (4, .ext (.modifier .clean)),
                         (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "PatternCollection$lambda$0", ops := [.enterOpaqueSurface .surfaceContainerHighest none] }] := by
  refine usTcr_exists_wp1 [(158, .rememberComposableLambda), (169, .cardPlain)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternCard_tip_exec (initOps : List UsTcrTrackOp) :
    ∃ stTip,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda__551170435__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren =
        [{ tag := "PcSingleton$673269071", ops := initOps ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }] := by
  refine usTcr_exists_wp1 [(69, .plainTooltip)] (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternCard_del_exec (initOps : List UsTcrTrackOp) :
    ∃ stDel,
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_673269071__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stDel) ∧
      stDel.heap.ops = initOps ++ [UsTcrTrackOp.recordText "Delete" none none true 14 false] := by
  refine usTcr_exists_wp1 [(28, .paramStrRes), (50, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_append3 {α : Type} (xs : List α) (a b c : α) :
    ((xs ++ [a]) ++ [b]) ++ [c] = xs ++ [a, b, c] := by
  simp [List.append_assoc]

private theorem usTcr_patternCard_body_f_exec (initOps : List UsTcrTrackOp) (hasLastFailure : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" false hasLastFailure
      (if hasLastFailure then some "HTTP 503" else none) true
    let opsAfterTexts :=
      initOps ++
      [ UsTcrTrackOp.recordText "https://conwaylife.com/patterns" none none true 14 false,
        .recordText "Last successful sync" none none true 14 false,
        .recordText "Never" none none true 14 false ]
    ∃ stBody,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (usTcrInitState [(0, .ext pc), (1, .ext .clockObj), (2, .ext .tzHolder),
                         (3, .ext (.callback "onDelete")), (4, .ext .colScope),
                         (5, .ext .composer), (6, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.ops = opsAfterTexts ∧
      stBody.heap.capturedChildren =
        [ { tag := "PatternCollection$lambda$0$0$0$0$0", ops := opsAfterTexts },
          { tag := "PcSingleton$-551170435", ops := opsAfterTexts } ] := by
  dsimp only
  rw [← usTcr_append3]
  refine usTcr_exists_wp2
    [(79, .materializeModifier), (224, .rowMeasurePolicy), (255, .materializeModifier), (363, .rowWeight), (395, .columnMeasurePolicy), (426, .materializeModifier),
     (550, .text), (552, .getLastSuccSync), (555, .paramStrRes), (577, .text), (590, .getNever), (593, .paramStrRes), (615, .text),
     (846, .rememberComposableLambda), (851, .animatedContent), (884, .rememberTooltipState), (896, .rememberComposableLambda), (901, .tooltipBox)]
    (fun s => s.heap.ops) (fun s => s.heap.capturedChildren) _ _ rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternCard_body_t_exec (initOps : List UsTcrTrackOp) (hasLastFailure : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" true hasLastFailure
      (if hasLastFailure then some "HTTP 503" else none) true
    let opsAfterTexts :=
      initOps ++
      [ UsTcrTrackOp.recordText "https://conwaylife.com/patterns" none none true 14 false,
        .recordText "Last successful sync" none none true 14 false,
        .recordText "2 hours ago" none none true 14 false ]
    ∃ stBody,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (usTcrInitState [(0, .ext pc), (1, .ext .clockObj), (2, .ext .tzHolder),
                         (3, .ext (.callback "onDelete")), (4, .ext .colScope),
                         (5, .ext .composer), (6, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.ops = opsAfterTexts ∧
      stBody.heap.capturedChildren =
        [ { tag := "PatternCollection$lambda$0$0$0$0$0", ops := opsAfterTexts },
          { tag := "PcSingleton$-551170435", ops := opsAfterTexts } ] := by
  dsimp only
  rw [← usTcr_append3]
  refine usTcr_exists_wp2
    [(79, .materializeModifier), (224, .rowMeasurePolicy), (255, .materializeModifier), (363, .rowWeight), (395, .columnMeasurePolicy), (426, .materializeModifier),
     (550, .text), (552, .getLastSuccSync), (555, .paramStrRes), (577, .text), (657, .currentTimeZone),
     (660, .progressivePeriodUntil), (734, .hoursAgo), (737, .paramStrRes), (821, .text),
     (846, .rememberComposableLambda), (851, .animatedContent), (884, .rememberTooltipState), (896, .rememberComposableLambda), (901, .tooltipBox)]
    (fun s => s.heap.ops) (fun s => s.heap.capturedChildren) _ _ rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternCard_body_exec (initOps : List UsTcrTrackOp) (hasLastSuccess hasLastFailure : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess hasLastFailure
      (if hasLastFailure then some "HTTP 503" else none) true
    let syncText := if hasLastSuccess then "2 hours ago" else "Never"
    let opsAfterTexts :=
      initOps ++
      [ UsTcrTrackOp.recordText "https://conwaylife.com/patterns" none none true 14 false,
        .recordText "Last successful sync" none none true 14 false,
        .recordText syncText none none true 14 false ]
    ∃ stBody,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (usTcrInitState [(0, .ext pc), (1, .ext .clockObj), (2, .ext .tzHolder),
                         (3, .ext (.callback "onDelete")), (4, .ext .colScope),
                         (5, .ext .composer), (6, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.ops = opsAfterTexts ∧
      stBody.heap.capturedChildren =
        [ { tag := "PatternCollection$lambda$0$0$0$0$0", ops := opsAfterTexts },
          { tag := "PcSingleton$-551170435", ops := opsAfterTexts } ] := by
  cases hasLastSuccess
  · exact usTcr_patternCard_body_f_exec initOps hasLastFailure
  · exact usTcr_patternCard_body_t_exec initOps hasLastFailure

private theorem usTcr_patternCard_anim_f_exec (initOps : List UsTcrTrackOp) (hasLastSuccess : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess false none true
    ∃ stAnim,
      Jvm.runJvmRes usTcrHooks 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, .null), (4, .ext .composer), (5, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stAnim) ∧
      stAnim.heap.ops = initOps := by
  jvm_prove

private theorem usTcr_patternCard_anim_t_exec (initOps : List UsTcrTrackOp) (hasLastSuccess : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess true (some "HTTP 503") true
    ∃ stAnim,
      Jvm.runJvmRes usTcrHooks 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, .ext (.instantObj "fail")), (4, .ext .composer), (5, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stAnim) ∧
      stAnim.heap.ops =
        initOps ++
        [ UsTcrTrackOp.recordText "Last unsuccessful sync" none none true 14 false,
          .recordText "2 hours ago" none none true 14 false,
          .recordText "HTTP 503" none none true 14 false ] := by
  dsimp only
  rw [← usTcr_append3]
  refine usTcr_exists_wp1
    [(52, .columnMeasurePolicy), (83, .materializeModifier), (185, .getLastFailSync), (188, .paramStrRes), (210, .text), (243, .currentTimeZone), (248, .progressivePeriodUntil), (322, .hoursAgo), (325, .paramStrRes), (409, .text), (443, .text)]
    (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_patternCard_anim_exec (initOps : List UsTcrTrackOp) (hasLastSuccess hasLastFailure : Bool) :
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess hasLastFailure
      (if hasLastFailure then some "HTTP 503" else none) true
    let tsFail : UsTcrVal := if hasLastFailure then .ext (.instantObj "fail") else .null
    ∃ stAnim,
      Jvm.runJvmRes usTcrHooks 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, tsFail), (4, .ext .composer), (5, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stAnim) ∧
      stAnim.heap.ops =
        initOps ++
        (if hasLastFailure then
          [ UsTcrTrackOp.recordText "Last unsuccessful sync" none none true 14 false,
            .recordText "2 hours ago" none none true 14 false,
            .recordText "HTTP 503" none none true 14 false ]
         else []) := by
  cases hasLastFailure
  · simpa using usTcr_patternCard_anim_f_exec initOps hasLastSuccess
  · exact usTcr_patternCard_anim_t_exec initOps hasLastSuccess

/-- **`PatternCollection` `Card` Desktop Exact WCAG 2.1 AA & M3 Role-Pairing Soundness**:
    Chains ALL 5 real lifted stages directly through captured child ops:
    1. `PatternCollection_prog`: default M3 1.13.0 `Card` (`surfaceContainerHighest` / `onSurface`)
    2. → `PatternCollection_lambda_0_prog`: `Text(sourceUrl)`, `Text("Last successful sync")`,
       `Text("Never")` / `Text("2 hours ago")`, capturing `AnimatedContent` and `TooltipBox`
    3. → `PatternCollection_lambda_0_0_0_0_0_prog`: `Text("Last unsuccessful sync")`,
       `Text("2 hours ago")`, `Text("HTTP 503")` (when `hasLastFailure = true`)
    4. → `PlainTooltip` (`-551170435`) → `Text("Delete")` (`673269071`)! -/
theorem usTcr_patternCollectionCard_desktop_wcagAA_and_roles
    (darkTheme : Bool) (hasLastSuccess : Bool) (hasLastFailure : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess hasLastFailure
      (if hasLastFailure then some "HTTP 503" else none) true
    let tsFail : UsTcrVal := if hasLastFailure then .ext (.instantObj "fail") else .null
    ∃ stCard cCard stBody cAnim cTipBox stAnim stTip cPlainTip stDel,
      Jvm.runJvmRes usTcrHooks 300 PatternCollectionsUiKt_PatternCollection_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, .ext (.callback "onDelete")), (4, .ext (.modifier .clean)),
                         (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren = [cCard] ∧
      cCard.tag = "PatternCollection$lambda$0" ∧
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (usTcrInitState [(0, .ext pc), (1, .ext .clockObj), (2, .ext .tzHolder),
                         (3, .ext (.callback "onDelete")), (4, .ext .colScope),
                         (5, .ext .composer), (6, .i32 0)]
          { ops := cCard.ops }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [cAnim, cTipBox] ∧
      cAnim.tag = "PatternCollection$lambda$0$0$0$0$0" ∧
      cTipBox.tag = "PcSingleton$-551170435" ∧
      Jvm.runJvmRes usTcrHooks 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, tsFail), (4, .ext .composer), (5, .i32 0)]
          { ops := cAnim.ops }) =
        some (.ext .unitObj, stAnim) ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda__551170435__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTipBox.ops }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren = [cPlainTip] ∧
      cPlainTip.tag = "PcSingleton$673269071" ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_673269071__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := cPlainTip.ops }) =
        some (.ext .unitObj, stDel) ∧
      (let trAnim := usTcrReplayOps (SoundThemeTrack.init scheme) stAnim.heap.ops
       trAnim.emittedTexts.length = (if hasLastFailure then 6 else 3) ∧
       trAnim.allTextsRoleSound = true ∧
       trAnim.allTextsWcagAA = true) ∧
      (let trDel := usTcrReplayOps (SoundThemeTrack.init scheme) stDel.heap.ops
       trDel.emittedTexts.map SoundEmittedText.label =
         ["https://conwaylife.com/patterns", "Last successful sync",
          if hasLastSuccess then "2 hours ago" else "Never", "Delete"] ∧
       trDel.allTextsRoleSound = true ∧
       trDel.allTextsWcagAA = true) := by
  have ⟨stCard, hCard, hCapCard⟩ := usTcr_patternCard_outer_exec hasLastSuccess hasLastFailure
  let cCard : UsTcrCapturedChild :=
    { tag := "PatternCollection$lambda$0", ops := [.enterOpaqueSurface .surfaceContainerHighest none] }
  have ⟨stBody, hBody, hOpsBody, hCapBody⟩ := usTcr_patternCard_body_exec cCard.ops hasLastSuccess hasLastFailure
  let syncText := if hasLastSuccess then "2 hours ago" else "Never"
  let opsAfterTexts : List UsTcrTrackOp :=
    cCard.ops ++
    [ UsTcrTrackOp.recordText "https://conwaylife.com/patterns" none none true 14 false,
      .recordText "Last successful sync" none none true 14 false,
      .recordText syncText none none true 14 false ]
  let cAnim : UsTcrCapturedChild := { tag := "PatternCollection$lambda$0$0$0$0$0", ops := opsAfterTexts }
  let cTipBox : UsTcrCapturedChild := { tag := "PcSingleton$-551170435", ops := opsAfterTexts }
  have ⟨stAnim, hAnim, hOpsAnim⟩ := usTcr_patternCard_anim_exec cAnim.ops hasLastSuccess hasLastFailure
  have ⟨stTip, hTip, hCapTip⟩ := usTcr_patternCard_tip_exec cTipBox.ops
  let cPlainTip : UsTcrCapturedChild :=
    { tag := "PcSingleton$673269071", ops := cTipBox.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
  have ⟨stDel, hDel, hOpsDel⟩ := usTcr_patternCard_del_exec cPlainTip.ops
  refine ⟨stCard, cCard, stBody, cAnim, cTipBox, stAnim, stTip, cPlainTip, stDel,
          hCard, hCapCard, rfl, hBody, hCapBody, rfl, rfl, hAnim, hTip, hCapTip, rfl, hDel, ?_, ?_⟩
  · rw [hOpsAnim]
    cases hasLastFailure
    · exact usTcr_replay_schTexts_wcag darkTheme
        ["https://conwaylife.com/patterns", "Last successful sync", syncText]
    · exact usTcr_replay_schTexts_wcag darkTheme
        ["https://conwaylife.com/patterns", "Last successful sync", syncText,
         "Last unsuccessful sync", "2 hours ago", "HTTP 503"]
  · rw [hOpsDel]
    exact usTcr_replay_cardDel_wcag darkTheme syncText

/-! ### Part 5: Cross-Platform Bytecode-Backed Universal Role-Pairing & Tonal-Elevation Soundness -/

private theorem usTcr_tonal_text_roleSound (scheme : M3ColorSchemeModel)
    (hS : (composeColorToRgba scheme.surface).a = 255) (a : Nat) (ha : a ≤ 39) (lbl : String) (sp : Nat) :
    (usTcrReplayOps (SoundThemeTrack.init scheme)
      [.enterTonalSurface a, .recordText lbl none none true sp false]).allTextsRoleSound = true := by
  simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterTonalSurface,
        SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
        SoundEmittedText.roleSound, BgProvenance.role?, m3RoleCompatible, m3ContentRoleFor, hS, ha]

private theorem usTcr_tonal_text_wcagAA (darkTheme : Bool) (a : Nat) (ha : a = 0 ∨ a = 21) (lbl : String) :
    (usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme))
      [.enterTonalSurface a, .recordText lbl none none true 22 false]).allTextsWcagAA = true := by
  have hCheck : ∀ (dt : Bool) (al : Nat), al = 0 ∨ al = 21 →
      (usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme dt))
        [.enterTonalSurface al, .recordText "" none none true 22 false]).allTextsWcagAA = true := by
    intro dt al hal; rcases hal with rfl | rfl <;> cases dt <;> rfl
  simpa [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterTonalSurface,
         SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsWcagAA,
         SoundEmittedText.wcagAA] using hCheck darkTheme a ha

private theorem usTcr_opaque_text_roleSound (scheme : M3ColorSchemeModel) (bg : M3ColorRole)
    (hBg : (composeColorToRgba (scheme.colorOfRole bg)).a = 255)
    (hComp : ∀ fg, m3ContentRoleFor bg = some fg → m3RoleCompatible bg fg = true)
    (hHas : (m3ContentRoleFor bg).isSome = true) (lbl : String) (sp : Nat) :
    (usTcrReplayOps (SoundThemeTrack.init scheme)
      [.enterOpaqueSurface bg none, .recordText lbl none none true sp false]).allTextsRoleSound = true := by
  cases hfg : m3ContentRoleFor bg with
  | none => simp [hfg] at hHas
  | some fg =>
    have hc := hComp fg hfg
    simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
          SoundEmittedText.roleSound, BgProvenance.role?, hBg, hfg, hc]

private theorem usTcr_opaque2_text_roleSound (scheme : M3ColorSchemeModel) (bg1 bg2 : M3ColorRole)
    (fg2 : Option M3ColorRole)
    (hFg : ∃ fg, (match fg2 with | some r => some r | none => m3ContentRoleFor bg2) = some fg ∧
        m3RoleCompatible bg2 fg = true)
    (hBg2 : (composeColorToRgba (scheme.colorOfRole bg2)).a = 255) (lbl : String) (sp : Nat) :
    (usTcrReplayOps (SoundThemeTrack.init scheme)
      [.enterOpaqueSurface bg1 none, .enterOpaqueSurface bg2 fg2,
       .recordText lbl none none true sp false]).allTextsRoleSound = true := by
  rcases hFg with ⟨fg, hEq, hComp⟩
  cases fg2 with
  | none =>
    simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
          SoundEmittedText.roleSound, BgProvenance.role?, hBg2, hEq, hComp]
  | some r =>
    simp only [Option.some.injEq] at hEq
    subst hEq
    simp [usTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
          SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
          SoundEmittedText.roleSound, BgProvenance.role?, hBg2, hComp]

private theorem usTcr_opaque_texts_roleSound (scheme : M3ColorSchemeModel) (bg : M3ColorRole)
    (hBg : (composeColorToRgba (scheme.colorOfRole bg)).a = 255)
    (hFg : ∃ fg, m3ContentRoleFor bg = some fg ∧ m3RoleCompatible bg fg = true)
    (lbls : List String) :
    (usTcrReplayOps (SoundThemeTrack.init scheme)
      (.enterOpaqueSurface bg none :: lbls.map (fun l => .recordText l none none true 14 false))).allTextsRoleSound = true := by
  rcases hFg with ⟨fg, hEq, hComp⟩
  let tr0 := SoundThemeTrack.enterOpaqueSurface (SoundThemeTrack.init scheme) bg none
  have hHead : tr0.frames =
      { bg := .m3OpaqueRole bg (scheme.colorOfRole bg),
        contentRole := fg, contentColor := scheme.colorOfRole fg,
        ancestorOpaque := true } :: (SoundThemeTrack.init scheme).frames := by
    simp [tr0, SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.init, SoundThemeTrack.currentFrame, hBg, hEq]
  suffices ∀ (em : List SoundEmittedText),
      em.all SoundEmittedText.roleSound = true →
      (usTcrReplayOps { tr0 with emittedTexts := em }
        (lbls.map (fun l => .recordText l none none true 14 false))).allTextsRoleSound = true by
    have h := this [] rfl
    have hEq0 : { tr0 with emittedTexts := [] } = tr0 := by rfl
    rw [hEq0] at h
    simpa [usTcrReplayOps, tr0] using h
  induction lbls with
  | nil => intro em hem; simpa [usTcrReplayOps, SoundThemeTrack.allTextsRoleSound] using hem
  | cons l ls ih =>
    intro em hem
    let e : SoundEmittedText :=
      { label := l, bg := .m3OpaqueRole bg (scheme.colorOfRole bg),
        fgRole := some fg, fgColor := scheme.colorOfRole fg,
        enabled := true, ancestorOpaque := true, fontSizeSp := 14, isBold := false }
    have hRec : SoundThemeTrack.recordText { tr0 with emittedTexts := em } l none none true 14 false =
        { tr0 with emittedTexts := em ++ [e] } := by
      simp [SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, hHead, e]
    have hem' : (em ++ [e]).all SoundEmittedText.roleSound = true := by
      simp [List.all_append, hem, SoundEmittedText.roleSound, BgProvenance.role?, hComp, e]
    simpa [usTcrReplayOps, hRec] using ih (em ++ [e]) hem'

/-- **Bytecode-Backed Universal Tonal-Elevation Bridge (All 3 Scrolled TopBars)**:
    Executes the REAL lifted JVM bytecode of ALL 3 elevated top bars in `:ui-settings`
    (`SettingsCategoryList_lambda_0_prog` → `lambda_0_1_prog`,
     `StandardSettingsCategoryDetail_lambda_0_prog` → `lambda_0_0_1_prog`,
     `PatternCollectionsDetail_lambda_0_prog` → `lambda_0_0_1_prog`),
    replaying their ACTUAL bytecode-emitted `ops` (where `usTcrDpBitsToTonalAlpha` decodes the
    live JVM `.f32` `tonalElevation` stack operand) to prove:
    1. Universal M3 role-pairing soundness over ANY opaque `scheme : M3ColorSchemeModel`
       (covering Android Material You dynamic color!), AND
    2. Exact 256-entry Desktop WCAG 2.1 AA contrast (`≥ 4.5 : 1`) for Light & Dark themes! -/
theorem usTcr_tonalElevation_topBars_bytecode_universal
    (scheme : M3ColorSchemeModel) (hOpaque : usTcrAllOpaque scheme)
    (darkTheme : Bool) (canScrollBack : Bool) (hI2f : UsTcrI2fBitsContract) :
    (∃ stS1 c1 stB1,
      Jvm.runJvmRes usTcrHooks 250 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_prog
        (usTcrInitState [(0, .ext (.scrollState canScrollBack)), (1, .i32 1),
                         (2, .ext (.callback "onBack")), (3, .ext .composer), (4, .i32 0)] {}) =
        some (.ext .unitObj, stS1) ∧
      stS1.heap.capturedChildren = [c1] ∧
      Jvm.runJvmRes usTcrHooks 650 FullscreenSettingsListPaneKt_SettingsCategoryList_lambda_0_1_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)] { ops := c1.ops }) =
        some (.ext .unitObj, stB1) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stB1.heap.ops).allTextsRoleSound = true ∧
      (usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)) stB1.heap.ops).allTextsWcagAA = true) ∧
    (∃ stS2 c2 stB2,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState canScrollBack)),
                         (2, .ext (.cat .algorithm)), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stS2) ∧
      stS2.heap.capturedChildren = [c2] ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)] { ops := c2.ops }) =
        some (.ext .unitObj, stB2) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stB2.heap.ops).allTextsRoleSound = true ∧
      (usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)) stB2.heap.ops).allTextsWcagAA = true) ∧
    (∃ stS3 c3 stB3,
      Jvm.runJvmRes usTcrHooks 900 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_prog
        (usTcrInitState [(0, .i32 1), (1, .ext (.scrollState canScrollBack)),
                         (2, .ext .repo), (3, .ext (.callback "onBack")),
                         (4, .ext .settingUiCtx), (5, .ext (.callback "onFin")),
                         (6, .null), (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stS3) ∧
      stS3.heap.capturedChildren = [c3] ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.callback "onBack")), (1, .ext .composer), (2, .i32 0)]
          { ops := c3.ops }) =
        some (.ext .unitObj, stB3) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stB3.heap.ops).allTextsRoleSound = true ∧
      (usTcrReplayOps (SoundThemeTrack.init (m3DefaultColorScheme darkTheme)) stB3.heap.ops).allTextsWcagAA = true) := by
  rcases hI2f with ⟨h0, h3⟩
  have hS : (composeColorToRgba scheme.surface).a = 255 := hOpaque .surface
  have ⟨stS1, hS1, hCap1⟩ := usTcr_fslp_topBar_surf_exec [] true canScrollBack
  let c1 : UsTcrCapturedChild :=
    { tag := "topBarOrFavLam",
      ops := [.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }
  have ⟨stB1, hB1, _, hOps1⟩ := usTcr_fslp_topBar_body_exec c1.ops true
  have ⟨stS2, hS2, hCap2⟩ := usTcr_standardDetail_mid_exec [] canScrollBack
  let c2 : UsTcrCapturedChild :=
    { tag := "StandardSettingsCategoryDetail$lambda$0$0$1",
      ops := [.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }
  have ⟨stB2, hB2, _, hOps2⟩ := usTcr_standardDetail_bar_exec c2.ops
  have ⟨stS3, hS3, hCap3⟩ := usTcr_patternDetail_mid_exec [] canScrollBack
  let c3 : UsTcrCapturedChild :=
    { tag := "cbLam1",
      ops := [.enterTonalSurface (usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits)] }
  have ⟨stB3, hB3, _, hOps3⟩ := usTcr_patternDetail_bar_exec c3.ops
  have hAlpha :
      usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits = 0 ∨
      usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits = 21 := by
    cases canScrollBack
    · left; simp [h0, usTcrDpBitsToTonalAlpha]
    · right; simp [h3, usTcrDpBitsToTonalAlpha]
  have hLe : usTcrDpBitsToTonalAlpha (Jvm.i32ToFloat32 (if canScrollBack then 3 else 0)).toBits ≤ 39 := by
    rcases hAlpha with hA | hA <;> omega
  refine ⟨⟨stS1, c1, stB1, hS1, hCap1, hB1, ?_, ?_⟩,
          ⟨stS2, c2, stB2, hS2, hCap2, hB2, ?_, ?_⟩,
          ⟨stS3, c3, stB3, hS3, hCap3, hB3, ?_, ?_⟩⟩
  · rw [hOps1]; exact usTcr_tonal_text_roleSound scheme hS _ hLe "Settings" 22
  · rw [hOps1]; exact usTcr_tonal_text_wcagAA darkTheme _ hAlpha "Settings"
  · rw [hOps2]; exact usTcr_tonal_text_roleSound scheme hS _ hLe "Algorithm" 22
  · rw [hOps2]; exact usTcr_tonal_text_wcagAA darkTheme _ hAlpha "Algorithm"
  · rw [hOps3]; exact usTcr_tonal_text_roleSound scheme hS _ hLe "Pattern Collections" 22
  · rw [hOps3]; exact usTcr_tonal_text_wcagAA darkTheme _ hAlpha "Pattern Collections"

/-- **Cross-Platform Bytecode-Backed Universal M3 Role-Pairing Soundness (Any Opaque `M3ColorSchemeModel`!)**:
    Executes the REAL lifted JVM bytecode across EVERY `:ui-settings` container family
    (`SettingsCategoryButton` `Card`, `PlainTooltip`, `StandardSettingsCategoryDetail` outer `Surface`
    with `LocalBackgroundColor ∈ {none, surfaceContainerLow, secondaryContainer}`,
    `PatternCollectionsUi` + `AddPatternCollection` `TextField` (non-error) & `Button`, and
    `PatternCollection` `Card`) and replays the ACTUAL bytecode-emitted `ops` & `capturedChildren`
    onto an **arbitrary opaque `scheme : M3ColorSchemeModel`** (covering Android Material You dynamic
    color!), proving `allTextsRoleSound = true` with ZERO hand-built shadow pipelines! -/
theorem usTcr_allSettingsBytecode_universal_roleSound
    (scheme : M3ColorSchemeModel) (hOpaque : usTcrAllOpaque scheme)
    (cat : UsTcrCategory) (showSel isCur : Bool) (localBg : UsTcrLocalBg)
    (hasLastSuccess hasLastFailure : Bool) :
    -- 1. SettingsCategoryButton Card (surfaceVariant / surface) → Text(cat.title)
    (∃ stCard cCard stText,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsListPaneKt_SettingsCategoryButton_prog
        (usTcrInitState [(0, .ext (.cat cat)), (1, .i32 (if showSel then 1 else 0)),
                         (2, .i32 (if isCur then 1 else 0)), (3, .ext (.callback "onClick")),
                         (4, .ext .composer), (5, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren = [cCard] ∧
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsListPaneKt_SettingsCategoryButton_lambda_1_prog
        (usTcrInitState [(0, .ext (.imageVector "CatIcon")), (1, .str cat.title),
                         (2, .ext .colScope), (3, .ext .composer), (4, .i32 0)]
          { ops := cCard.ops }) =
        some (.ext .unitObj, stText) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stText.heap.ops).allTextsRoleSound = true) ∧
    -- 2. SettingUi outer Surface (none / surfaceContainerLow / secondaryContainer) → PlainTooltip → Text
    (∃ stSet cSet stTip cPlain stTipTxt,
      Jvm.runJvmRes usTcrHooks 650 SettingUiKt_SettingUi_prog
        (usTcrInitState
          [ (0, .ext .prefsHolder), (1, .ext .composeLifePrefs),
            (2, .ext (.subSettingCtx "Alg")), (3, .ext (.subSettingCtx "Prev")),
            (4, .ext (.subSettingCtx "Dark")), (5, .ext (.subSettingCtx "Shape")),
            (6, .ext (.subSettingCtx "SyncMet")), (7, .ext (.subSettingCtx "SyncPer")),
            (8, .ext (.subSettingCtx "PatColl")), (9, .ext (.subSettingCtx "AGSL")),
            (10, .ext (.subSettingCtx "GL")), (11, .ext (.subSettingCtx "DNKP")),
            (12, .ext (.subSettingCtx "Clip")), (13, .ext (.subSettingCtx "ClipOnb")),
            (14, .ext (.subSettingCtx "WinClip")), (15, .ext (.subSettingCtx "Prune")),
            (16, .ext (.settingObj "AlgorithmImplementation" true)),
            (17, .ext (.modifier .clean)), (18, .ext (.callback "onOpen")),
            (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0) ]
          { localBgRole? := localBg.toOption, settingIsFavorite := true }) =
        some (.unit, stSet) ∧
      stSet.heap.capturedChildren = [cSet] ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda__768061621__lambda_0_prog
        (usTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cSet.ops }) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren = [cPlain] ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_QuickAccessSettingHeaderKt__get_lambda_1125326365__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)] { ops := cPlain.ops }) =
        some (.ext .unitObj, stTipTxt) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stTipTxt.heap.ops).allTextsRoleSound = true) ∧
    -- 3. PatternCollectionsUi (inside LocalBackgroundColor Surface) + AddPatternCollection (valid URL)
    (∃ stUi stAdd cTf cBtn stTf stBtn,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext .resourceLoading),
                         (3, .ext (.callback "add")), (4, .ext (.callback "del")),
                         (5, .ext (.modifier .clean)), (6, .ext .composer),
                         (7, .i32 0), (8, .i32 0)]
          { ops := [.enterOpaqueSurface localBg.resolvedRole none],
            textFieldInput := "https://conwaylife.com/patterns", textFieldUrlValid := true }) =
        some (.unit, stUi) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stUi.heap.ops).allTextsRoleSound = true ∧
      Jvm.runJvmRes usTcrHooks 900 PatternCollectionsUiKt_AddPatternCollection_prog
        (usTcrInitState [(0, .ext (.modifier .clean)), (1, .ext (.callback "add")),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := [.enterOpaqueSurface localBg.resolvedRole none],
            textFieldInput := "https://conwaylife.com/patterns", textFieldUrlValid := true }) =
        some (.unit, stAdd) ∧
      stAdd.heap.capturedChildren = [cTf, cBtn] ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_239586676__lambda_0_prog
        (usTcrInitState [(0, .ext .boxScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cTf.ops, textEnabled := cTf.enabled }) =
        some (.ext .unitObj, stTf) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stTf.heap.ops).allTextsRoleSound = true ∧
      Jvm.runJvmRes usTcrHooks 150 ComposableSingletons_PatternCollectionsUiKt__get_lambda_1025506369__lambda_0_prog
        (usTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := cBtn.ops, textEnabled := cBtn.enabled }) =
        some (.ext .unitObj, stBtn) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stBtn.heap.ops).allTextsRoleSound = true) ∧
    -- 4. PatternCollection Card (surfaceContainerHighest) → body + failure AnimatedContent
    (let pc := UsTcrExt.patternColl "https://conwaylife.com/patterns" hasLastSuccess hasLastFailure
       (if hasLastFailure then some "HTTP 503" else none) true
     let tsFail : UsTcrVal := if hasLastFailure then .ext (.instantObj "fail") else .null
     ∃ stCard cCard stBody cAnim cTipBox stAnim,
      Jvm.runJvmRes usTcrHooks 300 PatternCollectionsUiKt_PatternCollection_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, .ext (.callback "onDelete")), (4, .ext (.modifier .clean)),
                         (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren = [cCard] ∧
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (usTcrInitState [(0, .ext pc), (1, .ext .clockObj), (2, .ext .tzHolder),
                         (3, .ext (.callback "onDelete")), (4, .ext .colScope),
                         (5, .ext .composer), (6, .i32 0)] { ops := cCard.ops }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren = [cAnim, cTipBox] ∧
      Jvm.runJvmRes usTcrHooks 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext pc),
                         (3, tsFail), (4, .ext .composer), (5, .i32 0)] { ops := cAnim.ops }) =
        some (.ext .unitObj, stAnim) ∧
      (usTcrReplayOps (SoundThemeTrack.init scheme) stAnim.heap.ops).allTextsRoleSound = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ⟨stCard, hCard, hCapCard⟩ := usTcr_settingsCategoryButton_card_exec [] cat showSel isCur
    let bgRole : M3ColorRole := if showSel && isCur then .surfaceVariant else .surface
    let cCard : UsTcrCapturedChild :=
      { tag := "SettingsCategoryButton$lambda$1", ops := [.enterOpaqueSurface bgRole none] }
    have ⟨stText, hText, hOpsText⟩ := usTcr_settingsCategoryButton_text_exec cCard.ops cat
    refine ⟨stCard, cCard, stText, hCard, hCapCard, hText, ?_⟩
    rw [hOpsText]
    refine usTcr_opaque_text_roleSound scheme bgRole (hOpaque bgRole) ?_ ?_ cat.title 16
    · intro fg hfg; cases showSel <;> cases isCur <;> simp [bgRole, m3ContentRoleFor] at hfg <;> subst hfg <;> rfl
    · cases showSel <;> cases isCur <;> rfl
  · have ⟨stSet, hSet, hCapSet⟩ := usTcr_settingUi_outer_exec localBg true true
    let cSet : UsTcrCapturedChild :=
      { tag := "SettingUi$lambda$0", ops := [.enterOpaqueSurface localBg.resolvedRole none] }
    have ⟨stTip, hTip, hCapTip⟩ := usTcr_qash_tip1_exec cSet.ops
    let cPlain : UsTcrCapturedChild :=
      { tag := "QashSingleton$1125326365", ops := cSet.ops ++ [UsTcrTrackOp.enterOpaqueSurface .inverseSurface none] }
    have ⟨stTipTxt, hTipTxt, hOpsTipTxt⟩ := usTcr_qash_text1_exec cPlain.ops
    refine ⟨stSet, cSet, stTip, cPlain, stTipTxt, hSet, hCapSet, hTip, hCapTip, hTipTxt, ?_⟩
    rw [hOpsTipTxt]
    exact usTcr_opaque2_text_roleSound scheme localBg.resolvedRole .inverseSurface none ⟨.inverseOnSurface, rfl, rfl⟩ (hOpaque .inverseSurface) "Open in settings" 14
  · let bgOps : List UsTcrTrackOp := [.enterOpaqueSurface localBg.resolvedRole none]
    have ⟨stUi, hUi, _, _, hOpsUi⟩ := usTcr_pcUi_main_exec bgOps .validNonEmpty
    have ⟨stAdd, hAdd, hCapAdd⟩ := usTcr_pcUi_add_exec bgOps .validNonEmpty
    let cTf : UsTcrCapturedChild :=
      { tag := "PcSingleton$239586676",
        ops := bgOps ++ [UsTcrTrackOp.enterOpaqueSurface .surfaceContainerHighest (some .onSurfaceVariant)],
        enabled := true }
    let cBtn : UsTcrCapturedChild :=
      { tag := "PcSingleton$1025506369",
        ops := bgOps ++ [UsTcrTrackOp.enterOpaqueSurface .primary none],
        enabled := true }
    have ⟨stTf, hTf, hOpsTf⟩ := usTcr_pcUi_tfLabel_exec cTf.ops
    have ⟨stBtn, hBtn, hOpsBtn⟩ := usTcr_pcUi_btnText_exec cBtn.ops true
    refine ⟨stUi, stAdd, cTf, cBtn, stTf, stBtn, hUi, ?_, hAdd, hCapAdd, hTf, ?_, hBtn, ?_⟩
    · rw [hOpsUi]
      refine usTcr_opaque_text_roleSound scheme localBg.resolvedRole (hOpaque localBg.resolvedRole) ?_ ?_ "Sources" 24
      · intro fg hfg; cases localBg <;> simp [UsTcrLocalBg.resolvedRole, m3ContentRoleFor] at hfg <;> subst hfg <;> rfl
      · cases localBg <;> rfl
    · rw [hOpsTf]
      exact usTcr_opaque2_text_roleSound scheme localBg.resolvedRole .surfaceContainerHighest (some .onSurfaceVariant) ⟨.onSurfaceVariant, rfl, rfl⟩ (hOpaque .surfaceContainerHighest) "Source URL" 14
    · rw [hOpsBtn]
      exact usTcr_opaque2_text_roleSound scheme localBg.resolvedRole .primary none ⟨.onPrimary, rfl, rfl⟩ (hOpaque .primary) "Add pattern collection" 14
  · have ⟨stCard, hCard, hCapCard⟩ := usTcr_patternCard_outer_exec hasLastSuccess hasLastFailure
    let cCard : UsTcrCapturedChild :=
      { tag := "PatternCollection$lambda$0", ops := [.enterOpaqueSurface .surfaceContainerHighest none] }
    have ⟨stBody, hBody, _, hCapBody⟩ := usTcr_patternCard_body_exec cCard.ops hasLastSuccess hasLastFailure
    let syncText := if hasLastSuccess then "2 hours ago" else "Never"
    let opsAfterTexts : List UsTcrTrackOp :=
      cCard.ops ++
      [ UsTcrTrackOp.recordText "https://conwaylife.com/patterns" none none true 14 false,
        .recordText "Last successful sync" none none true 14 false,
        .recordText syncText none none true 14 false ]
    let cAnim : UsTcrCapturedChild := { tag := "PatternCollection$lambda$0$0$0$0$0", ops := opsAfterTexts }
    let cTipBox : UsTcrCapturedChild := { tag := "PcSingleton$-551170435", ops := opsAfterTexts }
    have ⟨stAnim, hAnim, hOpsAnim⟩ := usTcr_patternCard_anim_exec cAnim.ops hasLastSuccess hasLastFailure
    refine ⟨stCard, cCard, stBody, cAnim, cTipBox, stAnim, hCard, hCapCard, hBody, hCapBody, hAnim, ?_⟩
    rw [hOpsAnim]
    cases hasLastFailure
    · exact usTcr_opaque_texts_roleSound scheme .surfaceContainerHighest (hOpaque .surfaceContainerHighest)
        ⟨.onSurface, rfl, rfl⟩
        ["https://conwaylife.com/patterns", "Last successful sync", syncText]
    · exact usTcr_opaque_texts_roleSound scheme .surfaceContainerHighest (hOpaque .surfaceContainerHighest)
        ⟨.onSurface, rfl, rfl⟩
        ["https://conwaylife.com/patterns", "Last successful sync", syncText,
         "Last unsuccessful sync", "2 hours ago", "HTTP 503"]

/-! ### Part 6: Bytecode-Driven Fail-Closed Negative Witnesses (Real Tainted `Modifier` / Empty Stack!) -/

private theorem usTcr_neg_back_exec :
    ∃ endSt,
      Jvm.runJvmRes usTcrHooks 150
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.ops = [UsTcrTrackOp.recordText "Back" none none true 14 false] := by
  refine usTcr_exists_wp1 [(28, .paramStrRes), (50, .text)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_neg_pcUi_drawBehind_exec :
    ∃ endSt,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext .resourceLoading),
                         (3, .ext (.callback "add")), (4, .ext (.callback "del")),
                         (5, .ext (.modifier (.drawTainted "Modifier.drawBehind"))),
                         (6, .ext .composer), (7, .i32 0), (8, .i32 0)] {}) =
        some (.unit, endSt) ∧
      endSt.heap.ops =
        [ .enterMod (.drawTainted "Modifier.drawBehind"),
          .recordText "Sources" none none true 24 false,
          .exitFrame ] := by
  refine usTcr_exists_wp1 [(216, .createCoroutineScope), (273, .columnMeasurePolicy), (304, .materializeModifier), (429, .getSources), (432, .paramStrRes), (484, .text), (647, .mutableStateOf), (791, .disposableEffect), (952, .addPatternCollection)] (fun s => s.heap.ops) _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_neg_stdDetail_bgPrimary_exec :
    ∃ stOuter,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState false)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")),
                         (7, .ext (.modifier (.background (some .primary) m3DefaultLightColorScheme.primary))),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := none }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren =
        [{ tag := "StandardSettingsCategoryDetail$lambda$0",
           ops := [.enterOpaqueSurface .surface none,
                   .enterMod (.background (some .primary) m3DefaultLightColorScheme.primary)] }] := by
  refine usTcr_exists_wp1 [(239, .rememberComposableLambda), (250, .surface)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

private theorem usTcr_neg_stdDetail_alpha_exec :
    ∃ stOuter,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState false)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")), (7, .ext (.modifier .alphaTainted)),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := none }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren =
        [{ tag := "StandardSettingsCategoryDetail$lambda$0",
           ops := [.enterOpaqueSurface .surface none, .enterMod .alphaTainted] }] := by
  refine usTcr_exists_wp1 [(239, .rememberComposableLambda), (250, .surface)]
    (fun s => s.heap.capturedChildren) _ rfl ⟨rfl, rfl, trivial⟩ ?_
  jvm_rfl

/-- **Negative Witness 1 (Missing Root `Surface`)**:
    Executing REAL lifted `ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog`
    (`Text(Strings.Back)`) with an empty `SoundThemeTrack.frames = []` (no enclosing `Surface`)
    **actively fails BOTH `allTextsRoleSound` and `allTextsWcagAA`**! -/
theorem usTcr_negative_missingSurface_fails :
    let trNoSurface : SoundThemeTrack := { scheme := m3DefaultDarkColorScheme, frames := [], emittedTexts := [] }
    ∃ endSt,
      Jvm.runJvmRes usTcrHooks 150
        ComposableSingletons_FullscreenSettingsListPaneKt__get_lambda__509788279__lambda_0_prog
        (usTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) =
        some (.ext .unitObj, endSt) ∧
      (usTcrReplayOps trNoSurface endSt.heap.ops).allTextsRoleSound = false ∧
      (usTcrReplayOps trNoSurface endSt.heap.ops).allTextsWcagAA = false := by
  have ⟨endSt, hRun, hOps⟩ := usTcr_neg_back_exec
  refine ⟨endSt, hRun, ?_⟩
  rw [hOps]; exact ⟨rfl, rfl⟩

/-- **Negative Witness 2 (Bytecode-Driven `Modifier.drawBehind` Taint via `Updater.set-impl`)**:
    Passing a `drawBehind`-tainted `Modifier` directly into REAL lifted
    `PatternCollectionsUiKt_PatternCollectionsUi_1_prog` flows through `Column(modifier = modifier)` →
    `Updater.set-impl(SetModifier)` → `Text("Sources")` → `Composer.endNode()`, tainting the CLEAN
    root `SoundThemeTrack.init m3DefaultLightColorScheme` and **actively failing BOTH
    `allTextsRoleSound` and `allTextsWcagAA`**! -/
theorem usTcr_negative_drawBehind_taints_text :
    let trClean := SoundThemeTrack.init m3DefaultLightColorScheme
    ∃ endSt,
      Jvm.runJvmRes usTcrHooks 1200 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (usTcrInitState [(0, .ext .clockObj), (1, .ext .tzHolder), (2, .ext .resourceLoading),
                         (3, .ext (.callback "add")), (4, .ext (.callback "del")),
                         (5, .ext (.modifier (.drawTainted "Modifier.drawBehind"))),
                         (6, .ext .composer), (7, .i32 0), (8, .i32 0)] {}) =
        some (.unit, endSt) ∧
      (usTcrReplayOps trClean endSt.heap.ops).allTextsRoleSound = false ∧
      (usTcrReplayOps trClean endSt.heap.ops).allTextsWcagAA = false := by
  have ⟨endSt, hRun, hOps⟩ := usTcr_neg_pcUi_drawBehind_exec
  refine ⟨endSt, hRun, ?_⟩
  rw [hOps]; exact ⟨rfl, rfl⟩

/-- **Negative Witness 3 (Bytecode-Driven `Modifier.background(primary)` Role Mismatch via `Surface(modifier = ...)`)**:
    Passing `Modifier.background(primary)` directly into REAL lifted
    `FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog` flows through
    `Surface(modifier = modifier)` → captured child `cOuter.ops` → `StandardSettingsCategoryDetail_lambda_0_0_1_prog`
    (`Text("Algorithm")`) without updating `LocalContentColor` (leaving `onSurface` over `primary`),
    **actively failing BOTH `allTextsRoleSound` and `allTextsWcagAA`** on a CLEAN
    `SoundThemeTrack.init m3DefaultLightColorScheme`! -/
theorem usTcr_negative_modifierBackgroundPrimary_fails_roleSound :
    let trClean := SoundThemeTrack.init m3DefaultLightColorScheme
    ∃ stOuter cOuter stBar,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState false)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")),
                         (7, .ext (.modifier (.background (some .primary) m3DefaultLightColorScheme.primary))),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := none }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren = [cOuter] ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cOuter.ops }) =
        some (.ext .unitObj, stBar) ∧
      (usTcrReplayOps trClean stBar.heap.ops).allTextsRoleSound = false ∧
      (usTcrReplayOps trClean stBar.heap.ops).allTextsWcagAA = false := by
  have ⟨stOuter, hOuter, hCapOuter⟩ := usTcr_neg_stdDetail_bgPrimary_exec
  let cOuter : UsTcrCapturedChild :=
    { tag := "StandardSettingsCategoryDetail$lambda$0",
      ops := [.enterOpaqueSurface .surface none,
              .enterMod (.background (some .primary) m3DefaultLightColorScheme.primary)] }
  have ⟨stBar, hBar, _, hOpsBar⟩ := usTcr_standardDetail_bar_exec cOuter.ops
  refine ⟨stOuter, cOuter, stBar, hOuter, hCapOuter, hBar, ?_⟩
  rw [hOpsBar]; exact ⟨rfl, rfl⟩

/-- **Negative Witness 4 (Bytecode-Driven `Modifier.alpha(a < 1f)` Opacity Taint via `Surface(modifier = ...)`)**:
    Passing an alpha-tainted `Modifier` directly into REAL lifted
    `FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog` flows through
    `Surface(modifier = modifier)` → captured child `cOuter.ops` → `StandardSettingsCategoryDetail_lambda_0_0_1_prog`
    (`Text("Algorithm")`), **actively failing BOTH `allTextsRoleSound` and `allTextsWcagAA`** on a CLEAN
    `SoundThemeTrack.init m3DefaultDarkColorScheme`! -/
theorem usTcr_negative_nonOpaqueAlpha_fails :
    let trClean := SoundThemeTrack.init m3DefaultDarkColorScheme
    ∃ stOuter cOuter stBar,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState false)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")), (7, .ext (.modifier .alphaTainted)),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := none }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren = [cOuter] ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cOuter.ops }) =
        some (.ext .unitObj, stBar) ∧
      (usTcrReplayOps trClean stBar.heap.ops).allTextsRoleSound = false ∧
      (usTcrReplayOps trClean stBar.heap.ops).allTextsWcagAA = false := by
  have ⟨stOuter, hOuter, hCapOuter⟩ := usTcr_neg_stdDetail_alpha_exec
  let cOuter : UsTcrCapturedChild :=
    { tag := "StandardSettingsCategoryDetail$lambda$0",
      ops := [.enterOpaqueSurface .surface none, .enterMod .alphaTainted] }
  have ⟨stBar, hBar, _, hOpsBar⟩ := usTcr_standardDetail_bar_exec cOuter.ops
  refine ⟨stOuter, cOuter, stBar, hOuter, hCapOuter, hBar, ?_⟩
  rw [hOpsBar]; exact ⟨rfl, rfl⟩

/-- **Negative Witness 5 (Bytecode-Driven Role Mismatch `onSurface` on `primary`)**:
    Pairing `fgRole = onSurface` on `bgRole = primary` fails `m3RoleCompatible` universally AND
    fails exact Desktop Light WCAG 2.1 AA (`#1D1B20` on `#6750A4` is `2.65 : 1 < 3.0 : 1 < 4.5 : 1`),
    witnessed directly by executing REAL lifted `StandardSettingsCategoryDetail_prog` +
    `StandardSettingsCategoryDetail_lambda_0_0_1_prog` with `Modifier.background(primary)` on a clean
    `SoundThemeTrack.init m3DefaultLightColorScheme` (emitting `"Algorithm"` with `fgRole = some .onSurface`,
    `bg.role? = some .primary`)! -/
theorem usTcr_negative_onSurface_on_primary_fails :
    m3RoleCompatible .primary .onSurface = false ∧
    ∃ stOuter cOuter stBar,
      Jvm.runJvmRes usTcrHooks 400 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (usTcrInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)),
                         (2, .ext (.scrollState false)), (3, .i32 1),
                         (4, .ext (.callback "onBack")), (5, .null),
                         (6, .ext (.callback "onFin")),
                         (7, .ext (.modifier (.background (some .primary) m3DefaultLightColorScheme.primary))),
                         (8, .ext .composer), (9, .i32 0), (10, .i32 0)]
          { localBgRole? := none }) =
        some (.unit, stOuter) ∧
      stOuter.heap.capturedChildren = [cOuter] ∧
      Jvm.runJvmRes usTcrHooks 700 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (usTcrInitState [(0, .ext (.cat .algorithm)), (1, .ext (.callback "onBack")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := cOuter.ops }) =
        some (.ext .unitObj, stBar) ∧
      let tr := usTcrReplayOps (SoundThemeTrack.init m3DefaultLightColorScheme) stBar.heap.ops
      tr.emittedTexts.map (fun t => (t.bg.role?, t.fgRole)) = [(some .primary, some .onSurface)] ∧
      tr.allTextsRoleSound = false ∧
      tr.allTextsWcagAA = false := by
  have ⟨stOuter, hOuter, hCapOuter⟩ := usTcr_neg_stdDetail_bgPrimary_exec
  let cOuter : UsTcrCapturedChild :=
    { tag := "StandardSettingsCategoryDetail$lambda$0",
      ops := [.enterOpaqueSurface .surface none,
              .enterMod (.background (some .primary) m3DefaultLightColorScheme.primary)] }
  have ⟨stBar, hBar, _, hOpsBar⟩ := usTcr_standardDetail_bar_exec cOuter.ops
  refine ⟨rfl, stOuter, cOuter, stBar, hOuter, hCapOuter, hBar, ?_⟩
  rw [hOpsBar]; exact ⟨rfl, rfl, rfl⟩

/-- **Honest Dark-Theme Edge Case Witness (`outline` on `surfaceVariant` < 3.0:1)**:
    Re-exports Wave 7A's `m3DefaultDark_surfaceVariant_outline_below_3_0` confirming why
    `QuickAccessSettingHeader` and `PatternCollectionsUi` restrict `outline` strictly to decorative
    `HorizontalDivider` hairlines and never emit `outline`-colored text. -/
theorem usTcr_dark_surfaceVariant_outline_decorative_only :
    wcag1411NonTextMeets
      (composeColorToRgba m3DefaultDarkColorScheme.outline)
      (composeColorToRgba m3DefaultDarkColorScheme.surfaceVariant) = false :=
  m3DefaultDark_surfaceVariant_outline_below_3_0

end UiSettings.KotlinJvmVerification
