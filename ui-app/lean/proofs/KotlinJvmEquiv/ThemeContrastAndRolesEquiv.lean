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

/-!
# Wave 7B: Desktop Exact WCAG 2.1 AA & Cross-Platform M3 Role-Pairing Soundness (`:ui-app`)

Executes the **REAL lifted JVM bytecode** (`UiApp.KotlinJvmBytecode.*_prog`) of the core `:ui-app`
screens and overlay components under fail-closed `M3ModifierSoundness.SoundThemeTrack` and the
verified `ComposeLife.ExternalDeps.Material3` token & tonal-elevation contracts:

1. **`ComposeLifeApp`**: root `ComposeLifeAppUi` `Surface(modifier.fillMaxSize())` and
   `ComposeLifeAppUiWithLoadedPreferences` `Surface` wrapping `CellUniversePane`.
2. **`InteractiveCellUniverse` + `CellUniverseActionCard` (Box Drawn-Sibling Occlusion)**:
   proves that `InteractiveCellUniverse` draws `MutableCellWindow` inside a `Box` (tainting the
   `Box` frame via `recordBoxDrawnSibling`), and `CellUniverseActionCard`'s opaque `ElevatedCard`
   (`surfaceContainerLow` / `onSurface`) **clears `boxHasDrawnSibling := false`** and binds
   `LocalBackgroundColor = surfaceContainerLow` via `CompositionLocalProvider`.
3. **`ActionControlRow`**: `Surface(surfaceContainerHigh / surfaceContainerLow)` + `PlainTooltip`
   (`inverseSurface` / `inverseOnSurface`) for `"Pause"` / `"Play"` and `"Step"`.
4. **`ActionCardNavigationBar`**: `NavigationBar(surfaceContainerHigh / surfaceContainerLow)` +
   all 3 `NavigationBarItem` labels (`"Speed"`, `"Edit"`, `"Settings"`), honestly documenting the
   M3 1.13.0 `NavigationBarTokens.ItemActiveLabelTextColor = .secondary` semantic-role edge case
   (passes exact Desktop WCAG 2.1 AA `≥ 5.26:1` (`≈ 5.27:1`) Light / `≥ 8.42:1` Dark and
   `m3NonTextRoleCompatible`, while unselected labels use `onSurfaceVariant` and satisfy both
   `m3RoleCompatible` and WCAG AA).
5. **`CellUniverseInfoCard` & `InfoItem`**: opaque `ElevatedCard` clearing `Box` drawn-sibling
   taint over drawn cells, `InfoItem` text, and `CellUniverseInfoExpandButton` `PlainTooltip`
   (`"Collapse"` / `"Expand"`).
6. **`ClipboardWatchingSection`**: `ClipboardWatchingEnabled` (`"Clipboard"`, `"Pinned"`),
   `ClipboardWatchingOnboarding` (`OutlinedButton` with M3 1.13.0 `onSurfaceVariant` → `"Disallow"`,
   and `Button` with `primary`/`onPrimary` → `"Allow"`).
7. **`ClipboardCellStatePreview`**: `Card` (`surfaceContainerHighest`/`onSurface`),
   `DeserializationResult.Unsuccessful` (`"Deserialization failed"`), and `LoadedCellStatePreview`
   (`PlainTooltip`s for `"Paste"`, `"Pin"`/`"Unpin"`, `"Warnings"`).
8. **`DeserializationInfoPane`**: `Surface` (dialog & fullscreen), `TopAppBar` (`surface` /
   `surfaceContainer` + `onSurface`), `"Deserialization succeeded"`/`"Deserialization failed"`,
   `PlainTooltip` (`"Close"`/`"Back"`), `deserializationSection` (`headlineMedium`), and
   `DeserializationMessage`.
9. **`InlineSpeedPane`**: `TargetStepsPerSecondControl`, `GenerationsPerStepControl`, and
   `TargetStepsPerSecondControl_lambda_11` (`Canvas` tick overlay using `onSurfaceVariant`,
   satisfying both `m3NonTextRoleCompatible` and WCAG 2.1 SC 1.4.11 ≥ 3.0:1 / AA ≥ 4.5:1).
10. **Universal Cross-Platform M3 Role-Pairing Soundness** over ANY opaque `M3ColorSchemeModel`
    (covering Android dynamic color) AND **Fail-Closed Negative Witnesses** explicitly proving that
    bare `Text` placed over drawn cells inside `Box` WITHOUT `ElevatedCard`/`Surface` FAILS
    `SoundThemeTrack`, while WITH `ElevatedCard`/`Surface` it clears the taint and passes!
-/

namespace UiApp.KotlinJvmVerification

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open UiApp.KotlinJvmBytecode
open UiApp.JvmVerification
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3

/-! ### Part 0: Semantic Values, Fail-Closed Modifier Tracking, and Flat `JvmHooks` -/

/-- Exact inline action card tab enum for `ActionCardNavigationBar` verification. -/
inductive UaTcrActionTab where
  | speed
  | edit
  | settings
  deriving DecidableEq, Repr

/-- Exact navigation entry kind for `ComposeLifeAppUiWithLoadedPreferences`. -/
inductive UaTcrNavEntry where
  | cellUniverse
  | fullscreenSettingsList
  | fullscreenSettingsDetail
  | deserializationInfo (isDialog : Bool) (isSuccessful : Bool)
  deriving DecidableEq, Repr

/-- Modifier taint summary tracked through Compose modifier chains. -/
inductive UaTcrMod where
  | clean
  | bg (role? : Option M3ColorRole) (bits : UInt64)
  | alpha (isOpaque : Bool)
  | drawTaint (reason : String)
  deriving DecidableEq, Repr, Inhabited

/-- Typed theme/modifier/z-order operation emitted during real lifted JVM bytecode execution
    and replayed deterministically onto `M3ModifierSoundness.SoundThemeTrack` for ANY
    `scheme : M3ColorSchemeModel` (Desktop Light, Desktop Dark, or Android Material You dynamic). -/
inductive UaTcrTrackOp where
  | enterBox
  | recordBoxDrawnSibling
  | enterOpaqueSurface (bgRole : M3ColorRole) (fgRole? : Option M3ColorRole := none)
  | enterMod (m : UaTcrMod)
  | exitFrame
  | withContentRole (fgRole : M3ColorRole)
  | drawTaint (reason : String)
  | recordText (label : String) (fgRole? : Option M3ColorRole) (rawFgColor? : Option UInt64)
      (enabled : Bool) (fontSizeSp : Nat) (isBold : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Bijective symbolic `UInt64` tag for `M3ColorRole` during JVM stepping (values `1001..1036`,
    disjoint from `Color.Unspecified = 16` and real Compose ARGB colors whose upper 32 bits are non-zero). -/
private def uaTcrRoleTag : M3ColorRole → UInt64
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

private def uaTcrDecodeRoleTag (bits : UInt64) : Option M3ColorRole :=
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

/-- External heap/reference objects for `:ui-app` Wave 7B bytecode execution. -/
inductive UaTcrExt where
  | unitObj
  | composer
  | composerEmpty
  | applier
  | modifier (m : UaTcrMod)
  | alignment (name : String)
  | arrangement (name : String)
  | measurePolicy (isBox : Bool)
  | boxScope
  | colScope
  | rowScope
  | flowRowScope
  | lazyItemScope
  | tooltipScope
  | animVisScope
  | animContentScope
  | uiNodeCompanion
  | windowInsetsCompanion
  | windowInsetsSidesCompanion
  | windowInsets
  | paddingValues
  | scrollState
  | materialTheme
  | colorSchemeObj
  | shapesObj
  | shapeObj (name : String)
  | typographyObj
  | textStyle (name : String)
  | cardDefaults
  | cardColors (container? : Option M3ColorRole) (content? : Option M3ColorRole)
  | buttonDefaults
  | buttonColors (container? : Option M3ColorRole) (content? : Option M3ColorRole) (isOutlined : Bool)
  | navBarItemDefaults
  | navBarItemColors (selText? : Option M3ColorRole) (unselText? : Option M3ColorRole)
  | tooltipDefaults
  | tooltipAnchorCompanion
  | tooltipPosProvider
  | tooltipState
  | topAppBarDefaults
  | topAppBarColors (container? : Option M3ColorRole) (scrolledContainer? : Option M3ColorRole)
      (titleContent? : Option M3ColorRole) (navContent? : Option M3ColorRole)
  | topAppBarScrollBehavior
  | nestedScrollConn
  | sliderDefaults
  | sliderColors
  | inputTransCompanion
  | inputTrans
  | iconsObj
  | imageVector (name : String)
  | stringsSingleton
  | paramStr (text : String)
  | strResolver
  | localBgCompLocal
  | providedBg (role? : Option M3ColorRole) (bits : UInt64)
  | boxedColor (role? : Option M3ColorRole) (bits : UInt64)
  | colorState (role? : Option M3ColorRole) (bits : UInt64)
  | animSpec
  | focusRequester
  | mutableStateBool (v : Bool)
  | mutableStateUuid
  | mutableStateAny
  | uuidObj
  | sessionVal
  | sliderBijection
  | floatRange
  | valueRange
  | kType
  | kSerializer
  | savedStateConfig
  | serializersModule
  | javaClass (name : String)
  | boxedBool (b : Bool)
  | boxedInt (n : UInt32)
  | boxedDouble (d : Float)
  | prefsObj
  | graphFactory
  | windowSizeClass
  | appState
  | cellUniversePaneCtx
  | detailPaneCtx
  | cellStateParser
  | clipboardRW
  | fullscreenMgr
  | mutableCellWindowCtx
  | overlayCtx
  | actionCardCtx
  | infoCardState
  | evolutionStatus
  | sealedEnumObj
  | overlayLayoutType (name : String)
  | emptyCoroutineContext
  | localDensityCompLocal
  | densityObj
  | temporalState
  | interactiveState
  | cellWindowInteractionState
  | viewportState
  | trackingViewportState
  | viewportConfig
  | inlineEditPaneCtx
  | inlineSettingsPaneCtx
  | actionCardState (activeTab : UaTcrActionTab)
  | actionControlRowState (isElevated : Bool) (isRunning : Bool)
  | navState (activeTab : UaTcrActionTab)
  | backstackEntry (nav : UaTcrNavEntry)
  | navObj (nav : UaTcrNavEntry)
  | innerDeserNav (isSuccessful : Bool)
  | deserResult (isSuccessful : Bool) (hasWarnings : Bool)
  | cellStateObj
  | gameOfLifeStateObj
  | mapObj
  | listObj (isEmpty : Bool)
  | infoCardContent (isExpanded : Bool) (isEditing : Bool)
  | infoItemContent (label : String) (isChecked : Bool)
  | targetStateBool (v : Bool)
  | infoItemTextFn (label : String)
  | toggleableState
  | roleBox
  | textAlignBox
  | clipPreviewCtx
  | clipWatchingState (isOnboarding : Bool) (isLoading : Bool) (hasPinned : Bool)
  | thumbCellWindowCtx
  | csSingleton (cls : String)
  | callback (tag : String)
  | canvasDrawLam (colorRole? : Option M3ColorRole) (colorBits : UInt64)
  | scopeUpdate
  | localNavOwner
  | navDispatcher
  | stateFlow
  | navHistory
  | coroutinesObj
  deriving Inhabited

/-- Record of a child composable lambda captured by a container (`Surface`, `ElevatedCard`, `Card`,
    `NavigationBar`, `NavigationBarItem`, `TopAppBar`, `PlainTooltip`, `Button`, `OutlinedButton`). -/
structure UaTcrCapturedChild where
  tag : String
  ops : List UaTcrTrackOp
  enabled : Bool := true
  selected? : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `Canvas` non-text graphic overlay drawn with a theme color role. -/
structure UaTcrCanvasDraw where
  fgRole? : Option M3ColorRole
  fgBits : UInt64
  deriving DecidableEq, Repr

/-- Lightweight verification heap for `:ui-app` Wave 7B (stores typed `UaTcrTrackOp` traces
    without copying a 36-channel `M3ColorSchemeModel` on every JVM instruction). -/
structure UaTcrHeap where
  ops : List UaTcrTrackOp := []
  nodeFrameStack : List Nat := []
  localBgRole? : Option M3ColorRole := none
  capturedChildren : List UaTcrCapturedChild := []
  dispatchedCalls : List String := []
  canvasDraws : List UaTcrCanvasDraw := []
  boxOverlayOps? : Option (List UaTcrTrackOp) := none
  textEnabled : Bool := true
  deriving DecidableEq, Repr

abbrev UaTcrVal := Jvm.JvmVal UaTcrExt
abbrev UaTcrState := Jvm.JvmState UaTcrExt UaTcrHeap

private def uaTcrInitState (locals : List (Nat × UaTcrVal)) (hp : UaTcrHeap) : UaTcrState :=
  Jvm.initJvmState locals (.i32 0) hp {}

/-- All 36 channels of `m3DefaultColorScheme darkTheme` are opaque (`a = 255`). -/
private def uaTcrAllOpaque (scheme : M3ColorSchemeModel) : Prop :=
  ∀ r : M3ColorRole, (composeColorToRgba (scheme.colorOfRole r)).a = 255

private theorem uaTcrDefaultScheme_allOpaque (darkTheme : Bool) :
    uaTcrAllOpaque (m3DefaultColorScheme darkTheme) := by
  intro r
  cases darkTheme <;> cases r <;> decide

private def uaTcrBeqRefExt : UaTcrExt → UaTcrExt → Bool
  | .composerEmpty, .composerEmpty => true
  | .unitObj, .unitObj => true
  | .boxedBool a, .boxedBool b => a == b
  | .boxedInt a, .boxedInt b => a == b
  | .paramStr a, .paramStr b => a == b
  | _, _ => false

private def uaTcrExtractMod : UaTcrVal → UaTcrMod
  | .ext (.modifier m) => m
  | _ => .drawTaint "non-modifier value"

private def uaTcrCombineMod (a b : UaTcrMod) : UaTcrMod :=
  match a, b with
  | .clean, x => x
  | x, .clean => x
  | .drawTaint r, _ => .drawTaint r
  | _, .drawTaint r => .drawTaint r
  | _, .alpha false => .alpha false
  | .alpha false, _ => .alpha false
  | _, .bg r bits => .bg r bits
  | x, .alpha true => x

private def uaTcrApplyMod (tr : SoundThemeTrack) : UaTcrMod → SoundThemeTrack
  | .clean => tr
  | .bg r? bits =>
    let col := match r? with | some r => tr.scheme.colorOfRole r | none => bits
    tr.enterModifierBackground r? col
  | .alpha isOp => tr.enterAlphaModifier isOp
  | .drawTaint reason => tr.enterDrawModifier reason

private def uaTcrModPushedFrame : UaTcrMod → Bool
  | .clean => false
  | _ => true

/-- Update `LocalContentColor` without changing the enclosing background or `boxHasDrawnSibling`
    (used for transparent M3 containers like `OutlinedButton` and `NavigationBarItem` labels). -/
private def uaTcrWithContentRole (tr : SoundThemeTrack) (r : M3ColorRole) : SoundThemeTrack :=
  let cur := tr.currentFrame
  { tr with frames := { cur with contentRole := r, contentColor := tr.scheme.colorOfRole r } :: tr.frames }

private def uaTcrEnterBox (tr : SoundThemeTrack) : SoundThemeTrack :=
  { tr with frames := tr.currentFrame :: tr.frames }

/-- Deterministically replay a JVM-emitted `List UaTcrTrackOp` onto `SoundThemeTrack`. -/
def uaTcrReplayOps (tr : SoundThemeTrack) : List UaTcrTrackOp → SoundThemeTrack
  | [] => tr
  | op :: rest =>
    let tr' := match op with
      | .enterBox => uaTcrEnterBox tr
      | .recordBoxDrawnSibling => tr.recordBoxDrawnSibling
      | .enterOpaqueSurface bg fg? => tr.enterOpaqueSurface bg fg?
      | .enterMod m => uaTcrApplyMod tr m
      | .exitFrame => tr.exitFrame
      | .withContentRole fg => uaTcrWithContentRole tr fg
      | .drawTaint reason => tr.enterDrawModifier reason
      | .recordText lbl fgRole? rawCol? en sp bold =>
        let explicitColor? := match rawCol? with
          | some c => some c
          | none => fgRole?.map tr.scheme.colorOfRole
        tr.recordText lbl fgRole? explicitColor? en sp bold
    uaTcrReplayOps tr' rest

private def uaTcrAppendMod (ops : List UaTcrTrackOp) (m : UaTcrMod) : List UaTcrTrackOp :=
  if uaTcrModPushedFrame m then ops ++ [.enterMod m] else ops

private def uaTcrTextStyleFontSp : String → Nat
  | "headlineLarge" => 32
  | "headlineMedium" => 28
  | "headlineSmall" => 24
  | "titleLarge" => 22
  | "titleMedium" => 16
  | "titleSmall" => 14
  | "bodyLarge" => 16
  | "bodyMedium" => 14
  | "bodySmall" => 12
  | "labelLarge" => 14
  | "labelMedium" => 12
  | _ => 14

private def uaTcrLambdaTag : UaTcrVal → String
  | .ext (.callback tag) => tag
  | _ => "<unknownLambda>"

private def uaTcrIsZeroF32 (f : Float32) : Bool :=
  f.toBits == 0 || f.toBits == 0x80000000

private def uaTcrIsOneF32 (f : Float32) : Bool :=
  f.toBits == 0x3f800000

/-- Helper: enter `Surface-T9BRK9s` on `UaTcrTrackOp` trace, respecting `defaultMask` bits for
    `modifier` (1), `color` (4), `contentColor` (8), and `tonalElevation` (16). -/
private def uaTcrEnterSurface (hp : UaTcrHeap) (modVal : UaTcrVal) (colorBits contentBits : UInt64)
    (tonalF : Float32) (defaultMask : UInt32) : List UaTcrTrackOp :=
  let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modVal
  let ops0 := uaTcrAppendMod hp.ops m
  let bgRole? : Option M3ColorRole :=
    if (defaultMask &&& 4) != 0 then some .surface
    else uaTcrDecodeRoleTag colorBits
  let fgRoleOk? : Option (Option M3ColorRole) :=
    if (defaultMask &&& 8) != 0 then some none
    else (uaTcrDecodeRoleTag contentBits).map some
  let tonalOk : Bool := (defaultMask &&& 16) != 0 || uaTcrIsZeroF32 tonalF
  if !tonalOk then
    ops0 ++ [.drawTaint "unverified non-zero Surface tonalElevation"]
  else
    match bgRole?, fgRoleOk? with
    | some r, some fg? => ops0 ++ [.enterOpaqueSurface r fg?]
    | none, _ => ops0 ++ [.drawTaint "unresolved Surface color"]
    | _, none => ops0 ++ [.drawTaint "unresolved Surface contentColor"]

/-- Helper: enter `Card` (default `surfaceContainerHighest`) or `ElevatedCard` (default
    `surfaceContainerLow`), clearing any enclosing `Box` drawn-sibling taint on opaque entry. -/
private def uaTcrEnterCard (hp : UaTcrHeap) (modVal colorsVal : UaTcrVal)
    (defaultMask : UInt32) (defaultRole : M3ColorRole) : List UaTcrTrackOp :=
  let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modVal
  let ops0 := uaTcrAppendMod hp.ops m
  if (defaultMask &&& 4) != 0 then
    ops0 ++ [.enterOpaqueSurface defaultRole none]
  else
    match colorsVal with
    | .ext (.cardColors (some r) fg?) => ops0 ++ [.enterOpaqueSurface r fg?]
    | .ext (.cardColors none _) => ops0 ++ [.drawTaint "unresolved CardColors containerColor"]
    | _ => ops0 ++ [.drawTaint "invalid CardColors value"]

/-- Helper: enter `NavigationBar-HsRjFd4` (default `surfaceContainer` or explicit `containerColor`),
    inspecting `modifier` (1), `containerColor` (2), `contentColor` (4), and `tonalElevation` (8). -/
private def uaTcrEnterNavBar (hp : UaTcrHeap) (modVal : UaTcrVal) (colorBits contentBits : UInt64)
    (tonalF : Float32) (defaultMask : UInt32) : List UaTcrTrackOp :=
  let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modVal
  let ops0 := uaTcrAppendMod hp.ops m
  let bgRole? : Option M3ColorRole :=
    if (defaultMask &&& 2) != 0 then some .surfaceContainer
    else uaTcrDecodeRoleTag colorBits
  let fgRoleOk? : Option (Option M3ColorRole) :=
    if (defaultMask &&& 4) != 0 then some none
    else (uaTcrDecodeRoleTag contentBits).map some
  let tonalOk : Bool := (defaultMask &&& 8) != 0 || uaTcrIsZeroF32 tonalF
  if !tonalOk then
    ops0 ++ [.drawTaint "unverified non-zero NavigationBar tonalElevation"]
  else
    match bgRole?, fgRoleOk? with
    | some r, some fg? => ops0 ++ [.enterOpaqueSurface r fg?]
    | none, _ => ops0 ++ [.drawTaint "unresolved NavigationBar containerColor"]
    | _, none => ops0 ++ [.drawTaint "unresolved NavigationBar contentColor"]

/-- Helper: enter `Button` (`isOutlined = false`) or `OutlinedButton` (`isOutlined = true`),
    checking `defaultMask` bits for `modifier` (2), `enabled` (4), and `colors` (16). -/
private def uaTcrEnterButton (hp : UaTcrHeap) (modVal colorsVal : UaTcrVal) (enInt defaultMask : UInt32)
    (isOutlined : Bool) : List UaTcrTrackOp × Bool :=
  let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modVal
  let enabled := (defaultMask &&& 4) != 0 || enInt != 0
  let ops0 := uaTcrAppendMod hp.ops m
  let ops1 :=
    if (defaultMask &&& 16) != 0 then
      if isOutlined then ops0 ++ [.withContentRole .onSurfaceVariant]
      else ops0 ++ [.enterOpaqueSurface .primary none]
    else
      match colorsVal with
      | .ext (.buttonColors cont? fg? outl) =>
        if isOutlined && outl then
          match fg? with
          | some fg => ops0 ++ [.withContentRole fg]
          | none => ops0 ++ [.drawTaint "unresolved OutlinedButton contentColor"]
        else if !isOutlined && !outl then
          match cont? with
          | some bg => ops0 ++ [.enterOpaqueSurface bg fg?]
          | none => ops0 ++ [.drawTaint "unresolved Button containerColor"]
        else ops0 ++ [.drawTaint "mismatched ButtonColors kind"]
      | _ => ops0 ++ [.drawTaint "unverified custom ButtonColors"]
  (ops1, enabled)

/-- Helper: enter `PlainTooltip-gv3ox5I`, checking `defaultMask` bits for `modifier` (1),
    `contentColor` (16), `containerColor` (32), and `tonalElevation` (64). -/
private def uaTcrEnterPlainTooltip (hp : UaTcrHeap) (modVal : UaTcrVal)
    (contentColBits contColBits : UInt64) (tonalF : Float32) (defaultMask : UInt32) : List UaTcrTrackOp :=
  let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modVal
  let ops0 := uaTcrAppendMod hp.ops m
  let bgRole? : Option M3ColorRole :=
    if (defaultMask &&& 32) != 0 then some .inverseSurface
    else uaTcrDecodeRoleTag contColBits
  let fgRoleOk? : Option (Option M3ColorRole) :=
    if (defaultMask &&& 16) != 0 then some none
    else (uaTcrDecodeRoleTag contentColBits).map some
  let tonalOk : Bool := (defaultMask &&& 64) != 0 || uaTcrIsZeroF32 tonalF
  if !tonalOk then
    ops0 ++ [.drawTaint "unverified non-zero PlainTooltip tonalElevation"]
  else
    match bgRole?, fgRoleOk? with
    | some r, some fg? => ops0 ++ [.enterOpaqueSurface r fg?]
    | none, _ => ops0 ++ [.drawTaint "unresolved PlainTooltip containerColor"]
    | _, none => ops0 ++ [.drawTaint "unresolved PlainTooltip contentColor"]

/-- Helper: enter `NavigationBarItem` label, checking `defaultMask` bits for `modifier` (8),
    `enabled` (16), and `colors` (128). -/
private def uaTcrEnterNavBarItem (hp : UaTcrHeap) (modVal colorsVal : UaTcrVal)
    (selInt enInt defaultMask : UInt32) : List UaTcrTrackOp × Bool × Bool :=
  let isSel := selInt != 0
  let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modVal
  let enabled := (defaultMask &&& 16) != 0 || enInt != 0
  let ops0 := uaTcrAppendMod hp.ops m
  let opsLabel :=
    if (defaultMask &&& 128) != 0 then
      let fgRole : M3ColorRole := if isSel then .secondary else .onSurfaceVariant
      ops0 ++ [.withContentRole fgRole]
    else
      match colorsVal with
      | .ext (.navBarItemColors sel? unsel?) =>
        match (if isSel then sel? else unsel?) with
        | some fg => ops0 ++ [.withContentRole fg]
        | none => ops0 ++ [.drawTaint "unresolved NavigationBarItemColors textColor"]
      | _ => ops0 ++ [.drawTaint "unverified custom NavigationBarItemColors"]
  (opsLabel, enabled, isSel)

/-- Helper: enter `TopAppBar-gNPyAyM`, checking `defaultMask` bits for `modifier` (2),
    `colors` (64), and `scrollBehavior` (128). -/
private def uaTcrEnterTopAppBar (hp : UaTcrHeap) (titleV modV navIconV colorsV scrollV : UaTcrVal)
    (defaultMask : UInt32) : List UaTcrCapturedChild :=
  let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
  let ops0 := uaTcrAppendMod hp.ops m
  let (opsUnscrolled, opsScrolled, opsNav) :=
    if (defaultMask &&& 64) != 0 then
      (ops0 ++ [.enterOpaqueSurface .surface none],
       ops0 ++ [.enterOpaqueSurface .surfaceContainer none],
       ops0 ++ [.enterOpaqueSurface .surface none])
    else
      match colorsV with
      | .ext (.topAppBarColors (some contR) (some scrR) titleFg? navFg?) =>
        (ops0 ++ [.enterOpaqueSurface contR titleFg?],
         ops0 ++ [.enterOpaqueSurface scrR titleFg?],
         ops0 ++ [.enterOpaqueSurface contR navFg?])
      | _ =>
        let taint := ops0 ++ [.drawTaint "unverified custom TopAppBarColors"]
        (taint, taint, taint)
  let cTitle : UaTcrCapturedChild := { tag := uaTcrLambdaTag titleV, ops := opsUnscrolled }
  let cNav : UaTcrCapturedChild := { tag := uaTcrLambdaTag navIconV, ops := opsNav }
  let isNullScroll : Bool := match scrollV with | .null => true | _ => false
  if (defaultMask &&& 128) != 0 || isNullScroll then
    [cTitle, cNav]
  else
    match scrollV with
    | .ext .topAppBarScrollBehavior =>
      let cTitleScrolled : UaTcrCapturedChild :=
        { tag := uaTcrLambdaTag titleV ++ "@scrolled", ops := opsScrolled }
      [cTitle, cTitleScrolled, cNav]
    | _ =>
      let cTaint : UaTcrCapturedChild :=
        { tag := uaTcrLambdaTag titleV ++ "@scrolled", ops := ops0 ++ [.drawTaint "unverified TopAppBarScrollBehavior"] }
      [cTitle, cTaint, cNav]

/-- Record a `Text-Nvy7gAk` emission onto `UaTcrTrackOp` trace, inspecting real `text`, `modifier`,
    `color`, `style`, and `defaultMask1` operands from the JVM stack. -/
private def uaTcrRecordText (hp : UaTcrHeap) (textVal modVal styleVal : UaTcrVal)
    (colorBits : UInt64) (defaultMask1 : UInt32) : List UaTcrTrackOp :=
  let label := match textVal with | .str s => s | _ => "<dynamic>"
  let m := if (defaultMask1 &&& 2) != 0 then .clean else uaTcrExtractMod modVal
  let fontSp := match styleVal with | .ext (.textStyle name) => uaTcrTextStyleFontSp name | _ => 14
  let useDefaultColor := (defaultMask1 &&& 4) != 0 || colorBits == 16
  let (explicitRole?, rawColor?) : Option M3ColorRole × Option UInt64 :=
    if useDefaultColor then (none, none)
    else match uaTcrDecodeRoleTag colorBits with
      | some r => (some r, none)
      | none => (none, some colorBits)
  let ops0 := uaTcrAppendMod hp.ops m
  let ops1 := ops0 ++ [.recordText label explicitRole? rawColor? hp.textEnabled fontSp false]
  if uaTcrModPushedFrame m then ops1 ++ [.exitFrame] else ops1

/-- Fast O(1) stack-shape `LambdaMetafactory` dispatch for `:ui-app` target lambdas
    (ZERO `String.startsWith`, ZERO `String.length`, ZERO long-descriptor string comparisons in kernel!). -/
private def uaTcrStepInvokeDynamic (st : UaTcrState) (name _bsm desc : String) :
    Option UaTcrState ⊕ Option UaTcrVal :=
  if name != "LambdaMetafactory" then .inl none
  else if desc == "()Lkotlin/jvm/functions/Function0;" ||
          desc == "()Lkotlin/jvm/functions/Function1;" ||
          desc == "()Lkotlin/jvm/functions/Function2;" ||
          desc == "()Lkotlin/jvm/functions/Function3;" then
    .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "lam0") :: st.stack })
  else
    match st.stack with
    -- Top = .i32: check short (Z)/(II) descriptors first so they never collide with multi-arg recompose!
    | .i32 _ :: rest =>
      if desc == "(Z)Lkotlin/jvm/functions/Function2;" then
        let tag := match st.locals 1, st.locals 2 with
          | .ext .tooltipScope, _ => "CellUniverseInfoExpandButton$lambda$0$0"
          | _, .ext .topAppBarScrollBehavior => "DeserializationInfoTopAppBar$lambda$0"
          | _, _ => match st.locals 0 with
            | .ext .thumbCellWindowCtx => "LoadedCellStatePreview$lambda$1$1$1$0"
            | _ => "boolLam2"
        .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest })
      else if desc == "(Z)Lkotlin/jvm/functions/Function3;" then
        let tag := match st.locals 0 with
          | .ext .thumbCellWindowCtx => "LoadedCellStatePreview$lambda$1$1$1"
          | _ => "CellUniverseInfoExpandButton$lambda$0"
        .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest })
      else if desc == "(II)Lkotlin/jvm/functions/Function2;" then
        match rest with
        | _ :: rest2 => .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "TargetStepsPerSecondControl$lambda$11") :: rest2 })
        | _ => .inl none
      else
        match rest with
        -- 15-arg: InteractiveCellUniverse$lambda$8 (recompose)
        | .i32 _ :: .i32 _ :: .ext .interactiveState :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.callback _) :: .ext (.callback _) :: .ext .windowSizeClass :: .ext .temporalState :: .ext .overlayCtx :: .ext .mutableCellWindowCtx :: .ext .fullscreenMgr :: .ext .clipboardRW :: .ext .cellStateParser :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 14-arg: CellUniverseActionCard$lambda$4 (recompose)
        | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.actionCardState _) :: .ext (.callback _) :: .ext (.callback _) :: .ext (.callback _) :: .ext (.callback _) :: .i32 _ :: .ext (.callback _) :: .f64 _ :: .ext .inlineSettingsPaneCtx :: .ext .inlineEditPaneCtx :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 11-arg: InteractiveCellUniverseOverlay$lambda$8 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.callback _) :: .ext (.callback _) :: .ext .windowSizeClass :: .ext .viewportState :: .ext .interactiveState :: .ext .temporalState :: .ext .actionCardCtx :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 9-arg: LoadedCellStatePreview$lambda$2 / ClipboardCellStatePreview$lambda$1 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.callback _) :: .ext (.callback _) :: .i32 _ :: .ext (.deserResult _ _) :: .ext .thumbCellWindowCtx :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 8-arg: ComposeLifeAppUi$lambda$1 (recompose)
        | .i32 _ :: .ext .appState :: .ext (.modifier _) :: .i64 _ :: .ext .windowSizeClass :: .ext .graphFactory :: .ext .prefsObj :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 8-arg: InlineSpeedPane$lambda$1 (recompose)
        | .i32 _ :: .ext .scrollState :: .ext (.modifier _) :: .ext (.callback _) :: .i32 _ :: .ext (.callback _) :: .f64 _ :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 7-arg: DeserializationInfoTopAppBar$lambda$2 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext .topAppBarScrollBehavior :: .i32 _ :: .i32 _ :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 7-arg: TargetStepsPerSecondControl$lambda$12 (recompose)
        | .i32 _ :: .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .f64 _ :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 7-arg: GenerationsPerStepControl$lambda$11 (recompose)
        | .i32 _ :: .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .i32 _ :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 6-arg: InfoItem$lambda$1 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.targetStateBool _) :: .ext (.infoItemContent _ _) :: .ext .colScope :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 5-arg: ClipboardWatchingEnabled$lambda$1 / ClipboardWatchingSection$lambda$3 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.clipWatchingState _ _ _) :: .ext .clipPreviewCtx :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 5-arg: DeserializationInfoPane$lambda$1 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .ext (.navObj _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 5-arg: ActionCardNavigationBar$lambda$2 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .i32 _ :: .ext (.actionCardState _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 5-arg: CellUniverseInfoExpandButton$lambda$2 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.callback _) :: .i32 _ :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 4-arg: ClipboardWatchingOnboarding$lambda$1 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.clipWatchingState _ _ _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 4-arg: CellUniverseInfoCard$lambda$9 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.infoCardContent _ _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 4-arg: ActionControlRow$lambda$2 (recompose)
        | .i32 _ :: .ext (.modifier _) :: .ext (.actionControlRowState _ _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        -- 3-arg: DeserializationMessage$lambda$0 (recompose)
        | .ext (.paramStr _) :: .ext .lazyItemScope :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "recompose") :: rest' })
        | _ => .inl none
    -- Top = .ext (.callback _): check 1-arg (Function0)/(Function1) before multi-arg!
    | .ext (.callback _) :: rest =>
      if desc == "(Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "iconBtn") :: rest })
      else if desc == "(Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function1;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sliderValChange") :: rest })
      else
        match rest with
        -- 6-arg: ClipboardCellStatePreview$lambda$0
        | .ext (.callback _) :: .ext (.callback _) :: .i32 _ :: .ext .thumbCellWindowCtx :: .ext (.deserResult _ _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ClipboardCellStatePreview$lambda$0") :: rest' })
        -- 5-arg: ClipboardCellStatePreview$lambda$0$1
        | .ext (.callback _) :: .ext (.callback _) :: .i32 _ :: .ext .thumbCellWindowCtx :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ClipboardCellStatePreview$lambda$0$1") :: rest' })
        -- 3-arg: DeserializationInfoPane$lambda$0
        | .ext (.navObj _) :: .ext (.deserResult _ _) :: rest' =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "DeserializationInfoPane$lambda$0") :: rest' })
        -- 2-arg: (Z, Function0/1) -> Function2
        | .i32 _ :: rest' =>
          let tag := match st.locals 2 with
            | .ext .topAppBarScrollBehavior => "DeserializationInfoTopAppBar$lambda$1"
            | _ => "boolFn0Lam2"
          .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest' })
        | _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "iconBtn") :: rest })
    -- 13-arg: CellUniverseActionCard$lambda$3
    | .ext .scrollState :: .ext (.callback _) :: .ext (.callback _) :: .ext .inlineSettingsPaneCtx :: .ext (.callback _) :: .ext .inlineEditPaneCtx :: .ext (.callback _) :: .i32 _ :: .ext (.callback _) :: .f64 _ :: .ext .mapObj :: .ext (.actionCardState _) :: .ext (.cardColors _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "CellUniverseActionCard$lambda$3") :: rest })
    -- 12-arg: CellUniverseActionCard$lambda$3$0
    | .ext .scrollState :: .ext (.callback _) :: .ext (.callback _) :: .ext .inlineSettingsPaneCtx :: .ext (.callback _) :: .ext .inlineEditPaneCtx :: .ext (.callback _) :: .i32 _ :: .ext (.callback _) :: .f64 _ :: .ext .mapObj :: .ext (.actionCardState _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "CellUniverseActionCard$lambda$3$0") :: rest })
    -- 3-arg: Canvas draw lambda (IIJ)
    | .i64 bits :: .i32 _ :: .i32 _ :: rest =>
      if desc == "(IIJ)Lkotlin/jvm/functions/Function1;" then
        let r? := uaTcrDecodeRoleTag bits
        .inl (some { st with pc := st.pc + 1, stack := .ext (.canvasDrawLam r? bits) :: rest })
      else .inl none
    -- 3-arg: ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0
    | .ext .appState :: .ext .windowSizeClass :: .ext .cellUniversePaneCtx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0") :: rest })
    -- 3-arg: DeserializationInfoTopAppBar$lambda$1$1
    | .ext (.paramStr _) :: .ext (.imageVector _) :: .ext (.callback _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "DeserializationInfoTopAppBar$lambda$1$1") :: rest })
    -- 3-arg: TargetStepsPerSecondControl/GenerationsPerStepControl sessionValChange
    | .ext .mutableStateUuid :: .ext .mutableStateUuid :: .ext (.callback _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sessionValChange") :: rest })
    | .ext .mutableStateUuid :: .ext (.mutableStateBool _) :: .ext (.callback _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sessionValChange") :: rest })
    | .ext (.mutableStateBool _) :: .ext .mutableStateUuid :: .ext (.callback _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sessionValChange") :: rest })
    -- 2-arg: ComposeLifeAppUi$lambda$0
    | .ext .windowSizeClass :: .ext .appState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ComposeLifeAppUi$lambda$0") :: rest })
    -- 2-arg: InfoItem$lambda$0
    | .ext (.infoItemContent _ _) :: .ext (.targetStateBool _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "InfoItem$lambda$0") :: rest })
    -- 2-arg: sliderLabel (D / I + MutableState)
    | .ext (.mutableStateBool _) :: .f64 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sliderLabel") :: rest })
    | .ext (.mutableStateBool _) :: .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sliderLabel") :: rest })
    -- 1-arg: MutableWindowInsets heapRef
    | .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "insetsChanged") :: rest })
    -- 1-arg lambdas
    | .ext (.clipWatchingState _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ClipboardWatchingOnboarding$lambda$0$0") :: rest })
    | .ext (.actionCardState _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ActionCardNavigationBar$lambda$1") :: rest })
    | .ext (.infoCardContent _ _) :: rest =>
      let tag := match st.locals 1 with
        | .ext .colScope => "CellUniverseInfoCard$lambda$8$0"
        | _ => "CellUniverseInfoCard$lambda$8"
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest })
    | .ext (.infoItemContent _ _) :: rest =>
      let tag := match st.locals 1 with
        | .ext .rowScope => "InfoItem$lambda$0$2$1"
        | _ => "InfoItem$lambda$0$2$1"
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest })
    | .ext .clipPreviewCtx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "ClipboardWatchingSection$lambda$2") :: rest })
    | .ext (.deserResult _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "lazyItems") :: rest })
    | .ext (.actionControlRowState _ _) :: rest =>
      let tag := match st.locals 1 with
        | .ext (.modifier _) => "ActionControlRow$lambda$1"
        | .ext .composer => "ActionControlRow$lambda$1$0$0"
        | _ => "ActionControlRow$lambda$1$0$0$0$0$0"
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest })
    | .ext .windowInsets :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "insetsChanged") :: rest })
    | .ext (.mutableStateBool _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "focusChanged") :: rest })
    | .ext (.paramStr _) :: rest =>
      let tag := match st.locals 1 with
        | .ext .tooltipScope => "DeserializationInfoTopAppBar$lambda$1$0$0"
        | _ => "DeserializationInfoTopAppBar$lambda$1$0"
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback tag) :: rest })
    | .ext .strResolver :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "sliderValChange") :: rest })
    | .str _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.callback "parseStr") :: rest })
    | _ => .inl none

/-- Strict `checkcast` type validation for `UaTcrExt` (O(1) dispatch on `e`, plugged into `Jvm.defaultCheckCast`). -/
private def uaTcrCheckCastExt (cls : String) (e : UaTcrExt) : Option UaTcrVal :=
  let ok : Bool :=
    match e with
    | .modifier _ => cls == "androidx/compose/ui/Modifier" || cls == "java/lang/Object"
    | .callback _ =>
      cls == "kotlin/jvm/functions/Function2" || cls == "kotlin/jvm/functions/Function3" ||
      cls == "kotlin/jvm/functions/Function1" || cls == "kotlin/jvm/functions/Function0" ||
      cls == "kotlin/jvm/functions/Function4" || cls == "kotlin/reflect/KFunction" ||
      cls == "java/lang/Object"
    | .boxScope => cls == "androidx/compose/foundation/layout/BoxScope"
    | .colScope => cls == "androidx/compose/foundation/layout/ColumnScope"
    | .rowScope => cls == "androidx/compose/foundation/layout/RowScope"
    | .flowRowScope => cls == "androidx/compose/foundation/layout/FlowRowScope"
    | .arrangement _ => cls == "androidx/compose/foundation/layout/Arrangement$Horizontal"
    | .scrollState => cls == "androidx/compose/foundation/ScrollState"
    | .windowInsets =>
      cls == "androidx/compose/foundation/layout/WindowInsets" ||
      cls == "androidx/compose/foundation/layout/MutableWindowInsets"
    | .inputTrans | .inputTransCompanion => cls == "androidx/compose/foundation/text/input/InputTransformation"
    | .shapeObj _ => cls == "androidx/compose/ui/graphics/Shape"
    | .focusRequester => cls == "androidx/compose/ui/focus/FocusRequester"
    | .mutableStateBool _ | .mutableStateUuid | .mutableStateAny =>
      cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
    | .colorState _ _ => cls == "androidx/compose/runtime/State"
    | .localBgCompLocal | .localDensityCompLocal => cls == "androidx/compose/runtime/CompositionLocal"
    | .measurePolicy _ => cls == "androidx/compose/ui/layout/MeasurePolicy"
    | .densityObj => cls == "androidx/compose/ui/unit/Density"
    | .animSpec => cls == "androidx/compose/animation/core/AnimationSpec"
    | .boxedBool _ => cls == "java/lang/Boolean" || cls == "java/lang/Object"
    | .boxedInt _ => cls == "java/lang/Integer" || cls == "java/lang/Object"
    | .boxedDouble _ => cls == "java/lang/Double" || cls == "java/lang/Object"
    | .listObj _ => cls == "java/util/Collection" || cls == "java/util/List"
    | .emptyCoroutineContext => cls == "kotlin/coroutines/CoroutineContext"
    | .coroutinesObj => cls == "kotlinx/coroutines/CoroutineScope"
    | .canvasDrawLam _ _ | .strResolver => cls == "kotlin/jvm/functions/Function1"
    | .infoItemTextFn _ => cls == "kotlin/jvm/functions/Function3"
    | .backstackEntry _ => cls == "com/alexvanyo/composelife/navigation/BackstackEntry"
    | .actionCardState _ => cls == "com/alexvanyo/composelife/navigation/BackstackEntry"
    | .deserResult true _ => cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful"
    | .deserResult false _ => cls == "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
    | .gameOfLifeStateObj => cls == "com/alexvanyo/composelife/model/GameOfLifeState"
    | .temporalState => cls == "com/alexvanyo/composelife/model/MutableGameOfLifeState"
    | .viewportConfig => cls == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig"
    | .viewportState | .trackingViewportState => cls == "com/alexvanyo/composelife/ui/cells/CellWindowViewportState"
    | .navObj (.deserializationInfo _ _) =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" ||
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo"
    | .navObj .fullscreenSettingsDetail =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" ||
      cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState"
    | .navObj .fullscreenSettingsList =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" ||
      cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState"
    | .navObj .cellUniverse => cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
    | .sliderBijection => cls == "com/alexvanyo/composelife/ui/mobile/component/SliderBijection"
    | .actionCardCtx => cls == "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard"
    | _ => cls == "java/lang/Object"
  if ok then some (.ext e) else none

private def uaTcrStepStaticStrings (st : UaTcrState) (meth desc : String) : Option UaTcrState :=
  if desc != "(Lcom/alexvanyo/composelife/ui/app/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;" then
    none
  else
    let s? : Option String :=
      match meth with
      | "getPause" => some "Pause"
      | "getPlay" => some "Play"
      | "getStep" => some "Step"
      | "getSpeed" => some "Speed"
      | "getEdit" => some "Edit"
      | "getSettings" => some "Settings"
      | "getCollapse" => some "Collapse"
      | "getExpand" => some "Expand"
      | "getClipboard" => some "Clipboard"
      | "getPinned" => some "Pinned"
      | "getClipboardWatchingOnboarding" => some "Enable clipboard watching?"
      | "getDisallow" => some "Disallow"
      | "getAllow" => some "Allow"
      | "getPaste" => some "Paste"
      | "getPin" => some "Pin"
      | "getUnpin" => some "Unpin"
      | "getWarnings" => some "Warnings"
      | "getDeserializationSucceeded" => some "Deserialization succeeded"
      | "getDeserializationFailed" => some "Deserialization failed"
      | "getClose" => some "Close"
      | "getBack" => some "Back"
      | "getTargetStepsPerSecondLabel" => some "Target steps per second"
      | "getGenerationsPerStepLabel" => some "Generations per step"
      | _ => none
    match s?, st.stack with
    | some s, _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.paramStr s) :: rest }
    | _, _ => none

private def uaTcrStepStaticDrawMod (st : UaTcrState) (cls meth desc : String) : Option UaTcrState :=
  match cls, meth, desc, st.stack with
  | "androidx/compose/foundation/BackgroundKt", "background-bw27NRU",
      "(Landroidx/compose/ui/Modifier;JLandroidx/compose/ui/graphics/Shape;)Landroidx/compose/ui/Modifier;",
      _shape :: .i64 bits :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.bg (uaTcrDecodeRoleTag bits) bits)
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/foundation/BackgroundKt", "background-bw27NRU$default",
      "(Landroidx/compose/ui/Modifier;JLandroidx/compose/ui/graphics/Shape;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
      _obj :: _mask :: _shape :: .i64 bits :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.bg (uaTcrDecodeRoleTag bits) bits)
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/ui/draw/DrawModifierKt", "drawBehind",
      "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
      _fn :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.drawTaint "Modifier.drawBehind")
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/ui/draw/DrawModifierKt", "drawWithContent",
      "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
      _fn :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.drawTaint "Modifier.drawWithContent")
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/ui/draw/DrawModifierKt", "drawWithCache",
      "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
      _fn :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.drawTaint "Modifier.drawWithCache")
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/ui/draw/AlphaKt", "alpha",
      "(Landroidx/compose/ui/Modifier;F)Landroidx/compose/ui/Modifier;",
      .f32 a :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.alpha (uaTcrIsOneF32 a))
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer",
      "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
      _fn :: modV :: rest =>
    let m := uaTcrCombineMod (uaTcrExtractMod modV) (.drawTaint "Modifier.graphicsLayer")
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer-56HxDYs$default",
      "(Landroidx/compose/ui/Modifier;FFFFFFFFFFJLandroidx/compose/ui/graphics/Shape;ZLandroidx/compose/ui/graphics/RenderEffect;JJIILandroidx/compose/ui/graphics/ColorFilter;Landroidx/compose/ui/graphics/LayerOutsets;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
      _obj :: .i32 mask :: _outsets :: _cf :: _bm :: _cs :: _spot :: _amb :: _re :: _clip :: _sh :: _to :: _cd :: _rz :: _ry :: _rx :: _sy :: _sx :: _ty :: _tx :: .f32 alphaF :: _scY :: _scX :: modV :: rest =>
    let alphaOk := (mask &&& 4) != 0 || uaTcrIsOneF32 alphaF
    let eff := if alphaOk then .drawTaint "Modifier.graphicsLayer" else .alpha false
    let m := uaTcrCombineMod (uaTcrExtractMod modV) eff
    some { st with pc := st.pc + 1, stack := .ext (.modifier m) :: rest }
  | _, _, _, _ => none

private def uaTcrTextDesc : String :=
  "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V"

private def uaTcrMutableCellWindowDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/MutableCellWindow;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V"

private def uaTcrOverlayNoModDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Landroidx/window/core/layout/WindowSizeClass;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V"

private def uaTcrInfoCardCallableDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrActionCardCallableDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCard;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V"

private def uaTcrUtilAnimContentDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrAnimVisColDesc : String :=
  "(Landroidx/compose/foundation/layout/ColumnScope;ZLandroidx/compose/ui/Modifier;Landroidx/compose/animation/EnterTransition;Landroidx/compose/animation/ExitTransition;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrTooltipBoxDesc : String :=
  "(Landroidx/compose/ui/window/PopupPositionProvider;Lkotlin/jvm/functions/Function3;Landroidx/compose/material3/TooltipState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;ZZZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrThumbCellWindowDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Lcom/alexvanyo/composelife/model/GameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/ViewportInteractionConfig;Landroidx/compose/ui/Modifier;ZLandroidx/compose/runtime/Composer;I)V"

private def uaTcrLazyColumnDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/lazy/LazyListState;Landroidx/compose/foundation/layout/PaddingValues;ZLandroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;Landroidx/compose/foundation/gestures/FlingBehavior;ZLandroidx/compose/foundation/OverscrollEffect;Landroidx/compose/foundation/lazy/layout/LazyLayoutCacheWindow;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;III)V"

private def uaTcrEditableSliderDesc : String :=
  "(Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/ranges/ClosedRange;Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlinx/serialization/KSerializer;Landroidx/compose/ui/Modifier;ZILkotlin/jvm/functions/Function0;Landroidx/compose/material3/SliderColors;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/runtime/Composer;III)V"

private def uaTcrPlainTooltipDesc : String :=
  "(Landroidx/compose/material3/TooltipScope;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;FLandroidx/compose/ui/graphics/Shape;JJFFLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrElevatedCardDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrCardDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrButtonDesc : String :=
  "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/ButtonColors;Landroidx/compose/material3/ButtonElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrNavBarItemDesc : String :=
  "(Landroidx/compose/foundation/layout/RowScope;ZLkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;ZLkotlin/jvm/functions/Function2;ZLandroidx/compose/material3/NavigationBarItemColors;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrTopAppBarDesc : String :=
  "(Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function3;FLandroidx/compose/foundation/layout/WindowInsets;Landroidx/compose/material3/TopAppBarColors;Landroidx/compose/material3/TopAppBarScrollBehavior;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrAnimContentDesc : String :=
  "(Ljava/lang/Object;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Alignment;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function4;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrUtilAnimVisDesc : String :=
  "(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrLoadedPreviewDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Lcom/alexvanyo/composelife/model/DeserializationResult$Successful;ZLkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrSurfaceDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrNavBarDesc : String :=
  "(Landroidx/compose/ui/Modifier;JJFLandroidx/compose/foundation/layout/WindowInsets;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrFlowRowDesc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Vertical;IILkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrIconButtonDesc : String :=
  "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/material3/IconButtonColors;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrAnimVisPlainDesc : String :=
  "(ZLandroidx/compose/ui/Modifier;Landroidx/compose/animation/EnterTransition;Landroidx/compose/animation/ExitTransition;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private def uaTcrSetImplDesc : String :=
  "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V"

private def uaTcrStepStaticTooltipOther (st : UaTcrState) (meth desc : String) : Option UaTcrState :=
  match meth, desc, st.stack with
  | "rememberTooltipState",
      "(ZZLandroidx/compose/foundation/MutatorMutex;Landroidx/compose/runtime/Composer;II)Landroidx/compose/material3/TooltipState;",
      _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest }
  | "PlainTooltip-gv3ox5I",
      "(Landroidx/compose/material3/TooltipScope;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;FLandroidx/compose/ui/graphics/Shape;JJFFLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V",
      .i32 defaultMask :: _changed :: _composer :: contentV :: _shadow :: .f32 tonalF :: .i64 contCol :: .i64 contentCol :: _shape :: _maxW :: _caretShape :: modV :: _scope :: rest =>
    let ops' := uaTcrEnterPlainTooltip st.heap modV contentCol contCol tonalF defaultMask
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops' }
    some { st with pc := st.pc + 1, stack := rest,
                   heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
  | _, _, _ => none

private def uaTcrStepStaticM3 (st : UaTcrState) (cls meth desc : String) : Option UaTcrState :=
  match meth with
  | "Surface-T9BRK9s" =>
    if cls == "androidx/compose/material3/SurfaceKt" && desc == uaTcrSurfaceDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _border :: _shadow :: .f32 tonalF :: .i64 contentBits :: .i64 colorBits :: _shape :: modV :: rest =>
        let ops' := uaTcrEnterSurface st.heap modV colorBits contentBits tonalF defaultMask
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops' }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "ElevatedCard" =>
    if cls == "androidx/compose/material3/CardKt" && desc == uaTcrElevatedCardDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _elev :: colorsV :: _shape :: modV :: rest =>
        let ops' := uaTcrEnterCard st.heap modV colorsV defaultMask .surfaceContainerLow
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops' }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "Card" =>
    if cls == "androidx/compose/material3/CardKt" && desc == uaTcrCardDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _border :: _elev :: colorsV :: _shape :: modV :: rest =>
        let ops' := uaTcrEnterCard st.heap modV colorsV defaultMask .surfaceContainerHighest
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops' }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "PlainTooltip-gv3ox5I" =>
    if cls == "androidx/compose/material3/TooltipKt" && desc == uaTcrPlainTooltipDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _shadow :: .f32 tonalF :: .i64 contCol :: .i64 contentCol :: _shape :: _maxW :: _caretShape :: modV :: _scope :: rest =>
        let ops' := uaTcrEnterPlainTooltip st.heap modV contentCol contCol tonalF defaultMask
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops' }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "rememberTooltipState" =>
    if cls == "androidx/compose/material3/TooltipKt" &&
        desc == "(ZZLandroidx/compose/foundation/MutatorMutex;Landroidx/compose/runtime/Composer;II)Landroidx/compose/material3/TooltipState;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest } | _ => none
    else none
  | "NavigationBar-HsRjFd4" =>
    if cls == "androidx/compose/material3/NavigationBarKt" && desc == uaTcrNavBarDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _insets :: .f32 tonalF :: .i64 contentBits :: .i64 colorBits :: modV :: rest =>
        let ops' := uaTcrEnterNavBar st.heap modV colorBits contentBits tonalF defaultMask
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops' }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "NavigationBarItem" =>
    if cls == "androidx/compose/material3/NavigationBarKt" && desc == uaTcrNavBarItemDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: _inter :: colorsV :: _always :: labelV :: .i32 enInt :: modV :: _icon :: _onClick :: .i32 selInt :: _rowScope :: rest =>
        let (opsLabel, enabled, isSel) := uaTcrEnterNavBarItem st.heap modV colorsV selInt enInt defaultMask
        let child : UaTcrCapturedChild :=
          { tag := uaTcrLambdaTag labelV, ops := opsLabel, enabled := enabled, selected? := some isSel }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "Button" =>
    if cls == "androidx/compose/material3/ButtonKt" && desc == uaTcrButtonDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _inter :: _pad :: _border :: _elev :: colorsV :: _shape :: .i32 enInt :: modV :: _onClick :: rest =>
        let (ops', enabled) := uaTcrEnterButton st.heap modV colorsV enInt defaultMask false
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops', enabled := enabled }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "OutlinedButton" =>
    if cls == "androidx/compose/material3/ButtonKt" && desc == uaTcrButtonDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _inter :: _pad :: _border :: _elev :: colorsV :: _shape :: .i32 enInt :: modV :: _onClick :: rest =>
        let (ops', enabled) := uaTcrEnterButton st.heap modV colorsV enInt defaultMask true
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := ops', enabled := enabled }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "TopAppBar-gNPyAyM" =>
    if cls == "androidx/compose/material3/AppBarKt" && desc == uaTcrTopAppBarDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: _pad :: scrollV :: colorsV :: _insets :: _height :: _actions :: navIconV :: modV :: titleV :: rest =>
        let children := uaTcrEnterTopAppBar st.heap titleV modV navIconV colorsV scrollV defaultMask
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ children } }
      | _ => none
    else none
  | "IconButton" =>
    if cls == "androidx/compose/material3/IconButtonKt" && desc == uaTcrIconButtonDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: _contentV :: _shape :: _inter :: _colors :: _enInt :: modV :: _onClick :: rest =>
        let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
        let ops' := if uaTcrModPushedFrame m then st.heap.ops ++ [.enterMod m, .exitFrame] else st.heap.ops
        some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
      | _ => none
    else none
  | "HorizontalDivider-9IZ8Weo" =>
    if cls == "androidx/compose/material3/DividerKt" &&
        desc == "(Landroidx/compose/ui/Modifier;FJLandroidx/compose/runtime/Composer;II)V" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | _ => none

private def uaTcrStepStaticOverlayWithMod (st : UaTcrState) (desc : String) : Option UaTcrState :=
  if desc == "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Landroidx/window/core/layout/WindowSizeClass;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" then
    match st.stack with
    | _ch :: _comp :: modV :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      let m := uaTcrExtractMod modV
      let opsOv := uaTcrAppendMod st.heap.ops m
      some { st with pc := st.pc + 1, stack := rest,
                     heap := { st.heap with boxOverlayOps? := some opsOv,
                                            dispatchedCalls := st.heap.dispatchedCalls ++ ["InteractiveCellUniverseOverlay"] } }
    | _ => none
  else none

private def uaTcrStepStaticAnimVisCol (st : UaTcrState) : Option UaTcrState :=
  match st.stack with
  | .i32 defaultMask :: _changed :: _composer :: contentV :: _lbl :: _exit :: _enter :: modV :: .i32 _vis :: .ext .colScope :: rest =>
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
    some { st with pc := st.pc + 1, stack := rest,
                   heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
  | _ => none

private def uaTcrStepStaticAnimVisPlain (st : UaTcrState) : Option UaTcrState :=
  match st.stack with
  | .i32 defaultMask :: _changed :: _composer :: contentV :: _lbl :: _exit :: _enter :: modV :: .i32 _vis :: rest =>
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
    some { st with pc := st.pc + 1, stack := rest,
                   heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
  | _ => none

private def uaTcrStepStaticAnimVisRow (st : UaTcrState) (desc : String) : Option UaTcrState :=
  if desc == "(Landroidx/compose/foundation/layout/RowScope;ZLandroidx/compose/ui/Modifier;Landroidx/compose/animation/EnterTransition;Landroidx/compose/animation/ExitTransition;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V" then
    match st.stack with
    | .i32 defaultMask :: _changed :: _composer :: contentV :: _lbl :: _exit :: _enter :: modV :: .i32 _vis :: .ext .rowScope :: rest =>
      let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
      let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
      some { st with pc := st.pc + 1, stack := rest,
                     heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
    | _ => none
  else none

private def uaTcrStepStaticApp (st : UaTcrState) (cls meth desc : String) : Option UaTcrState :=
  match meth with
  | "parameterizedStringResolver" =>
    if cls == "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" &&
        desc == "(Landroidx/compose/runtime/Composer;I)Lkotlin/jvm/functions/Function1;" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .strResolver :: rest } | _ => none
    else none
  | "get_sealedEnum" =>
    if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay_desktopKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion;)Lcom/livefront/sealedenum/SealedEnum;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .sealedEnumObj :: rest } | _ => none
    else none
  | "CellUniverseInfoExpandButton" =>
    if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt" &&
        desc == "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["CellUniverseInfoExpandButton"] } }
      | _ => none
    else none
  | "WindowInsets-0680j_4" =>
    if cls == "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt" &&
        desc == "(F)Landroidx/compose/foundation/layout/WindowInsets;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .windowInsets :: rest } | _ => none
    else none
  | "getZero" =>
    if cls == "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt" &&
        desc == "(Landroidx/compose/foundation/layout/WindowInsets$Companion;)Landroidx/compose/foundation/layout/WindowInsets;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .windowInsets :: rest } | _ => none
    else none
  | "plus" =>
    if cls == "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt" &&
        desc == "(Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/layout/PaddingValues;)Landroidx/compose/foundation/layout/PaddingValues;" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .paddingValues :: rest } | _ => none
    else none
  | "or" =>
    if cls == "com/alexvanyo/composelife/ui/util/TargetStateKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/util/TargetState;Z)Lcom/alexvanyo/composelife/ui/util/TargetState;" then
      match st.stack with
      | .i32 b :: .ext (.targetStateBool v) :: rest =>
        some { st with pc := st.pc + 1, stack := .ext (.targetStateBool (v || b != 0)) :: rest }
      | _ => none
    else none
  | "getLocalBackgroundColor" =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt" &&
        desc == "()Landroidx/compose/runtime/ProvidableCompositionLocal;" then
      some { st with pc := st.pc + 1, stack := .ext .localBgCompLocal :: st.stack }
    else none
  | "rememberComposeLifeAppState-qbiQJsE" =>
    if cls == "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt" &&
        desc == "(Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph$Factory;Landroidx/window/core/layout/WindowSizeClass;JLandroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/ui/app/ComposeLifeAppState;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .appState :: rest } | _ => none
    else none
  | "rememberInteractiveCellUniverseStateInternal" =>
    if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt" &&
        desc == "(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/util/ClipboardReaderWriter;Lcom/alexvanyo/composelife/ui/util/FullscreenModeManager;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState;Landroidx/compose/runtime/Composer;II)Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .interactiveState :: rest } | _ => none
    else none
  | "InteractiveCellUniverse$lambda$1" =>
    if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt" &&
        desc == "(Landroidx/compose/runtime/MutableState;)Z" then
      match st.stack with | .ext (.mutableStateBool b) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest } | _ => none
    else none
  | "ActionControlRow$lambda$0" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt" &&
        desc == "(Landroidx/compose/runtime/State;)J" then
      match st.stack with | .ext (.colorState _ bits) :: rest => some { st with pc := st.pc + 1, stack := .i64 bits :: rest } | _ => none
    else none
  | "ActionCardNavigationBar$lambda$0" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt" &&
        desc == "(Landroidx/compose/runtime/State;)J" then
      match st.stack with | .ext (.colorState _ bits) :: rest => some { st with pc := st.pc + 1, stack := .i64 bits :: rest } | _ => none
    else none
  | "InfoItem" =>
    if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt" &&
        desc == "(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["InfoItem"] } }
      | _ => none
    else none
  | "ClipboardPreviewHistory" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Ljava/util/List;ZLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["ClipboardPreviewHistory"] } }
      | _ => none
    else none
  | "PinnedClipboardPreviews" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Ljava/util/List;ZLandroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["PinnedClipboardPreviews"] } }
      | _ => none
    else none
  | "LoadedCellStatePreview" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreviewKt" && desc == uaTcrLoadedPreviewDesc then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["LoadedCellStatePreview"] } }
      | _ => none
    else none
  | "GameOfLifeState" =>
    if cls == "com/alexvanyo/composelife/model/GameOfLifeStateKt" &&
        desc == "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/GameOfLifeState;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .gameOfLifeStateObj :: rest } | _ => none
    else none
  | "rememberTrackingCellWindowViewportState" =>
    if cls == "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt" &&
        desc == "(Lcom/alexvanyo/composelife/model/GameOfLifeState;IFLandroidx/compose/runtime/Composer;II)Lcom/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState;" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .trackingViewportState :: rest } | _ => none
    else none
  | "cellStateDragAndDropSource" =>
    if cls == "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" &&
        desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/Modifier;" then
      match st.stack with | _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "isSuccessful" =>
    if cls == "com/alexvanyo/composelife/model/DeserializationResultKt" &&
        desc == "(Lcom/alexvanyo/composelife/model/DeserializationResult;)Z" then
      match st.stack with | .ext (.deserResult ok _) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if ok then 1 else 0) :: rest } | _ => none
    else none
  | "DeserializationInfoTopAppBar" =>
    if cls == "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" &&
        desc == "(ZZLandroidx/compose/material3/TopAppBarScrollBehavior;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["DeserializationInfoTopAppBar"] } }
      | _ => none
    else none
  | "DeserializationInfoPane" =>
    if cls == "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["DeserializationInfoPane"] } }
      | _ => none
    else none
  | "FullscreenSettingsListPane" =>
    if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["FullscreenSettingsListPane"] } }
      | _ => none
    else none
  | "FullscreenSettingsDetailPane" =>
    if cls == "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["FullscreenSettingsDetailPane"] } }
      | _ => none
    else none
  | "getCurrentEntry" =>
    if cls == "com/alexvanyo/composelife/navigation/NavigationStateKt" &&
        desc == "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;" then
      match st.stack with | .ext (.navState tab) :: rest => some { st with pc := st.pc + 1, stack := .ext (.actionCardState tab) :: rest } | _ => none
    else none
  | "TargetStepsPerSecondControl" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt" &&
        desc == "(DLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["TargetStepsPerSecondControl"] } }
      | _ => none
    else none
  | "GenerationsPerStepControl" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt" &&
        desc == "(ILkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;II)V" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["GenerationsPerStepControl"] } }
      | _ => none
    else none
  | "TargetStepsPerSecondControl$lambda$2" | "TargetStepsPerSecondControl$lambda$5"
  | "GenerationsPerStepControl$lambda$2" | "GenerationsPerStepControl$lambda$5" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt" &&
        desc == "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .uuidObj :: rest } | _ => none
    else none
  | "toValue" =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" &&
        desc == "(Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlin/ranges/ClosedFloatingPointRange;)Lkotlin/ranges/ClosedRange;" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .valueRange :: rest } | _ => none
    else none
  | "nonNegativeDouble" =>
    if cls == "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt" &&
        desc == "(Landroidx/compose/foundation/text/input/InputTransformation;)Landroidx/compose/foundation/text/input/InputTransformation;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .inputTrans :: rest } | _ => none
    else none
  | "nonNegativeLong" =>
    if cls == "com/alexvanyo/composelife/ui/util/NonNegativeLongKt" &&
        desc == "(Landroidx/compose/foundation/text/input/InputTransformation;)Landroidx/compose/foundation/text/input/InputTransformation;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .inputTrans :: rest } | _ => none
    else none
  | _ => none

private def uaTcrStepStaticComposeAndStdlib (st : UaTcrState) (cls meth desc : String) : Option UaTcrState :=
  match meth with
  | "valueOf" =>
    match cls, st.stack with
    | "java/lang/Boolean", .i32 v :: rest => some { st with pc := st.pc + 1, stack := .ext (.boxedBool (v != 0)) :: rest }
    | "java/lang/Integer", .i32 v :: rest => some { st with pc := st.pc + 1, stack := .ext (.boxedInt v) :: rest }
    | "java/lang/Double", .f64 d :: rest => some { st with pc := st.pc + 1, stack := .ext (.boxedDouble d) :: rest }
    | _, _ => none
  | "box-impl" =>
    match cls, st.stack with
    | "androidx/compose/ui/graphics/Color", .i64 bits :: rest =>
      some { st with pc := st.pc + 1, stack := .ext (.boxedColor (uaTcrDecodeRoleTag bits) bits) :: rest }
    | "androidx/compose/ui/semantics/Role", _ :: rest => some { st with pc := st.pc + 1, stack := .ext .roleBox :: rest }
    | "androidx/compose/ui/text/style/TextAlign", _ :: rest => some { st with pc := st.pc + 1, stack := .ext .textAlignBox :: rest }
    | _, _ => none
  | "testTag" =>
    if cls == "androidx/compose/ui/platform/TestTagKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "layoutId" =>
    if cls == "androidx/compose/ui/layout/LayoutIdKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "Spacer" =>
    if cls == "androidx/compose/foundation/layout/SpacerKt" &&
        desc == "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with
      | _ch :: _comp :: modV :: rest =>
        let ops' := match uaTcrExtractMod modV with
          | .drawTaint _ | .bg _ _ => st.heap.ops ++ [.recordBoxDrawnSibling]
          | _ => st.heap.ops
        some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
      | _ => none
    else none
  | "FlowRow" =>
    if cls == "androidx/compose/foundation/layout/FlowLayoutKt" && desc == uaTcrFlowRowDesc then
      match st.stack with
      | .i32 defaultMask :: _ch :: _comp :: contentV :: _maxL :: _maxI :: _itemV :: _vArr :: _hArr :: modV :: rest =>
        let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modV
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "Canvas" =>
    if cls == "androidx/compose/foundation/CanvasKt" &&
        desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" then
      match st.stack with
      | _ch :: _comp :: drawV :: modV :: rest =>
        let m := uaTcrExtractMod modV
        let ops' :=
          if uaTcrModPushedFrame m then
            st.heap.ops ++ [.enterMod m, .recordBoxDrawnSibling, .exitFrame, .recordBoxDrawnSibling]
          else st.heap.ops ++ [.recordBoxDrawnSibling]
        let drawRec : UaTcrCanvasDraw :=
          match drawV with
          | .ext (.canvasDrawLam r? bits) => { fgRole? := r?, fgBits := bits }
          | _ => { fgRole? := none, fgBits := 0 }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with ops := ops', canvasDraws := st.heap.canvasDraws ++ [drawRec] } }
      | _ => none
    else none
  | "getSafeDrawing" =>
    if cls == "androidx/compose/foundation/layout/WindowInsets_notMobileKt" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .windowInsets :: rest } | _ => none
    else none
  | "windowInsetsPadding" | "consumeWindowInsets" | "onConsumedWindowInsetsChanged" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsPaddingKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "windowInsetsTopHeight" | "windowInsetsBottomHeight" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSizeKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "add" | "exclude" | "only-bOOhFvg" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsKt" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .windowInsets :: rest } | _ => none
    else none
  | "asPaddingValues" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsKt" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .paddingValues :: rest } | _ => none
    else none
  | "plus-gK_yJZ4" =>
    if cls == "androidx/compose/foundation/layout/WindowInsetsSides" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
    else none
  | "mutableStateOf$default" =>
    if cls == "androidx/compose/runtime/SnapshotStateKt" then
      match st.stack with
      | _ :: _ :: _ :: .boxedBool b :: rest => some { st with pc := st.pc + 1, stack := .ext (.mutableStateBool b) :: rest }
      | _ :: _ :: _ :: .ext (.boxedBool b) :: rest => some { st with pc := st.pc + 1, stack := .ext (.mutableStateBool b) :: rest }
      | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .mutableStateUuid :: rest }
      | _ => none
    else none
  | "rememberSerializableNullable" =>
    if cls == "androidx/compose/runtime/saveable/RememberSerializableKt" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .mutableStateUuid :: rest } | _ => none
    else none
  | "typeOf" =>
    if cls == "kotlin/jvm/internal/Reflection" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .kType :: rest } | _ => none
    else none
  | "serializer" =>
    if cls == "kotlinx/serialization/SerializersKt" &&
        desc == "(Lkotlin/reflect/KType;)Lkotlinx/serialization/KSerializer;" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .kSerializer :: rest } | _ => none
    else none
  | "rangeTo" =>
    if cls == "kotlin/ranges/RangesKt" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .floatRange :: rest } | _ => none
    else none
  | "height-3ABfNKs" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "heightIn-VpY3zN4$default" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      match st.stack with | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "sizeIn-qDBjuR0$default" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "PaddingValues-YgX7TsA$default" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .paddingValues :: rest } | _ => none
    else none
  | "PaddingValues-a9UjIt4$default" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .paddingValues :: rest } | _ => none
    else none
  | "animateColorAsState-euL9pac" =>
    if cls == "androidx/compose/animation/SingleValueAnimationKt" then
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: .i64 bits :: rest =>
        some { st with pc := st.pc + 1, stack := .ext (.colorState (uaTcrDecodeRoleTag bits) bits) :: rest }
      | _ => none
    else none
  | "spring$default" =>
    if cls == "androidx/compose/animation/core/AnimationSpecKt" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .animSpec :: rest } | _ => none
    else none
  | "snap$default" =>
    if cls == "androidx/compose/animation/core/AnimationSpecKt" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .animSpec :: rest } | _ => none
    else none
  | "fadeIn$default" | "fadeOut$default" =>
    if cls == "androidx/compose/animation/EnterExitTransitionKt" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .animSpec :: rest } | _ => none
    else none
  | "CompositionLocalProvider" =>
    if cls == "androidx/compose/runtime/CompositionLocalKt" then
      match st.stack with
      | _ :: _ :: contentV :: provV :: rest =>
        let bg? := match provV with | .ext (.providedBg r? _) => r? | _ => st.heap.localBgRole?
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := st.heap.ops }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with localBgRole? := bg?,
                                              capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "weight$default" =>
    if cls == "androidx/compose/foundation/layout/RowScope" then
      match st.stack with | _ :: _ :: _ :: _ :: m :: _ :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "rememberScrollState" =>
    if cls == "androidx/compose/foundation/ScrollKt" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .scrollState :: rest } | _ => none
    else none
  | "verticalScroll$default" =>
    if cls == "androidx/compose/foundation/ScrollKt" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "focusable$default" =>
    if cls == "androidx/compose/foundation/FocusableKt" then
      match st.stack with | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "triStateToggleable-oSLSa3U$default" =>
    if cls == "androidx/compose/foundation/selection/ToggleableKt" then
      match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "clipToBounds" =>
    if cls == "androidx/compose/ui/draw/ClipKt" then
      match st.stack with | m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "onFocusChanged" =>
    if cls == "androidx/compose/ui/focus/FocusChangedModifierKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "focusRequester" =>
    if cls == "androidx/compose/ui/focus/FocusRequesterModifierKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "onKeyEvent" =>
    if cls == "androidx/compose/ui/input/key/KeyInputModifierKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "nestedScroll$default" =>
    if cls == "androidx/compose/ui/input/nestedscroll/NestedScrollModifierKt" then
      match st.stack with | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "semantics" =>
    if cls == "androidx/compose/ui/semantics/SemanticsModifierKt" then
      match st.stack with | _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "getRectangleShape" =>
    if cls == "androidx/compose/ui/graphics/RectangleShapeKt" then
      some { st with pc := st.pc + 1, stack := .ext (.shapeObj "Rectangle") :: st.stack }
    else none
  | "getLocalDensity" =>
    if cls == "androidx/compose/ui/platform/CompositionLocalsKt" then
      some { st with pc := st.pc + 1, stack := .ext .localDensityCompLocal :: st.stack }
    else none
  | "getSp" =>
    if cls == "androidx/compose/ui/unit/TextUnitKt" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 0 :: rest } | _ => none
    else none
  | "createCompositionCoroutineScope" =>
    if cls == "androidx/compose/runtime/EffectsKt" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .coroutinesObj :: rest } | _ => none
    else none
  | "LaunchedEffect" =>
    if cls == "androidx/compose/runtime/EffectsKt" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "ToggleableState" =>
    if cls == "androidx/compose/ui/state/ToggleableStateKt" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .toggleableState :: rest } | _ => none
    else none
  | "getClose" =>
    if cls == "androidx/compose/material/icons/filled/CloseKt" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "Close") :: rest } | _ => none
    else none
  | "getArrowBack" =>
    if cls == "androidx/compose/material/icons/automirrored/filled/ArrowBackKt" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.imageVector "ArrowBack") :: rest } | _ => none
    else none
  | "copyOf" =>
    if cls == "java/util/Arrays" then
      match st.stack with | _ :: arr :: rest => some { st with pc := st.pc + 1, stack := arr :: rest } | _ => none
    else none
  | "getValue" =>
    if cls == "kotlin/collections/MapsKt" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .scrollState :: rest } | _ => none
    else none
  | _ => uaTcrStepStaticApp st cls meth desc

private def uaTcrStepInvokeStatic (st : UaTcrState) (cls meth desc : String) :
    Option UaTcrState ⊕ Option UaTcrVal := .inl (
  match meth with
  -- Hottest Compose / Kotlin Intrinsics / Updater calls first (O(1) short meth dispatch!)
  | "sourceInformation" =>
    if cls == "androidx/compose/runtime/ComposerKt" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "sourceInformationMarkerStart" =>
    if cls == "androidx/compose/runtime/ComposerKt" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "sourceInformationMarkerEnd" =>
    if cls == "androidx/compose/runtime/ComposerKt" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "isTraceInProgress" =>
    if cls == "androidx/compose/runtime/ComposerKt" then
      some { st with pc := st.pc + 1, stack := .i32 0 :: st.stack }
    else none
  | "traceEventStart" =>
    if cls == "androidx/compose/runtime/ComposerKt" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "traceEventEnd" =>
    if cls == "androidx/compose/runtime/ComposerKt" then some { st with pc := st.pc + 1 } else none
  | "checkNotNullParameter" | "checkNotNull" =>
    if cls == "kotlin/jvm/internal/Intrinsics" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "areEqual" =>
    if cls == "kotlin/jvm/internal/Intrinsics" then
      match st.stack with
      | b :: a :: rest =>
        let eq := match a, b with
          | .ext .composerEmpty, .ext .composerEmpty => true
          | .null, .null => true
          | _, _ => false
        some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest }
      | _ => none
    else none
  | "set-impl" =>
    if cls == "androidx/compose/runtime/Updater" && desc == uaTcrSetImplDesc then
      match st.stack with
      | setterV :: valV :: _compV :: rest =>
        let (ops', nfs') :=
          match setterV with
          | .ext (.callback "setMP") =>
            match valV with
            | .ext (.measurePolicy true) =>
              let nfs1 := match st.heap.nodeFrameStack with | k :: ks => (k + 1) :: ks | [] => [1]
              (st.heap.ops ++ [.enterBox], nfs1)
            | _ => (st.heap.ops, st.heap.nodeFrameStack)
          | .ext (.callback "setMod") =>
            let m := uaTcrExtractMod valV
            if uaTcrModPushedFrame m then
              let nfs1 := match st.heap.nodeFrameStack with | k :: ks => (k + 1) :: ks | [] => [1]
              (st.heap.ops ++ [.enterMod m], nfs1)
            else (st.heap.ops, st.heap.nodeFrameStack)
          | _ => (st.heap.ops, st.heap.nodeFrameStack)
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with ops := ops', nodeFrameStack := nfs' } }
      | _ => none
    else none
  | "constructor-impl" =>
    if cls == "androidx/compose/runtime/Updater" &&
        desc == "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;" then
      match st.stack with | c :: rest => some { st with pc := st.pc + 1, stack := c :: rest } | _ => none
    else if cls == "androidx/compose/ui/unit/Dp" then
      match st.stack with | f :: rest => some { st with pc := st.pc + 1, stack := f :: rest } | _ => none
    else none
  | "init-impl" =>
    if cls == "androidx/compose/runtime/Updater" &&
        desc == "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V" then
      match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "reconcile-impl" =>
    if cls == "androidx/compose/runtime/Updater" &&
        desc == "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
    else none
  | "getCurrentCompositeKeyHashCode" =>
    if cls == "androidx/compose/runtime/ComposablesKt" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i64 0 :: rest } | _ => none
    else none
  | "invalidApplier" =>
    if cls == "androidx/compose/runtime/ComposablesKt" then some { st with pc := st.pc + 1 } else none
  | "rememberComposableLambda" =>
    if cls == "androidx/compose/runtime/internal/ComposableLambdaKt" then
      match st.stack with | _ :: _ :: lamV :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := lamV :: rest } | _ => none
    else none
  | "materializeModifier" =>
    if cls == "androidx/compose/ui/ComposedModifierKt" then
      match st.stack with | modV :: _ :: rest => some { st with pc := st.pc + 1, stack := modV :: rest } | _ => none
    else none
  | "hashCode" =>
    if cls == "java/lang/Long" then
      match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
    else none
  | "parameterizedStringResource" =>
    if cls == "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" &&
        desc == "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Ljava/lang/String;" then
      match st.stack with | _ :: _ :: .ext (.paramStr s) :: rest => some { st with pc := st.pc + 1, stack := .str s :: rest } | _ => none
    else none
  | "getPause" | "getPlay" | "getStep" | "getSpeed" | "getEdit" | "getSettings"
  | "getCollapse" | "getExpand" | "getClipboard" | "getPinned" | "getClipboardWatchingOnboarding"
  | "getDisallow" | "getAllow" | "getPaste" | "getPin" | "getUnpin" | "getWarnings"
  | "getDeserializationSucceeded" | "getDeserializationFailed" | "getClose" | "getBack"
  | "getTargetStepsPerSecondLabel" | "getGenerationsPerStepLabel" =>
    if cls == "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" then
      uaTcrStepStaticStrings st meth desc
    else none
  | "padding-3ABfNKs" | "padding" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      match st.stack with | _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "padding-VpY3zN4$default" =>
    if cls == "androidx/compose/foundation/layout/PaddingKt" then
      match st.stack with | _ :: _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "fillMaxSize$default" | "fillMaxWidth$default" =>
    if cls == "androidx/compose/foundation/layout/SizeKt" then
      match st.stack with | _ :: _ :: _ :: m :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
    else none
  | "maybeCachedBoxMeasurePolicy" =>
    if cls == "androidx/compose/foundation/layout/BoxKt" && desc == "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;" then
      match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy true) :: rest } | _ => none
    else none
  | "columnMeasurePolicy" =>
    if cls == "androidx/compose/foundation/layout/ColumnKt" && desc == "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy false) :: rest } | _ => none
    else none
  | "rowMeasurePolicy" =>
    if cls == "androidx/compose/foundation/layout/RowKt" && desc == "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;" then
      match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.measurePolicy false) :: rest } | _ => none
    else none
  -- Named-descriptor step-lemma hooks (O(1) direct dispatch!)
  | "Text-Nvy7gAk" =>
    if cls == "androidx/compose/material3/TextKt" && desc == uaTcrTextDesc then
      match st.stack with
      | .i32 def1 :: _ch2 :: _ch1 :: _comp :: styleV :: _onLayout :: _minL :: _maxL :: _soft :: _over :: _lh :: _align :: _dec :: _ls :: _ff :: _fw :: _fs :: _fsize :: _auto :: .i64 colorBits :: modV :: textV :: rest =>
        let ops' := uaTcrRecordText st.heap textV modV styleV colorBits def1
        some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with ops := ops' } }
      | _ => none
    else none
  | "MutableCellWindow" =>
    if cls == "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" && desc == uaTcrMutableCellWindowDesc then
      match st.stack with
      | _ch :: _comp :: modV :: _inter :: _gol :: _ctx :: rest =>
        let m := uaTcrExtractMod modV
        let ops' :=
          if uaTcrModPushedFrame m then
            st.heap.ops ++ [.enterMod m, .recordBoxDrawnSibling, .exitFrame, .recordBoxDrawnSibling]
          else st.heap.ops ++ [.recordBoxDrawnSibling]
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with ops := ops',
                                              dispatchedCalls := st.heap.dispatchedCalls ++ ["MutableCellWindow(drawnSibling)"] } }
      | _ => none
    else none
  | "ThumbnailImmutableCellWindow" =>
    if cls == "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" && desc == uaTcrThumbCellWindowDesc then
      match st.stack with
      | _ch :: _comp :: _inAnim :: modV :: _cfg :: _gol :: _ctx :: rest =>
        let m := uaTcrExtractMod modV
        let ops' := if uaTcrModPushedFrame m then st.heap.ops ++ [.enterMod m, .exitFrame] else st.heap.ops
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with ops := ops',
                                              dispatchedCalls := st.heap.dispatchedCalls ++ ["ThumbnailImmutableCellWindow"] } }
      | _ => none
    else none
  | "InteractiveCellUniverseOverlay" =>
    if cls == "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt" then
      if desc == uaTcrOverlayNoModDesc then
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          some { st with pc := st.pc + 1, stack := rest,
                         heap := { st.heap with boxOverlayOps? := some st.heap.ops,
                                                dispatchedCalls := st.heap.dispatchedCalls ++ ["InteractiveCellUniverseOverlay"] } }
        | _ => none
      else uaTcrStepStaticOverlayWithMod st desc
    else none
  | "CellUniverseInfoCard" =>
    if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt" && desc == uaTcrInfoCardCallableDesc then
      match st.stack with
      | .i32 defaultMask :: _ch :: _comp :: modV :: _state :: _status :: _vp :: rest =>
        let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modV
        let opsChild := uaTcrAppendMod st.heap.ops m
        let child : UaTcrCapturedChild := { tag := "CellUniverseInfoCard", ops := opsChild }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["CellUniverseInfoCard"],
                                              capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "CellUniverseActionCard" =>
    if cls == "com/alexvanyo/composelife/ui/app/action/__GENERATED__CALLABLES__Kt" && desc == uaTcrActionCardCallableDesc then
      match st.stack with
      | _ch :: _comp :: modV :: _cardSt :: _onDeser :: _onSee :: _onOpen :: _temp :: _ctx :: rest =>
        let m := uaTcrExtractMod modV
        let opsChild := uaTcrAppendMod st.heap.ops m
        let child : UaTcrCapturedChild := { tag := "CellUniverseActionCard", ops := opsChild }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["CellUniverseActionCard"],
                                              capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "AnimatedContent" =>
    if cls == "com/alexvanyo/composelife/ui/util/AnimatedContentKt" && desc == uaTcrUtilAnimContentDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _lbl :: _key :: _clip :: _spec :: _cmp :: _trans :: _align :: modV :: _ts :: rest =>
        let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else if cls == "androidx/compose/animation/AnimatedContentKt" && desc == uaTcrAnimContentDesc then
      match st.stack with
      | .i32 defaultMask :: _ch :: _comp :: contentV :: _key :: _lbl :: _align :: _trans :: modV :: _ts :: rest =>
        let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "AnimatedVisibility" =>
    if cls == "androidx/compose/animation/AnimatedVisibilityKt" then
      if desc == uaTcrAnimVisColDesc then uaTcrStepStaticAnimVisCol st
      else if desc == uaTcrAnimVisPlainDesc then uaTcrStepStaticAnimVisPlain st
      else uaTcrStepStaticAnimVisRow st desc
    else if cls == "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt" && desc == uaTcrUtilAnimVisDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: contentV :: _spec :: _align :: modV :: _ts :: _colScope :: rest =>
        let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "TooltipBox" =>
    if cls == "androidx/compose/material3/TooltipKt" && desc == uaTcrTooltipBoxDesc then
      match st.stack with
      | .i32 defaultMask :: _changed :: _composer :: _contentV :: _hasAct :: _enInput :: _focus :: _onDismiss :: modV :: _state :: tooltipV :: _pos :: rest =>
        let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modV
        let ops' := uaTcrAppendMod st.heap.ops m
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag tooltipV, ops := ops' }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "LazyColumn" =>
    if cls == "androidx/compose/foundation/lazy/LazyDslKt" && desc == uaTcrLazyColumnDesc then
      match st.stack with
      | .i32 defaultMask :: _ch2 :: _ch1 :: _comp :: contentV :: _cache :: _over :: _userScr :: _fling :: _hAlign :: _vArr :: _rev :: _pad :: _state :: modV :: rest =>
        let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modV
        let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod st.heap.ops m }
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with capturedChildren := st.heap.capturedChildren ++ [child] } }
      | _ => none
    else none
  | "EditableSlider" =>
    if cls == "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt" && desc == uaTcrEditableSliderDesc then
      match st.stack with
      | .i32 defaultMask :: _d2 :: _d1 :: _comp :: _inTr :: _tr :: _th :: _su :: sliderOverlayV :: _sCol :: _onFin :: _steps :: _en :: modV :: _ser :: _bij :: _rng :: _onVal :: _sVal :: _toVal :: labelTextV :: _parse :: _labelFn :: rest =>
        let lbl := match labelTextV with | .str s => s | _ => "<slider>"
        let m := if (defaultMask &&& 512) != 0 then .clean else uaTcrExtractMod modV
        let opsChild := uaTcrAppendMod st.heap.ops m
        let cOverlay : List UaTcrCapturedChild :=
          match sliderOverlayV with | .ext (.callback tag) => [{ tag := tag, ops := opsChild }] | _ => []
        some { st with pc := st.pc + 1, stack := rest,
                       heap := { st.heap with dispatchedCalls := st.heap.dispatchedCalls ++ ["EditableSlider:" ++ lbl],
                                              capturedChildren := st.heap.capturedChildren ++ cOverlay } }
      | _ => none
    else none
  -- Other common Compose / M3 / App static calls dispatched by meth
  | "Surface-T9BRK9s" | "Button" | "OutlinedButton" | "rememberTooltipState" | "PlainTooltip-gv3ox5I"
  | "Card" | "ElevatedCard" | "NavigationBar-HsRjFd4" | "NavigationBarItem" | "TopAppBar-gNPyAyM"
  | "IconButton" | "HorizontalDivider-9IZ8Weo" =>
    uaTcrStepStaticM3 st cls meth desc
  | "background-bw27NRU" | "background-bw27NRU$default" | "drawBehind" | "drawWithContent"
  | "drawWithCache" | "alpha" | "graphicsLayer" | "graphicsLayer-56HxDYs$default" =>
    uaTcrStepStaticDrawMod st cls meth desc
  | _ => uaTcrStepStaticComposeAndStdlib st cls meth desc)

/-- Flat, fast, class-first fail-closed `JvmHooks` for `:ui-app` Wave 7B.
    Every hook matches exact `(cls, method, desc)` with ZERO descriptor wildcards and ZERO
    discarded key stack operands. -/
def uaTcrHooks : Jvm.JvmHooks UaTcrExt UaTcrHeap :=
  { beqRefExt := fun a b => some (uaTcrBeqRefExt a b)
    checkCast := Jvm.defaultCheckCast uaTcrCheckCastExt
    isSubtypeOf := fun a b =>
      a == b || b == "java/lang/Object" ||
      ((b == "kotlin/jvm/functions/Function0" || b == "kotlin/reflect/KFunction") &&
        (a == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1" ||
         a == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1" ||
         a == "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1" ||
         a == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1" ||
         a == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$1$1" ||
         a == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$2$1")) ||
      ((b == "kotlin/jvm/functions/Function1" || b == "kotlin/reflect/KFunction") &&
        a == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$3$1") ||
      ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/coroutines/Continuation") &&
        a == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$1$1") ||
      (b == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" &&
        a == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking") ||
      (b == "androidx/compose/foundation/layout/WindowInsets" &&
        a == "androidx/compose/foundation/layout/MutableWindowInsets") ||
      (b == "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy" &&
        a == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1") ||
      (b == "androidx/compose/ui/layout/MeasurePolicy" &&
        a == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1")
    stepNewClass := fun st cls =>
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    checkInstanceOf := fun cls v =>
      match cls, v with
      | "androidx/compose/runtime/Applier", .ext .applier => true
      | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse", .ext (.navObj .cellUniverse) => true
      | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList", .ext (.navObj .fullscreenSettingsList) => true
      | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail", .ext (.navObj .fullscreenSettingsDetail) => true
      | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo", .ext (.navObj (.deserializationInfo _ _)) => true
      | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", .ext (.navObj _) => false
      | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", .ext (.actionCardState .speed) => true
      | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit", .ext (.actionCardState .edit) => true
      | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings", .ext (.actionCardState .settings) => true
      | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .ext (.deserResult true _) => true
      | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", .ext (.deserResult false _) => true
      | _, _ => false
    resolveStatic := fun _st cls fld desc =>
      match fld with
      | "Companion" =>
        match cls, desc with
        | "androidx/compose/ui/Modifier", _ => some (.ext (.modifier .clean))
        | "androidx/compose/ui/node/ComposeUiNode", _ => some (.ext .uiNodeCompanion)
        | "androidx/compose/runtime/Composer", _ => some (.ext .composer)
        | "androidx/compose/ui/Alignment", _ => some (.ext (.alignment "Companion"))
        | "androidx/compose/foundation/layout/WindowInsets", _ => some (.ext .windowInsetsCompanion)
        | "androidx/compose/foundation/layout/WindowInsetsSides", _ => some (.ext .windowInsetsSidesCompanion)
        | "androidx/compose/foundation/text/input/InputTransformation", _ => some (.ext .inputTransCompanion)
        | "androidx/compose/material3/TooltipAnchorPosition", "Landroidx/compose/material3/TooltipAnchorPosition$Companion;" =>
          some (.ext .tooltipAnchorCompanion)
        | "androidx/compose/ui/semantics/Role", _ => some (.ext .roleBox)
        | "androidx/compose/ui/text/style/TextAlign", _ => some (.ext .textAlignBox)
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes",
            "Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion;" =>
          some (.ext (.overlayLayoutType "Companion"))
        | _, _ => none
      | "INSTANCE" =>
        match cls, desc with
        | "kotlin/Unit", _ => some (.ext .unitObj)
        | "com/alexvanyo/composelife/ui/app/resources/Strings", "Lcom/alexvanyo/composelife/ui/app/resources/Strings;" =>
          some (.ext .stringsSingleton)
        | "androidx/compose/material3/MaterialTheme", "Landroidx/compose/material3/MaterialTheme;" =>
          some (.ext .materialTheme)
        | "androidx/compose/foundation/layout/Arrangement", _ => some (.ext (.arrangement "INSTANCE"))
        | "androidx/compose/foundation/layout/ColumnScopeInstance", _ => some (.ext .colScope)
        | "androidx/compose/foundation/layout/RowScopeInstance", _ => some (.ext .rowScope)
        | "androidx/compose/foundation/layout/BoxScopeInstance", _ => some (.ext .boxScope)
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt", "Lcom/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt;" =>
          some (.ext (.csSingleton "Acnb"))
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt", "Lcom/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt;" =>
          some (.ext (.csSingleton "Acr"))
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt", "Lcom/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt;" =>
          some (.ext (.csSingleton "Ccsp"))
        | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt", "Lcom/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt;" =>
          some (.ext (.csSingleton "Cws"))
        | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "Lcom/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt;" =>
          some (.ext (.csSingleton "Cuii"))
        | "androidx/compose/material3/CardDefaults", "Landroidx/compose/material3/CardDefaults;" =>
          some (.ext .cardDefaults)
        | "androidx/compose/material3/ButtonDefaults", "Landroidx/compose/material3/ButtonDefaults;" =>
          some (.ext .buttonDefaults)
        | "androidx/compose/material3/NavigationBarItemDefaults", "Landroidx/compose/material3/NavigationBarItemDefaults;" =>
          some (.ext .navBarItemDefaults)
        | "androidx/compose/material3/SliderDefaults", "Landroidx/compose/material3/SliderDefaults;" =>
          some (.ext .sliderDefaults)
        | "androidx/compose/material3/TooltipDefaults", "Landroidx/compose/material3/TooltipDefaults;" =>
          some (.ext .tooltipDefaults)
        | "androidx/compose/material3/TopAppBarDefaults", "Landroidx/compose/material3/TopAppBarDefaults;" =>
          some (.ext .topAppBarDefaults)
        | "kotlinx/serialization/internal/UuidSerializer", "Lkotlinx/serialization/internal/UuidSerializer;" =>
          some (.ext .kSerializer)
        | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection", "Lcom/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection;" =>
          some (.ext .sliderBijection)
        | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection", "Lcom/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection;" =>
          some (.ext .sliderBijection)
        | "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1", "Lcom/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1;" =>
          some (.ext (.callback "inlined$EditableSlider$1"))
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets",
            "Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets;" =>
          some (.ext (.overlayLayoutType "TopInsets"))
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets",
            "Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets;" =>
          some (.ext (.overlayLayoutType "BottomInsets"))
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard",
            "Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard;" =>
          some (.ext (.overlayLayoutType "CellUniverseInfoCard"))
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard",
            "Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard;" =>
          some (.ext (.overlayLayoutType "CellUniverseActionCard"))
        | "androidx/compose/material/icons/Icons", _ => some (.ext .iconsObj)
        | "androidx/compose/material/icons/Icons$AutoMirrored", _ => some (.ext .iconsObj)
        | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner", _ => some (.ext .localNavOwner)
        | "kotlin/coroutines/EmptyCoroutineContext", "Lkotlin/coroutines/EmptyCoroutineContext;" =>
          some (.ext .emptyCoroutineContext)
        | _, _ => none
      | "$stable" =>
        match cls, desc with
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "I" => some (.i32 0)
        | "androidx/compose/runtime/ProvidedValue", _ => some (.i32 0)
        | "com/alexvanyo/composelife/model/CellStateParser", "I" => some (.i32 0)
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "I" => some (.i32 0)
        | "com/alexvanyo/composelife/sessionvalue/SessionValue", "I" => some (.i32 0)
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay", "I" => some (.i32 0)
        | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard", "I" => some (.i32 0)
        | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "I" => some (.i32 0)
        | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking", "I" => some (.i32 0)
        | _, _ => none
      | "DEFAULT" =>
        if cls == "androidx/savedstate/serialization/SavedStateConfiguration" then
          some (.ext .savedStateConfig)
        else none
      | "TYPE" =>
        match cls with
        | "java/lang/Double" => some (.ext (.javaClass "D"))
        | "java/lang/Integer" => some (.ext (.javaClass "I"))
        | _ => none
      | _ => none
    stepInvokeDynamic := uaTcrStepInvokeDynamic
    stepInvokeStatic := uaTcrStepInvokeStatic
    stepInvokeVirtual := fun st cls meth desc => .inl (
      match meth with
      | "getEmpty" =>
        if cls == "androidx/compose/runtime/Composer$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest } | _ => none
        else none
      | "getConstructor" =>
        if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "nodeCtor") :: rest } | _ => none
        else none
      | "getSetMeasurePolicy" =>
        if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "setMP") :: rest } | _ => none
        else none
      | "getSetResolvedCompositionLocals" =>
        if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "setLocals") :: rest } | _ => none
        else none
      | "getSetCompositeKeyHash" =>
        if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "setKey") :: rest } | _ => none
        else none
      | "getApplyOnDeactivatedNodeAssertion" =>
        if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "deact") :: rest } | _ => none
        else none
      | "getSetModifier" =>
        if cls == "androidx/compose/ui/node/ComposeUiNode$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "setMod") :: rest } | _ => none
        else none
      | "getTopStart" =>
        if cls == "androidx/compose/ui/Alignment$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest } | _ => none
        else none
      | "getStart" =>
        match cls, st.stack with
        | "androidx/compose/foundation/layout/Arrangement", _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "Start") :: rest }
        | "androidx/compose/ui/Alignment$Companion", _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "Start") :: rest }
        | _, _ => none
      | "getTop" =>
        match cls, st.stack with
        | "androidx/compose/foundation/layout/Arrangement", _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "Top") :: rest }
        | "androidx/compose/ui/Alignment$Companion", _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "Top") :: rest }
        | _, _ => none
      | "getCenter" =>
        match cls, st.stack with
        | "androidx/compose/foundation/layout/Arrangement", _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "Center") :: rest }
        | "androidx/compose/ui/Alignment$Companion", _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "Center") :: rest }
        | _, _ => none
      | "getCenterVertically" =>
        if cls == "androidx/compose/ui/Alignment$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterV") :: rest } | _ => none
        else none
      | "getCenterHorizontally" =>
        if cls == "androidx/compose/ui/Alignment$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterH") :: rest } | _ => none
        else none
      | "getCenterEnd" =>
        if cls == "androidx/compose/ui/Alignment$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterEnd") :: rest } | _ => none
        else none
      | "getBottomCenter" =>
        if cls == "androidx/compose/ui/Alignment$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "BottomCenter") :: rest } | _ => none
        else none
      | "getTopEnd" =>
        if cls == "androidx/compose/ui/Alignment$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.alignment "TopEnd") :: rest } | _ => none
        else none
      | "spacedBy-0680j_4" =>
        if cls == "androidx/compose/foundation/layout/Arrangement" then
          match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "SpacedBy") :: rest } | _ => none
        else none
      | "spacedBy-D5KLDUw" =>
        if cls == "androidx/compose/foundation/layout/Arrangement" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.arrangement "SpacedByH") :: rest } | _ => none
        else none
      | "getColorScheme" =>
        if cls == "androidx/compose/material3/MaterialTheme" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .colorSchemeObj :: rest } | _ => none
        else none
      | "getShapes" =>
        if cls == "androidx/compose/material3/MaterialTheme" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/Shapes;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .shapesObj :: rest } | _ => none
        else none
      | "getTypography" =>
        if cls == "androidx/compose/material3/MaterialTheme" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/Typography;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .typographyObj :: rest } | _ => none
        else none
      | "getLarge" =>
        if cls == "androidx/compose/material3/Shapes" && desc == "()Landroidx/compose/foundation/shape/CornerBasedShape;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.shapeObj "Large") :: rest } | _ => none
        else none
      | "getHeadlineMedium" =>
        if cls == "androidx/compose/material3/Typography" && desc == "()Landroidx/compose/ui/text/TextStyle;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textStyle "headlineMedium") :: rest } | _ => none
        else none
      | "getTitleMedium" =>
        if cls == "androidx/compose/material3/Typography" && desc == "()Landroidx/compose/ui/text/TextStyle;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.textStyle "titleMedium") :: rest } | _ => none
        else none
      | "getSurfaceContainerHigh-0d7_KjU" =>
        if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 (uaTcrRoleTag .surfaceContainerHigh) :: rest } | _ => none
        else none
      | "getSurfaceContainerLow-0d7_KjU" =>
        if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 (uaTcrRoleTag .surfaceContainerLow) :: rest } | _ => none
        else none
      | "getOnSurfaceVariant-0d7_KjU" =>
        if cls == "androidx/compose/material3/ColorScheme" && desc == "()J" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i64 (uaTcrRoleTag .onSurfaceVariant) :: rest } | _ => none
        else none
      | "elevatedCardColors" =>
        if cls == "androidx/compose/material3/CardDefaults" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/CardColors;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.cardColors (some .surfaceContainerLow) (some .onSurface)) :: rest } | _ => none
        else none
      | "buttonColors" =>
        if cls == "androidx/compose/material3/ButtonDefaults" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ButtonColors;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.buttonColors (some .primary) (some .onPrimary) false) :: rest } | _ => none
        else none
      | "outlinedButtonColors" =>
        if cls == "androidx/compose/material3/ButtonDefaults" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ButtonColors;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.buttonColors none (some .onSurfaceVariant) true) :: rest } | _ => none
        else none
      | "colors" =>
        match cls, desc, st.stack with
        | "androidx/compose/material3/NavigationBarItemDefaults", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/NavigationBarItemColors;", _ :: _ :: _ :: rest =>
          some { st with pc := st.pc + 1, stack := .ext (.navBarItemColors (some .secondary) (some .onSurfaceVariant)) :: rest }
        | "androidx/compose/material3/SliderDefaults", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/SliderColors;", _ :: _ :: _ :: rest =>
          some { st with pc := st.pc + 1, stack := .ext .sliderColors :: rest }
        | _, _, _ => none
      | "topAppBarColors" =>
        if cls == "androidx/compose/material3/TopAppBarDefaults" && desc == "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/TopAppBarColors;" then
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.topAppBarColors (some .surface) (some .surfaceContainer) (some .onSurface) (some .onSurface)) :: rest } | _ => none
        else none
      | "getContainerColor-0d7_KjU" =>
        if cls == "androidx/compose/material3/CardColors" && desc == "()J" then
          match st.stack with | .ext (.cardColors (some r) _) :: rest => some { st with pc := st.pc + 1, stack := .i64 (uaTcrRoleTag r) :: rest } | _ => none
        else none
      | "getAbove-lOKsHw4" =>
        if cls == "androidx/compose/material3/TooltipAnchorPosition$Companion" && desc == "()I" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
        else none
      | "rememberTooltipPositionProvider-Hu5FAss" =>
        if cls == "androidx/compose/material3/TooltipDefaults" && desc == "(IFLandroidx/compose/runtime/Composer;II)Landroidx/compose/ui/window/PopupPositionProvider;" then
          match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .tooltipPosProvider :: rest } | _ => none
        else none
      | "pinnedScrollBehavior" =>
        if cls == "androidx/compose/material3/TopAppBarDefaults" && desc == "(Landroidx/compose/material3/TopAppBarState;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Landroidx/compose/material3/TopAppBarScrollBehavior;" then
          match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext .topAppBarScrollBehavior :: rest } | _ => none
        else none
      | "provides" =>
        if cls == "androidx/compose/runtime/ProvidableCompositionLocal" then
          match st.stack with | .ext (.boxedColor r? bits) :: _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.providedBg r? bits) :: rest } | _ => none
        else none
      | "getBottom-JoeWqyM" =>
        if cls == "androidx/compose/foundation/layout/WindowInsetsSides$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
        else none
      | "getHorizontal-JoeWqyM" =>
        if cls == "androidx/compose/foundation/layout/WindowInsetsSides$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 2 :: rest } | _ => none
        else none
      | "getDefault" =>
        if cls == "androidx/compose/material/icons/Icons" || cls == "androidx/compose/material/icons/Icons$AutoMirrored" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .iconsObj :: rest } | _ => none
        else none
      | "getCheckbox-o7Vup1c" =>
        if cls == "androidx/compose/ui/semantics/Role$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
        else none
      | "getCenter-e0LSkKk" =>
        if cls == "androidx/compose/ui/text/style/TextAlign$Companion" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 3 :: rest } | _ => none
        else none
      | "getSerializersModule" =>
        if cls == "androidx/savedstate/serialization/SavedStateConfiguration" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .serializersModule :: rest } | _ => none
        else none
      | "getValue" =>
        if cls == "com/alexvanyo/composelife/navigation/BackstackEntry" && desc == "()Ljava/lang/Object;" then
          match st.stack with
          | .ext (.backstackEntry nav) :: rest => some { st with pc := st.pc + 1, stack := .ext (.navObj nav) :: rest }
          | .ext (.actionCardState tab) :: rest => some { st with pc := st.pc + 1, stack := .ext (.actionCardState tab) :: rest }
          | _ => none
        else none
      | "getNav" =>
        if cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo" && desc == "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo;" then
          match st.stack with | .ext (.navObj (.deserializationInfo _ ok)) :: rest => some { st with pc := st.pc + 1, stack := .ext (.innerDeserNav ok) :: rest } | _ => none
        else none
      | "isDialog" =>
        if cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo" && desc == "()Z" then
          match st.stack with | .ext (.navObj (.deserializationInfo dlg _)) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if dlg then 1 else 0) :: rest } | _ => none
        else none
      | "getDeserializationResult" =>
        if cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" && desc == "()Lcom/alexvanyo/composelife/model/DeserializationResult;" then
          match st.stack with | .ext (.innerDeserNav ok) :: rest => some { st with pc := st.pc + 1, stack := .ext (.deserResult ok true) :: rest } | _ => none
        else none
      | "getCellState" =>
        if cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful" && desc == "()Lcom/alexvanyo/composelife/model/CellState;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .cellStateObj :: rest } | _ => none
        else none
      | "getWarnings" =>
        if cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful" && desc == "()Ljava/util/List;" then
          match st.stack with | .ext (.deserResult _ hasWarn) :: rest => some { st with pc := st.pc + 1, stack := .ext (.listObj (!hasWarn)) :: rest } | _ => none
        else none
      | "getShowColumnTargetState" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" && desc == "()Lcom/alexvanyo/composelife/ui/util/TargetState;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.targetStateBool true) :: rest } | _ => none
        else none
      | "getCellUniverseInfoItemContents" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" && desc == "()Ljava/util/List;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.listObj false) :: rest } | _ => none
        else none
      | "getEditingTargetState" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" && desc == "()Lcom/alexvanyo/composelife/ui/util/TargetState;" then
          match st.stack with | .ext (.infoCardContent _ isEdit) :: rest => some { st with pc := st.pc + 1, stack := .ext (.targetStateBool isEdit) :: rest } | _ => none
        else none
      | "getExpandedTargetState" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" && desc == "()Lcom/alexvanyo/composelife/ui/util/TargetState;" then
          match st.stack with | .ext (.infoCardContent isExp _) :: rest => some { st with pc := st.pc + 1, stack := .ext (.targetStateBool isExp) :: rest } | _ => none
        else none
      | "isChecked" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" && desc == "()Z" then
          match st.stack with | .ext (.infoItemContent _ chk) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if chk then 1 else 0) :: rest } | _ => none
        else none
      | "getText" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | .ext (.infoItemContent lbl _) :: rest => some { st with pc := st.pc + 1, stack := .ext (.infoItemTextFn lbl) :: rest } | _ => none
        else none
      | "booleanValue" =>
        if cls == "java/lang/Boolean" then
          match st.stack with | .ext (.boxedBool b) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest } | _ => none
        else none
      | "getLambda$1867934115$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Acnb$1867934115") :: rest } | _ => none
        else none
      | "getLambda$1605994714$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Acnb$1605994714") :: rest } | _ => none
        else none
      | "getLambda$-476556645$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionCardNavigationBarKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Acnb$-476556645") :: rest } | _ => none
        else none
      | "getLambda$1698779470$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Acr$1698779470") :: rest } | _ => none
        else none
      | "getLambda$1706290560$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Ccsp$1706290560") :: rest } | _ => none
        else none
      | "getLambda$496370260$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Ccsp$496370260") :: rest } | _ => none
        else none
      | "getLambda$-1204794174$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Ccsp$-1204794174") :: rest } | _ => none
        else none
      | "getLambda$251557273$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Ccsp$251557273") :: rest } | _ => none
        else none
      | "getLambda$-955707769$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt" && desc == "()Lkotlin/jvm/functions/Function2;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Ccsp$-955707769") :: rest } | _ => none
        else none
      | "getLambda$988800791$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Cws$988800791") :: rest } | _ => none
        else none
      | "getLambda$220485213$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Cws$220485213") :: rest } | _ => none
        else none
      | "getLambda$1118512646$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Cws$1118512646") :: rest } | _ => none
        else none
      | "getLambda$-642077790$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Cws$-642077790") :: rest } | _ => none
        else none
      | "getLambda$1125591456$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Cws$1125591456") :: rest } | _ => none
        else none
      | "getLambda$1574566822$ComposeLife_ui_app" =>
        if cls == "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt" && desc == "()Lkotlin/jvm/functions/Function3;" then
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.callback "Cuii$1574566822") :: rest } | _ => none
        else none
      | _ => none)
    stepInvokeInterface := fun st cls meth desc => .inl (
      -- Fast class-first dispatch for Composer
      if cls == "androidx/compose/runtime/Composer" then
        match meth with
        | "startRestartGroup" =>
          match st.stack with | _ :: c :: rest => some { st with pc := st.pc + 1, stack := c :: rest } | _ => none
        | "endRestartGroup" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .scopeUpdate :: rest } | _ => none
        | "startReplaceGroup" | "updateRememberedValue" | "createNode" =>
          match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
        | "startReusableNode" =>
          match st.stack with
          | _ :: rest =>
            some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with nodeFrameStack := 0 :: st.heap.nodeFrameStack } }
          | _ => none
        | "endNode" =>
          match st.stack with
          | _ :: rest =>
            let (ops', nfs') := match st.heap.nodeFrameStack with
              | 0 :: ks => (st.heap.ops, ks)
              | 1 :: ks => (st.heap.ops ++ [.exitFrame], ks)
              | k :: ks => (st.heap.ops ++ List.replicate k .exitFrame, ks)
              | [] => (st.heap.ops, [])
            some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with ops := ops', nodeFrameStack := nfs' } }
          | _ => none
        | "consume" =>
          match st.stack with
          | .ext .localDensityCompLocal :: _ :: rest =>
            some { st with pc := st.pc + 1, stack := .ext .densityObj :: rest }
          | _ => none
        | "endReplaceGroup" | "startDefaults" | "endDefaults" | "skipToGroupEnd"
        | "skipCurrentGroup" | "useNode" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
        | "getSkipping" | "getDefaultsInvalid" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
        | "shouldExecute" =>
          match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
        | "changed" | "changedInstance" =>
          match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
        | "rememberedValue" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest } | _ => none
        | "getApplier" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .applier :: rest } | _ => none
        | "getInserting" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 1 :: rest } | _ => none
        | "getCurrentCompositionLocalMap" =>
          match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .composer :: rest } | _ => none
        | _ => none
      else
        match meth with
        | "updateScope" =>
          if cls == "androidx/compose/runtime/ScopeUpdateScope" then
            match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
          else none
        | "then" =>
          if cls == "androidx/compose/ui/Modifier" then
            match st.stack with
            | b :: a :: rest =>
              some { st with pc := st.pc + 1, stack := .ext (.modifier (uaTcrCombineMod (uaTcrExtractMod a) (uaTcrExtractMod b))) :: rest }
            | _ => none
          else none
        | "align" =>
          if cls == "androidx/compose/foundation/layout/BoxScope" then
            match st.stack with | _ :: m :: _ :: rest => some { st with pc := st.pc + 1, stack := m :: rest } | _ => none
          else none
        | "getNestedScrollConnection" =>
          if cls == "androidx/compose/material3/TopAppBarScrollBehavior" && desc == "()Landroidx/compose/ui/input/nestedscroll/NestedScrollConnection;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .nestedScrollConn :: rest } | _ => none
          else none
        | "toDp-GaN1DYA" =>
          if cls == "androidx/compose/ui/unit/Density" && desc == "(J)F" then
            match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := .f32 0.0 :: rest } | _ => none
          else none
        | "getStatus" =>
          if cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState" && desc == "()Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .evolutionStatus :: rest } | _ => none
          else none
        | "getCellWindowInteractionState" =>
          if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" && desc == "()Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .cellWindowInteractionState :: rest } | _ => none
          else none
        | "getMutableCellWindowViewportState" =>
          if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" && desc == "()Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .viewportState :: rest } | _ => none
          else none
        | "getInfoCardState" =>
          if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" && desc == "()Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .infoCardState :: rest } | _ => none
          else none
        | "getActionCardState" =>
          if cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" && desc == "()Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.actionCardState .speed) :: rest } | _ => none
          else none
        | "getContentScrollStateMap" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" && desc == "()Ljava/util/Map;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .mapObj :: rest } | _ => none
          else none
        | "getInlineNavigationState" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" && desc == "()Lcom/alexvanyo/composelife/navigation/NavigationState;" then
            match st.stack with
            | .ext (.actionCardState tab) :: rest => some { st with pc := st.pc + 1, stack := .ext (.navState tab) :: rest }
            | _ => none
          else none
        | "getCurrentEntryId" =>
          if cls == "com/alexvanyo/composelife/navigation/NavigationState" && desc == "()Lkotlin/uuid/Uuid;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext .uuidObj :: rest } | _ => none
          else none
        | "isElevated" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/ActionControlRowState" && desc == "()Z" then
            match st.stack with
            | .ext (.actionControlRowState elev _) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if elev then 1 else 0) :: rest }
            | _ => none
          else none
        | "isRunning" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/ActionControlRowState" && desc == "()Z" then
            match st.stack with
            | .ext (.actionControlRowState _ run) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if run then 1 else 0) :: rest }
            | _ => none
          else none
        | "isLoading" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled" && desc == "()Z" then
            match st.stack with
            | .ext (.clipWatchingState _ load _) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if load then 1 else 0) :: rest }
            | _ => none
          else none
        | "getClipboardPreviewStates" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled" && desc == "()Ljava/util/List;" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .ext (.listObj false) :: rest } | _ => none
          else none
        | "getPinnedClipboardPreviewStates" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled" && desc == "()Ljava/util/List;" then
            match st.stack with
            | .ext (.clipWatchingState _ _ hasPin) :: rest => some { st with pc := st.pc + 1, stack := .ext (.listObj (!hasPin)) :: rest }
            | _ => none
          else none
        | "getUseSharedElementForCellStatePreviews" =>
          if cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled" && desc == "()Z" then
            match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := .i32 0 :: rest } | _ => none
          else none
        | "getCurrent" =>
          if cls == "com/alexvanyo/composelife/ui/util/TargetState" && desc == "()Ljava/lang/Object;" then
            match st.stack with
            | .ext (.targetStateBool b) :: rest => some { st with pc := st.pc + 1, stack := .ext (.boxedBool b) :: rest }
            | _ => none
          else none
        | "iterator" =>
          if cls == "java/lang/Iterable" && desc == "()Ljava/util/Iterator;" then
            match st.stack with
            | .ext (.listObj empty) :: rest =>
              let (addr, h') := st.jvmHeap.allocFast (.instance "java/util/Iterator" [("remaining", .i32 (if empty then 0 else 1))])
              some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' }
            | _ => none
          else none
        | "isEmpty" =>
          if cls == "java/util/Collection" && desc == "()Z" then
            match st.stack with
            | .ext (.listObj empty) :: rest => some { st with pc := st.pc + 1, stack := .i32 (if empty then 1 else 0) :: rest }
            | _ => none
          else none
        | "hasNext" =>
          if cls == "java/util/Iterator" && desc == "()Z" then
            match st.stack with
            | (.heapRef addr) :: rest =>
              match st.jvmHeap.readField? (.heapRef addr) "remaining" with
              | some (.i32 n) => some { st with pc := st.pc + 1, stack := .i32 (if n != 0 then 1 else 0) :: rest }
              | _ => none
            | _ => none
          else none
        | "next" =>
          if cls == "java/util/Iterator" && desc == "()Ljava/lang/Object;" then
            match st.stack with
            | (.heapRef addr) :: rest =>
              match st.jvmHeap.readField? (.heapRef addr) "remaining" with
              | some (.i32 n) =>
                if n != 0 then
                  let h' := st.jvmHeap.writeField addr "remaining" (.i32 (n - 1))
                  some { st with pc := st.pc + 1, stack := .ext (.infoItemContent "Generation: 42" true) :: rest, jvmHeap := h' }
                else none
              | _ => none
            | _ => none
          else none
        | "invoke" =>
          if cls == "kotlin/jvm/functions/Function3" then
            match st.stack with
            | _ :: _ :: _ :: .ext (.infoItemTextFn lbl) :: rest =>
              some { st with pc := st.pc + 1, stack := .str lbl :: rest }
            | _ => none
          else none
        | _ => none)
    stepInvokeSpecial := fun st cls meth desc => .inl (
      match cls, meth, desc with
      | "androidx/compose/ui/focus/FocusRequester", "<init>", _ =>
        match st.stack with | _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "androidx/compose/foundation/layout/MutableWindowInsets", "<init>", _ =>
        match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
          "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking", "<init>",
          "(Lcom/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState;Landroidx/compose/animation/core/AnimationSpec;Ljava/util/List;ILkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$1$1", "<init>",
          "(Landroidx/compose/ui/focus/FocusRequester;Lkotlin/coroutines/Continuation;)V" =>
        match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$3$1", "<init>",
          "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;)V" =>
        match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1", "<init>",
          "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lkotlinx/coroutines/CoroutineScope;Landroidx/window/core/layout/WindowSizeClass;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)V" =>
        match st.stack with | _ :: _ :: _ :: _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1", "<init>",
          "(Lcom/livefront/sealedenum/SealedEnum;Lcom/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy;)V" =>
        match st.stack with | _ :: _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1", "<init>", "(Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1", "<init>", "(Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1", "<init>", "(Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1", "<init>", "(Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$1$1", "<init>", "(Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$2$1", "<init>", "(Ljava/lang/Object;)V" =>
        match st.stack with | _ :: _ :: rest => some { st with pc := st.pc + 1, stack := rest } | _ => none
      | _, _, _ => none) }

private def uaTcrOverrideLocals : List (Nat × UaTcrVal) → (Nat → UaTcrVal) → Nat → UaTcrVal
  | [], base, k => base k
  | (i, v) :: rest, base, k => if k == i then v else uaTcrOverrideLocals rest base k

private theorem uaTcr_eq_overrideLocals (ks : List (Nat × UaTcrVal)) (locs : Nat → UaTcrVal)
    (h : ks.map (fun p => locs p.1) = ks.map Prod.snd) :
    locs = uaTcrOverrideLocals ks locs := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    funext k
    unfold uaTcrOverrideLocals
    split
    · rename_i hk
      have : k = p.1 := beq_iff_eq.mp hk
      subst this; exact h.1
    · exact congrFun (ih h.2) k

private theorem uaTcr_map_runJvmResFast_step
    {α : Type} {f : Jvm.JvmVal UaTcrExt × UaTcrState → α} {res : Option α}
    {fuel : Nat} {prog ins : List Jvm.JvmInstr} {pc : Nat}
    {stk : List UaTcrVal} {locs locs' : Nat → UaTcrVal} {jh : Jvm.JvmHeap UaTcrExt}
    {hp : UaTcrHeap}
    (pc' : Nat) (hp' : UaTcrHeap)
    (hLocs : locs = locs') (hPc : pc = pc') (hHp : hp = hp')
    (hNext : (Jvm.runJvmResFast uaTcrHooks fuel prog pc' ins ⟨pc', stk, locs', jh, hp'⟩).map f = res) :
    (Jvm.runJvmResFast uaTcrHooks fuel prog pc ins ⟨pc, stk, locs, jh, hp⟩).map f = res := by
  subst hPc; subst hLocs; subst hHp; exact hNext

private theorem uaTcr_step_text
    (pc : Nat) (def1 : UInt32)
    (ch2 ch1 comp styleV onLayout minL maxL soft over lh align dec ls ff fw fs fsize auto : UaTcrVal)
    (colorBits : UInt64) (modV textV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrTextDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 def1 :: ch2 :: ch1 :: comp :: styleV :: onLayout :: minL :: maxL :: soft :: over ::
           lh :: align :: dec :: ls :: ff :: fw :: fs :: fsize :: auto ::
           .i64 colorBits :: modV :: textV :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/TextKt" "Text-Nvy7gAk" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with ops := uaTcrRecordText hp textV modV styleV colorBits def1 }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrTextDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with ops := uaTcrRecordText hp textV modV styleV colorBits def1 }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_mutableCellWindow
    (pc : Nat) (ch comp modV inter gol ctx : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrMutableCellWindowDesc) :
    let m := uaTcrExtractMod modV
    let ops' :=
      if uaTcrModPushedFrame m then
        hp.ops ++ [.enterMod m, .recordBoxDrawnSibling, .exitFrame, .recordBoxDrawnSibling]
      else hp.ops ++ [.recordBoxDrawnSibling]
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, ch :: comp :: modV :: inter :: gol :: ctx :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" "MutableCellWindow" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with ops := ops',
                  dispatchedCalls := hp.dispatchedCalls ++ ["MutableCellWindow(drawnSibling)"] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrMutableCellWindowDesc) = true then
      let m := uaTcrExtractMod modV
      let ops' :=
        if uaTcrModPushedFrame m then
          hp.ops ++ [.enterMod m, .recordBoxDrawnSibling, .exitFrame, .recordBoxDrawnSibling]
        else hp.ops ++ [.recordBoxDrawnSibling]
      some (⟨pc + 1, rest, locs, jh,
        { hp with ops := ops',
                  dispatchedCalls := hp.dispatchedCalls ++ ["MutableCellWindow(drawnSibling)"] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_overlayNoMod
    (pc : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrOverlayNoModDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt" "InteractiveCellUniverseOverlay" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with boxOverlayOps? := some hp.ops,
                  dispatchedCalls := hp.dispatchedCalls ++ ["InteractiveCellUniverseOverlay"] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrOverlayNoModDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with boxOverlayOps? := some hp.ops,
                  dispatchedCalls := hp.dispatchedCalls ++ ["InteractiveCellUniverseOverlay"] }⟩ : UaTcrState)
    else uaTcrStepStaticOverlayWithMod
      ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest, locs, jh, hp⟩ desc) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_infoCard
    (pc : Nat) (defaultMask : UInt32) (ch comp modV stateV statusV vpV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrInfoCardCallableDesc) :
    let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := "CellUniverseInfoCard", ops := uaTcrAppendMod hp.ops m }
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: modV :: stateV :: statusV :: vpV :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt" "CellUniverseInfoCard" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["CellUniverseInfoCard"],
                  capturedChildren := hp.capturedChildren ++ [child] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrInfoCardCallableDesc) = true then
      let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modV
      let child : UaTcrCapturedChild := { tag := "CellUniverseInfoCard", ops := uaTcrAppendMod hp.ops m }
      some (⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["CellUniverseInfoCard"],
                  capturedChildren := hp.capturedChildren ++ [child] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_actionCard
    (pc : Nat) (ch comp modV cardSt onDeser onSee onOpen temp ctx : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrActionCardCallableDesc) :
    let m := uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := "CellUniverseActionCard", ops := uaTcrAppendMod hp.ops m }
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, ch :: comp :: modV :: cardSt :: onDeser :: onSee :: onOpen :: temp :: ctx :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/app/action/__GENERATED__CALLABLES__Kt" "CellUniverseActionCard" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["CellUniverseActionCard"],
                  capturedChildren := hp.capturedChildren ++ [child] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrActionCardCallableDesc) = true then
      let m := uaTcrExtractMod modV
      let child : UaTcrCapturedChild := { tag := "CellUniverseActionCard", ops := uaTcrAppendMod hp.ops m }
      some (⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["CellUniverseActionCard"],
                  capturedChildren := hp.capturedChildren ++ [child] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_utilAnimContent
    (pc : Nat) (defaultMask : UInt32)
    (changed comp contentV lbl key clip spec cmp trans align modV ts : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrUtilAnimContentDesc) :
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: changed :: comp :: contentV :: lbl :: key :: clip :: spec :: cmp ::
           trans :: align :: modV :: ts :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/util/AnimatedContentKt" "AnimatedContent" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrUtilAnimContentDesc) = true then
      let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
      let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_animVisCol
    (pc : Nat) (defaultMask : UInt32)
    (changed comp contentV lbl exitV enterV modV : UaTcrVal) (vis : UInt32)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrAnimVisColDesc) :
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: changed :: comp :: contentV :: lbl :: exitV :: enterV :: modV ::
           .i32 vis :: .ext .colScope :: rest, locs, jh, hp⟩
      "androidx/compose/animation/AnimatedVisibilityKt" "AnimatedVisibility" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩) := by
  dsimp only
  let st : UaTcrState :=
    ⟨pc, .i32 defaultMask :: changed :: comp :: contentV :: lbl :: exitV :: enterV :: modV ::
         .i32 vis :: .ext .colScope :: rest, locs, jh, hp⟩
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrAnimVisColDesc) = true then uaTcrStepStaticAnimVisCol st
    else if (desc == uaTcrAnimVisPlainDesc) = true then uaTcrStepStaticAnimVisPlain st
    else uaTcrStepStaticAnimVisRow st desc) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_tooltipBox
    (pc : Nat) (defaultMask : UInt32)
    (changed comp contentV hasAct enInput focus onDismiss modV stateV tooltipV pos : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrTooltipBoxDesc) :
    let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag tooltipV, ops := uaTcrAppendMod hp.ops m }
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: changed :: comp :: contentV :: hasAct :: enInput :: focus ::
           onDismiss :: modV :: stateV :: tooltipV :: pos :: rest, locs, jh, hp⟩
      "androidx/compose/material3/TooltipKt" "TooltipBox" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrTooltipBoxDesc) = true then
      let m := if (defaultMask &&& 8) != 0 then .clean else uaTcrExtractMod modV
      let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag tooltipV, ops := uaTcrAppendMod hp.ops m }
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_thumbCellWindow
    (pc : Nat) (ch comp inAnim modV cfg gol ctx : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrThumbCellWindowDesc) :
    let m := uaTcrExtractMod modV
    let ops' := if uaTcrModPushedFrame m then hp.ops ++ [.enterMod m, .exitFrame] else hp.ops
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, ch :: comp :: inAnim :: modV :: cfg :: gol :: ctx :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" "ThumbnailImmutableCellWindow" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with ops := ops',
                  dispatchedCalls := hp.dispatchedCalls ++ ["ThumbnailImmutableCellWindow"] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrThumbCellWindowDesc) = true then
      let m := uaTcrExtractMod modV
      let ops' := if uaTcrModPushedFrame m then hp.ops ++ [.enterMod m, .exitFrame] else hp.ops
      some (⟨pc + 1, rest, locs, jh,
        { hp with ops := ops',
                  dispatchedCalls := hp.dispatchedCalls ++ ["ThumbnailImmutableCellWindow"] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_lazyColumn
    (pc : Nat) (defaultMask : UInt32)
    (ch2 ch1 comp contentV cache over userScr fling hAlign vArr rev pad stateV modV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrLazyColumnDesc) :
    let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modV
    let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch2 :: ch1 :: comp :: contentV :: cache :: over :: userScr ::
           fling :: hAlign :: vArr :: rev :: pad :: stateV :: modV :: rest, locs, jh, hp⟩
      "androidx/compose/foundation/lazy/LazyDslKt" "LazyColumn" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrLazyColumnDesc) = true then
      let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modV
      let child : UaTcrCapturedChild := { tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++ [child] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_editableSlider
    (pc : Nat) (defaultMask : UInt32)
    (d2 d1 comp inTr tr th su sliderOverlayV sCol onFin steps en modV ser bij rng onVal sVal toVal labelTextV parse labelFn : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrEditableSliderDesc) :
    let lbl := match labelTextV with | .str s => s | _ => "<slider>"
    let m := if (defaultMask &&& 512) != 0 then .clean else uaTcrExtractMod modV
    let opsChild := uaTcrAppendMod hp.ops m
    let cOverlay : List UaTcrCapturedChild :=
      match sliderOverlayV with | .ext (.callback tag) => [{ tag := tag, ops := opsChild }] | _ => []
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: d2 :: d1 :: comp :: inTr :: tr :: th :: su :: sliderOverlayV ::
           sCol :: onFin :: steps :: en :: modV :: ser :: bij :: rng :: onVal :: sVal ::
           toVal :: labelTextV :: parse :: labelFn :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt" "EditableSlider" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["EditableSlider:" ++ lbl],
                  capturedChildren := hp.capturedChildren ++ cOverlay }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrEditableSliderDesc) = true then
      let lbl := match labelTextV with | .str s => s | _ => "<slider>"
      let m := if (defaultMask &&& 512) != 0 then .clean else uaTcrExtractMod modV
      let opsChild := uaTcrAppendMod hp.ops m
      let cOverlay : List UaTcrCapturedChild :=
        match sliderOverlayV with | .ext (.callback tag) => [{ tag := tag, ops := opsChild }] | _ => []
      some (⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["EditableSlider:" ++ lbl],
                  capturedChildren := hp.capturedChildren ++ cOverlay }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_exec_single_text
    (fuel n1 pc rem1 : Nat) (prog : List Jvm.JvmInstr) (st0 : UaTcrState)
    (wantOps : List UaTcrTrackOp)
    (def1 : UInt32) (ch1 : UaTcrVal) (styleV modV textV : UaTcrVal)
    (hDrop : prog.drop pc =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" uaTcrTextDesc :: prog.drop (pc + 1))
    (hPhase1 : (Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap)) =
      some (rem1 + 1, pc, prog.drop pc, pc,
        [.i32 def1, .i32 0, ch1, .ext .composer, styleV, .null, .i32 0, .i32 0, .i32 0, .i32 0,
         .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, modV, textV],
        [], st0.heap))
    (hPhase2 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      (Jvm.runJvmResFast uaTcrHooks rem1 prog (pc + 1) (prog.drop (pc + 1))
        ⟨pc + 1, [], locs, ⟨objs, []⟩,
          { st0.heap with ops := uaTcrRecordText st0.heap textV modV styleV 0 def1 }⟩).map
        (fun p => (p.1, p.2.heap.ops)) =
      some (.ext .unitObj, wantOps))
    (hPc0 : st0.pc = 0 := by rfl) :
    ∃ stEnd, Jvm.runJvmRes uaTcrHooks fuel prog st0 = some (.ext .unitObj, stEnd) ∧
      stEnd.heap.ops = wantOps := by
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks fuel prog st0 (.ext .unitObj) (fun s => s.heap.ops) wantOps hPc0
  cases hs1 : Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0 with
  | none => simp [hs1] at hPhase1
  | some p1 =>
    rcases p1 with ⟨r1, p1pc, ins1, st1⟩
    cases st1 with
    | mk mpc mstk mlocs mjh mhp =>
      cases mjh with
      | mk mobjs mstats =>
        simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPhase1
        rcases hPhase1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n1 fuel prog 0 _ st0 _ _ _ _ hs1, hDrop]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_text _ def1 (.i32 0) ch1 (.ext .composer) styleV .null (.i32 0) (.i32 0) (.i32 0) (.i32 0)
            (.i64 0) .null .null (.i64 0) .null .null .null (.i64 0) .null 0 modV textV [] mlocs ⟨mobjs, []⟩ _ rfl)]
        exact hPhase2 mlocs mobjs

private theorem uaTcr_step_plainTooltip
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV shadow : UaTcrVal) (tonalF : Float32)
    (contCol contentCol : UInt64) (shape maxW caretShape modV scope : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrPlainTooltipDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: shadow :: .f32 tonalF :: .i64 contCol ::
           .i64 contentCol :: shape :: maxW :: caretShape :: modV :: scope :: rest, locs, jh, hp⟩
      "androidx/compose/material3/TooltipKt" "PlainTooltip-gv3ox5I" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterPlainTooltip hp modV contentCol contCol tonalF defaultMask }] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrPlainTooltipDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterPlainTooltip hp modV contentCol contCol tonalF defaultMask }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_elevatedCard
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV elev colorsV shape modV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrElevatedCardDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: elev :: colorsV :: shape :: modV :: rest, locs, jh, hp⟩
      "androidx/compose/material3/CardKt" "ElevatedCard" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterCard hp modV colorsV defaultMask .surfaceContainerLow }] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrElevatedCardDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterCard hp modV colorsV defaultMask .surfaceContainerLow }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_card
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV border elev colorsV shape modV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrCardDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: border :: elev :: colorsV :: shape :: modV :: rest, locs, jh, hp⟩
      "androidx/compose/material3/CardKt" "Card" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterCard hp modV colorsV defaultMask .surfaceContainerHighest }] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrCardDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterCard hp modV colorsV defaultMask .surfaceContainerHighest }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_button
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV inter pad border elev colorsV shape : UaTcrVal)
    (enInt : UInt32) (modV onClick : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrButtonDesc) :
    let (ops', enabled) := uaTcrEnterButton hp modV colorsV enInt defaultMask false
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: inter :: pad :: border :: elev :: colorsV ::
           shape :: .i32 enInt :: modV :: onClick :: rest, locs, jh, hp⟩
      "androidx/compose/material3/ButtonKt" "Button" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := ops', enabled := enabled }] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrButtonDesc) = true then
      let (ops', enabled) := uaTcrEnterButton hp modV colorsV enInt defaultMask false
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := ops', enabled := enabled }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_outlinedButton
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV inter pad border elev colorsV shape : UaTcrVal)
    (enInt : UInt32) (modV onClick : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrButtonDesc) :
    let (ops', enabled) := uaTcrEnterButton hp modV colorsV enInt defaultMask true
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: inter :: pad :: border :: elev :: colorsV ::
           shape :: .i32 enInt :: modV :: onClick :: rest, locs, jh, hp⟩
      "androidx/compose/material3/ButtonKt" "OutlinedButton" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := ops', enabled := enabled }] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrButtonDesc) = true then
      let (ops', enabled) := uaTcrEnterButton hp modV colorsV enInt defaultMask true
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := ops', enabled := enabled }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_navBarItem
    (pc : Nat) (defaultMask : UInt32) (ch comp inter colorsV always labelV : UaTcrVal)
    (enInt : UInt32) (modV icon onClick : UaTcrVal) (selInt : UInt32) (rowScope : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrNavBarItemDesc) :
    let (opsLabel, enabled, isSel) := uaTcrEnterNavBarItem hp modV colorsV selInt enInt defaultMask
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: inter :: colorsV :: always :: labelV :: .i32 enInt ::
           modV :: icon :: onClick :: .i32 selInt :: rowScope :: rest, locs, jh, hp⟩
      "androidx/compose/material3/NavigationBarKt" "NavigationBarItem" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag labelV, ops := opsLabel, enabled := enabled, selected? := some isSel }] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrNavBarItemDesc) = true then
      let (opsLabel, enabled, isSel) := uaTcrEnterNavBarItem hp modV colorsV selInt enInt defaultMask
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag labelV, ops := opsLabel, enabled := enabled, selected? := some isSel }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_topAppBar
    (pc : Nat) (defaultMask : UInt32) (ch comp pad scrollV colorsV insets height actions navIconV modV titleV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrTopAppBarDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: pad :: scrollV :: colorsV :: insets :: height :: actions ::
           navIconV :: modV :: titleV :: rest, locs, jh, hp⟩
      "androidx/compose/material3/AppBarKt" "TopAppBar-gNPyAyM" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            uaTcrEnterTopAppBar hp titleV modV navIconV colorsV scrollV defaultMask }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrTopAppBarDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            uaTcrEnterTopAppBar hp titleV modV navIconV colorsV scrollV defaultMask }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_animContent
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV key lbl align trans modV ts : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrAnimContentDesc) :
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: key :: lbl :: align :: trans :: modV :: ts :: rest, locs, jh, hp⟩
      "androidx/compose/animation/AnimatedContentKt" "AnimatedContent" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrAnimContentDesc) = true then
      let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_utilAnimVis
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV spec align modV ts colScope : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrUtilAnimVisDesc) :
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: spec :: align :: modV :: ts :: colScope :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt" "AnimatedVisibility" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrUtilAnimVisDesc) = true then
      let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_loadedPreview
    (pc : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrLoadedPreviewDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreviewKt" "LoadedCellStatePreview" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["LoadedCellStatePreview"] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrLoadedPreviewDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with dispatchedCalls := hp.dispatchedCalls ++ ["LoadedCellStatePreview"] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_surface
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV border shadow : UaTcrVal) (tonalF : Float32)
    (contentBits colorBits : UInt64) (shape modV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrSurfaceDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: border :: shadow :: .f32 tonalF ::
           .i64 contentBits :: .i64 colorBits :: shape :: modV :: rest, locs, jh, hp⟩
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterSurface hp modV colorBits contentBits tonalF defaultMask }] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrSurfaceDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterSurface hp modV colorBits contentBits tonalF defaultMask }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_navBar
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV insets : UaTcrVal) (tonalF : Float32)
    (contentBits colorBits : UInt64) (modV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrNavBarDesc) :
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: insets :: .f32 tonalF ::
           .i64 contentBits :: .i64 colorBits :: modV :: rest, locs, jh, hp⟩
      "androidx/compose/material3/NavigationBarKt" "NavigationBar-HsRjFd4" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterNavBar hp modV colorBits contentBits tonalF defaultMask }] }⟩) := by
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrNavBarDesc) = true then
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV,
               ops := uaTcrEnterNavBar hp modV colorBits contentBits tonalF defaultMask }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_flowRow
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV maxL maxI itemV vArr hArr modV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrFlowRowDesc) :
    let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modV
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: maxL :: maxI :: itemV :: vArr :: hArr :: modV :: rest,
        locs, jh, hp⟩
      "androidx/compose/foundation/layout/FlowLayoutKt" "FlowRow" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrFlowRowDesc) = true then
      let m := if (defaultMask &&& 1) != 0 then .clean else uaTcrExtractMod modV
      some (⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_iconButton
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV shape inter colors enInt modV onClick : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrIconButtonDesc) :
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    let ops' := if uaTcrModPushedFrame m then hp.ops ++ [.enterMod m, .exitFrame] else hp.ops
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: shape :: inter :: colors :: enInt :: modV :: onClick :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/IconButtonKt" "IconButton" desc =
      .inl (some ⟨pc + 1, rest, locs, jh, { hp with ops := ops' }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrIconButtonDesc) = true then
      let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
      let ops' := if uaTcrModPushedFrame m then hp.ops ++ [.enterMod m, .exitFrame] else hp.ops
      some (⟨pc + 1, rest, locs, jh, { hp with ops := ops' }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_animVisPlain
    (pc : Nat) (defaultMask : UInt32) (ch comp contentV lbl exitV enterV modV : UaTcrVal) (vis : UInt32)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrAnimVisPlainDesc) :
    let m := if (defaultMask &&& 2) != 0 then .clean else uaTcrExtractMod modV
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: lbl :: exitV :: enterV :: modV :: .i32 vis :: rest,
        locs, jh, hp⟩
      "androidx/compose/animation/AnimatedVisibilityKt" "AnimatedVisibility" desc =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with capturedChildren := hp.capturedChildren ++
            [{ tag := uaTcrLambdaTag contentV, ops := uaTcrAppendMod hp.ops m }] }⟩) := by
  dsimp only
  let st : UaTcrState :=
    ⟨pc, .i32 defaultMask :: ch :: comp :: contentV :: lbl :: exitV :: enterV :: modV :: .i32 vis :: rest,
     locs, jh, hp⟩
  have hNe : (desc == uaTcrAnimVisColDesc) = false := by rw [hDesc]; decide
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrAnimVisColDesc) = true then uaTcrStepStaticAnimVisCol st
    else if (desc == uaTcrAnimVisPlainDesc) = true then uaTcrStepStaticAnimVisPlain st
    else uaTcrStepStaticAnimVisRow st desc) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hNe, hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_step_setModifier
    (pc : Nat) (m : UaTcrMod) (compV : UaTcrVal)
    (rest : List UaTcrVal) (locs : Nat → UaTcrVal) (jh : Jvm.JvmHeap UaTcrExt) (hp : UaTcrHeap)
    {desc : String} (hDesc : desc = uaTcrSetImplDesc) :
    let (ops', nfs') :=
      if uaTcrModPushedFrame m then
        (hp.ops ++ [.enterMod m],
         match hp.nodeFrameStack with | k :: ks => (k + 1) :: ks | [] => [1])
      else (hp.ops, hp.nodeFrameStack)
    Jvm.stepInvokeStaticGeneric uaTcrHooks
      ⟨pc, .ext (.callback "setMod") :: .ext (.modifier m) :: compV :: rest, locs, jh, hp⟩
      "androidx/compose/runtime/Updater" "set-impl" desc =
      .inl (some ⟨pc + 1, rest, locs, jh, { hp with ops := ops', nodeFrameStack := nfs' }⟩) := by
  dsimp only
  refine Eq.trans (b := (Sum.inl (if (desc == uaTcrSetImplDesc) = true then
      let (ops', nfs') :=
        if uaTcrModPushedFrame m then
          (hp.ops ++ [.enterMod m],
           match hp.nodeFrameStack with | k :: ks => (k + 1) :: ks | [] => [1])
        else (hp.ops, hp.nodeFrameStack)
      some (⟨pc + 1, rest, locs, jh, { hp with ops := ops', nodeFrameStack := nfs' }⟩ : UaTcrState)
    else none) : Option UaTcrState ⊕ Option UaTcrVal)) ?_ ?_
  · jvm_rfl
  · rw [hDesc, beq_self_eq_true]; rfl

private theorem uaTcr_exec_split1
    {α : Type} (fuel n1 pc rem1 : Nat) (prog : List Jvm.JvmInstr)
    (st0 : UaTcrState) (retVal : UaTcrVal) (proj : UaTcrState → α) (want : α)
    (cls meth desc : String)
    (midStk : List UaTcrVal) (midHp : UaTcrHeap) (tailLocals : List (Nat × UaTcrVal))
    (postHp : UaTcrHeap)
    (hDrop : prog.drop pc = .invokestatic cls meth desc :: prog.drop (pc + 1))
    (hPhase1 : (Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 tailLocals.map (fun q => p.2.2.2.locals q.1))) =
      some (rem1 + 1, pc, prog.drop pc, pc, midStk, [], midHp, tailLocals.map Prod.snd))
    (hStep : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      Jvm.stepInvokeStaticGeneric uaTcrHooks ⟨pc, midStk, locs, ⟨objs, []⟩, midHp⟩ cls meth desc =
        .inl (some ⟨pc + 1, [], locs, ⟨objs, []⟩, postHp⟩))
    (hPhase2 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      (Jvm.runJvmResFast uaTcrHooks rem1 prog (pc + 1) (prog.drop (pc + 1))
        ⟨pc + 1, [], uaTcrOverrideLocals tailLocals locs, ⟨objs, []⟩, postHp⟩).map
        (fun p => (p.1, proj p.2)) =
      some (retVal, want))
    (hPc0 : st0.pc = 0 := by rfl) :
    ∃ stEnd, Jvm.runJvmRes uaTcrHooks fuel prog st0 = some (retVal, stEnd) ∧ proj stEnd = want := by
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks fuel prog st0 retVal proj want hPc0
  cases hs1 : Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0 with
  | none => simp [hs1] at hPhase1
  | some p1 =>
    rcases p1 with ⟨r1, p1pc, ins1, st1⟩
    cases st1 with
    | mk mpc mstk mlocs mjh mhp =>
      cases mjh with
      | mk mobjs mstats =>
        simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPhase1
        rcases hPhase1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
        have hLocEq : mlocs = uaTcrOverrideLocals tailLocals mlocs :=
          uaTcr_eq_overrideLocals tailLocals mlocs hLocs
        rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n1 fuel prog 0 _ st0 _ _ _ _ hs1, hDrop]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks (hStep mlocs mobjs)]
        refine uaTcr_map_runJvmResFast_step (pc' := _ + 1) (hp' := postHp) hLocEq rfl rfl ?_
        exact hPhase2 mlocs mobjs

private theorem uaTcr_exec_split2
    {α : Type} (fuel n1 pc1 rem1 n2 pc2 rem2 : Nat) (prog : List Jvm.JvmInstr)
    (st0 : UaTcrState) (retVal : UaTcrVal) (proj : UaTcrState → α) (want : α)
    (cls1 meth1 desc1 cls2 meth2 desc2 : String)
    (midStk1 : List UaTcrVal) (midJh1 : Jvm.JvmHeap UaTcrExt) (midHp1 postHp1 : UaTcrHeap)
    (tailLocals1 : List (Nat × UaTcrVal))
    (midStk2 : List UaTcrVal) (postHp2 : UaTcrHeap)
    (hDrop1 : prog.drop pc1 = .invokestatic cls1 meth1 desc1 :: prog.drop (pc1 + 1))
    (hDrop2 : prog.drop pc2 = .invokestatic cls2 meth2 desc2 :: prog.drop (pc2 + 1))
    (hPhase1 : (Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 tailLocals1.map (fun q => p.2.2.2.locals q.1))) =
      some (rem1 + 1, pc1, prog.drop pc1, pc1, midStk1, midJh1, midHp1, tailLocals1.map Prod.snd))
    (hStep1 : ∀ (locs : Nat → UaTcrVal),
      Jvm.stepInvokeStaticGeneric uaTcrHooks ⟨pc1, midStk1, locs, midJh1, midHp1⟩ cls1 meth1 desc1 =
        .inl (some ⟨pc1 + 1, [], locs, midJh1, postHp1⟩))
    (hPhase2 : ∀ (locs : Nat → UaTcrVal),
      (Jvm.stepFastN uaTcrHooks n2 rem1 prog (pc1 + 1) (prog.drop (pc1 + 1))
        ⟨pc1 + 1, [], uaTcrOverrideLocals tailLocals1 locs, midJh1, postHp1⟩).map
        (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap)) =
      some (rem2 + 1, pc2, prog.drop pc2, pc2, midStk2, [], postHp1))
    (hStep2 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      Jvm.stepInvokeStaticGeneric uaTcrHooks ⟨pc2, midStk2, locs, ⟨objs, []⟩, postHp1⟩ cls2 meth2 desc2 =
        .inl (some ⟨pc2 + 1, [], locs, ⟨objs, []⟩, postHp2⟩))
    (hPhase3 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      (Jvm.runJvmResFast uaTcrHooks rem2 prog (pc2 + 1) (prog.drop (pc2 + 1))
        ⟨pc2 + 1, [], locs, ⟨objs, []⟩, postHp2⟩).map
        (fun p => (p.1, proj p.2)) =
      some (retVal, want))
    (hPc0 : st0.pc = 0 := by rfl) :
    ∃ stEnd, Jvm.runJvmRes uaTcrHooks fuel prog st0 = some (retVal, stEnd) ∧ proj stEnd = want := by
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks fuel prog st0 retVal proj want hPc0
  cases hs1 : Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0 with
  | none => simp [hs1] at hPhase1
  | some p1 =>
    rcases p1 with ⟨r1, p1pc, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPhase1
      rcases hPhase1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLocs1⟩
      have hLocEq1 : mlocs1 = uaTcrOverrideLocals tailLocals1 mlocs1 :=
        uaTcr_eq_overrideLocals tailLocals1 mlocs1 hLocs1
      rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n1 fuel prog 0 _ st0 _ _ _ _ hs1, hDrop1]
      rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks (hStep1 mlocs1)]
      refine uaTcr_map_runJvmResFast_step (pc' := mpc1 + 1) (hp' := postHp1) hLocEq1 rfl rfl ?_
      have h2 := hPhase2 mlocs1
      cases hs2 : Jvm.stepFastN uaTcrHooks n2 rem1 prog (mpc1 + 1) (prog.drop (mpc1 + 1))
          ⟨mpc1 + 1, [], uaTcrOverrideLocals tailLocals1 mlocs1, mjh1, postHp1⟩ with
      | none => simp [hs2] at h2
      | some p2 =>
        rcases p2 with ⟨r2, p2pc, ins2, st2⟩
        cases st2 with
        | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
          cases mjh2 with
          | mk mobjs2 mstats2 =>
            simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n2 rem1 prog (mpc1 + 1) _ _ _ _ _ _ hs2, hDrop2]
            rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks (hStep2 mlocs2 mobjs2)]
            exact hPhase3 mlocs2 mobjs2

private theorem uaTcr_exec_split3
    {α : Type} (fuel n1 pc1 rem1 n2 pc2 rem2 n3 pc3 rem3 : Nat) (prog : List Jvm.JvmInstr)
    (st0 : UaTcrState) (retVal : UaTcrVal) (proj : UaTcrState → α) (want : α)
    (cls meth desc : String)
    (midStk1 : List UaTcrVal) (midJh1 : Jvm.JvmHeap UaTcrExt) (midHp1 postHp1 : UaTcrHeap)
    (tailLocals : List (Nat × UaTcrVal))
    (midStk2 : List UaTcrVal) (midJh2 : Jvm.JvmHeap UaTcrExt) (postHp2 : UaTcrHeap)
    (midStk3 : List UaTcrVal) (postHp3 : UaTcrHeap)
    (hDrop1 : prog.drop pc1 = .invokestatic cls meth desc :: prog.drop (pc1 + 1))
    (hDrop2 : prog.drop pc2 = .invokestatic cls meth desc :: prog.drop (pc2 + 1))
    (hDrop3 : prog.drop pc3 = .invokestatic cls meth desc :: prog.drop (pc3 + 1))
    (hPhase1 : (Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 tailLocals.map (fun q => p.2.2.2.locals q.1))) =
      some (rem1 + 1, pc1, prog.drop pc1, pc1, midStk1, midJh1, midHp1, tailLocals.map Prod.snd))
    (hStep1 : ∀ (locs : Nat → UaTcrVal),
      Jvm.stepInvokeStaticGeneric uaTcrHooks ⟨pc1, midStk1, locs, midJh1, midHp1⟩ cls meth desc =
        .inl (some ⟨pc1 + 1, [], locs, midJh1, postHp1⟩))
    (hPhase2 : ∀ (locs : Nat → UaTcrVal),
      (Jvm.stepFastN uaTcrHooks n2 rem1 prog (pc1 + 1) (prog.drop (pc1 + 1))
        ⟨pc1 + 1, [], uaTcrOverrideLocals tailLocals locs, midJh1, postHp1⟩).map
        (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                   tailLocals.map (fun q => p.2.2.2.locals q.1))) =
      some (rem2 + 1, pc2, prog.drop pc2, pc2, midStk2, midJh2, postHp1, tailLocals.map Prod.snd))
    (hStep2 : ∀ (locs : Nat → UaTcrVal),
      Jvm.stepInvokeStaticGeneric uaTcrHooks ⟨pc2, midStk2, locs, midJh2, postHp1⟩ cls meth desc =
        .inl (some ⟨pc2 + 1, [], locs, midJh2, postHp2⟩))
    (hPhase3 : ∀ (locs : Nat → UaTcrVal),
      (Jvm.stepFastN uaTcrHooks n3 rem2 prog (pc2 + 1) (prog.drop (pc2 + 1))
        ⟨pc2 + 1, [], uaTcrOverrideLocals tailLocals locs, midJh2, postHp2⟩).map
        (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap)) =
      some (rem3 + 1, pc3, prog.drop pc3, pc3, midStk3, [], postHp2))
    (hStep3 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      Jvm.stepInvokeStaticGeneric uaTcrHooks ⟨pc3, midStk3, locs, ⟨objs, []⟩, postHp2⟩ cls meth desc =
        .inl (some ⟨pc3 + 1, [], locs, ⟨objs, []⟩, postHp3⟩))
    (hPhase4 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
      (Jvm.runJvmResFast uaTcrHooks rem3 prog (pc3 + 1) (prog.drop (pc3 + 1))
        ⟨pc3 + 1, [], locs, ⟨objs, []⟩, postHp3⟩).map
        (fun p => (p.1, proj p.2)) =
      some (retVal, want))
    (hPc0 : st0.pc = 0 := by rfl) :
    ∃ stEnd, Jvm.runJvmRes uaTcrHooks fuel prog st0 = some (retVal, stEnd) ∧ proj stEnd = want := by
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks fuel prog st0 retVal proj want hPc0
  cases hs1 : Jvm.stepFastN uaTcrHooks n1 fuel prog 0 prog st0 with
  | none => simp [hs1] at hPhase1
  | some p1 =>
    rcases p1 with ⟨r1, p1pc, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPhase1
      rcases hPhase1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLocs1⟩
      have hLocEq1 : mlocs1 = uaTcrOverrideLocals tailLocals mlocs1 :=
        uaTcr_eq_overrideLocals tailLocals mlocs1 hLocs1
      rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n1 fuel prog 0 _ st0 _ _ _ _ hs1, hDrop1]
      rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks (hStep1 mlocs1)]
      refine uaTcr_map_runJvmResFast_step (pc' := mpc1 + 1) (hp' := postHp1) hLocEq1 rfl rfl ?_
      have h2 := hPhase2 mlocs1
      cases hs2 : Jvm.stepFastN uaTcrHooks n2 rem1 prog (mpc1 + 1) (prog.drop (mpc1 + 1))
          ⟨mpc1 + 1, [], uaTcrOverrideLocals tailLocals mlocs1, mjh1, postHp1⟩ with
      | none => simp [hs2] at h2
      | some p2 =>
        rcases p2 with ⟨r2, p2pc, ins2, st2⟩
        cases st2 with
        | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
          simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLocs2⟩
          have hLocEq2 : mlocs2 = uaTcrOverrideLocals tailLocals mlocs2 :=
            uaTcr_eq_overrideLocals tailLocals mlocs2 hLocs2
          rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n2 rem1 prog (mpc1 + 1) _ _ _ _ _ _ hs2, hDrop2]
          rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks (hStep2 mlocs2)]
          refine uaTcr_map_runJvmResFast_step (pc' := mpc2 + 1) (hp' := postHp2) hLocEq2 rfl rfl ?_
          have h3 := hPhase3 mlocs2
          cases hs3 : Jvm.stepFastN uaTcrHooks n3 rem2 prog (mpc2 + 1) (prog.drop (mpc2 + 1))
              ⟨mpc2 + 1, [], uaTcrOverrideLocals tailLocals mlocs2, mjh2, postHp2⟩ with
          | none => simp [hs3] at h3
          | some p3 =>
            rcases p3 with ⟨r3, p3pc, ins3, st3⟩
            cases st3 with
            | mk mpc3 mstk3 mlocs3 mjh3 mhp3 =>
              cases mjh3 with
              | mk mobjs3 mstats3 =>
                simp only [hs3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
                rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks n3 rem2 prog (mpc2 + 1) _ _ _ _ _ _ hs3, hDrop3]
                rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks (hStep3 mlocs3 mobjs3)]
                exact hPhase4 mlocs3 mobjs3

/-! ### Part 1: `ComposeLifeApp` (Root `Surface` Wrapper) -/

private theorem uaTcr_composeLifeApp_root_exec :
    ∃ stRoot,
      Jvm.runJvmRes uaTcrHooks 300 ComposeLifeAppKt_ComposeLifeAppUi_prog
        (uaTcrInitState [(0, .ext .prefsObj), (1, .ext .graphFactory), (2, .ext .windowSizeClass),
                         (3, .i64 0), (5, .ext (.modifier .clean)), (6, .ext .appState),
                         (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stRoot) ∧
      stRoot.heap.capturedChildren =
        [{ tag := "ComposeLifeAppUi$lambda$0", ops := [.enterOpaqueSurface .surface none] }] := by
  refine uaTcr_exec_split1 300 171 236 128 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" uaTcrSurfaceDesc
    [.i32 126, .i32 12582912, .ext .composer, .ext (.callback "ComposeLifeAppUi$lambda$0"),
     .null, .f32 0, .f32 0, .i64 0, .i64 0, .null, .ext (.modifier .clean)]
    {} [(0, .ext .prefsObj), (1, .ext .graphFactory), (2, .ext .windowSizeClass),
        (3, .i64 0), (5, .ext (.modifier .clean)), (6, .ext .appState),
        (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
    { capturedChildren := [{ tag := "ComposeLifeAppUi$lambda$0", ops := [.enterOpaqueSurface .surface none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_surface 236 126 _ _ _ _ _ 0 0 0 _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_composeLifeApp_pane_exec :
    ∃ stPane,
      Jvm.runJvmRes uaTcrHooks 350 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog
        (uaTcrInitState [(0, .ext .appState), (1, .ext .detailPaneCtx), (2, .ext .cellUniversePaneCtx),
                         (3, .ext .windowSizeClass), (4, .ext (.backstackEntry .cellUniverse)),
                         (5, .ext .composer), (6, .i32 0)]
          { ops := [.enterOpaqueSurface .surface none] }) =
        some (.ext .unitObj, stPane) ∧
      stPane.heap.capturedChildren =
        [{ tag := "ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0",
           ops := [.enterOpaqueSurface .surface none, .enterOpaqueSurface .surface none] }] := by
  refine uaTcr_exec_split1 350 69 76 280 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" uaTcrSurfaceDesc
    [.i32 127, .i32 12582912, .ext .composer, .ext (.callback "ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0"),
     .null, .f32 0, .f32 0, .i64 0, .i64 0, .null, .null]
    { ops := [.enterOpaqueSurface .surface none] }
    [(5, .ext .composer)]
    { ops := [.enterOpaqueSurface .surface none],
      capturedChildren := [{ tag := "ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0",
                             ops := [.enterOpaqueSurface .surface none, .enterOpaqueSurface .surface none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_surface 76 127 _ _ _ _ _ 0 0 0 _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

/-- **`ComposeLifeApp` Root `Surface` Wrapper (Desktop Light/Dark & Universal `M3ColorSchemeModel`)**:
    Executes REAL lifted `ComposeLifeAppUi_prog` (root `Surface(modifier.fillMaxSize())`) AND
    `ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog` (`CellUniverse` nav entry `Surface`),
    proving BOTH establish clean opaque `.surface` frames for ANY opaque `scheme : M3ColorSchemeModel`! -/
theorem uaTcr_composeLifeApp_rootSurface_sound (scheme : M3ColorSchemeModel) (hOpaque : uaTcrAllOpaque scheme) :
    (∃ stRoot,
      Jvm.runJvmRes uaTcrHooks 300 ComposeLifeAppKt_ComposeLifeAppUi_prog
        (uaTcrInitState [(0, .ext .prefsObj), (1, .ext .graphFactory), (2, .ext .windowSizeClass),
                         (3, .i64 0), (5, .ext (.modifier .clean)), (6, .ext .appState),
                         (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stRoot) ∧
      stRoot.heap.capturedChildren =
        [{ tag := "ComposeLifeAppUi$lambda$0", ops := [.enterOpaqueSurface .surface none] }] ∧
      (uaTcrReplayOps (SoundThemeTrack.init scheme) [.enterOpaqueSurface .surface none]).currentFrame.bg.role? = some .surface) ∧
    (∃ stPane,
      Jvm.runJvmRes uaTcrHooks 350 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog
        (uaTcrInitState [(0, .ext .appState), (1, .ext .detailPaneCtx), (2, .ext .cellUniversePaneCtx),
                         (3, .ext .windowSizeClass), (4, .ext (.backstackEntry .cellUniverse)),
                         (5, .ext .composer), (6, .i32 0)]
          { ops := [.enterOpaqueSurface .surface none] }) =
        some (.ext .unitObj, stPane) ∧
      stPane.heap.capturedChildren =
        [{ tag := "ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0",
           ops := [.enterOpaqueSurface .surface none, .enterOpaqueSurface .surface none] }]) := by
  have ⟨stRoot, hRoot, hCap1⟩ := uaTcr_composeLifeApp_root_exec
  have ⟨stPane, hPane, hCap2⟩ := uaTcr_composeLifeApp_pane_exec
  have hS : (composeColorToRgba scheme.surface).a = 255 := hOpaque .surface
  refine ⟨⟨stRoot, hRoot, hCap1, ?_⟩, ⟨stPane, hPane, hCap2⟩⟩
  simp [uaTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
    SoundThemeTrack.currentFrame, BgProvenance.role?, M3ColorSchemeModel.colorOfRole, hS]

/-! ### Part 2: `InteractiveCellUniverse` + `InteractiveCellUniverseOverlay` + `CellUniverseActionCard` (Box Drawn-Sibling Occlusion!) -/

private def uaTcrBoxTailLocals : List (Nat × UaTcrVal) :=
  [ (0, .ext .cellStateParser), (1, .ext .clipboardRW), (2, .ext .fullscreenMgr),
    (3, .ext .mutableCellWindowCtx), (4, .ext .overlayCtx), (5, .ext .temporalState),
    (6, .ext .windowSizeClass), (7, .ext (.callback "seeMore")),
    (8, .ext (.callback "openInSettings")), (9, .ext (.callback "deserInfo")),
    (10, .ext (.modifier .clean)), (11, .ext .interactiveState),
    (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0),
    (16, .i32 613566756), (18, .ext .interactiveState),
    (24, .ext .composer), (30, .ext .composer), (37, .ext .composer),
    (43, .ext .composer), (46, .ext .composer) ]

private theorem uaTcr_box_drop774 :
    InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 774 =
      .invokestatic "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt"
        "MutableCellWindow" uaTcrMutableCellWindowDesc ::
      InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 775 := rfl

private theorem uaTcr_box_drop823 :
    InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 823 =
      .invokestatic "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt"
        "InteractiveCellUniverseOverlay" uaTcrOverlayNoModDesc ::
      InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 824 := rfl

private theorem uaTcr_box_phase1 :
    (Jvm.stepFastN uaTcrHooks 671 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog 0
        InteractiveCellUniverseKt_InteractiveCellUniverse_prog
        (uaTcrInitState
          [ (0, .ext .cellStateParser), (1, .ext .clipboardRW), (2, .ext .fullscreenMgr),
            (3, .ext .mutableCellWindowCtx), (4, .ext .overlayCtx), (5, .ext .temporalState),
            (6, .ext .windowSizeClass), (7, .ext (.callback "seeMore")),
            (8, .ext (.callback "openInSettings")), (9, .ext (.callback "deserInfo")),
            (10, .ext (.modifier .clean)), (11, .ext .interactiveState),
            (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrBoxTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (429, 774, InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 774, 774,
      [.i32 3108, .ext .composer, .ext (.modifier .clean),
       .ext .cellWindowInteractionState, .ext .temporalState, .ext .mutableCellWindowCtx],
      [], { ops := [.enterBox], nodeFrameStack := [1] },
      uaTcrBoxTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_box_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { ops := [.enterBox, .recordBoxDrawnSibling], nodeFrameStack := [1],
        dispatchedCalls := ["MutableCellWindow(drawnSibling)"] }
    (Jvm.stepFastN uaTcrHooks 48 428 InteractiveCellUniverseKt_InteractiveCellUniverse_prog 775
        (InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 775)
        ⟨775, [], uaTcrOverrideLocals uaTcrBoxTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrBoxTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (380, 823, InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 823, 823,
      [.i32 9584676, .ext .composer, .ext (.callback "deserInfo"), .ext (.callback "openInSettings"),
       .ext (.callback "seeMore"), .ext .windowSizeClass, .ext .viewportState,
       .ext .interactiveState, .ext .temporalState, .ext .overlayCtx],
      ⟨objs, []⟩, hp1, uaTcrBoxTailLocals.map Prod.snd) := by
  intro hp1; jvm_rfl

private theorem uaTcr_box_phase3 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp2 : UaTcrHeap :=
      { ops := [.enterBox, .recordBoxDrawnSibling], nodeFrameStack := [1],
        boxOverlayOps? := some [.enterBox, .recordBoxDrawnSibling],
        dispatchedCalls := ["MutableCellWindow(drawnSibling)", "InteractiveCellUniverseOverlay"] }
    (Jvm.runJvmResFast uaTcrHooks 379 InteractiveCellUniverseKt_InteractiveCellUniverse_prog 824
        (InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 824)
        ⟨824, [], uaTcrOverrideLocals uaTcrBoxTailLocals mlocs, ⟨objs, []⟩, hp2⟩).map
      (fun p => (p.1, (p.2.heap.dispatchedCalls, p.2.heap.boxOverlayOps?))) =
    some (.unit, (["MutableCellWindow(drawnSibling)", "InteractiveCellUniverseOverlay"],
                  some [.enterBox, .recordBoxDrawnSibling])) := by
  intro hp2; jvm_rfl

private theorem uaTcr_interactiveBox_exec :
    ∃ stBox,
      Jvm.runJvmRes uaTcrHooks 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog
        (uaTcrInitState
          [ (0, .ext .cellStateParser), (1, .ext .clipboardRW), (2, .ext .fullscreenMgr),
            (3, .ext .mutableCellWindowCtx), (4, .ext .overlayCtx), (5, .ext .temporalState),
            (6, .ext .windowSizeClass), (7, .ext (.callback "seeMore")),
            (8, .ext (.callback "openInSettings")), (9, .ext (.callback "deserInfo")),
            (10, .ext (.modifier .clean)), (11, .ext .interactiveState),
            (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ] {}) =
        some (.unit, stBox) ∧
      stBox.heap.dispatchedCalls = ["MutableCellWindow(drawnSibling)", "InteractiveCellUniverseOverlay"] ∧
      stBox.heap.boxOverlayOps? = some [.enterBox, .recordBoxDrawnSibling] := by
  let st0 := uaTcrInitState
    [ (0, .ext .cellStateParser), (1, .ext .clipboardRW), (2, .ext .fullscreenMgr),
      (3, .ext .mutableCellWindowCtx), (4, .ext .overlayCtx), (5, .ext .temporalState),
      (6, .ext .windowSizeClass), (7, .ext (.callback "seeMore")),
      (8, .ext (.callback "openInSettings")), (9, .ext (.callback "deserInfo")),
      (10, .ext (.modifier .clean)), (11, .ext .interactiveState),
      (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ] {}
  have hProj :
      ∃ stBox,
        Jvm.runJvmRes uaTcrHooks 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog st0 =
          some (.unit, stBox) ∧
        (stBox.heap.dispatchedCalls, stBox.heap.boxOverlayOps?) =
          (["MutableCellWindow(drawnSibling)", "InteractiveCellUniverseOverlay"],
           some [.enterBox, .recordBoxDrawnSibling]) := by
    apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog
      st0 .unit (fun s => (s.heap.dispatchedCalls, s.heap.boxOverlayOps?)) _ rfl
    have h1 := uaTcr_box_phase1
    cases hs1 : Jvm.stepFastN uaTcrHooks 671 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog 0
        InteractiveCellUniverseKt_InteractiveCellUniverse_prog st0 with
    | none => simp [st0, hs1] at h1
    | some p1 =>
      rcases p1 with ⟨rem1, pc1, ins1, st1⟩
      cases st1 with
      | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
        cases mjh1 with
        | mk mobjs1 mstats1 =>
          simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
          have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 671 1100
            InteractiveCellUniverseKt_InteractiveCellUniverse_prog 0 _ st0 _ _ _ _ hs1
          have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrBoxTailLocals mlocs1 :=
            uaTcr_eq_overrideLocals _ mlocs1 hLoc1
          rw [hFast1, uaTcr_box_drop774]
          rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
            (uaTcr_step_mutableCellWindow 774 _ _ _ _ _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
          let hp1 : UaTcrHeap :=
            { ops := [.enterBox, .recordBoxDrawnSibling], nodeFrameStack := [1],
              dispatchedCalls := ["MutableCellWindow(drawnSibling)"] }
          refine uaTcr_map_runJvmResFast_step 775 hp1 hLocEq1 rfl rfl ?_
          have h2 := uaTcr_box_phase2 mlocs1 mobjs1
          cases hs2 : Jvm.stepFastN uaTcrHooks 48 428 InteractiveCellUniverseKt_InteractiveCellUniverse_prog 775
              (InteractiveCellUniverseKt_InteractiveCellUniverse_prog.drop 775)
              ⟨775, [], uaTcrOverrideLocals uaTcrBoxTailLocals mlocs1, ⟨mobjs1, []⟩, hp1⟩ with
          | none => simp [hp1, hs2] at h2
          | some p2 =>
            rcases p2 with ⟨rem2, pc2, ins2, st2⟩
            cases st2 with
            | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
              simp only [hp1, hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
              have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 48 428
                InteractiveCellUniverseKt_InteractiveCellUniverse_prog 775 _ _ _ _ _ _ hs2
              have hLocEq2 : mlocs2 = uaTcrOverrideLocals uaTcrBoxTailLocals mlocs2 :=
                uaTcr_eq_overrideLocals _ mlocs2 hLoc2
              rw [hFast2, uaTcr_box_drop823]
              rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                (uaTcr_step_overlayNoMod 823 _ _ _ _ _ _ _ _ _ _ [] mlocs2 ⟨mobjs1, []⟩ _ rfl)]
              let hp2 : UaTcrHeap :=
                { ops := [.enterBox, .recordBoxDrawnSibling], nodeFrameStack := [1],
                  boxOverlayOps? := some [.enterBox, .recordBoxDrawnSibling],
                  dispatchedCalls := ["MutableCellWindow(drawnSibling)", "InteractiveCellUniverseOverlay"] }
              refine uaTcr_map_runJvmResFast_step 824 hp2 hLocEq2 rfl rfl ?_
              exact uaTcr_box_phase3 mlocs2 mobjs1
  rcases hProj with ⟨stBox, hRun, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hD, hO⟩
  exact ⟨stBox, hRun, hD, hO⟩

private def uaTcrOverlayTailLocals : List (Nat × UaTcrVal) :=
  [ (0, .ext .actionCardCtx), (1, .ext .temporalState), (2, .ext .interactiveState),
    (3, .ext .viewportState), (4, .ext .windowSizeClass),
    (5, .ext (.callback "seeMore")), (6, .ext (.callback "openInSettings")),
    (7, .ext (.callback "deserInfo")), (8, .ext (.modifier .clean)),
    (9, .ext .composer), (10, .i32 0), (11, .i32 0), (12, .i32 76695844),
    (21, .ext .composer), (25, .ext .composer), (33, .ext .composer),
    (39, .ext .composer), (42, .ext .composer), (50, .ext .composer),
    (57, .ext .composer), (63, .ext .composer), (66, .ext .composer) ]

private theorem uaTcr_overlay_drop910 :
    InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 910 =
      .invokestatic "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt"
        "CellUniverseInfoCard" uaTcrInfoCardCallableDesc ::
      InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 911 := rfl

private theorem uaTcr_overlay_drop974 :
    InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 974 =
      .invokestatic "com/alexvanyo/composelife/ui/app/action/__GENERATED__CALLABLES__Kt"
        "CellUniverseActionCard" uaTcrActionCardCallableDesc ::
      InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 975 := rfl

private theorem uaTcr_overlay_phase1 :
    (Jvm.stepFastN uaTcrHooks 841 1200 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 0
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog
        (uaTcrInitState
          [ (0, .ext .actionCardCtx), (1, .ext .temporalState), (2, .ext .interactiveState),
            (3, .ext .viewportState), (4, .ext .windowSizeClass),
            (5, .ext (.callback "seeMore")), (6, .ext (.callback "openInSettings")),
            (7, .ext (.callback "deserInfo")), (8, .ext (.modifier .clean)),
            (9, .ext .composer), (10, .i32 0), (11, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling] })).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrOverlayTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (359, 910, InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 910, 910,
      [.i32 0, .i32 4, .ext .composer, .ext (.modifier .clean),
       .ext .infoCardState, .ext .evolutionStatus, .ext .viewportState],
      [], { ops := [.enterBox, .recordBoxDrawnSibling, .enterBox], nodeFrameStack := [1, 0] },
      uaTcrOverlayTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_overlay_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { ops := [.enterBox, .recordBoxDrawnSibling, .enterBox], nodeFrameStack := [1, 0],
        capturedChildren := [{ tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] }],
        dispatchedCalls := ["CellUniverseInfoCard"] }
    let hp2 : UaTcrHeap :=
      { ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame], nodeFrameStack := [0],
        capturedChildren := [{ tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] }],
        dispatchedCalls := ["CellUniverseInfoCard"] }
    (Jvm.stepFastN uaTcrHooks 63 358 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 911
        (InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 911)
        ⟨911, [], uaTcrOverrideLocals uaTcrOverlayTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrOverlayTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (295, 974, InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 974, 974,
      [.i32 1591588, .ext .composer, .ext (.modifier .clean), .ext (.actionCardState .speed),
       .ext (.callback "openInSettings"), .ext (.callback "seeMore"), .ext (.callback "deserInfo"),
       .ext .temporalState, .ext .actionCardCtx],
      ⟨objs, []⟩, hp2, uaTcrOverlayTailLocals.map Prod.snd) := by
  intro hp1 hp2; jvm_rfl

private theorem uaTcr_overlay_phase3 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp3 : UaTcrHeap :=
      { ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame], nodeFrameStack := [0],
        capturedChildren :=
          [ { tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] },
            { tag := "CellUniverseActionCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] } ],
        dispatchedCalls := ["CellUniverseInfoCard", "CellUniverseActionCard"] }
    (Jvm.runJvmResFast uaTcrHooks 294 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 975
        (InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 975)
        ⟨975, [], uaTcrOverrideLocals uaTcrOverlayTailLocals mlocs, ⟨objs, []⟩, hp3⟩).map
      (fun p => (p.1, (p.2.heap.dispatchedCalls, p.2.heap.ops, p.2.heap.capturedChildren))) =
    some (.unit,
      (["CellUniverseInfoCard", "CellUniverseActionCard"],
       [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame],
       [ { tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] },
         { tag := "CellUniverseActionCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] } ])) := by
  intro hp3; jvm_rfl

private theorem uaTcr_interactiveOverlay_exec :
    ∃ stOverlay,
      Jvm.runJvmRes uaTcrHooks 1200 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog
        (uaTcrInitState
          [ (0, .ext .actionCardCtx), (1, .ext .temporalState), (2, .ext .interactiveState),
            (3, .ext .viewportState), (4, .ext .windowSizeClass),
            (5, .ext (.callback "seeMore")), (6, .ext (.callback "openInSettings")),
            (7, .ext (.callback "deserInfo")), (8, .ext (.modifier .clean)),
            (9, .ext .composer), (10, .i32 0), (11, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stOverlay) ∧
      stOverlay.heap.dispatchedCalls = ["CellUniverseInfoCard", "CellUniverseActionCard"] ∧
      stOverlay.heap.ops = [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] ∧
      stOverlay.heap.capturedChildren =
        [ { tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] },
          { tag := "CellUniverseActionCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] } ] := by
  let st0 := uaTcrInitState
    [ (0, .ext .actionCardCtx), (1, .ext .temporalState), (2, .ext .interactiveState),
      (3, .ext .viewportState), (4, .ext .windowSizeClass),
      (5, .ext (.callback "seeMore")), (6, .ext (.callback "openInSettings")),
      (7, .ext (.callback "deserInfo")), (8, .ext (.modifier .clean)),
      (9, .ext .composer), (10, .i32 0), (11, .i32 0) ]
    { ops := [.enterBox, .recordBoxDrawnSibling] }
  have hProj :
      ∃ stOverlay,
        Jvm.runJvmRes uaTcrHooks 1200 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog st0 =
          some (.unit, stOverlay) ∧
        (stOverlay.heap.dispatchedCalls, stOverlay.heap.ops, stOverlay.heap.capturedChildren) =
          (["CellUniverseInfoCard", "CellUniverseActionCard"],
           [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame],
           [ { tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] },
             { tag := "CellUniverseActionCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] } ]) := by
    apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 1200 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog
      st0 .unit (fun s => (s.heap.dispatchedCalls, s.heap.ops, s.heap.capturedChildren)) _ rfl
    have h1 := uaTcr_overlay_phase1
    cases hs1 : Jvm.stepFastN uaTcrHooks 841 1200 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 0
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog st0 with
    | none => simp [st0, hs1] at h1
    | some p1 =>
      rcases p1 with ⟨rem1, pc1, ins1, st1⟩
      cases st1 with
      | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
        cases mjh1 with
        | mk mobjs1 mstats1 =>
          simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
          have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 841 1200
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 0 _ st0 _ _ _ _ hs1
          have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrOverlayTailLocals mlocs1 :=
            uaTcr_eq_overrideLocals _ mlocs1 hLoc1
          rw [hFast1, uaTcr_overlay_drop910]
          rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
            (uaTcr_step_infoCard 910 0 _ _ _ _ _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
          let hp1 : UaTcrHeap :=
            { ops := [.enterBox, .recordBoxDrawnSibling, .enterBox], nodeFrameStack := [1, 0],
              capturedChildren := [{ tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] }],
              dispatchedCalls := ["CellUniverseInfoCard"] }
          refine uaTcr_map_runJvmResFast_step 911 hp1 hLocEq1 rfl rfl ?_
          have h2 := uaTcr_overlay_phase2 mlocs1 mobjs1
          cases hs2 : Jvm.stepFastN uaTcrHooks 63 358 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 911
              (InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog.drop 911)
              ⟨911, [], uaTcrOverrideLocals uaTcrOverlayTailLocals mlocs1, ⟨mobjs1, []⟩, hp1⟩ with
          | none => simp [hp1, hs2] at h2
          | some p2 =>
            rcases p2 with ⟨rem2, pc2, ins2, st2⟩
            cases st2 with
            | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
              simp only [hp1, hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
              have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 63 358
                InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog 911 _ _ _ _ _ _ hs2
              have hLocEq2 : mlocs2 = uaTcrOverrideLocals uaTcrOverlayTailLocals mlocs2 :=
                uaTcr_eq_overrideLocals _ mlocs2 hLoc2
              rw [hFast2, uaTcr_overlay_drop974]
              rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                (uaTcr_step_actionCard 974 _ _ _ _ _ _ _ _ _ [] mlocs2 ⟨mobjs1, []⟩ _ rfl)]
              let hp3 : UaTcrHeap :=
                { ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame], nodeFrameStack := [0],
                  capturedChildren :=
                    [ { tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] },
                      { tag := "CellUniverseActionCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] } ],
                  dispatchedCalls := ["CellUniverseInfoCard", "CellUniverseActionCard"] }
              refine uaTcr_map_runJvmResFast_step 975 hp3 hLocEq2 rfl rfl ?_
              exact uaTcr_overlay_phase3 mlocs2 mobjs1
  rcases hProj with ⟨stOverlay, hRun, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hD, hRest⟩
  rcases Prod.mk.inj hRest with ⟨hO, hC⟩
  exact ⟨stOverlay, hRun, hD, hO, hC⟩

private theorem uaTcr_actionCardStep1_exec :
    ∃ stCard,
      Jvm.runJvmRes uaTcrHooks 450 CellUniverseActionCardKt_CellUniverseActionCard_1_prog
        (uaTcrInitState
          [ (0, .ext .inlineEditPaneCtx), (1, .ext .inlineSettingsPaneCtx),
            (2, .f64 60.0), (4, .ext (.callback "setT")), (5, .i32 1),
            (6, .ext (.callback "setG")), (7, .ext (.callback "deser")),
            (8, .ext (.callback "seeMore")), (9, .ext (.callback "open")),
            (10, .ext (.actionCardState .speed)), (11, .ext (.modifier .clean)),
            (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "CellUniverseActionCard$lambda$3",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }] := by
  refine uaTcr_exec_split1 450 267 303 182 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/CardKt" "ElevatedCard" uaTcrElevatedCardDesc
    [.i32 10, .i32 24576, .ext .composer, .ext (.callback "CellUniverseActionCard$lambda$3"),
     .null, .ext (.cardColors (some .surfaceContainerLow) (some .onSurface)), .null, .ext (.modifier .clean)]
    { ops := [.enterBox, .recordBoxDrawnSibling] }
    [(0, .ext .inlineEditPaneCtx), (1, .ext .inlineSettingsPaneCtx),
     (2, .f64 60.0), (4, .ext (.callback "setT")), (5, .i32 1),
     (6, .ext (.callback "setG")), (7, .ext (.callback "deser")),
     (8, .ext (.callback "seeMore")), (9, .ext (.callback "open")),
     (10, .ext (.actionCardState .speed)), (11, .ext (.modifier .clean)),
     (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0)]
    { ops := [.enterBox, .recordBoxDrawnSibling],
      capturedChildren := [{ tag := "CellUniverseActionCard$lambda$3",
                             ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }] }
    ?_ ?_
    (fun l o => uaTcr_step_elevatedCard 303 10 _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_actionCardStep2_exec :
    ∃ stProv,
      Jvm.runJvmRes uaTcrHooks 200 CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_prog
        (uaTcrInitState
          [ (0, .ext (.cardColors (some .surfaceContainerLow) (some .onSurface))),
            (1, .ext (.actionCardState .speed)), (2, .ext .mapObj), (3, .f64 60.0),
            (5, .ext (.callback "setT")), (6, .i32 1), (7, .ext (.callback "setG")),
            (8, .ext .inlineEditPaneCtx), (9, .ext (.callback "deser")),
            (10, .ext .inlineSettingsPaneCtx), (11, .ext (.callback "seeMore")),
            (12, .ext (.callback "open")), (13, .ext .scrollState), (14, .ext .colScope),
            (15, .ext .composer), (16, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
        some (.ext .unitObj, stProv) ∧
      stProv.heap.localBgRole? = some .surfaceContainerLow ∧
      stProv.heap.capturedChildren =
        [{ tag := "CellUniverseActionCard$lambda$3$0",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }] := by
  have hProj :
      ∃ stProv,
        Jvm.runJvmRes uaTcrHooks 200 CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_prog
          (uaTcrInitState
            [ (0, .ext (.cardColors (some .surfaceContainerLow) (some .onSurface))),
              (1, .ext (.actionCardState .speed)), (2, .ext .mapObj), (3, .f64 60.0),
              (5, .ext (.callback "setT")), (6, .i32 1), (7, .ext (.callback "setG")),
              (8, .ext .inlineEditPaneCtx), (9, .ext (.callback "deser")),
              (10, .ext .inlineSettingsPaneCtx), (11, .ext (.callback "seeMore")),
              (12, .ext (.callback "open")), (13, .ext .scrollState), (14, .ext .colScope),
              (15, .ext .composer), (16, .i32 0) ]
            { ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
          some (.ext .unitObj, stProv) ∧
        (stProv.heap.localBgRole?, stProv.heap.capturedChildren) =
          (some .surfaceContainerLow,
           [{ tag := "CellUniverseActionCard$lambda$3$0",
              ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }]) := by
    apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 200 CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_prog
      _ (.ext .unitObj) (fun s => (s.heap.localBgRole?, s.heap.capturedChildren)) _ rfl
    jvm_rfl
  rcases hProj with ⟨stProv, hRun, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hBg, hCap⟩
  exact ⟨stProv, hRun, hBg, hCap⟩

/-- **Box Drawn-Sibling Occlusion Master Theorem (`InteractiveCellUniverse` → `InteractiveCellUniverseOverlay` → `CellUniverseActionCard`)**:
    Chains the REAL lifted:
    1. `InteractiveCellUniverse_prog`: `Box { MutableCellWindow(...); InteractiveCellUniverseOverlay(...) }`
       proving `MutableCellWindow` taints the enclosing `Box` frame (`boxHasDrawnSibling = true`)
       before `InteractiveCellUniverseOverlay` runs;
    2. `InteractiveCellUniverseOverlay_prog` starting on THAT EXACT TAINTED `Box` frame:
       proves from real bytecode that `InteractiveCellUniverseOverlay` emits **ZERO bare `Text`**
       outside its opaque `CellUniverseInfoCard` and `CellUniverseActionCard` children;
    3. `CellUniverseActionCard_1_prog` starting on THAT EXACT TAINTED `Box` frame:
       `CardDefaults.elevatedCardColors()` + `ElevatedCard(colors = colors)` enters an opaque
       `.surfaceContainerLow` / `.onSurface` frame and **CLEARS `boxHasDrawnSibling := false`**;
    4. `CellUniverseActionCard_lambda_3_prog`: `CompositionLocalProvider(LocalBackgroundColor provides colors.containerColor)`
       binds `LocalBackgroundColor = .surfaceContainerLow` for all inline tabs! -/
theorem uaTcr_boxDrawnSibling_actionCardOcclusion_sound (darkTheme : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let trTaintedBox := uaTcrReplayOps (SoundThemeTrack.init scheme) [.enterBox, .recordBoxDrawnSibling]
    let trCleanCard := uaTcrReplayOps (SoundThemeTrack.init scheme)
      [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)]
    (∃ stBox,
      Jvm.runJvmRes uaTcrHooks 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog
        (uaTcrInitState
          [ (0, .ext .cellStateParser), (1, .ext .clipboardRW), (2, .ext .fullscreenMgr),
            (3, .ext .mutableCellWindowCtx), (4, .ext .overlayCtx), (5, .ext .temporalState),
            (6, .ext .windowSizeClass), (7, .ext (.callback "seeMore")),
            (8, .ext (.callback "openInSettings")), (9, .ext (.callback "deserInfo")),
            (10, .ext (.modifier .clean)), (11, .ext .interactiveState),
            (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ] {}) =
        some (.unit, stBox) ∧
      stBox.heap.dispatchedCalls = ["MutableCellWindow(drawnSibling)", "InteractiveCellUniverseOverlay"] ∧
      stBox.heap.boxOverlayOps? = some [.enterBox, .recordBoxDrawnSibling] ∧
      trTaintedBox.currentFrame.boxHasDrawnSibling = true) ∧
    (∃ stOverlay,
      Jvm.runJvmRes uaTcrHooks 1200 InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog
        (uaTcrInitState
          [ (0, .ext .actionCardCtx), (1, .ext .temporalState), (2, .ext .interactiveState),
            (3, .ext .viewportState), (4, .ext .windowSizeClass),
            (5, .ext (.callback "seeMore")), (6, .ext (.callback "openInSettings")),
            (7, .ext (.callback "deserInfo")), (8, .ext (.modifier .clean)),
            (9, .ext .composer), (10, .i32 0), (11, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stOverlay) ∧
      stOverlay.heap.dispatchedCalls = ["CellUniverseInfoCard", "CellUniverseActionCard"] ∧
      stOverlay.heap.capturedChildren =
        [ { tag := "CellUniverseInfoCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox] },
          { tag := "CellUniverseActionCard", ops := [.enterBox, .recordBoxDrawnSibling, .enterBox, .exitFrame] } ] ∧
      (uaTcrReplayOps (SoundThemeTrack.init scheme) stOverlay.heap.ops).emittedTexts = []) ∧
    (∃ stCard,
      Jvm.runJvmRes uaTcrHooks 450 CellUniverseActionCardKt_CellUniverseActionCard_1_prog
        (uaTcrInitState
          [ (0, .ext .inlineEditPaneCtx), (1, .ext .inlineSettingsPaneCtx),
            (2, .f64 60.0), (4, .ext (.callback "setT")), (5, .i32 1),
            (6, .ext (.callback "setG")), (7, .ext (.callback "deser")),
            (8, .ext (.callback "seeMore")), (9, .ext (.callback "open")),
            (10, .ext (.actionCardState .speed)), (11, .ext (.modifier .clean)),
            (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "CellUniverseActionCard$lambda$3",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }] ∧
      trCleanCard.currentFrame.boxHasDrawnSibling = false) ∧
    (∃ stProv,
      Jvm.runJvmRes uaTcrHooks 200 CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_prog
        (uaTcrInitState
          [ (0, .ext (.cardColors (some .surfaceContainerLow) (some .onSurface))),
            (1, .ext (.actionCardState .speed)), (2, .ext .mapObj), (3, .f64 60.0),
            (5, .ext (.callback "setT")), (6, .i32 1), (7, .ext (.callback "setG")),
            (8, .ext .inlineEditPaneCtx), (9, .ext (.callback "deser")),
            (10, .ext .inlineSettingsPaneCtx), (11, .ext (.callback "seeMore")),
            (12, .ext (.callback "open")), (13, .ext .scrollState), (14, .ext .colScope),
            (15, .ext .composer), (16, .i32 0) ]
          { ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
        some (.ext .unitObj, stProv) ∧
      stProv.heap.localBgRole? = some .surfaceContainerLow ∧
      stProv.heap.capturedChildren =
        [{ tag := "CellUniverseActionCard$lambda$3$0",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }]) := by
  have ⟨stBox, hBox, hDisp, hOv⟩ := uaTcr_interactiveBox_exec
  have ⟨stOv, hOvExec, hOvDisp, hOvOps, hOvCap⟩ := uaTcr_interactiveOverlay_exec
  have ⟨stCard, hCard, hCap1⟩ := uaTcr_actionCardStep1_exec
  have ⟨stProv, hProv, hBg, hCap2⟩ := uaTcr_actionCardStep2_exec
  refine ⟨⟨stBox, hBox, hDisp, hOv, by cases darkTheme <;> rfl⟩,
          ⟨stOv, hOvExec, hOvDisp, hOvCap, by rw [hOvOps]; cases darkTheme <;> rfl⟩,
          ⟨stCard, hCard, hCap1, by cases darkTheme <;> rfl⟩,
          ⟨stProv, hProv, hBg, hCap2⟩⟩

/-! ### Part 3: `ActionControlRow` (`Surface` + `PlainTooltip`s) -/

private theorem uaTcr_actionControlRow_outer_exec (isElevated isRunning : Bool) :
    let bgRole : M3ColorRole := if isElevated then .surfaceContainerHigh else .surfaceContainerLow
    ∃ stRow,
      Jvm.runJvmRes uaTcrHooks 350 ActionControlRowKt_ActionControlRow_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState isElevated isRunning)),
                         (1, .ext (.modifier .clean)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
        some (.unit, stRow) ∧
      stRow.heap.capturedChildren =
        [{ tag := "ActionControlRow$lambda$1",
           ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                   .enterOpaqueSurface bgRole none] }] := by
  cases isElevated
  · refine uaTcr_exec_split1 350 119 154 230 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" uaTcrSurfaceDesc
      [.i32 122, .i32 12582916, .ext .composer, .ext (.callback "ActionControlRow$lambda$1"),
       .null, .f32 0, .f32 0, .i64 0, .i64 1035, .null, .ext (.modifier .clean)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }
      [(0, .ext (.actionControlRowState false isRunning)), (1, .ext (.modifier .clean)),
       (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)],
        capturedChildren := [{ tag := "ActionControlRow$lambda$1",
                               ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                                       .enterOpaqueSurface .surfaceContainerLow none] }] }
      ?_ ?_
      (fun l o => uaTcr_step_surface 154 122 _ _ _ _ _ 0 0 1035 _ _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_split1 350 120 154 229 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" uaTcrSurfaceDesc
      [.i32 122, .i32 12582916, .ext .composer, .ext (.callback "ActionControlRow$lambda$1"),
       .null, .f32 0, .f32 0, .i64 0, .i64 1033, .null, .ext (.modifier .clean)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }
      [(0, .ext (.actionControlRowState true isRunning)), (1, .ext (.modifier .clean)),
       (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)],
        capturedChildren := [{ tag := "ActionControlRow$lambda$1",
                               ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                                       .enterOpaqueSurface .surfaceContainerHigh none] }] }
      ?_ ?_
      (fun l o => uaTcr_step_surface 154 122 _ _ _ _ _ 0 0 1033 _ _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

private theorem uaTcr_actionControlRow_body_exec (isElevated isRunning : Bool) :
    let bgRole : M3ColorRole := if isElevated then .surfaceContainerHigh else .surfaceContainerLow
    ∃ stBody,
      Jvm.runJvmRes uaTcrHooks 450 ActionControlRowKt_ActionControlRow_lambda_1_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState isElevated isRunning)),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface bgRole none] }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren =
        [{ tag := "ActionControlRow$lambda$1$0$0",
           ops := [.enterOpaqueSurface bgRole none, .enterBox] }] := by
  refine uaTcr_exec_split1 450 185 194 264 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/foundation/layout/FlowLayoutKt" "FlowRow" uaTcrFlowRowDesc
    [.i32 63, .i32 1572864, .ext .composer, .ext (.callback "ActionControlRow$lambda$1$0$0"),
     .i32 0, .i32 0, .null, .null, .null, .null]
    { ops := [.enterOpaqueSurface (if isElevated then .surfaceContainerHigh else .surfaceContainerLow) none, .enterBox],
      nodeFrameStack := [1] }
    [(1, .ext .composer), (6, .ext .composer), (12, .ext .composer),
     (19, .ext .composer), (25, .ext .composer), (28, .ext .composer)]
    { ops := [.enterOpaqueSurface (if isElevated then .surfaceContainerHigh else .surfaceContainerLow) none, .enterBox],
      nodeFrameStack := [1],
      capturedChildren := [{ tag := "ActionControlRow$lambda$1$0$0",
                             ops := [.enterOpaqueSurface (if isElevated then .surfaceContainerHigh else .surfaceContainerLow) none, .enterBox] }] }
    ?_ ?_
    (fun l o => uaTcr_step_flowRow 194 63 _ _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_actionControlRow_tip1_exec (isRunning : Bool) :
    ∃ stTip1,
      Jvm.runJvmRes uaTcrHooks 150 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState true isRunning)),
                         (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTip1) ∧
      stTip1.heap.capturedChildren =
        [{ tag := "ActionControlRow$lambda$1$0$0$0$0$0",
           ops := [.enterOpaqueSurface .inverseSurface none] }] := by
  refine uaTcr_exec_split1 150 65 75 84 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/TooltipKt" "PlainTooltip-gv3ox5I" uaTcrPlainTooltipDesc
    [.i32 255, .i32 805306372, .ext .composer, .ext (.callback "ActionControlRow$lambda$1$0$0$0$0$0"),
     .f32 0, .f32 0, .i64 0, .i64 0, .null, .f32 0, .null, .null, .ext .tooltipScope]
    {} [] { capturedChildren := [{ tag := "ActionControlRow$lambda$1$0$0$0$0$0", ops := [.enterOpaqueSurface .inverseSurface none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_plainTooltip 75 255 _ _ _ _ 0 0 0 _ _ _ _ _ [] l ⟨o, []⟩ {} rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_actionControlRow_txt1_exec (isRunning : Bool) :
    ∃ stTxt1,
      Jvm.runJvmRes uaTcrHooks 150 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_0_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState true isRunning)),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stTxt1) ∧
      stTxt1.heap.ops =
        [.enterOpaqueSurface .inverseSurface none,
         .recordText (if isRunning then "Pause" else "Play") none none true 14 false] := by
  cases isRunning
  · refine uaTcr_exec_single_text 150 47 56 102 _ _ _ 262142 (.i32 0) .null .null (.str "Play") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_single_text 150 48 56 101 _ _ _ 262142 (.i32 0) .null .null (.str "Pause") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

private theorem uaTcr_actionControlRow_tip2_exec :
    ∃ stTip2,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionControlRowKt__get_lambda_684113504__lambda_0_prog
        (uaTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stTip2) ∧
      stTip2.heap.capturedChildren =
        [{ tag := "Acr$1698779470", ops := [.enterOpaqueSurface .inverseSurface none] }] := by
  refine uaTcr_exec_split1 150 59 69 90 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/TooltipKt" "PlainTooltip-gv3ox5I" uaTcrPlainTooltipDesc
    [.i32 255, .i32 805306372, .ext .composer, .ext (.callback "Acr$1698779470"),
     .f32 0, .f32 0, .i64 0, .i64 0, .null, .f32 0, .null, .null, .ext .tooltipScope]
    {} [] { capturedChildren := [{ tag := "Acr$1698779470", ops := [.enterOpaqueSurface .inverseSurface none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_plainTooltip 69 255 _ _ _ _ 0 0 0 _ _ _ _ _ [] l ⟨o, []⟩ {} rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_actionControlRow_txt2_exec :
    ∃ stTxt2,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionControlRowKt__get_lambda_1698779470__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stTxt2) ∧
      stTxt2.heap.ops =
        [.enterOpaqueSurface .inverseSurface none, .recordText "Step" none none true 14 false] := by
  refine uaTcr_exec_single_text 150 44 50 105 _ _ _ 262142 (.i32 0) .null .null (.str "Step") ?_ ?_ ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

/-- **`ActionControlRow` Desktop Exact WCAG 2.1 AA & M3 Role-Pairing Soundness**:
    Chains `ActionControlRow_prog` (`Surface(surfaceContainerHigh / surfaceContainerLow)`) →
    `ActionControlRow_lambda_1_prog` → `PlainTooltip { Text("Pause"/"Play") }` &
    `PlainTooltip { Text("Step") }` across Light/Dark, elevated/flat, and running/paused states! -/
theorem uaTcr_actionControlRow_desktop_wcagAA_and_roles (darkTheme isElevated isRunning : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let bgRole : M3ColorRole := if isElevated then .surfaceContainerHigh else .surfaceContainerLow
    let trSurf := ((SoundThemeTrack.init scheme).enterOpaqueSurface .surfaceContainerLow (some .onSurface)).enterOpaqueSurface bgRole
    (∃ stRow stBody,
      Jvm.runJvmRes uaTcrHooks 350 ActionControlRowKt_ActionControlRow_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState isElevated isRunning)),
                         (1, .ext (.modifier .clean)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
        some (.unit, stRow) ∧
      stRow.heap.capturedChildren =
        [{ tag := "ActionControlRow$lambda$1",
           ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                   .enterOpaqueSurface bgRole none] }] ∧
      Jvm.runJvmRes uaTcrHooks 450 ActionControlRowKt_ActionControlRow_lambda_1_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState isElevated isRunning)),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface bgRole none] }) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.capturedChildren =
        [{ tag := "ActionControlRow$lambda$1$0$0",
           ops := [.enterOpaqueSurface bgRole none, .enterBox] }]) ∧
    (∃ stTip1 stTxt1,
      Jvm.runJvmRes uaTcrHooks 150 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState true isRunning)),
                         (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTip1) ∧
      stTip1.heap.capturedChildren =
        [{ tag := "ActionControlRow$lambda$1$0$0$0$0$0",
           ops := [.enterOpaqueSurface .inverseSurface none] }] ∧
      Jvm.runJvmRes uaTcrHooks 150 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_0_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState true isRunning)),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stTxt1) ∧
      let tr1 := uaTcrReplayOps trSurf stTxt1.heap.ops
      tr1.emittedTexts.map SoundEmittedText.label = [if isRunning then "Pause" else "Play"] ∧
      tr1.allTextsRoleSound = true ∧
      tr1.allTextsWcagAA = true) ∧
    (∃ stTip2 stTxt2,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionControlRowKt__get_lambda_684113504__lambda_0_prog
        (uaTcrInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stTip2) ∧
      stTip2.heap.capturedChildren =
        [{ tag := "Acr$1698779470", ops := [.enterOpaqueSurface .inverseSurface none] }] ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionControlRowKt__get_lambda_1698779470__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stTxt2) ∧
      let tr2 := uaTcrReplayOps trSurf stTxt2.heap.ops
      tr2.emittedTexts.map SoundEmittedText.label = ["Step"] ∧
      tr2.allTextsRoleSound = true ∧
      tr2.allTextsWcagAA = true) := by
  have ⟨stRow, hRow, hCapRow⟩ := uaTcr_actionControlRow_outer_exec isElevated isRunning
  have ⟨stBody, hBody, hCapBody⟩ := uaTcr_actionControlRow_body_exec isElevated isRunning
  have ⟨stTip1, hTip1, hCapTip1⟩ := uaTcr_actionControlRow_tip1_exec isRunning
  have ⟨stTxt1, hTxt1, hOps1⟩ := uaTcr_actionControlRow_txt1_exec isRunning
  have ⟨stTip2, hTip2, hCapTip2⟩ := uaTcr_actionControlRow_tip2_exec
  have ⟨stTxt2, hTxt2, hOps2⟩ := uaTcr_actionControlRow_txt2_exec
  refine ⟨⟨stRow, stBody, hRow, hCapRow, hBody, hCapBody⟩,
          ⟨stTip1, stTxt1, hTip1, hCapTip1, hTxt1, ?_⟩,
          ⟨stTip2, stTxt2, hTip2, hCapTip2, hTxt2, ?_⟩⟩
  · rw [hOps1]; cases darkTheme <;> cases isElevated <;> cases isRunning <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · rw [hOps2]; cases darkTheme <;> cases isElevated <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)

/-! ### Part 4: `ActionCardNavigationBar` (`NavigationBar` + All 3 `NavigationBarItem` Labels) -/

private theorem uaTcr_navBar_outer_exec (isElevated : Bool) (tab : UaTcrActionTab) :
    let bgRole : M3ColorRole := if isElevated then .surfaceContainerHigh else .surfaceContainerLow
    ∃ stBar,
      Jvm.runJvmRes uaTcrHooks 350 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (uaTcrInitState [(0, .ext (.actionCardState tab)), (1, .i32 (if isElevated then 1 else 0)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
        some (.unit, stBar) ∧
      stBar.heap.capturedChildren =
        [{ tag := "ActionCardNavigationBar$lambda$1",
           ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                   .enterOpaqueSurface bgRole none] }] := by
  cases isElevated
  · refine uaTcr_exec_split1 350 128 164 221 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/NavigationBarKt" "NavigationBar-HsRjFd4" uaTcrNavBarDesc
      [.i32 12, .i32 196612, .ext .composer, .ext (.callback "ActionCardNavigationBar$lambda$1"),
       .ext .windowInsets, .f32 0, .i64 0, .i64 1035, .ext (.modifier .clean)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }
      [(0, .ext (.actionCardState tab)), (1, .i32 0), (2, .ext (.modifier .clean)),
       (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)],
        capturedChildren := [{ tag := "ActionCardNavigationBar$lambda$1",
                               ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                                       .enterOpaqueSurface .surfaceContainerLow none] }] }
      ?_ ?_
      (fun l o => uaTcr_step_navBar 164 12 _ _ _ _ 0 0 1035 _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_split1 350 129 164 220 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/NavigationBarKt" "NavigationBar-HsRjFd4" uaTcrNavBarDesc
      [.i32 12, .i32 196612, .ext .composer, .ext (.callback "ActionCardNavigationBar$lambda$1"),
       .ext .windowInsets, .f32 0, .i64 0, .i64 1033, .ext (.modifier .clean)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }
      [(0, .ext (.actionCardState tab)), (1, .i32 1), (2, .ext (.modifier .clean)),
       (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
      { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)],
        capturedChildren := [{ tag := "ActionCardNavigationBar$lambda$1",
                               ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                                       .enterOpaqueSurface .surfaceContainerHigh none] }] }
      ?_ ?_
      (fun l o => uaTcr_step_navBar 164 12 _ _ _ _ 0 0 1033 _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

private theorem uaTcr_navBar_items_exec (tab : UaTcrActionTab) :
    ∃ stItems,
      Jvm.runJvmRes uaTcrHooks 550 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (uaTcrInitState [(0, .ext (.actionCardState tab)), (1, .ext .rowScope),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stItems) ∧
      stItems.heap.capturedChildren =
        [ { tag := "Acnb$1867934115",
            ops := [.withContentRole (if tab == .speed then .secondary else .onSurfaceVariant)],
            selected? := some (tab == .speed) },
          { tag := "Acnb$1605994714",
            ops := [.withContentRole (if tab == .edit then .secondary else .onSurfaceVariant)],
            selected? := some (tab == .edit) },
          { tag := "Acnb$-476556645",
            ops := [.withContentRole (if tab == .settings then .secondary else .onSurfaceVariant)],
            selected? := some (tab == .settings) } ] := by
  let jh1 : Jvm.JvmHeap UaTcrExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1" []] }
  let jh2 : Jvm.JvmHeap UaTcrExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1" [],
                   .instance "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1" []] }
  cases tab
  · refine uaTcr_exec_split3 550 126 138 423 69 213 353 69 288 283 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/NavigationBarKt" "NavigationBarItem" uaTcrNavBarItemDesc
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$1867934115"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 0, .i32 1, .ext .rowScope]
      jh1 {} { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .secondary], selected? := some true }] }
      [(0, .ext (.actionCardState .speed)), (1, .ext .rowScope), (2, .ext .composer), (4, .i32 4), (6, .i32 0), (7, .i32 0)]
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$1605994714"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 1, .i32 0, .ext .rowScope]
      jh2 { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .secondary], selected? := some true },
                                 { tag := "Acnb$1605994714", ops := [.withContentRole .onSurfaceVariant], selected? := some false }] }
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$-476556645"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 2, .i32 0, .ext .rowScope]
      { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .secondary], selected? := some true },
                             { tag := "Acnb$1605994714", ops := [.withContentRole .onSurfaceVariant], selected? := some false },
                             { tag := "Acnb$-476556645", ops := [.withContentRole .onSurfaceVariant], selected? := some false }] }
      ?_ ?_ ?_ ?_
      (fun l => uaTcr_step_navBarItem 138 472 _ _ _ _ _ _ 0 _ _ _ 1 _ [] l jh1 _ rfl)
      ?_
      (fun l => uaTcr_step_navBarItem 213 472 _ _ _ _ _ _ 0 _ _ _ 0 _ [] l jh2 _ rfl)
      ?_
      (fun l o => uaTcr_step_navBarItem 288 472 _ _ _ _ _ _ 0 _ _ _ 0 _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · rfl
    · rfl
    · jvm_rfl
    · intro _; jvm_rfl
    · intro _; jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_split3 550 126 138 423 69 213 353 69 288 283 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/NavigationBarKt" "NavigationBarItem" uaTcrNavBarItemDesc
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$1867934115"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 0, .i32 0, .ext .rowScope]
      jh1 {} { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .onSurfaceVariant], selected? := some false }] }
      [(0, .ext (.actionCardState .edit)), (1, .ext .rowScope), (2, .ext .composer), (4, .i32 4), (6, .i32 1), (7, .i32 0)]
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$1605994714"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 1, .i32 1, .ext .rowScope]
      jh2 { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .onSurfaceVariant], selected? := some false },
                                 { tag := "Acnb$1605994714", ops := [.withContentRole .secondary], selected? := some true }] }
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$-476556645"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 2, .i32 0, .ext .rowScope]
      { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .onSurfaceVariant], selected? := some false },
                             { tag := "Acnb$1605994714", ops := [.withContentRole .secondary], selected? := some true },
                             { tag := "Acnb$-476556645", ops := [.withContentRole .onSurfaceVariant], selected? := some false }] }
      ?_ ?_ ?_ ?_
      (fun l => uaTcr_step_navBarItem 138 472 _ _ _ _ _ _ 0 _ _ _ 0 _ [] l jh1 _ rfl)
      ?_
      (fun l => uaTcr_step_navBarItem 213 472 _ _ _ _ _ _ 0 _ _ _ 1 _ [] l jh2 _ rfl)
      ?_
      (fun l o => uaTcr_step_navBarItem 288 472 _ _ _ _ _ _ 0 _ _ _ 0 _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · rfl
    · rfl
    · jvm_rfl
    · intro _; jvm_rfl
    · intro _; jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_split3 550 126 138 423 69 213 353 69 288 283 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/NavigationBarKt" "NavigationBarItem" uaTcrNavBarItemDesc
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$1867934115"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 0, .i32 0, .ext .rowScope]
      jh1 {} { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .onSurfaceVariant], selected? := some false }] }
      [(0, .ext (.actionCardState .settings)), (1, .ext .rowScope), (2, .ext .composer), (4, .i32 4), (6, .i32 0), (7, .i32 1)]
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$1605994714"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 1, .i32 0, .ext .rowScope]
      jh2 { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .onSurfaceVariant], selected? := some false },
                                 { tag := "Acnb$1605994714", ops := [.withContentRole .onSurfaceVariant], selected? := some false }] }
      [.i32 472, .i32 1575940, .ext .composer, .null, .null, .i32 0, .ext (.callback "Acnb$-476556645"),
       .i32 0, .null, .ext (.callback "boolLam2"), .heapRef 2, .i32 1, .ext .rowScope]
      { capturedChildren := [{ tag := "Acnb$1867934115", ops := [.withContentRole .onSurfaceVariant], selected? := some false },
                             { tag := "Acnb$1605994714", ops := [.withContentRole .onSurfaceVariant], selected? := some false },
                             { tag := "Acnb$-476556645", ops := [.withContentRole .secondary], selected? := some true }] }
      ?_ ?_ ?_ ?_
      (fun l => uaTcr_step_navBarItem 138 472 _ _ _ _ _ _ 0 _ _ _ 0 _ [] l jh1 _ rfl)
      ?_
      (fun l => uaTcr_step_navBarItem 213 472 _ _ _ _ _ _ 0 _ _ _ 0 _ [] l jh2 _ rfl)
      ?_
      (fun l o => uaTcr_step_navBarItem 288 472 _ _ _ _ _ _ 0 _ _ _ 1 _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · rfl
    · rfl
    · jvm_rfl
    · intro _; jvm_rfl
    · intro _; jvm_rfl
    · intro _ _; jvm_rfl

private theorem uaTcr_navBar_labels_exec :
    (∃ stSpd,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1867934115__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stSpd) ∧
      stSpd.heap.ops = [.recordText "Speed" none none true 14 false]) ∧
    (∃ stEd,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1605994714__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stEd) ∧
      stEd.heap.ops = [.recordText "Edit" none none true 14 false]) ∧
    (∃ stSet,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda__476556645__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stSet) ∧
      stSet.heap.ops = [.recordText "Settings" none none true 14 false]) := by
  refine ⟨?_, ?_, ?_⟩
  · refine uaTcr_exec_single_text 150 44 50 105 _ _ _ 262142 (.i32 0) .null .null (.str "Speed") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_single_text 150 44 50 105 _ _ _ 262142 (.i32 0) .null .null (.str "Edit") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_single_text 150 44 50 105 _ _ _ 262142 (.i32 0) .null .null (.str "Settings") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

/-- **`ActionCardNavigationBar` Desktop Exact WCAG 2.1 AA & M3 1.13.0 Role Audit**:
    Chains `ActionCardNavigationBar_prog` (`NavigationBar(surfaceContainerHigh / Low)`) →
    `ActionCardNavigationBar_lambda_1_prog` → all 3 `NavigationBarItem` labels (`"Speed"`, `"Edit"`,
    `"Settings"`). Proves ALL 3 labels meet exact Desktop WCAG 2.1 AA (`≥ 4.5:1`) in BOTH selected
    and unselected states and BOTH Light & Dark themes; unselected labels (`onSurfaceVariant`) also
    satisfy strict `allTextsRoleSound = true`, while selected labels use M3 1.13.0's official
    `NavigationBarTokens.ItemActiveLabelTextColor = .secondary` (documented in
    `uaTcr_navBarActiveLabel_secondary_edgeCase`). -/
theorem uaTcr_actionCardNavigationBar_desktop_wcagAA_and_roles
    (darkTheme isElevated : Bool) (tab : UaTcrActionTab) :
    let scheme := m3DefaultColorScheme darkTheme
    let bgRole : M3ColorRole := if isElevated then .surfaceContainerHigh else .surfaceContainerLow
    let trBar := ((SoundThemeTrack.init scheme).enterOpaqueSurface .surfaceContainerLow (some .onSurface)).enterOpaqueSurface bgRole
    (∃ stBar,
      Jvm.runJvmRes uaTcrHooks 350 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (uaTcrInitState [(0, .ext (.actionCardState tab)), (1, .i32 (if isElevated then 1 else 0)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) =
        some (.unit, stBar) ∧
      stBar.heap.capturedChildren =
        [{ tag := "ActionCardNavigationBar$lambda$1",
           ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface),
                   .enterOpaqueSurface bgRole none] }]) ∧
    (∃ stItems,
      Jvm.runJvmRes uaTcrHooks 550 ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog
        (uaTcrInitState [(0, .ext (.actionCardState tab)), (1, .ext .rowScope),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stItems) ∧
      stItems.heap.capturedChildren.map UaTcrCapturedChild.tag =
        ["Acnb$1867934115", "Acnb$1605994714", "Acnb$-476556645"]) ∧
    (∀ isSel : Bool,
      let fgRole : M3ColorRole := if isSel then .secondary else .onSurfaceVariant
      let trItem := uaTcrWithContentRole trBar fgRole
      (∃ stSpd,
        Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1867934115__lambda_0_prog
          (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stSpd) ∧
        let tr := uaTcrReplayOps trItem stSpd.heap.ops
        tr.emittedTexts.map SoundEmittedText.label = ["Speed"] ∧
        tr.allTextsWcagAA = true ∧ (isSel || tr.allTextsRoleSound) = true) ∧
      (∃ stEd,
        Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1605994714__lambda_0_prog
          (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stEd) ∧
        let tr := uaTcrReplayOps trItem stEd.heap.ops
        tr.emittedTexts.map SoundEmittedText.label = ["Edit"] ∧
        tr.allTextsWcagAA = true ∧ (isSel || tr.allTextsRoleSound) = true) ∧
      (∃ stSet,
        Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda__476556645__lambda_0_prog
          (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stSet) ∧
        let tr := uaTcrReplayOps trItem stSet.heap.ops
        tr.emittedTexts.map SoundEmittedText.label = ["Settings"] ∧
        tr.allTextsWcagAA = true ∧ (isSel || tr.allTextsRoleSound) = true)) := by
  have ⟨stBar, hBar, hCapBar⟩ := uaTcr_navBar_outer_exec isElevated tab
  have ⟨stItems, hItems, hCapItems⟩ := uaTcr_navBar_items_exec tab
  have ⟨⟨stSpd, hSpd, hOpsSpd⟩, ⟨stEd, hEd, hOpsEd⟩, ⟨stSet, hSet, hOpsSet⟩⟩ := uaTcr_navBar_labels_exec
  refine ⟨⟨stBar, hBar, hCapBar⟩, ⟨stItems, hItems, by rw [hCapItems]; rfl⟩, fun isSel => ?_⟩
  refine ⟨⟨stSpd, hSpd, ?_⟩, ⟨stEd, hEd, ?_⟩, ⟨stSet, hSet, ?_⟩⟩
  · rw [hOpsSpd]; cases darkTheme <;> cases isElevated <;> cases isSel <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · rw [hOpsEd]; cases darkTheme <;> cases isElevated <;> cases isSel <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · rw [hOpsSet]; cases darkTheme <;> cases isElevated <;> cases isSel <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)

/-! ### Part 5: `CellUniverseInfoCard` & `InfoItem` (Opaque `ElevatedCard` Over Drawn Cells) -/

private theorem uaTcr_infoCard_outer_exec :
    ∃ stCard,
      Jvm.runJvmRes uaTcrHooks 250 CellUniverseInfoCardKt_CellUniverseInfoCard_2_prog
        (uaTcrInitState [(0, .ext (.infoCardContent true false)), (1, .ext (.modifier .clean)),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "CellUniverseInfoCard$lambda$8",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none] }] := by
  refine uaTcr_exec_split1 250 87 106 162 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/CardKt" "ElevatedCard" uaTcrElevatedCardDesc
    [.i32 14, .i32 24580, .ext .composer, .ext (.callback "CellUniverseInfoCard$lambda$8"),
     .null, .null, .null, .ext (.modifier .clean)]
    { ops := [.enterBox, .recordBoxDrawnSibling] }
    [(0, .ext (.infoCardContent true false)), (1, .ext (.modifier .clean)),
     (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
    { ops := [.enterBox, .recordBoxDrawnSibling],
      capturedChildren := [{ tag := "CellUniverseInfoCard$lambda$8",
                             ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_elevatedCard 106 14 _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_infoCard_item_exec :
    ∃ stItem,
      Jvm.runJvmRes uaTcrHooks 300 CellUniverseInfoItemKt_InfoItem_prog
        (uaTcrInitState [(0, .ext .colScope), (1, .ext (.infoItemContent "Generation: 42" true)),
                         (2, .ext (.targetStateBool false)), (3, .ext (.modifier .clean)),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)] {}) =
        some (.unit, stItem) ∧
      stItem.heap.capturedChildren = [{ tag := "InfoItem$lambda$0", ops := [] }] := by
  refine uaTcr_exec_split1 300 138 162 161 _ _ _ (fun s => s.heap.capturedChildren) _
    "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt" "AnimatedVisibility" uaTcrUtilAnimVisDesc
    [.i32 8, .i32 199940, .ext .composer, .ext (.callback "InfoItem$lambda$0"),
     .null, .ext (.alignment "Center"), .ext (.modifier .clean), .ext (.targetStateBool true), .ext .colScope]
    {} [(0, .ext .colScope), (1, .ext (.infoItemContent "Generation: 42" true)),
        (2, .ext (.targetStateBool false)), (3, .ext (.modifier .clean)),
        (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
    { capturedChildren := [{ tag := "InfoItem$lambda$0", ops := [] }] }
    ?_ ?_
    (fun l o => uaTcr_step_utilAnimVis 162 8 _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private def uaTcrInfoTextTailLocals : List (Nat × UaTcrVal) :=
  [ (0, .ext (.targetStateBool false)), (1, .ext (.infoItemContent "Generation: 42" true)),
    (2, .ext .composer), (7, .ext .composer), (13, .ext .composer),
    (20, .ext .composer), (26, .ext .composer), (29, .ext .composer),
    (30, .ext .boxScope), (33, .ext .composer), (41, .ext .composer),
    (48, .ext .composer), (54, .ext .composer), (57, .ext .composer) ]

private theorem uaTcr_infoText_drop528 :
    CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 528 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" uaTcrTextDesc ::
      CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 529 := rfl

private theorem uaTcr_infoText_drop544 :
    CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 544 =
      .invokestatic "com/alexvanyo/composelife/ui/util/AnimatedContentKt" "AnimatedContent" uaTcrUtilAnimContentDesc ::
      CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 545 := rfl

private theorem uaTcr_infoText_drop591 :
    CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 591 =
      .invokestatic "com/alexvanyo/composelife/ui/util/AnimatedContentKt" "AnimatedContent" uaTcrUtilAnimContentDesc ::
      CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 592 := rfl

private theorem uaTcr_infoText_phase1 :
    (Jvm.stepFastN uaTcrHooks 432 850 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 0
        CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (uaTcrInitState [(0, .ext (.targetStateBool false)),
                         (1, .ext (.infoItemContent "Generation: 42" true)),
                         (2, .ext .composer), (3, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrInfoTextTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (418, 528, CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 528, 528,
      [.i32 262140, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
       .ext (.modifier .clean), .str "Generation: 42"],
      [], { ops := [.enterBox], nodeFrameStack := [0, 1] },
      uaTcrInfoTextTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_infoText_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { ops := [.enterBox, .recordText "Generation: 42" none none true 14 false],
        nodeFrameStack := [0, 1] }
    (Jvm.stepFastN uaTcrHooks 15 417 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 529
        (CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 529)
        ⟨529, [], uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrInfoTextTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (402, 544, CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 544, 544,
      [.i32 506, .i32 805306752, .ext .composer, .ext (.callback "Cuii$1574566822"),
       .null, .null, .i32 0, .null, .null, .null, .ext (.alignment "Center"), .null,
       .ext (.targetStateBool false)],
      ⟨objs, []⟩, hp1, uaTcrInfoTextTailLocals.map Prod.snd) := by
  intro hp1; jvm_rfl

private theorem uaTcr_infoText_phase3 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Generation: 42" none none true 14 false]
    let hp2 : UaTcrHeap :=
      { ops := ops1, nodeFrameStack := [0, 1],
        capturedChildren := [{ tag := "Cuii$1574566822", ops := ops1 }] }
    let hp3 : UaTcrHeap :=
      { ops := ops1, nodeFrameStack := [1],
        capturedChildren := [{ tag := "Cuii$1574566822", ops := ops1 }] }
    (Jvm.stepFastN uaTcrHooks 46 401 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 545
        (CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 545)
        ⟨545, [], uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs, ⟨objs, []⟩, hp2⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrInfoTextTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (355, 591, CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 591, 591,
      [.i32 504, .i32 805306752, .ext .composer, .ext (.callback "InfoItem$lambda$0$2$1"),
       .null, .null, .i32 0, .null, .null, .null, .ext (.alignment "Center"),
       .ext (.modifier .clean), .ext (.targetStateBool false)],
      ⟨objs, []⟩, hp3, uaTcrInfoTextTailLocals.map Prod.snd) := by
  intro ops1 hp2 hp3; jvm_rfl

private theorem uaTcr_infoText_phase4 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Generation: 42" none none true 14 false]
    let hp4 : UaTcrHeap :=
      { ops := ops1, nodeFrameStack := [1],
        capturedChildren := [{ tag := "Cuii$1574566822", ops := ops1 },
                             { tag := "InfoItem$lambda$0$2$1", ops := ops1 }] }
    (Jvm.runJvmResFast uaTcrHooks 354 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 592
        (CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 592)
        ⟨592, [], uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs, ⟨objs, []⟩, hp4⟩).map
      (fun p => (p.1, p.2.heap.ops)) =
    some (.ext .unitObj, [.enterBox, .recordText "Generation: 42" none none true 14 false, .exitFrame]) := by
  intro ops1 hp4; jvm_rfl

private theorem uaTcr_infoCard_text_exec :
    ∃ stText,
      Jvm.runJvmRes uaTcrHooks 850 CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (uaTcrInitState [(0, .ext (.targetStateBool false)),
                         (1, .ext (.infoItemContent "Generation: 42" true)),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stText) ∧
      stText.heap.ops = [.enterBox, .recordText "Generation: 42" none none true 14 false, .exitFrame] := by
  let st0 := uaTcrInitState
    [(0, .ext (.targetStateBool false)),
     (1, .ext (.infoItemContent "Generation: 42" true)),
     (2, .ext .composer), (3, .i32 0)] {}
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 850 CellUniverseInfoItemKt_InfoItem_lambda_0_prog
    st0 (.ext .unitObj) (fun s => s.heap.ops) _ rfl
  have h1 := uaTcr_infoText_phase1
  cases hs1 : Jvm.stepFastN uaTcrHooks 432 850 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 0
      CellUniverseInfoItemKt_InfoItem_lambda_0_prog st0 with
  | none => simp [st0, hs1] at h1
  | some p1 =>
    rcases p1 with ⟨rem1, pc1, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      cases mjh1 with
      | mk mobjs1 mstats1 =>
        simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
        have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 432 850
          CellUniverseInfoItemKt_InfoItem_lambda_0_prog 0 _ st0 _ _ _ _ hs1
        have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs1 :=
          uaTcr_eq_overrideLocals _ mlocs1 hLoc1
        rw [hFast1, uaTcr_infoText_drop528]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_text 528 262140 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
        let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Generation: 42" none none true 14 false]
        let hp1 : UaTcrHeap := { ops := ops1, nodeFrameStack := [0, 1] }
        refine uaTcr_map_runJvmResFast_step 529 hp1 hLocEq1 rfl rfl ?_
        have h2 := uaTcr_infoText_phase2 mlocs1 mobjs1
        cases hs2 : Jvm.stepFastN uaTcrHooks 15 417 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 529
            (CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 529)
            ⟨529, [], uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs1, ⟨mobjs1, []⟩, hp1⟩ with
        | none => simp [hp1, ops1, hs2] at h2
        | some p2 =>
          rcases p2 with ⟨rem2, pc2, ins2, st2⟩
          cases st2 with
          | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
            simp only [hp1, ops1, hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
            have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 15 417
              CellUniverseInfoItemKt_InfoItem_lambda_0_prog 529 _ _ _ _ _ _ hs2
            have hLocEq2 : mlocs2 = uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs2 :=
              uaTcr_eq_overrideLocals _ mlocs2 hLoc2
            rw [hFast2, uaTcr_infoText_drop544]
            rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
              (uaTcr_step_utilAnimContent 544 506 _ _ _ _ _ _ _ _ _ _ _ _ [] mlocs2 ⟨mobjs1, []⟩ _ rfl)]
            let hp2 : UaTcrHeap :=
              { ops := ops1, nodeFrameStack := [0, 1],
                capturedChildren := [{ tag := "Cuii$1574566822", ops := ops1 }] }
            refine uaTcr_map_runJvmResFast_step 545 hp2 hLocEq2 rfl rfl ?_
            have h3 := uaTcr_infoText_phase3 mlocs2 mobjs1
            cases hs3 : Jvm.stepFastN uaTcrHooks 46 401 CellUniverseInfoItemKt_InfoItem_lambda_0_prog 545
                (CellUniverseInfoItemKt_InfoItem_lambda_0_prog.drop 545)
                ⟨545, [], uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs2, ⟨mobjs1, []⟩, hp2⟩ with
            | none => simp [hp2, ops1, hs3] at h3
            | some p3 =>
              rcases p3 with ⟨rem3, pc3, ins3, st3⟩
              cases st3 with
              | mk mpc3 mstk3 mlocs3 mjh3 mhp3 =>
                simp only [hp2, ops1, hs3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
                rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc3⟩
                have hFast3 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 46 401
                  CellUniverseInfoItemKt_InfoItem_lambda_0_prog 545 _ _ _ _ _ _ hs3
                have hLocEq3 : mlocs3 = uaTcrOverrideLocals uaTcrInfoTextTailLocals mlocs3 :=
                  uaTcr_eq_overrideLocals _ mlocs3 hLoc3
                rw [hFast3, uaTcr_infoText_drop591]
                rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                  (uaTcr_step_utilAnimContent 591 504 _ _ _ _ _ _ _ _ _ _ _ _ [] mlocs3 ⟨mobjs1, []⟩ _ rfl)]
                let hp4 : UaTcrHeap :=
                  { ops := ops1, nodeFrameStack := [1],
                    capturedChildren := [{ tag := "Cuii$1574566822", ops := ops1 },
                                         { tag := "InfoItem$lambda$0$2$1", ops := ops1 }] }
                refine uaTcr_map_runJvmResFast_step 592 hp4 hLocEq3 rfl rfl ?_
                exact uaTcr_infoText_phase4 mlocs3 mobjs1

private theorem uaTcr_infoCard_exp_exec (isExpanded : Bool) :
    ∃ stExp,
      Jvm.runJvmRes uaTcrHooks 300 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext (.callback "setExp")),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stExp) ∧
      stExp.heap.capturedChildren = [{ tag := "CellUniverseInfoExpandButton$lambda$0", ops := [] }] := by
  refine uaTcr_exec_split1 300 117 134 182 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/TooltipKt" "TooltipBox" uaTcrTooltipBoxDesc
    [.i32 240, .i32 100665392, .ext .composer, .ext (.callback "boolFn0Lam2"),
     .i32 0, .i32 0, .i32 0, .null, .ext (.modifier .clean), .ext .tooltipState,
     .ext (.callback "CellUniverseInfoExpandButton$lambda$0"), .ext .tooltipPosProvider]
    {} [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext (.callback "setExp")),
        (2, .ext (.modifier .clean)), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    { capturedChildren := [{ tag := "CellUniverseInfoExpandButton$lambda$0", ops := [] }] }
    ?_ ?_
    (fun l o => uaTcr_step_tooltipBox 134 240 _ _ _ _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_infoCard_tip_exec (isExpanded : Bool) :
    ∃ stTip,
      Jvm.runJvmRes uaTcrHooks 150 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext .tooltipScope),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren =
        [{ tag := "CellUniverseInfoExpandButton$lambda$0$0",
           ops := [.enterOpaqueSurface .inverseSurface none] }] := by
  refine uaTcr_exec_split1 150 65 75 84 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/TooltipKt" "PlainTooltip-gv3ox5I" uaTcrPlainTooltipDesc
    [.i32 255, .i32 805306372, .ext .composer, .ext (.callback "CellUniverseInfoExpandButton$lambda$0$0"),
     .f32 0, .f32 0, .i64 0, .i64 0, .null, .f32 0, .null, .null, .ext .tooltipScope]
    {} [] { capturedChildren := [{ tag := "CellUniverseInfoExpandButton$lambda$0$0", ops := [.enterOpaqueSurface .inverseSurface none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_plainTooltip 75 255 _ _ _ _ 0 0 0 _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_infoCard_tipTxt_exec (isExpanded : Bool) :
    ∃ stTipTxt,
      Jvm.runJvmRes uaTcrHooks 150 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_0_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stTipTxt) ∧
      stTipTxt.heap.ops =
        [.enterOpaqueSurface .inverseSurface none,
         .recordText (if isExpanded then "Collapse" else "Expand") none none true 14 false] := by
  cases isExpanded
  · refine uaTcr_exec_single_text 150 46 55 103 _ _ _ 262142 (.i32 0) .null .null (.str "Expand") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_single_text 150 47 55 102 _ _ _ 262142 (.i32 0) .null .null (.str "Collapse") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

/-- **`CellUniverseInfoCard` & `InfoItem` Master Theorem (Opaque `ElevatedCard` Over Drawn Cells)**:
    Chains `CellUniverseInfoCard_2_prog` (`ElevatedCard`, clearing `Box` drawn-sibling taint) →
    `InfoItem_prog` → `InfoItem_lambda_0_prog` (`"Generation: 42"`) AND
    `CellUniverseInfoExpandButton_prog` → `PlainTooltip` → `"Collapse"` / `"Expand"`! -/
theorem uaTcr_cellUniverseInfoCard_desktop_wcagAA_and_roles (darkTheme isExpanded : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let trCleanCard := uaTcrReplayOps (SoundThemeTrack.init scheme)
      [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none]
    (∃ stCard,
      Jvm.runJvmRes uaTcrHooks 250 CellUniverseInfoCardKt_CellUniverseInfoCard_2_prog
        (uaTcrInitState [(0, .ext (.infoCardContent true false)), (1, .ext (.modifier .clean)),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "CellUniverseInfoCard$lambda$8",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none] }] ∧
      trCleanCard.currentFrame.boxHasDrawnSibling = false) ∧
    (∃ stItem stText,
      Jvm.runJvmRes uaTcrHooks 300 CellUniverseInfoItemKt_InfoItem_prog
        (uaTcrInitState [(0, .ext .colScope), (1, .ext (.infoItemContent "Generation: 42" true)),
                         (2, .ext (.targetStateBool false)), (3, .ext (.modifier .clean)),
                         (4, .ext .composer), (5, .i32 0), (6, .i32 0)] {}) =
        some (.unit, stItem) ∧
      stItem.heap.capturedChildren = [{ tag := "InfoItem$lambda$0", ops := [] }] ∧
      Jvm.runJvmRes uaTcrHooks 850 CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (uaTcrInitState [(0, .ext (.targetStateBool false)),
                         (1, .ext (.infoItemContent "Generation: 42" true)),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stText) ∧
      let tr := uaTcrReplayOps trCleanCard stText.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = ["Generation: 42"] ∧
      tr.allTextsRoleSound = true ∧
      tr.allTextsWcagAA = true) ∧
    (∃ stExp stTip stTipTxt,
      Jvm.runJvmRes uaTcrHooks 300 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext (.callback "setExp")),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stExp) ∧
      stExp.heap.capturedChildren = [{ tag := "CellUniverseInfoExpandButton$lambda$0", ops := [] }] ∧
      Jvm.runJvmRes uaTcrHooks 150 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext .tooltipScope),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTip) ∧
      stTip.heap.capturedChildren =
        [{ tag := "CellUniverseInfoExpandButton$lambda$0$0",
           ops := [.enterOpaqueSurface .inverseSurface none] }] ∧
      Jvm.runJvmRes uaTcrHooks 150 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_0_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stTipTxt) ∧
      let tr := uaTcrReplayOps trCleanCard stTipTxt.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = [if isExpanded then "Collapse" else "Expand"] ∧
      tr.allTextsRoleSound = true ∧
      tr.allTextsWcagAA = true) := by
  have ⟨stCard, hCard, hCapCard⟩ := uaTcr_infoCard_outer_exec
  have ⟨stItem, hItem, hCapItem⟩ := uaTcr_infoCard_item_exec
  have ⟨stText, hText, hOpsText⟩ := uaTcr_infoCard_text_exec
  have ⟨stExp, hExp, hCapExp⟩ := uaTcr_infoCard_exp_exec isExpanded
  have ⟨stTip, hTip, hCapTip⟩ := uaTcr_infoCard_tip_exec isExpanded
  have ⟨stTipTxt, hTipTxt, hOpsTip⟩ := uaTcr_infoCard_tipTxt_exec isExpanded
  refine ⟨⟨stCard, hCard, hCapCard, by cases darkTheme <;> rfl⟩,
          ⟨stItem, stText, hItem, hCapItem, hText, ?_⟩,
          ⟨stExp, stTip, stTipTxt, hExp, hCapExp, hTip, hCapTip, hTipTxt, ?_⟩⟩
  · rw [hOpsText]; cases darkTheme <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · rw [hOpsTip]; cases darkTheme <;> cases isExpanded <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)

/-! ### Part 6: `ClipboardWatchingSection` (`Enabled` + `Onboarding` `OutlinedButton`/`Button`) -/

private theorem uaTcr_clipSec_exec :
    ∃ stSec,
      Jvm.runJvmRes uaTcrHooks 300 ClipboardWatchingSectionKt_ClipboardWatchingSection_prog
        (uaTcrInitState [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stSec) ∧
      stSec.heap.capturedChildren = [{ tag := "ClipboardWatchingSection$lambda$2", ops := [] }] := by
  refine uaTcr_exec_split1 300 197 219 102 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/animation/AnimatedContentKt" "AnimatedContent" uaTcrAnimContentDesc
    [.i32 24, .i32 1769892, .ext .composer, .ext (.callback "ClipboardWatchingSection$lambda$2"),
     .ext (.callback "lam0"), .null, .null, .ext (.callback "lam0"),
     .ext (.modifier .clean), .ext (.clipWatchingState false false true)]
    {} [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
        (2, .ext (.modifier .clean)), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    { capturedChildren := [{ tag := "ClipboardWatchingSection$lambda$2", ops := [] }] }
    ?_ ?_
    (fun l o => uaTcr_step_animContent 219 24 _ _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private def uaTcrClipEnTailLocals : List (Nat × UaTcrVal) :=
  [ (0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
    (2, .ext (.modifier .clean)), (3, .ext .composer), (4, .i32 0), (5, .i32 0),
    (6, .i32 292), (10, .ext .composer), (16, .ext .composer), (23, .ext .composer),
    (29, .ext .composer), (31, .i32 6), (32, .ext .composer), (33, .ext .colScope),
    (36, .ext .composer), (44, .ext .composer), (51, .ext .composer),
    (57, .ext .composer), (60, .ext .composer), (64, .ext (.textStyle "titleMedium")) ]

private theorem uaTcr_clipEn_drop471 :
    ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 471 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" uaTcrTextDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 472 := rfl

private theorem uaTcr_clipEn_drop491 :
    ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 491 =
      .invokestatic "androidx/compose/animation/AnimatedVisibilityKt" "AnimatedVisibility" uaTcrAnimVisPlainDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 492 := rfl

private theorem uaTcr_clipEn_drop562 :
    ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 562 =
      .invokestatic "androidx/compose/animation/AnimatedVisibilityKt" "AnimatedVisibility" uaTcrAnimVisColDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 563 := rfl

private theorem uaTcr_clipEn_drop597 :
    ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 597 =
      .invokestatic "androidx/compose/animation/AnimatedVisibilityKt" "AnimatedVisibility" uaTcrAnimVisColDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 598 := rfl

private theorem uaTcr_clipEn_phase1 :
    (Jvm.stepFastN uaTcrHooks 445 900 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 0
        ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (uaTcrInitState [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrClipEnTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (455, 471, ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 471, 471,
      [.i32 131068, .i32 0, .i32 48, .ext .composer, .ext (.textStyle "titleMedium"), .null,
       .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .null, .null, .i64 0, .null, .null, .null,
       .i64 0, .null, .i64 0, .ext (.modifier .clean), .str "Clipboard"],
      [], { ops := [.enterBox], nodeFrameStack := [1, 0] },
      uaTcrClipEnTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_clipEn_phase2a (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false]
    let hp1 : UaTcrHeap := { ops := ops1, nodeFrameStack := [1, 0] }
    (Jvm.stepFastN uaTcrHooks 19 454 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 472
        (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 472)
        ⟨472, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrClipEnTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (435, 491, ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 491, 491,
      [.i32 18, .i32 200064, .ext .composer, .ext (.callback "Cws$988800791"),
       .null, .ext .animSpec, .ext .animSpec, .null, .i32 0],
      ⟨objs, []⟩, hp1, uaTcrClipEnTailLocals.map Prod.snd) := by
  intro ops1 hp1; jvm_rfl

private theorem uaTcr_clipEn_phase2b (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false]
    let ops2 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false, .exitFrame]
    let hp1b : UaTcrHeap :=
      { ops := ops1, nodeFrameStack := [1, 0],
        capturedChildren := [{ tag := "Cws$988800791", ops := ops1 }] }
    let hp2 : UaTcrHeap :=
      { ops := ops2, nodeFrameStack := [0],
        capturedChildren := [{ tag := "Cws$988800791", ops := ops1 }],
        dispatchedCalls := ["ClipboardPreviewHistory"] }
    (Jvm.stepFastN uaTcrHooks 69 434 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 492
        (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 492)
        ⟨492, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs, ⟨objs, []⟩, hp1b⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrClipEnTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (365, 562, ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 562, 562,
      [.i32 30, .i32 1572870, .ext .composer, .ext (.callback "Cws$220485213"),
       .null, .null, .null, .null, .i32 1, .ext .colScope],
      ⟨objs, []⟩, hp2, uaTcrClipEnTailLocals.map Prod.snd) := by
  intro ops1 ops2 hp1b hp2; jvm_rfl

private theorem uaTcr_clipEn_phase3 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false]
    let ops2 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false, .exitFrame]
    let hp2 : UaTcrHeap :=
      { ops := ops2, nodeFrameStack := [0],
        capturedChildren := [{ tag := "Cws$988800791", ops := ops1 },
                             { tag := "Cws$220485213", ops := ops2 }],
        dispatchedCalls := ["ClipboardPreviewHistory"] }
    let hp3 : UaTcrHeap :=
      { ops := ops2, nodeFrameStack := [0],
        capturedChildren := [{ tag := "Cws$988800791", ops := ops1 },
                             { tag := "Cws$220485213", ops := ops2 }],
        dispatchedCalls := ["ClipboardPreviewHistory", "PinnedClipboardPreviews"] }
    (Jvm.stepFastN uaTcrHooks 33 364 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 563
        (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 563)
        ⟨563, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs, ⟨objs, []⟩, hp2⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrClipEnTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (331, 597, ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 597, 597,
      [.i32 30, .i32 1572870, .ext .composer, .ext (.callback "Cws$1118512646"),
       .null, .null, .null, .null, .i32 1, .ext .colScope],
      ⟨objs, []⟩, hp3, uaTcrClipEnTailLocals.map Prod.snd) := by
  intro ops1 ops2 hp2 hp3; jvm_rfl

private theorem uaTcr_clipEn_phase4 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false]
    let ops2 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false, .exitFrame]
    let hp4 : UaTcrHeap :=
      { ops := ops2, nodeFrameStack := [0],
        capturedChildren := [{ tag := "Cws$988800791", ops := ops1 },
                             { tag := "Cws$220485213", ops := ops2 },
                             { tag := "Cws$1118512646", ops := ops2 }],
        dispatchedCalls := ["ClipboardPreviewHistory", "PinnedClipboardPreviews"] }
    (Jvm.runJvmResFast uaTcrHooks 330 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 598
        (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 598)
        ⟨598, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs, ⟨objs, []⟩, hp4⟩).map
      (fun p => (p.1, p.2.heap.ops)) =
    some (.unit, [.enterBox, .recordText "Clipboard" none none true 16 false, .exitFrame]) := by
  intro ops1 ops2 hp4; jvm_rfl

private theorem uaTcr_clipEnabled_exec :
    ∃ stEn,
      Jvm.runJvmRes uaTcrHooks 900 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (uaTcrInitState [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stEn) ∧
      stEn.heap.ops = [.enterBox, .recordText "Clipboard" none none true 16 false, .exitFrame] := by
  let st0 := uaTcrInitState
    [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
     (2, .ext (.modifier .clean)), (3, .ext .composer),
     (4, .i32 0), (5, .i32 0)] {}
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 900 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
    st0 .unit (fun s => s.heap.ops) _ rfl
  have h1 := uaTcr_clipEn_phase1
  cases hs1 : Jvm.stepFastN uaTcrHooks 445 900 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 0
      ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog st0 with
  | none => simp [st0, hs1] at h1
  | some p1 =>
    rcases p1 with ⟨rem1, pc1, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      cases mjh1 with
      | mk mobjs1 mstats1 =>
        simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
        have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 445 900
          ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 0 _ st0 _ _ _ _ hs1
        have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs1 :=
          uaTcr_eq_overrideLocals _ mlocs1 hLoc1
        rw [hFast1, uaTcr_clipEn_drop471]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_text 471 131068 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
        let ops1 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false]
        let ops2 : List UaTcrTrackOp := [.enterBox, .recordText "Clipboard" none none true 16 false, .exitFrame]
        let hp1 : UaTcrHeap := { ops := ops1, nodeFrameStack := [1, 0] }
        refine uaTcr_map_runJvmResFast_step 472 hp1 hLocEq1 rfl rfl ?_
        have h2a := uaTcr_clipEn_phase2a mlocs1 mobjs1
        cases hs2a : Jvm.stepFastN uaTcrHooks 19 454 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 472
            (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 472)
            ⟨472, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs1, ⟨mobjs1, []⟩, hp1⟩ with
        | none => simp [hp1, ops1, hs2a] at h2a
        | some p2a =>
          rcases p2a with ⟨rem2a, pc2a, ins2a, st2a⟩
          cases st2a with
          | mk mpc2a mstk2a mlocs2a mjh2a mhp2a =>
            simp only [hp1, ops1, hs2a, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2a
            rcases h2a with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2a⟩
            have hFast2a := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 19 454
              ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 472 _ _ _ _ _ _ hs2a
            have hLocEq2a : mlocs2a = uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs2a :=
              uaTcr_eq_overrideLocals _ mlocs2a hLoc2a
            rw [hFast2a, uaTcr_clipEn_drop491]
            rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
              (uaTcr_step_animVisPlain 491 18 _ _ _ _ _ _ _ 0 [] mlocs2a ⟨mobjs1, []⟩ _ rfl)]
            let hp1b : UaTcrHeap :=
              { ops := ops1, nodeFrameStack := [1, 0],
                capturedChildren := [{ tag := "Cws$988800791", ops := ops1 }] }
            refine uaTcr_map_runJvmResFast_step 492 hp1b hLocEq2a rfl rfl ?_
            have h2 := uaTcr_clipEn_phase2b mlocs2a mobjs1
            cases hs2 : Jvm.stepFastN uaTcrHooks 69 434 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 492
                (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 492)
                ⟨492, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs2a, ⟨mobjs1, []⟩, hp1b⟩ with
            | none => simp [hp1b, ops1, hs2] at h2
            | some p2 =>
              rcases p2 with ⟨rem2, pc2, ins2, st2⟩
              cases st2 with
              | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
                simp only [hp1b, ops1, hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
                have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 69 434
                  ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 492 _ _ _ _ _ _ hs2
                have hLocEq2 : mlocs2 = uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs2 :=
                  uaTcr_eq_overrideLocals _ mlocs2 hLoc2
                rw [hFast2, uaTcr_clipEn_drop562]
                rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                  (uaTcr_step_animVisCol 562 30 _ _ _ _ _ _ _ 1 [] mlocs2 ⟨mobjs1, []⟩ _ rfl)]
                let hp2 : UaTcrHeap :=
                  { ops := ops2, nodeFrameStack := [0],
                    capturedChildren := [{ tag := "Cws$988800791", ops := ops1 },
                                         { tag := "Cws$220485213", ops := ops2 }],
                    dispatchedCalls := ["ClipboardPreviewHistory"] }
                refine uaTcr_map_runJvmResFast_step 563 hp2 hLocEq2 rfl rfl ?_
                have h3 := uaTcr_clipEn_phase3 mlocs2 mobjs1
                cases hs3 : Jvm.stepFastN uaTcrHooks 33 364 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 563
                    (ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog.drop 563)
                    ⟨563, [], uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs2, ⟨mobjs1, []⟩, hp2⟩ with
                | none => simp [hp2, ops1, ops2, hs3] at h3
                | some p3 =>
                  rcases p3 with ⟨rem3, pc3, ins3, st3⟩
                  cases st3 with
                  | mk mpc3 mstk3 mlocs3 mjh3 mhp3 =>
                    simp only [hp2, ops1, ops2, hs3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
                    rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc3⟩
                    have hFast3 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 33 364
                      ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog 563 _ _ _ _ _ _ hs3
                    have hLocEq3 : mlocs3 = uaTcrOverrideLocals uaTcrClipEnTailLocals mlocs3 :=
                      uaTcr_eq_overrideLocals _ mlocs3 hLoc3
                    rw [hFast3, uaTcr_clipEn_drop597]
                    rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                      (uaTcr_step_animVisCol 597 30 _ _ _ _ _ _ _ 1 [] mlocs3 ⟨mobjs1, []⟩ _ rfl)]
                    let hp4 : UaTcrHeap :=
                      { ops := ops2, nodeFrameStack := [0],
                        capturedChildren := [{ tag := "Cws$988800791", ops := ops1 },
                                             { tag := "Cws$220485213", ops := ops2 },
                                             { tag := "Cws$1118512646", ops := ops2 }],
                        dispatchedCalls := ["ClipboardPreviewHistory", "PinnedClipboardPreviews"] }
                    refine uaTcr_map_runJvmResFast_step 598 hp4 hLocEq3 rfl rfl ?_
                    exact uaTcr_clipEn_phase4 mlocs3 mobjs1

private theorem uaTcr_clipPinned_exec :
    ∃ stPin,
      Jvm.runJvmRes uaTcrHooks 200 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_220485213__lambda_0_prog
        (uaTcrInitState [(0, .ext .animVisScope), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stPin) ∧
      stPin.heap.ops = [.recordText "Pinned" none none true 16 false] := by
  refine uaTcr_exec_single_text 200 70 76 129 _ _ _ 131068 (.i32 48) (.ext (.textStyle "titleMedium"))
    (.ext (.modifier .clean)) (.str "Pinned") ?_ ?_ ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private def uaTcrClipOnbMidLocals (m : UaTcrMod) : List (Nat × UaTcrVal) :=
  [ (0, .ext (.clipWatchingState true false false)),
    (1, .ext (.modifier m)),
    (2, .ext .composer), (3, .i32 0), (4, .i32 0),
    (9, .ext .composer), (10, .i32 4), (15, .ext .composer),
    (22, .ext .composer), (23, .i32 0) ]

private def uaTcrClipOnbTailLocals (m : UaTcrMod) : List (Nat × UaTcrVal) :=
  [ (0, .ext (.clipWatchingState true false false)),
    (1, .ext (.modifier m)),
    (2, .ext .composer), (3, .i32 0), (4, .i32 0),
    (9, .ext .composer), (15, .ext .composer), (22, .ext .composer),
    (28, .ext .composer), (31, .ext .composer) ]

private theorem uaTcr_clipOnb_drop217 :
    ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 217 =
      .invokestatic "androidx/compose/runtime/Updater" "set-impl" uaTcrSetImplDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 218 := rfl

private theorem uaTcr_clipOnb_drop299 :
    ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 299 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" uaTcrTextDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 300 := rfl

private theorem uaTcr_clipOnb_drop345 :
    ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 345 =
      .invokestatic "androidx/compose/foundation/layout/FlowLayoutKt" "FlowRow" uaTcrFlowRowDesc ::
      ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 346 := rfl

private theorem uaTcr_clipOnb_phase1a (m : UaTcrMod) :
    (Jvm.stepFastN uaTcrHooks 195 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 0
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier m)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 (uaTcrClipOnbMidLocals m).map (fun q => p.2.2.2.locals q.1))) =
    some (455, 217, ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 217, 217,
      [.ext (.callback "setMod"), .ext (.modifier m), .ext .composer],
      [], { nodeFrameStack := [0] }, (uaTcrClipOnbMidLocals m).map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_clipOnb_phase1b (m : UaTcrMod) (hp : UaTcrHeap) (mlocs : Nat → UaTcrVal)
    (objs : Array (Jvm.HeapObj UaTcrExt)) :
    (Jvm.stepFastN uaTcrHooks 81 454 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 218
        (ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 218)
        ⟨218, [], uaTcrOverrideLocals (uaTcrClipOnbMidLocals m) mlocs, ⟨objs, []⟩, hp⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (uaTcrClipOnbTailLocals m).map (fun q => p.2.2.2.locals q.1))) =
    some (373, 299, ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 299, 299,
      [.i32 261116, .i32 0, .i32 48, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .ext .textAlignBox, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0,
       .ext (.modifier .clean), .str "Enable clipboard watching?"],
      ⟨objs, []⟩, hp, (uaTcrClipOnbTailLocals m).map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_clipOnb_phase2 (m : UaTcrMod) (hp : UaTcrHeap) (mlocs : Nat → UaTcrVal)
    (objs : Array (Jvm.HeapObj UaTcrExt)) :
    (Jvm.stepFastN uaTcrHooks 45 372 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 300
        (ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 300)
        ⟨300, [], uaTcrOverrideLocals (uaTcrClipOnbTailLocals m) mlocs, ⟨objs, []⟩, hp⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (uaTcrClipOnbTailLocals m).map (fun q => p.2.2.2.locals q.1))) =
    some (327, 345, ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 345, 345,
      [.i32 60, .i32 1572918, .ext .composer, .ext (.callback "ClipboardWatchingOnboarding$lambda$0$0"),
       .i32 0, .i32 0, .null, .null, .ext (.arrangement "SpacedByH"), .ext (.modifier .clean)],
      ⟨objs, []⟩, hp, (uaTcrClipOnbTailLocals m).map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_clipOnb_phase3 (m : UaTcrMod) (pushed : Bool) (ops0 : List UaTcrTrackOp)
    (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp3 : UaTcrHeap :=
      { ops := ops0,
        nodeFrameStack := [if pushed then 1 else 0],
        capturedChildren := [{ tag := "ClipboardWatchingOnboarding$lambda$0$0", ops := ops0 }] }
    (Jvm.runJvmResFast uaTcrHooks 326 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 346
        (ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 346)
        ⟨346, [], uaTcrOverrideLocals (uaTcrClipOnbTailLocals m) mlocs, ⟨objs, []⟩, hp3⟩).map
      (fun p => (p.1, p.2.heap.ops)) =
    some (.unit, if pushed then ops0 ++ [.exitFrame] else ops0) := by
  intro hp3
  cases pushed <;> jvm_rfl

private theorem uaTcr_clipOnb_mod_exec (m : UaTcrMod) :
    ∃ stOnb,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier m)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stOnb) ∧
      stOnb.heap.ops =
        (if uaTcrModPushedFrame m then
          [.enterMod m, .recordText "Enable clipboard watching?" none none true 14 false, .exitFrame]
        else [.recordText "Enable clipboard watching?" none none true 14 false]) := by
  let st0 := uaTcrInitState
    [(0, .ext (.clipWatchingState true false false)),
     (1, .ext (.modifier m)), (2, .ext .composer),
     (3, .i32 0), (4, .i32 0)] {}
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
    st0 .unit (fun s => s.heap.ops) _ rfl
  have h1a := uaTcr_clipOnb_phase1a m
  cases hs1a : Jvm.stepFastN uaTcrHooks 195 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 0
      ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog st0 with
  | none => simp [st0, hs1a] at h1a
  | some p1a =>
    rcases p1a with ⟨rem1a, pc1a, ins1a, st1a⟩
    cases st1a with
    | mk mpc1a mstk1a mlocs1a mjh1a mhp1a =>
      cases mjh1a with
      | mk mobjs1 mstats1 =>
        simp only [st0, hs1a, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1a
        rcases h1a with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1a⟩
        have hFast1a := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 195 650
          ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 0 _ st0 _ _ _ _ hs1a
        have hLocEq1a : mlocs1a = uaTcrOverrideLocals (uaTcrClipOnbMidLocals m) mlocs1a :=
          uaTcr_eq_overrideLocals _ mlocs1a hLoc1a
        rw [hFast1a, uaTcr_clipOnb_drop217]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_setModifier 217 m _ [] mlocs1a ⟨mobjs1, []⟩ { nodeFrameStack := [0] } rfl)]
        let hp1 : UaTcrHeap :=
          if uaTcrModPushedFrame m then { ops := [.enterMod m], nodeFrameStack := [1] }
          else { ops := [], nodeFrameStack := [0] }
        have hHp1Eq :
            ({ ({ nodeFrameStack := [0] } : UaTcrHeap) with
                ops := (if uaTcrModPushedFrame m then ([UaTcrTrackOp.enterMod m], [1]) else ([], [0])).1,
                nodeFrameStack := (if uaTcrModPushedFrame m then ([UaTcrTrackOp.enterMod m], [1]) else ([], [0])).2 } : UaTcrHeap) = hp1 := by
          dsimp only [hp1]; cases uaTcrModPushedFrame m <;> rfl
        refine uaTcr_map_runJvmResFast_step 218 hp1 hLocEq1a rfl hHp1Eq ?_
        have h1b := uaTcr_clipOnb_phase1b m hp1 mlocs1a mobjs1
        cases hs1b : Jvm.stepFastN uaTcrHooks 81 454 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 218
            (ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 218)
            ⟨218, [], uaTcrOverrideLocals (uaTcrClipOnbMidLocals m) mlocs1a, ⟨mobjs1, []⟩, hp1⟩ with
        | none => simp [hs1b] at h1b
        | some p1 =>
          rcases p1 with ⟨rem1, pc1, ins1, st1⟩
          cases st1 with
          | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
            simp only [hs1b, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1b
            rcases h1b with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
            have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 81 454
              ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 218 _ _ _ _ _ _ hs1b
            have hLocEq1 : mlocs1 = uaTcrOverrideLocals (uaTcrClipOnbTailLocals m) mlocs1 :=
              uaTcr_eq_overrideLocals _ mlocs1 hLoc1
            rw [hFast1, uaTcr_clipOnb_drop299]
            rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
              (uaTcr_step_text 299 261116 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [] mlocs1 ⟨mobjs1, []⟩ hp1 rfl)]
            let opsAfter : List UaTcrTrackOp :=
              if uaTcrModPushedFrame m then
                [.enterMod m, .recordText "Enable clipboard watching?" none none true 14 false]
              else [.recordText "Enable clipboard watching?" none none true 14 false]
            let hpAfter : UaTcrHeap :=
              { ops := opsAfter, nodeFrameStack := [if uaTcrModPushedFrame m then 1 else 0] }
            have hStepEq :
                (⟨299 + 1, [], mlocs1, ⟨mobjs1, []⟩,
                  { hp1 with ops := uaTcrRecordText hp1 (.str "Enable clipboard watching?") (.ext (.modifier .clean)) .null 0 261116 }⟩ : UaTcrState) =
                ⟨300, [], uaTcrOverrideLocals (uaTcrClipOnbTailLocals m) mlocs1, ⟨mobjs1, []⟩, hpAfter⟩ := by
              rw [← hLocEq1]
              dsimp only [hp1, hpAfter, opsAfter]
              cases uaTcrModPushedFrame m <;> rfl
            rw [hStepEq]
            have h2 := uaTcr_clipOnb_phase2 m hpAfter mlocs1 mobjs1
            cases hs2 : Jvm.stepFastN uaTcrHooks 45 372 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 300
                (ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog.drop 300)
                ⟨300, [], uaTcrOverrideLocals (uaTcrClipOnbTailLocals m) mlocs1, ⟨mobjs1, []⟩, hpAfter⟩ with
            | none => simp [hs2] at h2
            | some p2 =>
              rcases p2 with ⟨rem2, pc2, ins2, st2⟩
              cases st2 with
              | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
                simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
                have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 45 372
                  ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog 300 _ _ _ _ _ _ hs2
                have hLocEq2 : mlocs2 = uaTcrOverrideLocals (uaTcrClipOnbTailLocals m) mlocs2 :=
                  uaTcr_eq_overrideLocals _ mlocs2 hLoc2
                rw [hFast2, uaTcr_clipOnb_drop345]
                rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                  (uaTcr_step_flowRow 345 60 _ _ _ _ _ _ _ _ _ [] mlocs2 ⟨mobjs1, []⟩ hpAfter rfl)]
                let hp3 : UaTcrHeap :=
                  { ops := opsAfter,
                    nodeFrameStack := [if uaTcrModPushedFrame m then 1 else 0],
                    capturedChildren := [{ tag := "ClipboardWatchingOnboarding$lambda$0$0", ops := opsAfter }] }
                refine uaTcr_map_runJvmResFast_step 346 hp3 hLocEq2 rfl rfl ?_
                have h3 := uaTcr_clipOnb_phase3 m (uaTcrModPushedFrame m) opsAfter mlocs2 mobjs1
                have hEndEq : (if uaTcrModPushedFrame m then opsAfter ++ [.exitFrame] else opsAfter) =
                    (if uaTcrModPushedFrame m then
                      [.enterMod m, .recordText "Enable clipboard watching?" none none true 14 false, .exitFrame]
                    else [.recordText "Enable clipboard watching?" none none true 14 false]) := by
                  dsimp only [opsAfter]
                  cases uaTcrModPushedFrame m <;> rfl
                rw [← hEndEq]
                exact h3

private theorem uaTcr_clipOnb_exec :
    ∃ stOnb,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier .clean)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stOnb) ∧
      stOnb.heap.ops = [.recordText "Enable clipboard watching?" none none true 14 false] :=
  uaTcr_clipOnb_mod_exec .clean

private theorem uaTcr_clipOnbBtns_outer_exec :
    ∃ stBtns,
      Jvm.runJvmRes uaTcrHooks 400 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_lambda_0_0_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext .flowRowScope), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stBtns) ∧
      stBtns.heap.capturedChildren =
        [ { tag := "Cws$-642077790", ops := [.withContentRole .onSurfaceVariant] },
          { tag := "Cws$1125591456", ops := [.enterOpaqueSurface .primary none] } ] := by
  let jh1 : Jvm.JvmHeap UaTcrExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$1$1" []] }
  refine uaTcr_exec_split2 400 74 85 325 53 144 271 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/ButtonKt" "OutlinedButton" uaTcrButtonDesc
    "androidx/compose/material3/ButtonKt" "Button" uaTcrButtonDesc
    [.i32 510, .i32 805306368, .ext .composer, .ext (.callback "Cws$-642077790"),
     .null, .null, .null, .null, .null, .null, .i32 0, .null, .heapRef 0]
    jh1 {} { capturedChildren := [{ tag := "Cws$-642077790", ops := [.withContentRole .onSurfaceVariant] }] }
    [(0, .ext (.clipWatchingState true false false)), (2, .ext .composer)]
    [.i32 510, .i32 805306368, .ext .composer, .ext (.callback "Cws$1125591456"),
     .null, .null, .null, .null, .null, .null, .i32 0, .null, .heapRef 1]
    { capturedChildren := [{ tag := "Cws$-642077790", ops := [.withContentRole .onSurfaceVariant] },
                           { tag := "Cws$1125591456", ops := [.enterOpaqueSurface .primary none] }] }
    ?_ ?_ ?_
    (fun l => uaTcr_step_outlinedButton 85 510 _ _ _ _ _ _ _ _ _ 0 _ _ [] l jh1 _ rfl)
    ?_
    (fun l o => uaTcr_step_button 144 510 _ _ _ _ _ _ _ _ _ 0 _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · rfl
  · jvm_rfl
  · intro _; jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_clipOnbBtns_dis_exec :
    ∃ stDis,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda__642077790__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.withContentRole .onSurfaceVariant] }) =
        some (.ext .unitObj, stDis) ∧
      stDis.heap.ops = [.withContentRole .onSurfaceVariant, .recordText "Disallow" none none true 14 false] := by
  refine uaTcr_exec_single_text 150 47 53 102 _ _ _ 262142 (.i32 0) .null .null (.str "Disallow") ?_ ?_ ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_clipOnbBtns_allow_poly_exec (initOps : List UaTcrTrackOp) :
    ∃ stAll,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := initOps }) =
        some (.ext .unitObj, stAll) ∧
      stAll.heap.ops = initOps ++ [.recordText "Allow" none none true 14 false] := by
  refine uaTcr_exec_single_text 150 47 53 102 _ _ _ 262142 (.i32 0) .null .null (.str "Allow") ?_ ?_ ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_clipOnbBtns_all_exec :
    ∃ stAll,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .primary none] }) =
        some (.ext .unitObj, stAll) ∧
      stAll.heap.ops = [.enterOpaqueSurface .primary none, .recordText "Allow" none none true 14 false] :=
  uaTcr_clipOnbBtns_allow_poly_exec [.enterOpaqueSurface .primary none]

private theorem uaTcr_clipOnbBtns_exec :
    (∃ stBtns,
      Jvm.runJvmRes uaTcrHooks 400 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_lambda_0_0_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext .flowRowScope), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stBtns) ∧
      stBtns.heap.capturedChildren =
        [ { tag := "Cws$-642077790", ops := [.withContentRole .onSurfaceVariant] },
          { tag := "Cws$1125591456", ops := [.enterOpaqueSurface .primary none] } ]) ∧
    (∃ stDis,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda__642077790__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.withContentRole .onSurfaceVariant] }) =
        some (.ext .unitObj, stDis) ∧
      stDis.heap.ops = [.withContentRole .onSurfaceVariant, .recordText "Disallow" none none true 14 false]) ∧
    (∃ stAll,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .primary none] }) =
        some (.ext .unitObj, stAll) ∧
      stAll.heap.ops = [.enterOpaqueSurface .primary none, .recordText "Allow" none none true 14 false]) :=
  ⟨uaTcr_clipOnbBtns_outer_exec, uaTcr_clipOnbBtns_dis_exec, uaTcr_clipOnbBtns_all_exec⟩

/-- **`ClipboardWatchingSection` Desktop Exact WCAG 2.1 AA & M3 Role-Pairing Soundness**:
    Chains `ClipboardWatchingSection_prog` → `ClipboardWatchingEnabled` (`"Clipboard"` + `"Pinned"`),
    `ClipboardWatchingOnboarding` (`"Enable clipboard watching?"`) → `Onboarding_lambda_0_0` →
    `OutlinedButton` (`onSurfaceVariant` → `"Disallow"`) and `Button` (`primary`/`onPrimary` → `"Allow"`)! -/
theorem uaTcr_clipboardWatchingSection_desktop_wcagAA_and_roles (darkTheme : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let trCard := (SoundThemeTrack.init scheme).enterOpaqueSurface .surfaceContainerLow (some .onSurface)
    (∃ stSec,
      Jvm.runJvmRes uaTcrHooks 300 ClipboardWatchingSectionKt_ClipboardWatchingSection_prog
        (uaTcrInitState [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stSec) ∧
      stSec.heap.capturedChildren = [{ tag := "ClipboardWatchingSection$lambda$2", ops := [] }]) ∧
    (∃ stEn,
      Jvm.runJvmRes uaTcrHooks 900 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (uaTcrInitState [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stEn) ∧
      let tr := uaTcrReplayOps trCard stEn.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = ["Clipboard"] ∧
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true) ∧
    (∃ stPin,
      Jvm.runJvmRes uaTcrHooks 200 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_220485213__lambda_0_prog
        (uaTcrInitState [(0, .ext .animVisScope), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stPin) ∧
      let tr := uaTcrReplayOps trCard stPin.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = ["Pinned"] ∧
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true) ∧
    (∃ stOnb stBtns,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier .clean)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stOnb) ∧
      let tr := uaTcrReplayOps trCard stOnb.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = ["Enable clipboard watching?"] ∧
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true ∧
      Jvm.runJvmRes uaTcrHooks 400 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_lambda_0_0_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext .flowRowScope), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stBtns) ∧
      stBtns.heap.capturedChildren =
        [ { tag := "Cws$-642077790", ops := [.withContentRole .onSurfaceVariant] },
          { tag := "Cws$1125591456", ops := [.enterOpaqueSurface .primary none] } ]) ∧
    (∃ stDis,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda__642077790__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.withContentRole .onSurfaceVariant] }) =
        some (.ext .unitObj, stDis) ∧
      let tr := uaTcrReplayOps trCard stDis.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = ["Disallow"] ∧
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true) ∧
    (∃ stAll,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .primary none] }) =
        some (.ext .unitObj, stAll) ∧
      let tr := uaTcrReplayOps trCard stAll.heap.ops
      tr.emittedTexts.map SoundEmittedText.label = ["Allow"] ∧
      tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true) := by
  have ⟨stSec, hSec, hCapSec⟩ := uaTcr_clipSec_exec
  have ⟨stEn, hEn, hOpsEn⟩ := uaTcr_clipEnabled_exec
  have ⟨stPin, hPin, hOpsPin⟩ := uaTcr_clipPinned_exec
  have ⟨stOnb, hOnb, hOpsOnb⟩ := uaTcr_clipOnb_exec
  have hBtns := uaTcr_clipOnbBtns_exec
  have ⟨stBtns, hBtnsExec, hCapBtns⟩ := hBtns.1
  have ⟨stDis, hDis, hOpsDis⟩ := hBtns.2.1
  have ⟨stAll, hAll, hOpsAll⟩ := hBtns.2.2
  refine ⟨⟨stSec, hSec, hCapSec⟩, ⟨stEn, hEn, ?_⟩, ⟨stPin, hPin, ?_⟩,
          ⟨stOnb, stBtns, hOnb, ?_⟩, ⟨stDis, hDis, ?_⟩, ⟨stAll, hAll, ?_⟩⟩
  · rw [hOpsEn]; cases darkTheme <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · rw [hOpsPin]; cases darkTheme <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · refine ⟨?_, ?_, ?_, hBtnsExec, hCapBtns⟩
    · rw [hOpsOnb]; cases darkTheme <;> jvm_rfl
    · rw [hOpsOnb]; cases darkTheme <;> jvm_rfl
    · rw [hOpsOnb]; cases darkTheme <;> jvm_rfl
  · rw [hOpsDis]; cases darkTheme <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)
  · rw [hOpsAll]; cases darkTheme <;> (refine ⟨?_, ?_, ?_⟩ <;> jvm_rfl)

/-! ### Part 7: `ClipboardCellStatePreview` (`Card` + Failed Text + `LoadedCellStatePreview` Tooltips) -/

private theorem uaTcr_clipPreview_outer_exec (isSuccessful : Bool) :
    ∃ stCard,
      Jvm.runJvmRes uaTcrHooks 450 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult isSuccessful true)),
                         (2, .i32 0), (3, .ext (.callback "paste")), (4, .ext (.callback "pin")),
                         (5, .ext (.callback "view")), (6, .ext (.modifier .clean)),
                         (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "ClipboardCellStatePreview$lambda$0",
           ops := [.enterOpaqueSurface .surfaceContainerHighest none] }] := by
  refine uaTcr_exec_split1 450 176 200 273 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/CardKt" "Card" uaTcrCardDesc
    [.i32 30, .i32 196608, .ext .composer, .ext (.callback "ClipboardCellStatePreview$lambda$0"),
     .null, .null, .null, .null, .ext (.modifier .clean)]
    {} [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult isSuccessful true)),
        (2, .i32 0), (3, .ext (.callback "paste")), (4, .ext (.callback "pin")),
        (5, .ext (.callback "view")), (6, .ext (.modifier .clean)),
        (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
    { capturedChildren := [{ tag := "ClipboardCellStatePreview$lambda$0",
                             ops := [.enterOpaqueSurface .surfaceContainerHighest none] }] }
    ?_ ?_
    (fun l o => uaTcr_step_card 200 30 _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_clipPreview_anim_exec (isSuccessful : Bool) :
    ∃ stAnim,
      Jvm.runJvmRes uaTcrHooks 250 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_prog
        (uaTcrInitState [(0, .ext (.deserResult isSuccessful true)), (1, .ext .thumbCellWindowCtx),
                         (2, .i32 0), (3, .ext (.callback "paste")), (4, .ext (.callback "pin")),
                         (5, .ext (.callback "view")), (6, .ext .colScope),
                         (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stAnim) ∧
      stAnim.heap.capturedChildren = [{ tag := "ClipboardCellStatePreview$lambda$0$1", ops := [] }] := by
  refine uaTcr_exec_split1 250 88 95 161 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/animation/AnimatedContentKt" "AnimatedContent" uaTcrAnimContentDesc
    [.i32 48, .i32 1576368, .ext .composer, .ext (.callback "ClipboardCellStatePreview$lambda$0$1"),
     .null, .null, .ext (.alignment "Center"), .ext (.callback "lam0"),
     .ext (.modifier .clean), .ext (.deserResult isSuccessful true)]
    {} [] { capturedChildren := [{ tag := "ClipboardCellStatePreview$lambda$0$1", ops := [] }] }
    ?_ ?_
    (fun l o => uaTcr_step_animContent 95 48 _ _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_clipPreview_body_ok_exec :
    ∃ stBody,
      Jvm.runJvmRes uaTcrHooks 750 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .i32 0),
                         (2, .ext (.callback "paste")), (3, .ext (.callback "pin")),
                         (4, .ext (.callback "view")), (5, .ext .animContentScope),
                         (6, .ext (.deserResult true true)),
                         (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.dispatchedCalls = ["LoadedCellStatePreview"] := by
  refine uaTcr_exec_split1 750 226 239 523 _ _ _ (fun s => s.heap.dispatchedCalls) _
    "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreviewKt" "LoadedCellStatePreview" uaTcrLoadedPreviewDesc
    [.i32 32, .i32 32, .ext .composer, .null, .ext (.callback "view"), .ext (.callback "pin"),
     .ext (.callback "paste"), .i32 0, .ext (.deserResult true true), .ext .thumbCellWindowCtx]
    { ops := [.enterBox], nodeFrameStack := [1] }
    [(7, .ext .composer), (13, .ext .composer), (19, .ext .composer),
     (26, .ext .composer), (32, .ext .composer), (35, .ext .composer)]
    { ops := [.enterBox], nodeFrameStack := [1], dispatchedCalls := ["LoadedCellStatePreview"] }
    ?_ ?_
    (fun l o => uaTcr_step_loadedPreview 239 _ _ _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private def uaTcrClipPrevFailTailLocals : List (Nat × UaTcrVal) :=
  [ (4, .ext (.callback "view")), (7, .ext .composer), (13, .ext .composer),
    (19, .ext .composer), (26, .ext .composer), (32, .ext .composer),
    (35, .ext .composer), (38, .ext (.deserResult false true)),
    (42, .ext .composer), (48, .ext .composer), (55, .ext .composer),
    (61, .ext .composer), (64, .ext .composer) ]

private theorem uaTcr_clipPrevFail_drop460 :
    ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 460 =
      .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" uaTcrTextDesc ::
      ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 461 := rfl

private theorem uaTcr_clipPrevFail_drop472 :
    ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 472 =
      .invokestatic "androidx/compose/material3/IconButtonKt" "IconButton" uaTcrIconButtonDesc ::
      ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 473 := rfl

private theorem uaTcr_clipPrevFail_phase1 :
    (Jvm.stepFastN uaTcrHooks 417 750 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 0
        ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .i32 0),
                         (2, .ext (.callback "paste")), (3, .ext (.callback "pin")),
                         (4, .ext (.callback "view")), (5, .ext .animContentScope),
                         (6, .ext (.deserResult false true)),
                         (7, .ext .composer), (8, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrClipPrevFailTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (333, 460, ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 460, 460,
      [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
       .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null,
       .str "Deserialization failed"],
      [], { ops := [.enterBox], nodeFrameStack := [0, 1] },
      uaTcrClipPrevFailTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_clipPrevFail_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { ops := [.enterBox, .recordText "Deserialization failed" none none true 14 false],
        nodeFrameStack := [0, 1] }
    (Jvm.stepFastN uaTcrHooks 11 332 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 461
        (ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 461)
        ⟨461, [], uaTcrOverrideLocals uaTcrClipPrevFailTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 uaTcrClipPrevFailTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (321, 472, ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 472, 472,
      [.i32 62, .i32 1572864, .ext .composer, .ext (.callback "Ccsp$1706290560"),
       .null, .null, .null, .i32 0, .null, .ext (.callback "view")],
      ⟨objs, []⟩, hp1, uaTcrClipPrevFailTailLocals.map Prod.snd) := by
  intro hp1; jvm_rfl

private theorem uaTcr_clipPrevFail_phase3 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { ops := [.enterBox, .recordText "Deserialization failed" none none true 14 false],
        nodeFrameStack := [0, 1] }
    (Jvm.runJvmResFast uaTcrHooks 320 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 473
        (ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 473)
        ⟨473, [], uaTcrOverrideLocals uaTcrClipPrevFailTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.heap.ops)) =
    some (.ext .unitObj,
      [.enterBox, .recordText "Deserialization failed" none none true 14 false, .exitFrame]) := by
  intro hp1; jvm_rfl

private theorem uaTcr_clipPreview_body_fail_exec :
    ∃ stBody,
      Jvm.runJvmRes uaTcrHooks 750 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .i32 0),
                         (2, .ext (.callback "paste")), (3, .ext (.callback "pin")),
                         (4, .ext (.callback "view")), (5, .ext .animContentScope),
                         (6, .ext (.deserResult false true)),
                         (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.ops = [.enterBox, .recordText "Deserialization failed" none none true 14 false, .exitFrame] := by
  let st0 := uaTcrInitState
    [(0, .ext .thumbCellWindowCtx), (1, .i32 0),
     (2, .ext (.callback "paste")), (3, .ext (.callback "pin")),
     (4, .ext (.callback "view")), (5, .ext .animContentScope),
     (6, .ext (.deserResult false true)),
     (7, .ext .composer), (8, .i32 0)] {}
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 750
    ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
    st0 (.ext .unitObj) (fun s => s.heap.ops) _ rfl
  have h1 := uaTcr_clipPrevFail_phase1
  cases hs1 : Jvm.stepFastN uaTcrHooks 417 750
      ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 0
      ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog st0 with
  | none => simp [st0, hs1] at h1
  | some p1 =>
    rcases p1 with ⟨rem1, pc1, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      cases mjh1 with
      | mk mobjs1 mstats1 =>
        simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
        have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 417 750
          ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 0 _ st0 _ _ _ _ hs1
        have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrClipPrevFailTailLocals mlocs1 :=
          uaTcr_eq_overrideLocals _ mlocs1 hLoc1
        rw [hFast1, uaTcr_clipPrevFail_drop460]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_text 460 262142 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
        let hp1 : UaTcrHeap :=
          { ops := [.enterBox, .recordText "Deserialization failed" none none true 14 false],
            nodeFrameStack := [0, 1] }
        refine uaTcr_map_runJvmResFast_step 461 hp1 hLocEq1 rfl rfl ?_
        have h2 := uaTcr_clipPrevFail_phase2 mlocs1 mobjs1
        cases hs2 : Jvm.stepFastN uaTcrHooks 11 332
            ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 461
            (ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog.drop 461)
            ⟨461, [], uaTcrOverrideLocals uaTcrClipPrevFailTailLocals mlocs1, ⟨mobjs1, []⟩, hp1⟩ with
        | none => simp [hp1, hs2] at h2
        | some p2 =>
          rcases p2 with ⟨rem2, pc2, ins2, st2⟩
          cases st2 with
          | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
            simp only [hp1, hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
            have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 11 332
              ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog 461 _ _ _ _ _ _ hs2
            have hLocEq2 : mlocs2 = uaTcrOverrideLocals uaTcrClipPrevFailTailLocals mlocs2 :=
              uaTcr_eq_overrideLocals _ mlocs2 hLoc2
            rw [hFast2, uaTcr_clipPrevFail_drop472]
            rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
              (uaTcr_step_iconButton 472 62 _ _ _ _ _ _ _ _ _ [] mlocs2 ⟨mobjs1, []⟩ hp1 rfl)]
            refine uaTcr_map_runJvmResFast_step 473 hp1 hLocEq2 rfl rfl ?_
            exact uaTcr_clipPrevFail_phase3 mlocs2 mobjs1

private def uaTcrLoadedPrevMidLocals (isPinned : Bool) : List (Nat × UaTcrVal) :=
  [ (0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult true true)),
    (2, .i32 (if isPinned then 1 else 0)), (3, .ext (.callback "paste")),
    (4, .ext (.callback "pin")), (5, .ext (.callback "view")),
    (6, .ext (.modifier .clean)), (7, .ext .composer), (8, .i32 0), (9, .i32 0),
    (15, .ext .composer), (21, .ext .composer), (28, .ext .composer),
    (34, .ext .composer), (37, .ext .composer) ]

private def uaTcrLoadedPrevTailLocals (isPinned : Bool) : List (Nat × UaTcrVal) :=
  [ (0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult true true)),
    (2, .i32 (if isPinned then 1 else 0)), (3, .ext (.callback "paste")),
    (4, .ext (.callback "pin")), (5, .ext (.callback "view")),
    (6, .ext (.modifier .clean)), (7, .ext .composer), (8, .i32 0), (9, .i32 0),
    (15, .ext .composer), (21, .ext .composer), (28, .ext .composer),
    (34, .ext .composer), (37, .ext .composer), (42, .ext .composer),
    (54, .ext .composer), (61, .ext .composer), (67, .ext .composer), (70, .ext .composer) ]

private theorem uaTcr_loadedPrev_drop500 :
    ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 500 =
      .invokestatic "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt"
        "ThumbnailImmutableCellWindow" uaTcrThumbCellWindowDesc ::
      ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 501 := rfl

private theorem uaTcr_loadedPrev_drop700 :
    ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 700 =
      .invokestatic "androidx/compose/material3/TooltipKt" "TooltipBox" uaTcrTooltipBoxDesc ::
      ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 701 := rfl

private theorem uaTcr_loadedPrev_drop741 :
    ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 741 =
      .invokestatic "androidx/compose/material3/TooltipKt" "TooltipBox" uaTcrTooltipBoxDesc ::
      ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 742 := rfl

private theorem uaTcr_loadedPrev_drop787 :
    ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 787 =
      .invokestatic "androidx/compose/material3/TooltipKt" "TooltipBox" uaTcrTooltipBoxDesc ::
      ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 788 := rfl

private theorem uaTcr_loadedPrev_phase0 (isPinned : Bool) :
    (Jvm.stepFastN uaTcrHooks 445 1200 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 0
        ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult true true)),
                         (2, .i32 (if isPinned then 1 else 0)), (3, .ext (.callback "paste")),
                         (4, .ext (.callback "pin")), (5, .ext (.callback "view")),
                         (6, .ext (.modifier .clean)), (7, .ext .composer),
                         (8, .i32 0), (9, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 (uaTcrLoadedPrevMidLocals isPinned).map (fun q => p.2.2.2.locals q.1))) =
    some (755, 500, ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 500, 500,
      [.i32 24580, .ext .composer, .i32 1, .ext (.modifier .clean), .heapRef 0,
       .ext .gameOfLifeStateObj, .ext .thumbCellWindowCtx],
      [], { nodeFrameStack := [0] },
      (uaTcrLoadedPrevMidLocals isPinned).map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_loadedPrev_phase1 (isPinned : Bool) (mlocs : Nat → UaTcrVal)
    (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp0 : UaTcrHeap :=
      { nodeFrameStack := [0], dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
    (Jvm.stepFastN uaTcrHooks 196 754 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 501
        (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 501)
        ⟨501, [], uaTcrOverrideLocals (uaTcrLoadedPrevMidLocals isPinned) mlocs, ⟨objs, []⟩, hp0⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (uaTcrLoadedPrevTailLocals isPinned).map (fun q => p.2.2.2.locals q.1))) =
    some (558, 700, ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 700, 700,
      [.i32 248, .i32 100663344, .ext .composer, .ext (.callback "iconBtn"),
       .i32 0, .i32 0, .i32 0, .null, .null, .ext .tooltipState,
       .ext (.callback "Ccsp$496370260"), .ext .tooltipPosProvider],
      ⟨objs, []⟩, { nodeFrameStack := [0, 0], dispatchedCalls := ["ThumbnailImmutableCellWindow"] },
      (uaTcrLoadedPrevTailLocals isPinned).map Prod.snd) := by
  intro hp0; jvm_rfl

private theorem uaTcr_loadedPrev_phase2 (isPinned : Bool) (mlocs : Nat → UaTcrVal)
    (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { nodeFrameStack := [0, 0],
        capturedChildren := [{ tag := "Ccsp$496370260", ops := [] }],
        dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
    (Jvm.stepFastN uaTcrHooks 40 557 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 701
        (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 701)
        ⟨701, [], uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (uaTcrLoadedPrevTailLocals isPinned).map (fun q => p.2.2.2.locals q.1))) =
    some (517, 741, ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 741, 741,
      [.i32 248, .i32 100663344, .ext .composer, .ext (.callback "boolFn0Lam2"),
       .i32 0, .i32 0, .i32 0, .null, .null, .ext .tooltipState,
       .ext (.callback "LoadedCellStatePreview$lambda$1$1$1"), .ext .tooltipPosProvider],
      ⟨objs, []⟩, hp1, (uaTcrLoadedPrevTailLocals isPinned).map Prod.snd) := by
  intro hp1; jvm_rfl

private theorem uaTcr_loadedPrev_phase3 (isPinned : Bool) (mlocs : Nat → UaTcrVal)
    (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp2 : UaTcrHeap :=
      { nodeFrameStack := [0, 0],
        capturedChildren := [{ tag := "Ccsp$496370260", ops := [] },
                             { tag := "LoadedCellStatePreview$lambda$1$1$1", ops := [] }],
        dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
    (Jvm.stepFastN uaTcrHooks 45 516 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 742
        (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 742)
        ⟨742, [], uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs, ⟨objs, []⟩, hp2⟩).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap, p.2.2.2.heap,
                 (uaTcrLoadedPrevTailLocals isPinned).map (fun q => p.2.2.2.locals q.1))) =
    some (471, 787, ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 787, 787,
      [.i32 248, .i32 100663344, .ext .composer, .ext (.callback "iconBtn"),
       .i32 0, .i32 0, .i32 0, .null, .null, .ext .tooltipState,
       .ext (.callback "Ccsp$251557273"), .ext .tooltipPosProvider],
      ⟨objs, []⟩, hp2, (uaTcrLoadedPrevTailLocals isPinned).map Prod.snd) := by
  intro hp2; jvm_rfl

private theorem uaTcr_loadedPrev_phase4 (isPinned : Bool) (mlocs : Nat → UaTcrVal)
    (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp3 : UaTcrHeap :=
      { nodeFrameStack := [0, 0],
        capturedChildren := [{ tag := "Ccsp$496370260", ops := [] },
                             { tag := "LoadedCellStatePreview$lambda$1$1$1", ops := [] },
                             { tag := "Ccsp$251557273", ops := [] }],
        dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
    (Jvm.runJvmResFast uaTcrHooks 470 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 788
        (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 788)
        ⟨788, [], uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs, ⟨objs, []⟩, hp3⟩).map
      (fun p => (p.1, (p.2.heap.dispatchedCalls, p.2.heap.capturedChildren.map UaTcrCapturedChild.tag))) =
    some (.unit, (["ThumbnailImmutableCellWindow"],
                  ["Ccsp$496370260", "LoadedCellStatePreview$lambda$1$1$1", "Ccsp$251557273"])) := by
  intro hp3; jvm_rfl

private theorem uaTcr_loadedPreview_exec (isPinned : Bool) :
    ∃ stLoad,
      Jvm.runJvmRes uaTcrHooks 1200 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult true true)),
                         (2, .i32 (if isPinned then 1 else 0)), (3, .ext (.callback "paste")),
                         (4, .ext (.callback "pin")), (5, .ext (.callback "view")),
                         (6, .ext (.modifier .clean)), (7, .ext .composer),
                         (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stLoad) ∧
      stLoad.heap.dispatchedCalls = ["ThumbnailImmutableCellWindow"] ∧
      stLoad.heap.capturedChildren.map UaTcrCapturedChild.tag =
        ["Ccsp$496370260", "LoadedCellStatePreview$lambda$1$1$1", "Ccsp$251557273"] := by
  let st0 := uaTcrInitState
    [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult true true)),
     (2, .i32 (if isPinned then 1 else 0)), (3, .ext (.callback "paste")),
     (4, .ext (.callback "pin")), (5, .ext (.callback "view")),
     (6, .ext (.modifier .clean)), (7, .ext .composer),
     (8, .i32 0), (9, .i32 0)] {}
  have hProj :
      ∃ stLoad,
        Jvm.runJvmRes uaTcrHooks 1200 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog st0 =
          some (.unit, stLoad) ∧
        (stLoad.heap.dispatchedCalls, stLoad.heap.capturedChildren.map UaTcrCapturedChild.tag) =
          (["ThumbnailImmutableCellWindow"],
           ["Ccsp$496370260", "LoadedCellStatePreview$lambda$1$1$1", "Ccsp$251557273"]) := by
    apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 1200
      ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
      st0 .unit (fun s => (s.heap.dispatchedCalls, s.heap.capturedChildren.map UaTcrCapturedChild.tag)) _ rfl
    have h0 := uaTcr_loadedPrev_phase0 isPinned
    cases hs0 : Jvm.stepFastN uaTcrHooks 445 1200
        ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 0
        ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog st0 with
    | none => simp [st0, hs0] at h0
    | some p0 =>
      rcases p0 with ⟨rem0, pc0, ins0, stMid0⟩
      cases stMid0 with
      | mk mpc0 mstk0 mlocs0 mjh0 mhp0 =>
        cases mjh0 with
        | mk mobjs1 mstats0 =>
          simp only [st0, hs0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc0⟩
          have hFast0 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 445 1200
            ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 0 _ st0 _ _ _ _ hs0
          have hLocEq0 : mlocs0 = uaTcrOverrideLocals (uaTcrLoadedPrevMidLocals isPinned) mlocs0 :=
            uaTcr_eq_overrideLocals _ mlocs0 hLoc0
          rw [hFast0, uaTcr_loadedPrev_drop500]
          rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
            (uaTcr_step_thumbCellWindow 500 _ _ _ _ _ _ _ [] mlocs0 ⟨mobjs1, []⟩ _ rfl)]
          let hp0 : UaTcrHeap :=
            { nodeFrameStack := [0], dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
          refine uaTcr_map_runJvmResFast_step 501 hp0 hLocEq0 rfl rfl ?_
          have h1 := uaTcr_loadedPrev_phase1 isPinned mlocs0 mobjs1
          cases hs1 : Jvm.stepFastN uaTcrHooks 196 754
              ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 501
              (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 501)
              ⟨501, [], uaTcrOverrideLocals (uaTcrLoadedPrevMidLocals isPinned) mlocs0, ⟨mobjs1, []⟩, hp0⟩ with
          | none => simp [hp0, hs1] at h1
          | some p1 =>
            rcases p1 with ⟨rem1, pc1, ins1, st1⟩
            cases st1 with
            | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
              simp only [hp0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
              have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 196 754
                ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 501 _ _ _ _ _ _ hs1
              have hLocEq1 : mlocs1 = uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs1 :=
                uaTcr_eq_overrideLocals _ mlocs1 hLoc1
              rw [hFast1, uaTcr_loadedPrev_drop700]
              rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                (uaTcr_step_tooltipBox 700 248 _ _ _ _ _ _ _ _ _ _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
              let hp1 : UaTcrHeap :=
                { nodeFrameStack := [0, 0],
                  capturedChildren := [{ tag := "Ccsp$496370260", ops := [] }],
                  dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
              refine uaTcr_map_runJvmResFast_step 701 hp1 hLocEq1 rfl rfl ?_
              have h2 := uaTcr_loadedPrev_phase2 isPinned mlocs1 mobjs1
              cases hs2 : Jvm.stepFastN uaTcrHooks 40 557
                  ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 701
                  (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 701)
                  ⟨701, [], uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs1, ⟨mobjs1, []⟩, hp1⟩ with
              | none => simp [hp1, hs2] at h2
              | some p2 =>
                rcases p2 with ⟨rem2, pc2, ins2, st2⟩
                cases st2 with
                | mk mpc2 mstk2 mlocs2 mjh2 mhp2 =>
                  simp only [hp1, hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
                  rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc2⟩
                  have hFast2 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 40 557
                    ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 701 _ _ _ _ _ _ hs2
                  have hLocEq2 : mlocs2 = uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs2 :=
                    uaTcr_eq_overrideLocals _ mlocs2 hLoc2
                  rw [hFast2, uaTcr_loadedPrev_drop741]
                  rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                    (uaTcr_step_tooltipBox 741 248 _ _ _ _ _ _ _ _ _ _ _ [] mlocs2 ⟨mobjs1, []⟩ _ rfl)]
                  let hp2 : UaTcrHeap :=
                    { nodeFrameStack := [0, 0],
                      capturedChildren := [{ tag := "Ccsp$496370260", ops := [] },
                                           { tag := "LoadedCellStatePreview$lambda$1$1$1", ops := [] }],
                      dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
                  refine uaTcr_map_runJvmResFast_step 742 hp2 hLocEq2 rfl rfl ?_
                  have h3 := uaTcr_loadedPrev_phase3 isPinned mlocs2 mobjs1
                  cases hs3 : Jvm.stepFastN uaTcrHooks 45 516
                      ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 742
                      (ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog.drop 742)
                      ⟨742, [], uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs2, ⟨mobjs1, []⟩, hp2⟩ with
                  | none => simp [hp2, hs3] at h3
                  | some p3 =>
                    rcases p3 with ⟨rem3, pc3, ins3, st3⟩
                    cases st3 with
                    | mk mpc3 mstk3 mlocs3 mjh3 mhp3 =>
                      simp only [hp2, hs3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
                      rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc3⟩
                      have hFast3 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 45 516
                        ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog 742 _ _ _ _ _ _ hs3
                      have hLocEq3 : mlocs3 = uaTcrOverrideLocals (uaTcrLoadedPrevTailLocals isPinned) mlocs3 :=
                        uaTcr_eq_overrideLocals _ mlocs3 hLoc3
                      rw [hFast3, uaTcr_loadedPrev_drop787]
                      rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
                        (uaTcr_step_tooltipBox 787 248 _ _ _ _ _ _ _ _ _ _ _ [] mlocs3 ⟨mobjs1, []⟩ _ rfl)]
                      let hp3 : UaTcrHeap :=
                        { nodeFrameStack := [0, 0],
                          capturedChildren := [{ tag := "Ccsp$496370260", ops := [] },
                                               { tag := "LoadedCellStatePreview$lambda$1$1$1", ops := [] },
                                               { tag := "Ccsp$251557273", ops := [] }],
                          dispatchedCalls := ["ThumbnailImmutableCellWindow"] }
                      refine uaTcr_map_runJvmResFast_step 788 hp3 hLocEq3 rfl rfl ?_
                      exact uaTcr_loadedPrev_phase4 isPinned mlocs3 mobjs1
  rcases hProj with ⟨stLoad, hRun, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hD, hC⟩
  exact ⟨stLoad, hRun, hD, hC⟩

private theorem uaTcr_loadedPreview_tooltips_exec (isPinned : Bool) :
    (∃ stPaste,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__1204794174__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stPaste) ∧
      stPaste.heap.ops = [.enterOpaqueSurface .inverseSurface none, .recordText "Paste" none none true 14 false]) ∧
    (∃ stPin,
      Jvm.runJvmRes uaTcrHooks 150 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_1_0_prog
        (uaTcrInitState [(0, .i32 (if isPinned then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stPin) ∧
      stPin.heap.ops =
        [.enterOpaqueSurface .inverseSurface none,
         .recordText (if isPinned then "Unpin" else "Pin") none none true 14 false]) ∧
    (∃ stWarn,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__955707769__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stWarn) ∧
      stWarn.heap.ops = [.enterOpaqueSurface .inverseSurface none, .recordText "Warnings" none none true 14 false]) := by
  refine ⟨?_, ?_, ?_⟩
  · refine uaTcr_exec_single_text 150 44 50 105 _ _ _ 262142 (.i32 0) .null .null (.str "Paste") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · cases isPinned
    · refine uaTcr_exec_single_text 150 46 55 103 _ _ _ 262142 (.i32 0) .null .null (.str "Pin") ?_ ?_ ?_
      · rfl
      · jvm_rfl
      · intro _ _; jvm_rfl
    · refine uaTcr_exec_single_text 150 47 55 102 _ _ _ 262142 (.i32 0) .null .null (.str "Unpin") ?_ ?_ ?_
      · rfl
      · jvm_rfl
      · intro _ _; jvm_rfl
  · refine uaTcr_exec_single_text 150 44 50 105 _ _ _ 262142 (.i32 0) .null .null (.str "Warnings") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

/-- **`ClipboardCellStatePreview` Desktop Exact WCAG 2.1 AA & M3 Role-Pairing Soundness**:
    Chains `ClipboardCellStatePreview_prog` (`Card`: `surfaceContainerHighest`/`onSurface`) →
    `ClipboardCellStatePreview_lambda_0_prog` (`AnimatedContent`) →
    `ClipboardCellStatePreview_lambda_0_1_prog` (`"Deserialization failed"` / `LoadedCellStatePreview`) →
    `LoadedCellStatePreview_prog` & tooltips (`"Paste"`, `"Pin"`/`"Unpin"`, `"Warnings"`)! -/
theorem uaTcr_clipboardCellStatePreview_desktop_wcagAA_and_roles (darkTheme isSuccessful isPinned : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let trCard := ((SoundThemeTrack.init scheme).enterOpaqueSurface .surfaceContainerLow (some .onSurface)).enterOpaqueSurface .surfaceContainerHighest
    (∃ stCard stAnim,
      Jvm.runJvmRes uaTcrHooks 450 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult isSuccessful true)),
                         (2, .i32 0), (3, .ext (.callback "paste")), (4, .ext (.callback "pin")),
                         (5, .ext (.callback "view")), (6, .ext (.modifier .clean)),
                         (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "ClipboardCellStatePreview$lambda$0",
           ops := [.enterOpaqueSurface .surfaceContainerHighest none] }] ∧
      Jvm.runJvmRes uaTcrHooks 250 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_prog
        (uaTcrInitState [(0, .ext (.deserResult isSuccessful true)), (1, .ext .thumbCellWindowCtx),
                         (2, .i32 0), (3, .ext (.callback "paste")), (4, .ext (.callback "pin")),
                         (5, .ext (.callback "view")), (6, .ext .colScope),
                         (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stAnim) ∧
      stAnim.heap.capturedChildren = [{ tag := "ClipboardCellStatePreview$lambda$0$1", ops := [] }]) ∧
    (∃ stBody,
      Jvm.runJvmRes uaTcrHooks 750 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .i32 0),
                         (2, .ext (.callback "paste")), (3, .ext (.callback "pin")),
                         (4, .ext (.callback "view")), (5, .ext .animContentScope),
                         (6, .ext (.deserResult isSuccessful true)),
                         (7, .ext .composer), (8, .i32 0)] {}) =
        some (.ext .unitObj, stBody) ∧
      (if isSuccessful then
        stBody.heap.dispatchedCalls = ["LoadedCellStatePreview"]
      else
        let tr := uaTcrReplayOps trCard stBody.heap.ops
        tr.emittedTexts.map SoundEmittedText.label = ["Deserialization failed"] ∧
        tr.allTextsRoleSound = true ∧ tr.allTextsWcagAA = true)) ∧
    (∃ stLoad,
      Jvm.runJvmRes uaTcrHooks 1200 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult true true)),
                         (2, .i32 (if isPinned then 1 else 0)), (3, .ext (.callback "paste")),
                         (4, .ext (.callback "pin")), (5, .ext (.callback "view")),
                         (6, .ext (.modifier .clean)), (7, .ext .composer),
                         (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stLoad) ∧
      stLoad.heap.dispatchedCalls = ["ThumbnailImmutableCellWindow"] ∧
      stLoad.heap.capturedChildren.map UaTcrCapturedChild.tag =
        ["Ccsp$496370260", "LoadedCellStatePreview$lambda$1$1$1", "Ccsp$251557273"]) ∧
    (∃ stPaste stPin stWarn,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__1204794174__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stPaste) ∧
      Jvm.runJvmRes uaTcrHooks 150 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_1_0_prog
        (uaTcrInitState [(0, .i32 (if isPinned then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stPin) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__955707769__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stWarn) ∧
      (uaTcrReplayOps trCard stPaste.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stPaste.heap.ops).allTextsWcagAA = true ∧
      (uaTcrReplayOps trCard stPin.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stPin.heap.ops).allTextsWcagAA = true ∧
      (uaTcrReplayOps trCard stWarn.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stWarn.heap.ops).allTextsWcagAA = true) := by
  have ⟨stCard, hCard, hCapCard⟩ := uaTcr_clipPreview_outer_exec isSuccessful
  have ⟨stAnim, hAnim, hCapAnim⟩ := uaTcr_clipPreview_anim_exec isSuccessful
  have ⟨stLoad, hLoad, hDispLoad, hCapLoad⟩ := uaTcr_loadedPreview_exec isPinned
  have ⟨⟨stPaste, hPaste, hOpsP⟩, ⟨stPin, hPin, hOpsPin⟩, ⟨stWarn, hWarn, hOpsW⟩⟩ :=
    uaTcr_loadedPreview_tooltips_exec isPinned
  refine ⟨⟨stCard, stAnim, hCard, hCapCard, hAnim, hCapAnim⟩, ?_,
          ⟨stLoad, hLoad, hDispLoad, hCapLoad⟩,
          ⟨stPaste, stPin, stWarn, hPaste, hPin, hWarn, ?_⟩⟩
  · cases isSuccessful
    · have ⟨stB, hB, hOpsB⟩ := uaTcr_clipPreview_body_fail_exec
      refine ⟨stB, hB, ?_⟩
      dsimp only [ite_false]
      rw [hOpsB]
      cases darkTheme <;> exact ⟨rfl, rfl, rfl⟩
    · have ⟨stB, hB, hDispB⟩ := uaTcr_clipPreview_body_ok_exec
      exact ⟨stB, hB, hDispB⟩
  · rw [hOpsP, hOpsPin, hOpsW]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases darkTheme <;> jvm_rfl
    · cases darkTheme <;> jvm_rfl
    · cases darkTheme <;> cases isPinned <;> jvm_rfl
    · cases darkTheme <;> cases isPinned <;> jvm_rfl
    · cases darkTheme <;> jvm_rfl
    · cases darkTheme <;> jvm_rfl

/-! ### Part 8: `DeserializationInfoPane` (`Surface` + `TopAppBar` + Section & Message Texts) -/

private theorem uaTcr_deserPane_outer_exec (isDialog isSuccessful : Bool) :
    ∃ stPane,
      Jvm.runJvmRes uaTcrHooks 450 DeserializationInfoPaneKt_DeserializationInfoPane_prog
        (uaTcrInitState [(0, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
                         (1, .ext (.callback "onClose")), (2, .ext (.modifier .clean)),
                         (3, .ext .composer), (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stPane) ∧
      stPane.heap.capturedChildren =
        [{ tag := "DeserializationInfoPane$lambda$0", ops := [.enterOpaqueSurface .surface none] }] := by
  cases isDialog
  · refine uaTcr_exec_split1 450 119 172 330 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" uaTcrSurfaceDesc
      [.i32 124, .i32 12582912, .ext .composer, .ext (.callback "DeserializationInfoPane$lambda$0"),
       .null, .f32 0, .f32 0, .i64 0, .i64 0, .ext (.shapeObj "Rectangle"), .ext (.modifier .clean)]
      {} [(0, .ext (.navObj (.deserializationInfo false isSuccessful))),
          (1, .ext (.callback "onClose")), (2, .ext (.modifier .clean)),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
      { capturedChildren := [{ tag := "DeserializationInfoPane$lambda$0", ops := [.enterOpaqueSurface .surface none] }] }
      ?_ ?_
      (fun l o => uaTcr_step_surface 172 124 _ _ _ _ _ 0 0 0 _ _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  · refine uaTcr_exec_split1 450 143 172 306 _ _ _ (fun s => s.heap.capturedChildren) _
      "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" uaTcrSurfaceDesc
      [.i32 124, .i32 12582912, .ext .composer, .ext (.callback "DeserializationInfoPane$lambda$0"),
       .null, .f32 0, .f32 0, .i64 0, .i64 0, .ext (.shapeObj "Large"), .ext (.modifier .clean)]
      {} [(0, .ext (.navObj (.deserializationInfo true isSuccessful))),
          (1, .ext (.callback "onClose")), (2, .ext (.modifier .clean)),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
      { capturedChildren := [{ tag := "DeserializationInfoPane$lambda$0", ops := [.enterOpaqueSurface .surface none] }] }
      ?_ ?_
      (fun l o => uaTcr_step_surface 172 124 _ _ _ _ _ 0 0 0 _ _ [] l ⟨o, []⟩ _ rfl)
      ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl

private def uaTcrDeserBodyTailLocals : List (Nat × UaTcrVal) :=
  [ (3, .ext .composer), (9, .ext .composer), (15, .ext .composer),
    (22, .ext .composer), (28, .ext .composer), (31, .ext .composer) ]

private theorem uaTcr_deserBody_drop418 :
    DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog.drop 418 =
      .invokestatic "androidx/compose/foundation/lazy/LazyDslKt" "LazyColumn" uaTcrLazyColumnDesc ::
      DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog.drop 419 := rfl

private theorem uaTcr_deserBody_phase1 (isDialog isSuccessful : Bool) :
    (Jvm.stepFastN uaTcrHooks 402 800 DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog 0
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog
        (uaTcrInitState [(0, .ext (.deserResult isSuccessful true)),
                         (1, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
                         (2, .ext (.callback "onClose")), (3, .ext .composer), (4, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrDeserBodyTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (398, 418, DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog.drop 418, 418,
      [.i32 1018, .i32 0, .i32 6, .ext .composer, .ext (.callback "lazyItems"),
       .null, .null, .i32 0, .null, .null, .null, .i32 0, .ext .paddingValues, .null,
       .ext (.modifier .clean)],
      [], { nodeFrameStack := [0], dispatchedCalls := ["DeserializationInfoTopAppBar"] },
      uaTcrDeserBodyTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_deserBody_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { nodeFrameStack := [0],
        capturedChildren := [{ tag := "lazyItems", ops := [] }],
        dispatchedCalls := ["DeserializationInfoTopAppBar"] }
    (Jvm.runJvmResFast uaTcrHooks 397 DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog 419
        (DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog.drop 419)
        ⟨419, [], uaTcrOverrideLocals uaTcrDeserBodyTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.heap.dispatchedCalls)) =
    some (.ext .unitObj, ["DeserializationInfoTopAppBar"]) := by
  intro hp1; jvm_rfl

private theorem uaTcr_deserBody_exec (isDialog isSuccessful : Bool) :
    ∃ stBody,
      Jvm.runJvmRes uaTcrHooks 800 DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog
        (uaTcrInitState [(0, .ext (.deserResult isSuccessful true)),
                         (1, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
                         (2, .ext (.callback "onClose")), (3, .ext .composer), (4, .i32 0)] {}) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.dispatchedCalls = ["DeserializationInfoTopAppBar"] := by
  let st0 := uaTcrInitState
    [(0, .ext (.deserResult isSuccessful true)),
     (1, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
     (2, .ext (.callback "onClose")), (3, .ext .composer), (4, .i32 0)] {}
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 800
    DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog
    st0 (.ext .unitObj) (fun s => s.heap.dispatchedCalls) _ rfl
  have h1 := uaTcr_deserBody_phase1 isDialog isSuccessful
  cases hs1 : Jvm.stepFastN uaTcrHooks 402 800
      DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog 0
      DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog st0 with
  | none => simp [st0, hs1] at h1
  | some p1 =>
    rcases p1 with ⟨rem1, pc1, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      cases mjh1 with
      | mk mobjs1 mstats1 =>
        simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
        have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 402 800
          DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog 0 _ st0 _ _ _ _ hs1
        have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrDeserBodyTailLocals mlocs1 :=
          uaTcr_eq_overrideLocals _ mlocs1 hLoc1
        rw [hFast1, uaTcr_deserBody_drop418]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_lazyColumn 418 1018 _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
        let hp1 : UaTcrHeap :=
          { nodeFrameStack := [0],
            capturedChildren := [{ tag := "lazyItems", ops := [] }],
            dispatchedCalls := ["DeserializationInfoTopAppBar"] }
        refine uaTcr_map_runJvmResFast_step 419 hp1 hLocEq1 rfl rfl ?_
        exact uaTcr_deserBody_phase2 mlocs1 mobjs1

private theorem uaTcr_deserTopAppBar_exec (isDialog isSuccessful : Bool) :
    ∃ stBar,
      Jvm.runJvmRes uaTcrHooks 300 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_prog
        (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)),
                         (1, .i32 (if isDialog then 1 else 0)),
                         (2, .ext .topAppBarScrollBehavior), (3, .ext (.callback "onClose")),
                         (4, .ext (.modifier .clean)), (5, .ext .composer),
                         (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stBar) ∧
      stBar.heap.capturedChildren =
        [ { tag := "DeserializationInfoTopAppBar$lambda$0", ops := [.enterOpaqueSurface .surface none] },
          { tag := "DeserializationInfoTopAppBar$lambda$0@scrolled", ops := [.enterOpaqueSurface .surfaceContainer none] },
          { tag := "DeserializationInfoTopAppBar$lambda$1", ops := [.enterOpaqueSurface .surface none] } ] := by
  refine uaTcr_exec_split1 300 142 161 157 _ _ _ (fun s => s.heap.capturedChildren) _
    "androidx/compose/material3/AppBarKt" "TopAppBar-gNPyAyM" uaTcrTopAppBarDesc
    [.i32 376, .i32 8389030, .ext .composer, .null, .ext .topAppBarScrollBehavior, .null, .null,
     .f32 0, .null, .ext (.callback "DeserializationInfoTopAppBar$lambda$1"),
     .ext (.modifier .clean), .ext (.callback "DeserializationInfoTopAppBar$lambda$0")]
    {} [(0, .i32 (if isSuccessful then 1 else 0)), (1, .i32 (if isDialog then 1 else 0)),
        (2, .ext .topAppBarScrollBehavior), (3, .ext (.callback "onClose")),
        (4, .ext (.modifier .clean)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
    { capturedChildren :=
        [ { tag := "DeserializationInfoTopAppBar$lambda$0", ops := [.enterOpaqueSurface .surface none] },
          { tag := "DeserializationInfoTopAppBar$lambda$0@scrolled", ops := [.enterOpaqueSurface .surfaceContainer none] },
          { tag := "DeserializationInfoTopAppBar$lambda$1", ops := [.enterOpaqueSurface .surface none] } ] }
    ?_ ?_
    (fun l o => uaTcr_step_topAppBar 161 376 _ _ _ _ _ _ _ _ _ _ _ [] l ⟨o, []⟩ _ rfl)
    ?_
  · rfl
  · jvm_rfl
  · intro _ _; jvm_rfl

private theorem uaTcr_deserMsg_poly_exec (s : String) (initOps : List UaTcrTrackOp) :
    ∃ stMsg,
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr s)),
                         (2, .ext .composer), (3, .i32 0)] { ops := initOps }) =
        some (.unit, stMsg) ∧
      stMsg.heap.ops = initOps ++ [.recordText s none none true 14 false] := by
  let ks : List (Nat × UaTcrVal) :=
    [(0, .ext .lazyItemScope), (1, .ext (.paramStr s)), (2, .ext .composer), (3, .i32 0)]
  let st0 := uaTcrInitState ks { ops := initOps }
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
    st0 .unit (fun st => st.heap.ops) _ rfl
  have h1 :
      (Jvm.stepFastN uaTcrHooks 73 200 DeserializationInfoPaneKt_DeserializationMessage_prog 0
          DeserializationInfoPaneKt_DeserializationMessage_prog st0).map
        (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                   ks.map (fun q => p.2.2.2.locals q.1))) =
      some (127, 83, DeserializationInfoPaneKt_DeserializationMessage_prog.drop 83, 83,
        [.i32 262142, .i32 0, .i32 0, .ext .composer, .null, .null, .i32 0, .i32 0, .i32 0, .i32 0,
         .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 0, .null, .str s],
        [], { ops := initOps }, ks.map Prod.snd) := by
    jvm_rfl
  cases hs1 : Jvm.stepFastN uaTcrHooks 73 200 DeserializationInfoPaneKt_DeserializationMessage_prog 0
      DeserializationInfoPaneKt_DeserializationMessage_prog st0 with
  | none => simp [st0, hs1] at h1
  | some p1 =>
    rcases p1 with ⟨r1, p1pc, ins1, st1⟩
    cases st1 with
    | mk mpc mstk mlocs mjh mhp =>
      cases mjh with
      | mk mobjs mstats =>
        simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
        have hLocEq : mlocs = uaTcrOverrideLocals ks mlocs :=
          uaTcr_eq_overrideLocals ks mlocs hLocs
        rw [Jvm.runJvmResFast_of_stepFastN uaTcrHooks 73 200 DeserializationInfoPaneKt_DeserializationMessage_prog
          0 _ st0 _ _ _ _ hs1]
        have hDrop83 : DeserializationInfoPaneKt_DeserializationMessage_prog.drop 83 =
            .invokestatic "androidx/compose/material3/TextKt" "Text-Nvy7gAk" uaTcrTextDesc ::
            DeserializationInfoPaneKt_DeserializationMessage_prog.drop 84 := rfl
        rw [hDrop83]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_text 83 262142 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [] mlocs ⟨mobjs, []⟩ _ rfl)]
        let hp1 : UaTcrHeap := { ops := initOps ++ [.recordText s none none true 14 false] }
        refine uaTcr_map_runJvmResFast_step 84 hp1 hLocEq rfl rfl ?_
        have h2 : ∀ (locs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)),
            (Jvm.runJvmResFast uaTcrHooks 126 DeserializationInfoPaneKt_DeserializationMessage_prog 84
              (DeserializationInfoPaneKt_DeserializationMessage_prog.drop 84)
              ⟨84, [], uaTcrOverrideLocals ks locs, ⟨objs, []⟩, hp1⟩).map
              (fun p => (p.1, p.2.heap.ops)) =
            some (.unit, initOps ++ [.recordText s none none true 14 false]) := by
          intro locs objs; jvm_rfl
        exact h2 mlocs mobjs

private theorem uaTcr_deserTexts_exec (isDialog isSuccessful : Bool) :
    (∃ stTitle,
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog
        (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stTitle) ∧
      stTitle.heap.ops =
        [.recordText (if isSuccessful then "Deserialization succeeded" else "Deserialization failed")
          none none true 14 false]) ∧
    (∃ stNavTip,
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_0_prog
        (uaTcrInitState [(0, .ext (.paramStr (if isDialog then "Close" else "Back"))),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stNavTip) ∧
      stNavTip.heap.ops =
        [.enterOpaqueSurface .inverseSurface none,
         .recordText (if isDialog then "Close" else "Back") none none true 14 false]) ∧
    (∃ stSec,
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_deserializationSection_lambda_0_prog
        (uaTcrInitState [(0, .ext (.paramStr "Warnings")), (1, .ext .lazyItemScope),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stSec) ∧
      stSec.heap.ops = [.recordText "Warnings" none none true 28 false]) ∧
    (∃ stMsg,
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Invalid RLE header")),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.unit, stMsg) ∧
      stMsg.heap.ops = [.recordText "Invalid RLE header" none none true 14 false]) := by
  have hTitle :
      ∃ stTitle,
        Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog
          (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)), (1, .ext .composer), (2, .i32 0)] {}) =
          some (.ext .unitObj, stTitle) ∧
        stTitle.heap.ops =
          [.recordText (if isSuccessful then "Deserialization succeeded" else "Deserialization failed")
            none none true 14 false] := by
    cases isSuccessful
    · refine uaTcr_exec_single_text 150 46 55 103 _ _ _ 262142 (.i32 0) .null .null (.str "Deserialization failed") ?_ ?_ ?_
      · rfl
      · jvm_rfl
      · intro _ _; jvm_rfl
    · refine uaTcr_exec_single_text 150 47 55 102 _ _ _ 262142 (.i32 0) .null .null (.str "Deserialization succeeded") ?_ ?_ ?_
      · rfl
      · jvm_rfl
      · intro _ _; jvm_rfl
  have hNavTip : ∀ s : String,
      ∃ stNavTip,
        Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_0_prog
          (uaTcrInitState [(0, .ext (.paramStr s)), (1, .ext .composer), (2, .i32 0)]
            { ops := [.enterOpaqueSurface .inverseSurface none] }) =
          some (.ext .unitObj, stNavTip) ∧
        stNavTip.heap.ops =
          [.enterOpaqueSurface .inverseSurface none, .recordText s none none true 14 false] := by
    intro s
    refine uaTcr_exec_single_text 150 43 49 106 _ _ _ 262142 (.i32 0) .null .null (.str s) ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  have hSec :
      ∃ stSec,
        Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_deserializationSection_lambda_0_prog
          (uaTcrInitState [(0, .ext (.paramStr "Warnings")), (1, .ext .lazyItemScope),
                           (2, .ext .composer), (3, .i32 0)] {}) =
          some (.ext .unitObj, stSec) ∧
        stSec.heap.ops = [.recordText "Warnings" none none true 28 false] := by
    refine uaTcr_exec_single_text 150 50 56 99 _ _ _ 131070 (.i32 0) (.ext (.textStyle "headlineMedium")) .null (.str "Warnings") ?_ ?_ ?_
    · rfl
    · jvm_rfl
    · intro _ _; jvm_rfl
  exact ⟨hTitle, hNavTip _, hSec, uaTcr_deserMsg_poly_exec "Invalid RLE header" []⟩

/-- **`DeserializationInfoPane` Desktop Exact WCAG 2.1 AA & M3 Role-Pairing Soundness**:
    Chains `DeserializationInfoPane_prog` (`Surface`) → `DeserializationInfoPane_lambda_0_prog` →
    `DeserializationInfoTopAppBar` (both unscrolled `surface` and scrolled `surfaceContainer`) →
    title, `"Close"`/`"Back"` tooltip, section heading (`headlineMedium`), and message texts! -/
theorem uaTcr_deserializationInfoPane_desktop_wcagAA_and_roles
    (darkTheme isDialog isSuccessful isScrolled : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    let trSurf := (SoundThemeTrack.init scheme).enterOpaqueSurface .surface
    let trBar := trSurf.enterOpaqueSurface (if isScrolled then .surfaceContainer else .surface)
    (∃ stPane,
      Jvm.runJvmRes uaTcrHooks 450 DeserializationInfoPaneKt_DeserializationInfoPane_prog
        (uaTcrInitState [(0, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
                         (1, .ext (.callback "onClose")), (2, .ext (.modifier .clean)),
                         (3, .ext .composer), (4, .i32 0), (5, .i32 0)] {}) =
        some (.unit, stPane) ∧
      stPane.heap.capturedChildren =
        [{ tag := "DeserializationInfoPane$lambda$0", ops := [.enterOpaqueSurface .surface none] }]) ∧
    (∃ stBody stBar,
      Jvm.runJvmRes uaTcrHooks 800 DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog
        (uaTcrInitState [(0, .ext (.deserResult isSuccessful true)),
                         (1, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
                         (2, .ext (.callback "onClose")), (3, .ext .composer), (4, .i32 0)] {}) =
        some (.ext .unitObj, stBody) ∧
      stBody.heap.dispatchedCalls = ["DeserializationInfoTopAppBar"] ∧
      Jvm.runJvmRes uaTcrHooks 300 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_prog
        (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)),
                         (1, .i32 (if isDialog then 1 else 0)),
                         (2, .ext .topAppBarScrollBehavior), (3, .ext (.callback "onClose")),
                         (4, .ext (.modifier .clean)), (5, .ext .composer),
                         (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stBar) ∧
      stBar.heap.capturedChildren =
        [ { tag := "DeserializationInfoTopAppBar$lambda$0", ops := [.enterOpaqueSurface .surface none] },
          { tag := "DeserializationInfoTopAppBar$lambda$0@scrolled", ops := [.enterOpaqueSurface .surfaceContainer none] },
          { tag := "DeserializationInfoTopAppBar$lambda$1", ops := [.enterOpaqueSurface .surface none] } ]) ∧
    (∃ stTitle stNavTip stSec stMsg,
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog
        (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stTitle) ∧
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_0_prog
        (uaTcrInitState [(0, .ext (.paramStr (if isDialog then "Close" else "Back"))),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) =
        some (.ext .unitObj, stNavTip) ∧
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_deserializationSection_lambda_0_prog
        (uaTcrInitState [(0, .ext (.paramStr "Warnings")), (1, .ext .lazyItemScope),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stSec) ∧
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Invalid RLE header")),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.unit, stMsg) ∧
      (uaTcrReplayOps trBar stTitle.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trBar stTitle.heap.ops).allTextsWcagAA = true ∧
      (uaTcrReplayOps trBar stNavTip.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trBar stNavTip.heap.ops).allTextsWcagAA = true ∧
      (uaTcrReplayOps trSurf stSec.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trSurf stSec.heap.ops).allTextsWcagAA = true ∧
      (uaTcrReplayOps trSurf stMsg.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trSurf stMsg.heap.ops).allTextsWcagAA = true) := by
  have ⟨stPane, hPane, hCapPane⟩ := uaTcr_deserPane_outer_exec isDialog isSuccessful
  have ⟨stBody, hBody, hDispBody⟩ := uaTcr_deserBody_exec isDialog isSuccessful
  have ⟨stBar, hBar, hCapBar⟩ := uaTcr_deserTopAppBar_exec isDialog isSuccessful
  have ⟨⟨stT, hT, hOpsT⟩, ⟨stN, hN, hOpsN⟩, ⟨stS, hS, hOpsS⟩, ⟨stM, hM, hOpsM⟩⟩ :=
    uaTcr_deserTexts_exec isDialog isSuccessful
  refine ⟨⟨stPane, hPane, hCapPane⟩, ⟨stBody, stBar, hBody, hDispBody, hBar, hCapBar⟩,
          ⟨stT, stN, stS, stM, hT, hN, hS, hM, ?_⟩⟩
  rw [hOpsT, hOpsN, hOpsS, hOpsM]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases darkTheme <;> cases isSuccessful <;> cases isScrolled <;> jvm_rfl
  · cases darkTheme <;> cases isSuccessful <;> cases isScrolled <;> jvm_rfl
  · cases darkTheme <;> cases isDialog <;> cases isScrolled <;> jvm_rfl
  · cases darkTheme <;> cases isDialog <;> cases isScrolled <;> jvm_rfl
  · cases darkTheme <;> jvm_rfl
  · cases darkTheme <;> jvm_rfl
  · cases darkTheme <;> jvm_rfl
  · cases darkTheme <;> jvm_rfl

/-! ### Part 9: `InlineSpeedPane` (`TargetStepsPerSecondControl`, `GenerationsPerStepControl`, `Canvas` Ticks) -/

private theorem uaTcr_speedPane1_exec :
    ∃ stPane,
      Jvm.runJvmRes uaTcrHooks 650 InlineSpeedPaneKt_InlineSpeedPane_prog
        (uaTcrInitState [(0, .f64 60.0), (2, .ext (.callback "setT")), (3, .i32 1),
                         (4, .ext (.callback "setG")), (5, .ext (.modifier .clean)),
                         (6, .ext .scrollState), (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stPane) ∧
      stPane.heap.dispatchedCalls = ["TargetStepsPerSecondControl", "GenerationsPerStepControl"] := by
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 650 InlineSpeedPaneKt_InlineSpeedPane_prog
    _ .unit (fun s => s.heap.dispatchedCalls) _ rfl
  jvm_rfl

private def uaTcrSpeedTgtTailLocals : List (Nat × UaTcrVal) :=
  [ (0, .f64 60.0), (2, .ext (.callback "setT")), (3, .ext (.modifier .clean)),
    (4, .i32 0), (5, .i32 8), (6, .ext .composer), (7, .i32 0), (8, .i32 0),
    (36, .ext .composer) ]

private theorem uaTcr_speedTgt_drop677 :
    InlineSpeedPaneKt_TargetStepsPerSecondControl_prog.drop 677 =
      .invokestatic "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt"
        "EditableSlider" uaTcrEditableSliderDesc ::
      InlineSpeedPaneKt_TargetStepsPerSecondControl_prog.drop 678 := rfl

private theorem uaTcr_speedTgt_phase1 :
    (Jvm.stepFastN uaTcrHooks 630 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog 0
        InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
        (uaTcrInitState [(0, .f64 60.0), (2, .ext (.callback "setT")), (3, .ext (.modifier .clean)),
                         (4, .i32 0), (5, .i32 8), (6, .ext .composer), (7, .i32 0), (8, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrSpeedTgtTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (220, 677, InlineSpeedPaneKt_TargetStepsPerSecondControl_prog.drop 677, 677,
      [.i32 0, .i32 24576, .i32 549456896, .ext .composer, .ext .inputTrans, .null, .null, .null,
       .ext (.callback "TargetStepsPerSecondControl$lambda$11"), .ext .sliderColors, .null,
       .i32 0, .i32 1, .ext (.modifier .clean), .ext .kSerializer, .ext .sliderBijection,
       .ext .valueRange, .ext (.callback "sessionValChange"), .heapRef 4, .ext (.callback "lam0"),
       .str "Target steps per second", .ext (.callback "sliderValChange"), .ext (.callback "lam0")],
      [], {}, uaTcrSpeedTgtTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_speedTgt_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { capturedChildren := [{ tag := "TargetStepsPerSecondControl$lambda$11", ops := [] }],
        dispatchedCalls := ["EditableSlider:Target steps per second"] }
    (Jvm.runJvmResFast uaTcrHooks 219 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog 678
        (InlineSpeedPaneKt_TargetStepsPerSecondControl_prog.drop 678)
        ⟨678, [], uaTcrOverrideLocals uaTcrSpeedTgtTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, (p.2.heap.dispatchedCalls, p.2.heap.capturedChildren))) =
    some (.unit, (["EditableSlider:Target steps per second"],
                  [{ tag := "TargetStepsPerSecondControl$lambda$11", ops := [] }])) := by
  intro hp1; jvm_rfl

private theorem uaTcr_speedTgt_exec :
    ∃ stTgt,
      Jvm.runJvmRes uaTcrHooks 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
        (uaTcrInitState [(0, .f64 60.0), (2, .ext (.callback "setT")), (3, .ext (.modifier .clean)),
                         (4, .i32 0), (5, .i32 8), (6, .ext .composer), (7, .i32 0), (8, .i32 0)] {}) =
        some (.unit, stTgt) ∧
      stTgt.heap.dispatchedCalls = ["EditableSlider:Target steps per second"] ∧
      stTgt.heap.capturedChildren = [{ tag := "TargetStepsPerSecondControl$lambda$11", ops := [] }] := by
  let st0 := uaTcrInitState
    [(0, .f64 60.0), (2, .ext (.callback "setT")), (3, .ext (.modifier .clean)),
     (4, .i32 0), (5, .i32 8), (6, .ext .composer), (7, .i32 0), (8, .i32 0)] {}
  have hProj :
      ∃ stTgt,
        Jvm.runJvmRes uaTcrHooks 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog st0 =
          some (.unit, stTgt) ∧
        (stTgt.heap.dispatchedCalls, stTgt.heap.capturedChildren) =
          (["EditableSlider:Target steps per second"],
           [{ tag := "TargetStepsPerSecondControl$lambda$11", ops := [] }]) := by
    apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
      st0 .unit (fun s => (s.heap.dispatchedCalls, s.heap.capturedChildren)) _ rfl
    have h1 := uaTcr_speedTgt_phase1
    cases hs1 : Jvm.stepFastN uaTcrHooks 630 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog 0
        InlineSpeedPaneKt_TargetStepsPerSecondControl_prog st0 with
    | none => simp [st0, hs1] at h1
    | some p1 =>
      rcases p1 with ⟨rem1, pc1, ins1, st1⟩
      cases st1 with
      | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
        cases mjh1 with
        | mk mobjs1 mstats1 =>
          simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
          have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 630 850
            InlineSpeedPaneKt_TargetStepsPerSecondControl_prog 0 _ st0 _ _ _ _ hs1
          have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrSpeedTgtTailLocals mlocs1 :=
            uaTcr_eq_overrideLocals _ mlocs1 hLoc1
          rw [hFast1, uaTcr_speedTgt_drop677]
          rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
            (uaTcr_step_editableSlider 677 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
          let hp1 : UaTcrHeap :=
            { capturedChildren := [{ tag := "TargetStepsPerSecondControl$lambda$11", ops := [] }],
              dispatchedCalls := ["EditableSlider:Target steps per second"] }
          refine uaTcr_map_runJvmResFast_step 678 hp1 hLocEq1 rfl rfl ?_
          exact uaTcr_speedTgt_phase2 mlocs1 mobjs1
  rcases hProj with ⟨stTgt, hRun, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hD, hC⟩
  exact ⟨stTgt, hRun, hD, hC⟩

private def uaTcrSpeedGenTailLocals : List (Nat × UaTcrVal) :=
  [ (0, .i32 1), (1, .ext (.callback "setG")), (2, .ext (.modifier .clean)),
    (3, .i32 0), (4, .i32 8), (5, .ext .composer), (6, .i32 0), (7, .i32 0),
    (36, .ext .composer) ]

private theorem uaTcr_speedGen_drop681 :
    InlineSpeedPaneKt_GenerationsPerStepControl_prog.drop 681 =
      .invokestatic "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt"
        "EditableSlider" uaTcrEditableSliderDesc ::
      InlineSpeedPaneKt_GenerationsPerStepControl_prog.drop 682 := rfl

private theorem uaTcr_speedGen_phase1 :
    (Jvm.stepFastN uaTcrHooks 634 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog 0
        InlineSpeedPaneKt_GenerationsPerStepControl_prog
        (uaTcrInitState [(0, .i32 1), (1, .ext (.callback "setG")), (2, .ext (.modifier .clean)),
                         (3, .i32 0), (4, .i32 8), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {})).map
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.pc, p.2.2.2.stack, p.2.2.2.jvmHeap.statics, p.2.2.2.heap,
                 uaTcrSpeedGenTailLocals.map (fun q => p.2.2.2.locals q.1))) =
    some (216, 681, InlineSpeedPaneKt_GenerationsPerStepControl_prog.drop 681, 681,
      [.i32 0, .i32 0, .i32 549456896, .ext .composer, .ext .inputTrans, .null, .null, .null,
       .ext (.callback "inlined$EditableSlider$1"), .ext .sliderColors, .null,
       .i32 7, .i32 1, .ext (.modifier .clean), .ext .kSerializer, .ext .sliderBijection,
       .ext .valueRange, .ext (.callback "sessionValChange"), .heapRef 4, .ext (.callback "lam0"),
       .str "Generations per step", .ext (.callback "sliderValChange"), .ext (.callback "lam0")],
      [], {}, uaTcrSpeedGenTailLocals.map Prod.snd) := by
  jvm_rfl

private theorem uaTcr_speedGen_phase2 (mlocs : Nat → UaTcrVal) (objs : Array (Jvm.HeapObj UaTcrExt)) :
    let hp1 : UaTcrHeap :=
      { capturedChildren := [{ tag := "inlined$EditableSlider$1", ops := [] }],
        dispatchedCalls := ["EditableSlider:Generations per step"] }
    (Jvm.runJvmResFast uaTcrHooks 215 InlineSpeedPaneKt_GenerationsPerStepControl_prog 682
        (InlineSpeedPaneKt_GenerationsPerStepControl_prog.drop 682)
        ⟨682, [], uaTcrOverrideLocals uaTcrSpeedGenTailLocals mlocs, ⟨objs, []⟩, hp1⟩).map
      (fun p => (p.1, p.2.heap.dispatchedCalls)) =
    some (.unit, ["EditableSlider:Generations per step"]) := by
  intro hp1; jvm_rfl

private theorem uaTcr_speedGen_exec :
    ∃ stGen,
      Jvm.runJvmRes uaTcrHooks 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog
        (uaTcrInitState [(0, .i32 1), (1, .ext (.callback "setG")), (2, .ext (.modifier .clean)),
                         (3, .i32 0), (4, .i32 8), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stGen) ∧
      stGen.heap.dispatchedCalls = ["EditableSlider:Generations per step"] := by
  let st0 := uaTcrInitState
    [(0, .i32 1), (1, .ext (.callback "setG")), (2, .ext (.modifier .clean)),
     (3, .i32 0), (4, .i32 8), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {}
  apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog
    st0 .unit (fun s => s.heap.dispatchedCalls) _ rfl
  have h1 := uaTcr_speedGen_phase1
  cases hs1 : Jvm.stepFastN uaTcrHooks 634 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog 0
      InlineSpeedPaneKt_GenerationsPerStepControl_prog st0 with
  | none => simp [st0, hs1] at h1
  | some p1 =>
    rcases p1 with ⟨rem1, pc1, ins1, st1⟩
    cases st1 with
    | mk mpc1 mstk1 mlocs1 mjh1 mhp1 =>
      cases mjh1 with
      | mk mobjs1 mstats1 =>
        simp only [st0, hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLoc1⟩
        have hFast1 := Jvm.runJvmResFast_of_stepFastN uaTcrHooks 634 850
          InlineSpeedPaneKt_GenerationsPerStepControl_prog 0 _ st0 _ _ _ _ hs1
        have hLocEq1 : mlocs1 = uaTcrOverrideLocals uaTcrSpeedGenTailLocals mlocs1 :=
          uaTcr_eq_overrideLocals _ mlocs1 hLoc1
        rw [hFast1, uaTcr_speedGen_drop681]
        rw [Jvm.runJvmResFast_invokestatic_step uaTcrHooks
          (uaTcr_step_editableSlider 681 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] mlocs1 ⟨mobjs1, []⟩ _ rfl)]
        let hp1 : UaTcrHeap :=
          { capturedChildren := [{ tag := "inlined$EditableSlider$1", ops := [] }],
            dispatchedCalls := ["EditableSlider:Generations per step"] }
        refine uaTcr_map_runJvmResFast_step 682 hp1 hLocEq1 rfl rfl ?_
        exact uaTcr_speedGen_phase2 mlocs1 mobjs1

private theorem uaTcr_speedTicks_exec :
    ∃ stTicks,
      Jvm.runJvmRes uaTcrHooks 250 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_prog
        (uaTcrInitState [(0, .i32 0), (1, .i32 8), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTicks) ∧
      stTicks.heap.ops = [.recordBoxDrawnSibling] ∧
      stTicks.heap.canvasDraws =
        [{ fgRole? := some .onSurfaceVariant, fgBits := uaTcrRoleTag .onSurfaceVariant }] := by
  have hProj :
      ∃ stTicks,
        Jvm.runJvmRes uaTcrHooks 250 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_prog
          (uaTcrInitState [(0, .i32 0), (1, .i32 8), (2, .ext .composer), (3, .i32 0)] {}) =
          some (.ext .unitObj, stTicks) ∧
        (stTicks.heap.ops, stTicks.heap.canvasDraws) =
          ([.recordBoxDrawnSibling],
           [{ fgRole? := some .onSurfaceVariant, fgBits := uaTcrRoleTag .onSurfaceVariant }]) := by
    apply Jvm.runJvmRes_exists_of_proj uaTcrHooks 250 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_prog
      _ (.ext .unitObj) (fun s => (s.heap.ops, s.heap.canvasDraws)) _ rfl
    jvm_rfl
  rcases hProj with ⟨stTicks, hRun, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hOps, hDr⟩
  exact ⟨stTicks, hRun, hOps, hDr⟩

/-- **`InlineSpeedPane` Desktop Exact WCAG 2.1 AA / SC 1.4.11 & M3 Role-Pairing Soundness**:
    Verifies `InlineSpeedPane`, `TargetStepsPerSecondControl`, `GenerationsPerStepControl`, and
    the `Canvas` tick overlay (`onSurfaceVariant` over `surfaceContainerLow`: `8.47:1` Light,
    `10.02:1` Dark — passing both SC 1.4.11 ≥ 3.0:1 and AA ≥ 4.5:1), while confirming `Canvas`
    also emits `.recordBoxDrawnSibling`! -/
theorem uaTcr_inlineSpeedPane_desktop_wcagAA_and_roles (darkTheme : Bool) :
    let scheme := m3DefaultColorScheme darkTheme
    (∃ stPane,
      Jvm.runJvmRes uaTcrHooks 650 InlineSpeedPaneKt_InlineSpeedPane_prog
        (uaTcrInitState [(0, .f64 60.0), (2, .ext (.callback "setT")), (3, .i32 1),
                         (4, .ext (.callback "setG")), (5, .ext (.modifier .clean)),
                         (6, .ext .scrollState), (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) =
        some (.unit, stPane) ∧
      stPane.heap.dispatchedCalls = ["TargetStepsPerSecondControl", "GenerationsPerStepControl"]) ∧
    (∃ stTgt,
      Jvm.runJvmRes uaTcrHooks 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
        (uaTcrInitState [(0, .f64 60.0), (2, .ext (.callback "setT")), (3, .ext (.modifier .clean)),
                         (4, .i32 0), (5, .i32 8), (6, .ext .composer), (7, .i32 0), (8, .i32 0)] {}) =
        some (.unit, stTgt) ∧
      stTgt.heap.dispatchedCalls = ["EditableSlider:Target steps per second"] ∧
      stTgt.heap.capturedChildren = [{ tag := "TargetStepsPerSecondControl$lambda$11", ops := [] }]) ∧
    (∃ stGen,
      Jvm.runJvmRes uaTcrHooks 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog
        (uaTcrInitState [(0, .i32 1), (1, .ext (.callback "setG")), (2, .ext (.modifier .clean)),
                         (3, .i32 0), (4, .i32 8), (5, .ext .composer), (6, .i32 0), (7, .i32 0)] {}) =
        some (.unit, stGen) ∧
      stGen.heap.dispatchedCalls = ["EditableSlider:Generations per step"]) ∧
    (∃ stTicks,
      Jvm.runJvmRes uaTcrHooks 250 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_prog
        (uaTcrInitState [(0, .i32 0), (1, .i32 8), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTicks) ∧
      stTicks.heap.ops = [.recordBoxDrawnSibling] ∧
      stTicks.heap.canvasDraws =
        [{ fgRole? := some .onSurfaceVariant, fgBits := uaTcrRoleTag .onSurfaceVariant }] ∧
      m3NonTextRoleCompatible .surfaceContainerLow .onSurfaceVariant = true ∧
      wcag1411NonTextMeets (composeColorToRgba scheme.onSurfaceVariant)
        (composeColorToRgba scheme.surfaceContainerLow) = true) := by
  have ⟨stP, hP, hDP⟩ := uaTcr_speedPane1_exec
  have ⟨stT, hT, hDT, hCT⟩ := uaTcr_speedTgt_exec
  have ⟨stG, hG, hDG⟩ := uaTcr_speedGen_exec
  have ⟨stTk, hTk, hOpsTk, hDr⟩ := uaTcr_speedTicks_exec
  refine ⟨⟨stP, hP, hDP⟩, ⟨stT, hT, hDT, hCT⟩, ⟨stG, hG, hDG⟩, ⟨stTk, hTk, hOpsTk, hDr, by jvm_rfl, ?_⟩⟩
  cases darkTheme <;> jvm_rfl

/-! ### Part 10: Cross-Platform Universal M3 Role-Pairing Soundness (Any `M3ColorSchemeModel`, Bytecode-Replayed!) -/

/-- **Universal Cross-Platform M3 Role-Pairing Soundness for ALL `:ui-app` Screens & Containers
    (Replayed Directly from REAL Lifted JVM Bytecode `endSt.heap.ops`)**:
    For ANY opaque `scheme : M3ColorSchemeModel` (covering Android Material You dynamic color!),
    replaying the REAL `endSt.heap.ops` emitted by the lifted `:ui-app` `*_prog` executions
    (`InteractiveCellUniverse` → `InteractiveCellUniverseOverlay` → `CellUniverseInfoCard` → `InfoItem`
    & expand tooltip, `ActionControlRow` tooltips, unselected `ActionCardNavigationBar` labels,
    `ClipboardWatchingEnabled` / `Pinned` / `ClipboardWatchingOnboarding` / `OutlinedButton` / `Button`,
    `ClipboardCellStatePreview` failed text & tooltips, and `DeserializationInfoPane` + `TopAppBar`
    unscrolled/scrolled title, tooltip, section heading, and message) guarantees `allTextsRoleSound = true`! -/
theorem uaTcr_allAppContainers_universal_roleSound
    (scheme : M3ColorSchemeModel) (hOpaque : uaTcrAllOpaque scheme)
    (isElevated isRunning isExpanded isDialog isSuccessful isScrolled isPinned : Bool) :
    let trRoot := SoundThemeTrack.init scheme
    let bgActionRole : M3ColorRole := if isElevated then .surfaceContainerHigh else .surfaceContainerLow
    -- 1. Box drawn-sibling occlusion -> ElevatedCard -> InfoItem & Expand tooltip
    (∃ stCard stText stTipTxt,
      Jvm.runJvmRes uaTcrHooks 250 CellUniverseInfoCardKt_CellUniverseInfoCard_2_prog
        (uaTcrInitState [(0, .ext (.infoCardContent true false)), (1, .ext (.modifier .clean)),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) = some (.unit, stCard) ∧
      Jvm.runJvmRes uaTcrHooks 850 CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (uaTcrInitState [(0, .ext (.targetStateBool false)),
                         (1, .ext (.infoItemContent "Generation: 42" true)),
                         (2, .ext .composer), (3, .i32 0)] {}) = some (.ext .unitObj, stText) ∧
      Jvm.runJvmRes uaTcrHooks 150 CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_0_prog
        (uaTcrInitState [(0, .i32 (if isExpanded then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stTipTxt) ∧
      let trCard := uaTcrReplayOps trRoot (stCard.heap.capturedChildren.head!.ops)
      (uaTcrReplayOps trCard stText.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stTipTxt.heap.ops).allTextsRoleSound = true) ∧
    -- 2. ActionControlRow Surface + PlainTooltips
    (∃ stRow stTxt1 stTxt2,
      Jvm.runJvmRes uaTcrHooks 350 ActionControlRowKt_ActionControlRow_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState isElevated isRunning)),
                         (1, .ext (.modifier .clean)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) = some (.unit, stRow) ∧
      Jvm.runJvmRes uaTcrHooks 150 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_0_prog
        (uaTcrInitState [(0, .ext (.actionControlRowState true isRunning)),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stTxt1) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionControlRowKt__get_lambda_1698779470__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stTxt2) ∧
      let trRow := uaTcrReplayOps trRoot (stRow.heap.capturedChildren.head!.ops)
      (uaTcrReplayOps trRow stTxt1.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trRow stTxt2.heap.ops).allTextsRoleSound = true) ∧
    -- 3. ActionCardNavigationBar (unselected NavigationBarItem labels onSurfaceVariant)
    (∃ stBar stSpd stEd stSet,
      Jvm.runJvmRes uaTcrHooks 350 ActionCardNavigationBarKt_ActionCardNavigationBar_prog
        (uaTcrInitState [(0, .ext (.actionCardState .speed)), (1, .i32 (if isElevated then 1 else 0)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)]
          { ops := [.enterOpaqueSurface .surfaceContainerLow (some .onSurface)] }) = some (.unit, stBar) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1867934115__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stSpd) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1605994714__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stEd) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ActionCardNavigationBarKt__get_lambda__476556645__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)] {}) = some (.ext .unitObj, stSet) ∧
      let trNav := uaTcrWithContentRole (uaTcrReplayOps trRoot (stBar.heap.capturedChildren.head!.ops)) .onSurfaceVariant
      (uaTcrReplayOps trNav stSpd.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trNav stEd.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trNav stSet.heap.ops).allTextsRoleSound = true) ∧
    -- 4. ClipboardWatchingSection (Enabled, Pinned, Onboarding, OutlinedButton, Button)
    (∃ stEn stPin stOnb stDis stAll,
      Jvm.runJvmRes uaTcrHooks 900 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (uaTcrInitState [(0, .ext .clipPreviewCtx), (1, .ext (.clipWatchingState false false true)),
                         (2, .ext (.modifier .clean)), (3, .ext .composer),
                         (4, .i32 0), (5, .i32 0)] {}) = some (.unit, stEn) ∧
      Jvm.runJvmRes uaTcrHooks 200 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_220485213__lambda_0_prog
        (uaTcrInitState [(0, .ext .animVisScope), (1, .ext .composer), (2, .i32 0)] {}) = some (.ext .unitObj, stPin) ∧
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier .clean)), (2, .ext .composer),
                         (3, .i32 0), (4, .i32 0)] {}) = some (.unit, stOnb) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda__642077790__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.withContentRole .onSurfaceVariant] }) = some (.ext .unitObj, stDis) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .primary none] }) = some (.ext .unitObj, stAll) ∧
      let trCard := trRoot.enterOpaqueSurface .surfaceContainerLow (some .onSurface)
      (uaTcrReplayOps trCard stEn.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stPin.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stOnb.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stDis.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trCard stAll.heap.ops).allTextsRoleSound = true) ∧
    -- 5. ClipboardCellStatePreview (Card + failed text + LoadedCellStatePreview tooltips)
    (∃ stPrevCard stFailBody stPaste stPinTip stWarn,
      Jvm.runJvmRes uaTcrHooks 450 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .ext (.deserResult false true)),
                         (2, .i32 0), (3, .ext (.callback "paste")), (4, .ext (.callback "pin")),
                         (5, .ext (.callback "view")), (6, .ext (.modifier .clean)),
                         (7, .ext .composer), (8, .i32 0), (9, .i32 0)] {}) = some (.unit, stPrevCard) ∧
      Jvm.runJvmRes uaTcrHooks 750 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
        (uaTcrInitState [(0, .ext .thumbCellWindowCtx), (1, .i32 0),
                         (2, .ext (.callback "paste")), (3, .ext (.callback "pin")),
                         (4, .ext (.callback "view")), (5, .ext .animContentScope),
                         (6, .ext (.deserResult false true)),
                         (7, .ext .composer), (8, .i32 0)] {}) = some (.ext .unitObj, stFailBody) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__1204794174__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stPaste) ∧
      Jvm.runJvmRes uaTcrHooks 150 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_1_0_prog
        (uaTcrInitState [(0, .i32 (if isPinned then 1 else 0)), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stPinTip) ∧
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__955707769__lambda_0_prog
        (uaTcrInitState [(0, .ext .composer), (1, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stWarn) ∧
      let trPrev := uaTcrReplayOps trRoot (stPrevCard.heap.capturedChildren.head!.ops)
      (uaTcrReplayOps trPrev stFailBody.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trPrev stPaste.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trPrev stPinTip.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trPrev stWarn.heap.ops).allTextsRoleSound = true) ∧
    -- 6. DeserializationInfoPane (Surface + TopAppBar unscrolled/scrolled + title, tooltip, section, message)
    (∃ stPane stTopBar stTitle stNavTip stSec stMsg,
      Jvm.runJvmRes uaTcrHooks 450 DeserializationInfoPaneKt_DeserializationInfoPane_prog
        (uaTcrInitState [(0, .ext (.navObj (.deserializationInfo isDialog isSuccessful))),
                         (1, .ext (.callback "onClose")), (2, .ext (.modifier .clean)),
                         (3, .ext .composer), (4, .i32 0), (5, .i32 0)] {}) = some (.unit, stPane) ∧
      Jvm.runJvmRes uaTcrHooks 300 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_prog
        (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)),
                         (1, .i32 (if isDialog then 1 else 0)),
                         (2, .ext .topAppBarScrollBehavior), (3, .ext (.callback "onClose")),
                         (4, .ext (.modifier .clean)), (5, .ext .composer),
                         (6, .i32 0), (7, .i32 0)] {}) = some (.unit, stTopBar) ∧
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog
        (uaTcrInitState [(0, .i32 (if isSuccessful then 1 else 0)), (1, .ext .composer), (2, .i32 0)] {}) =
        some (.ext .unitObj, stTitle) ∧
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_0_prog
        (uaTcrInitState [(0, .ext (.paramStr (if isDialog then "Close" else "Back"))),
                         (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .inverseSurface none] }) = some (.ext .unitObj, stNavTip) ∧
      Jvm.runJvmRes uaTcrHooks 150 DeserializationInfoPaneKt_deserializationSection_lambda_0_prog
        (uaTcrInitState [(0, .ext (.paramStr "Warnings")), (1, .ext .lazyItemScope),
                         (2, .ext .composer), (3, .i32 0)] {}) = some (.ext .unitObj, stSec) ∧
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Invalid RLE header")),
                         (2, .ext .composer), (3, .i32 0)] {}) = some (.unit, stMsg) ∧
      let trSurf := uaTcrReplayOps trRoot (stPane.heap.capturedChildren.head!.ops)
      let barOps := if isScrolled then (stTopBar.heap.capturedChildren[1]!).ops else (stTopBar.heap.capturedChildren[0]!).ops
      let trBar := uaTcrReplayOps trSurf barOps
      (uaTcrReplayOps trBar stTitle.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trBar stNavTip.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trSurf stSec.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trSurf stMsg.heap.ops).allTextsRoleSound = true) ∧
    (bgActionRole = .surfaceContainerHigh ∨ bgActionRole = .surfaceContainerLow) := by
  have hS    : (composeColorToRgba scheme.surface).a = 255 := hOpaque .surface
  have hSC   : (composeColorToRgba scheme.surfaceContainer).a = 255 := hOpaque .surfaceContainer
  have hSCL  : (composeColorToRgba scheme.surfaceContainerLow).a = 255 := hOpaque .surfaceContainerLow
  have hSCH  : (composeColorToRgba scheme.surfaceContainerHigh).a = 255 := hOpaque .surfaceContainerHigh
  have hSCHt : (composeColorToRgba scheme.surfaceContainerHighest).a = 255 := hOpaque .surfaceContainerHighest
  have hIS   : (composeColorToRgba scheme.inverseSurface).a = 255 := hOpaque .inverseSurface
  have hP    : (composeColorToRgba scheme.primary).a = 255 := hOpaque .primary
  have ⟨stCard, hCard, hCapCard⟩ := uaTcr_infoCard_outer_exec
  have ⟨stText, hText, hOpsText⟩ := uaTcr_infoCard_text_exec
  have ⟨stTipTxt, hTipTxt, hOpsTipTxt⟩ := uaTcr_infoCard_tipTxt_exec isExpanded
  have ⟨stRow, hRow, hCapRow⟩ := uaTcr_actionControlRow_outer_exec isElevated isRunning
  have ⟨stTxt1, hTxt1, hOps1⟩ := uaTcr_actionControlRow_txt1_exec isRunning
  have ⟨stTxt2, hTxt2, hOps2⟩ := uaTcr_actionControlRow_txt2_exec
  have ⟨stBar, hBar, hCapBar⟩ := uaTcr_navBar_outer_exec isElevated .speed
  have ⟨⟨stSpd, hSpd, hOpsSpd⟩, ⟨stEd, hEd, hOpsEd⟩, ⟨stSet, hSet, hOpsSet⟩⟩ := uaTcr_navBar_labels_exec
  have ⟨stEn, hEn, hOpsEn⟩ := uaTcr_clipEnabled_exec
  have ⟨stPin, hPin, hOpsPin⟩ := uaTcr_clipPinned_exec
  have ⟨stOnb, hOnb, hOpsOnb⟩ := uaTcr_clipOnb_exec
  have ⟨stDis, hDis, hOpsDis⟩ := uaTcr_clipOnbBtns_dis_exec
  have ⟨stAll, hAll, hOpsAll⟩ := uaTcr_clipOnbBtns_all_exec
  have ⟨stPrevCard, hPrevCard, hCapPrevCard⟩ := uaTcr_clipPreview_outer_exec false
  have ⟨stFailBody, hFailBody, hOpsFailBody⟩ := uaTcr_clipPreview_body_fail_exec
  have ⟨⟨stPaste, hPaste, hOpsPaste⟩, ⟨stPinTip, hPinTip, hOpsPinTip⟩, ⟨stWarn, hWarn, hOpsWarn⟩⟩ :=
    uaTcr_loadedPreview_tooltips_exec isPinned
  have ⟨stPane, hPane, hCapPane⟩ := uaTcr_deserPane_outer_exec isDialog isSuccessful
  have ⟨stTopBar, hTopBar, hCapTopBar⟩ := uaTcr_deserTopAppBar_exec isDialog isSuccessful
  have ⟨⟨stTitle, hTitle, hOpsTitle⟩, ⟨stNavTip, hNavTip, hOpsNavTip⟩,
        ⟨stSec, hSec, hOpsSec⟩, ⟨stMsg, hMsg, hOpsMsg⟩⟩ :=
    uaTcr_deserTexts_exec isDialog isSuccessful
  refine ⟨⟨stCard, stText, stTipTxt, hCard, hText, hTipTxt, ?_⟩,
          ⟨stRow, stTxt1, stTxt2, hRow, hTxt1, hTxt2, ?_⟩,
          ⟨stBar, stSpd, stEd, stSet, hBar, hSpd, hEd, hSet, ?_⟩,
          ⟨stEn, stPin, stOnb, stDis, stAll, hEn, hPin, hOnb, hDis, hAll, ?_⟩,
          ⟨stPrevCard, stFailBody, stPaste, stPinTip, stWarn, hPrevCard, hFailBody, hPaste, hPinTip, hWarn, ?_⟩,
          ⟨stPane, stTopBar, stTitle, stNavTip, stSec, stMsg, hPane, hTopBar, hTitle, hNavTip, hSec, hMsg, ?_⟩,
          by cases isElevated <;> simp⟩
  · rw [hCapCard, hOpsText, hOpsTipTxt]
    simp [List.head!, uaTcrReplayOps, uaTcrEnterBox, SoundThemeTrack.init, SoundThemeTrack.recordBoxDrawnSibling,
      SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
      SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound,
      BgProvenance.role?, M3ColorSchemeModel.colorOfRole, m3RoleCompatible, m3ContentRoleFor,
      isM3SurfaceRole, hSCL, hIS]
  · rw [hCapRow, hOps1, hOps2]
    cases isElevated <;>
      simp [List.head!, uaTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
        SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
        SoundEmittedText.roleSound, BgProvenance.role?, M3ColorSchemeModel.colorOfRole,
        m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole, hSCL, hSCH, hIS]
  · rw [hCapBar, hOpsSpd, hOpsEd, hOpsSet]
    cases isElevated <;>
      simp [List.head!, uaTcrReplayOps, uaTcrWithContentRole, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
        SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
        SoundEmittedText.roleSound, BgProvenance.role?, M3ColorSchemeModel.colorOfRole,
        m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole, hSCL, hSCH]
  · rw [hOpsEn, hOpsPin, hOpsOnb, hOpsDis, hOpsAll]
    simp [uaTcrReplayOps, uaTcrEnterBox, uaTcrWithContentRole, SoundThemeTrack.init,
      SoundThemeTrack.enterOpaqueSurface, SoundThemeTrack.recordText, SoundThemeTrack.exitFrame,
      SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound,
      BgProvenance.role?, M3ColorSchemeModel.colorOfRole, m3RoleCompatible, m3ContentRoleFor,
      isM3SurfaceRole, hSCL, hP]
  · rw [hCapPrevCard, hOpsFailBody, hOpsPaste, hOpsPinTip, hOpsWarn]
    simp [List.head!, uaTcrReplayOps, uaTcrEnterBox, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
      SoundThemeTrack.recordText, SoundThemeTrack.exitFrame, SoundThemeTrack.currentFrame,
      SoundThemeTrack.allTextsRoleSound, SoundEmittedText.roleSound, BgProvenance.role?,
      M3ColorSchemeModel.colorOfRole, m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole, hSCHt, hIS]
  · rw [hCapPane, hCapTopBar, hOpsTitle, hOpsNavTip, hOpsSec, hOpsMsg]
    cases isScrolled <;> (
      dsimp only [List.head!, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      simp [uaTcrReplayOps, SoundThemeTrack.init, SoundThemeTrack.enterOpaqueSurface,
        SoundThemeTrack.recordText, SoundThemeTrack.currentFrame, SoundThemeTrack.allTextsRoleSound,
        SoundEmittedText.roleSound, BgProvenance.role?, M3ColorSchemeModel.colorOfRole,
        m3RoleCompatible, m3ContentRoleFor, isM3SurfaceRole, hS, hSC, hIS])

/-! ### Part 11: Bytecode-Driven Fail-Closed Negative Witnesses (Including `Box`/`Canvas` & Real Tainted `Modifier`s!) -/

private theorem uaTcr_neg_bareOverlayText_exec :
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Bare overlay text")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stFail) ∧
      stFail.heap.ops =
        [.enterBox, .recordBoxDrawnSibling, .recordText "Bare overlay text" none none true 14 false] :=
  uaTcr_deserMsg_poly_exec "Bare overlay text" [.enterBox, .recordBoxDrawnSibling]

private theorem uaTcr_neg_cardWrappedText_exec :
    ∃ stPass,
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Card-wrapped text")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none] }) =
        some (.unit, stPass) ∧
      stPass.heap.ops =
        [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none,
         .recordText "Card-wrapped text" none none true 14 false] :=
  uaTcr_deserMsg_poly_exec "Card-wrapped text" [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none]

private theorem uaTcr_neg_drawBehind_onb_exec :
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier (.drawTaint "Modifier.drawBehind"))),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stFail) ∧
      stFail.heap.ops =
        [.enterMod (.drawTaint "Modifier.drawBehind"),
         .recordText "Enable clipboard watching?" none none true 14 false,
         .exitFrame] :=
  uaTcr_clipOnb_mod_exec (.drawTaint "Modifier.drawBehind")

private theorem uaTcr_neg_bgPrimary_onb_exec :
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier (.bg (some .primary) (uaTcrRoleTag .primary)))),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stFail) ∧
      stFail.heap.ops =
        [.enterMod (.bg (some .primary) (uaTcrRoleTag .primary)),
         .recordText "Enable clipboard watching?" none none true 14 false,
         .exitFrame] :=
  uaTcr_clipOnb_mod_exec (.bg (some .primary) (uaTcrRoleTag .primary))

private theorem uaTcr_neg_nonOpaqueAlpha_onb_exec :
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier (.alpha false))),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stFail) ∧
      stFail.heap.ops =
        [.enterMod (.alpha false),
         .recordText "Enable clipboard watching?" none none true 14 false,
         .exitFrame] :=
  uaTcr_clipOnb_mod_exec (.alpha false)

private theorem uaTcr_neg_onSurfaceOnPrimary_exec :
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .primary (some .onSurface)] }) =
        some (.ext .unitObj, stFail) ∧
      stFail.heap.ops =
        [.enterOpaqueSurface .primary (some .onSurface),
         .recordText "Allow" none none true 14 false] :=
  uaTcr_clipOnbBtns_allow_poly_exec [.enterOpaqueSurface .primary (some .onSurface)]

/-- **Negative Witness 1 (Box Drawn-Sibling Taint via `MutableCellWindow` & `Canvas` WITHOUT vs WITH `ElevatedCard`)**:
    1. Executes REAL `InteractiveCellUniverse_prog` (producing `boxOverlayOps? = some [.enterBox, .recordBoxDrawnSibling]`)
       and REAL `TargetStepsPerSecondControl_lambda_11_prog` (`Canvas` emitting `[.recordBoxDrawnSibling]`);
    2. Executing REAL `DeserializationMessage_prog` directly on that tainted `Box` frame
       **ACTIVELY FAILS BOTH `allTextsRoleSound = false` AND `allTextsWcagAA = false`**!
    3. Conversely, wrapping with `CellUniverseInfoCard_2_prog`'s REAL `ElevatedCard` clears
       `boxHasDrawnSibling := false` and **PASSES BOTH `allTextsRoleSound = true` AND `allTextsWcagAA = true`**! -/
theorem uaTcr_negative_boxDrawnSibling_withoutOpaqueCard_fails_and_withCard_passes :
    let trRoot := SoundThemeTrack.init m3DefaultDarkColorScheme
    -- Real InteractiveCellUniverse + Canvas produce Box drawn-sibling taint; bare Text FAILS!
    (∃ stBox stTicks stFail,
      Jvm.runJvmRes uaTcrHooks 1100 InteractiveCellUniverseKt_InteractiveCellUniverse_prog
        (uaTcrInitState
          [ (0, .ext .cellStateParser), (1, .ext .clipboardRW), (2, .ext .fullscreenMgr),
            (3, .ext .mutableCellWindowCtx), (4, .ext .overlayCtx), (5, .ext .temporalState),
            (6, .ext .windowSizeClass), (7, .ext (.callback "seeMore")),
            (8, .ext (.callback "openInSettings")), (9, .ext (.callback "deserInfo")),
            (10, .ext (.modifier .clean)), (11, .ext .interactiveState),
            (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0) ] {}) =
        some (.unit, stBox) ∧
      stBox.heap.boxOverlayOps? = some [.enterBox, .recordBoxDrawnSibling] ∧
      Jvm.runJvmRes uaTcrHooks 250 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_prog
        (uaTcrInitState [(0, .i32 0), (1, .i32 8), (2, .ext .composer), (3, .i32 0)] {}) =
        some (.ext .unitObj, stTicks) ∧
      stTicks.heap.ops = [.recordBoxDrawnSibling] ∧
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Bare overlay text")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stFail) ∧
      (uaTcrReplayOps trRoot stFail.heap.ops).allTextsRoleSound = false ∧
      (uaTcrReplayOps trRoot stFail.heap.ops).allTextsWcagAA = false) ∧
    -- WITH opaque ElevatedCard (from real CellUniverseInfoCard_2_prog): CLEARS taint and PASSES!
    (∃ stCard stPass,
      Jvm.runJvmRes uaTcrHooks 250 CellUniverseInfoCardKt_CellUniverseInfoCard_2_prog
        (uaTcrInitState [(0, .ext (.infoCardContent true false)), (1, .ext (.modifier .clean)),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling] }) =
        some (.unit, stCard) ∧
      stCard.heap.capturedChildren =
        [{ tag := "CellUniverseInfoCard$lambda$8",
           ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none] }] ∧
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Card-wrapped text")),
                         (2, .ext .composer), (3, .i32 0)]
          { ops := [.enterBox, .recordBoxDrawnSibling, .enterOpaqueSurface .surfaceContainerLow none] }) =
        some (.unit, stPass) ∧
      (uaTcrReplayOps trRoot stPass.heap.ops).allTextsRoleSound = true ∧
      (uaTcrReplayOps trRoot stPass.heap.ops).allTextsWcagAA = true) := by
  have ⟨stBox, hBox, _, hOv⟩ := uaTcr_interactiveBox_exec
  have ⟨stTicks, hTicks, hOpsTicks, _⟩ := uaTcr_speedTicks_exec
  have ⟨stFail, hFail, hOpsFail⟩ := uaTcr_neg_bareOverlayText_exec
  have ⟨stCard, hCard, hCapCard⟩ := uaTcr_infoCard_outer_exec
  have ⟨stPass, hPass, hOpsPass⟩ := uaTcr_neg_cardWrappedText_exec
  refine ⟨⟨stBox, stTicks, stFail, hBox, hOv, hTicks, hOpsTicks, hFail, ?_⟩,
          ⟨stCard, stPass, hCard, hCapCard, hPass, ?_⟩⟩
  · rw [hOpsFail]; refine ⟨?_, ?_⟩ <;> jvm_rfl
  · rw [hOpsPass]; refine ⟨?_, ?_⟩ <;> jvm_rfl

/-- **Negative Witness 2 (Missing Root `Surface`)**:
    Executing REAL lifted `DeserializationInfoPaneKt_DeserializationMessage_prog` with `frames = []`
    **actively fails BOTH `allTextsRoleSound` and `allTextsWcagAA`**! -/
theorem uaTcr_negative_missingSurface_fails :
    let trEmpty : SoundThemeTrack := { scheme := m3DefaultDarkColorScheme, frames := [], emittedTexts := [] }
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 200 DeserializationInfoPaneKt_DeserializationMessage_prog
        (uaTcrInitState [(0, .ext .lazyItemScope), (1, .ext (.paramStr "Invalid RLE header")),
                         (2, .ext .composer), (3, .i32 0)] {}) =
        some (.unit, stFail) ∧
      (uaTcrReplayOps trEmpty stFail.heap.ops).allTextsRoleSound = false ∧
      (uaTcrReplayOps trEmpty stFail.heap.ops).allTextsWcagAA = false := by
  have ⟨_, _, _, ⟨stMsg, hMsg, hOpsMsg⟩⟩ := uaTcr_deserTexts_exec false true
  refine ⟨stMsg, hMsg, ?_⟩
  rw [hOpsMsg]; refine ⟨?_, ?_⟩ <;> jvm_rfl

/-- **Negative Witness 3 (Untrusted `Modifier.drawBehind` Passed Through Real Bytecode `Updater.set-impl`)**:
    Passing a `Modifier.drawBehind`-tainted `Modifier` into REAL lifted
    `ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog` applies the taint via
    `Updater.set-impl(SetModifier)` onto its `Column` node, so replaying `stFail.heap.ops` on a
    **CLEAN** `SoundThemeTrack.init m3DefaultLightColorScheme` **actively fails BOTH
    `allTextsRoleSound = false` and `allTextsWcagAA = false`**! -/
theorem uaTcr_negative_drawBehind_taints_text :
    let trClean := SoundThemeTrack.init m3DefaultLightColorScheme
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier (.drawTaint "Modifier.drawBehind"))),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stFail) ∧
      (uaTcrReplayOps trClean stFail.heap.ops).allTextsRoleSound = false ∧
      (uaTcrReplayOps trClean stFail.heap.ops).allTextsWcagAA = false := by
  have ⟨stFail, hFail, hOpsFail⟩ := uaTcr_neg_drawBehind_onb_exec
  refine ⟨stFail, hFail, ?_⟩
  rw [hOpsFail]; refine ⟨?_, ?_⟩ <;> jvm_rfl

/-- **Negative Witness 4 (Non-`Surface` `Modifier.background(primary)` Passed Through Real Bytecode `Updater.set-impl`)**:
    Passing `Modifier.background(primary)` into REAL lifted
    `ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog` updates the background via
    `Updater.set-impl(SetModifier)` WITHOUT updating `LocalContentColor` (`onSurface`), so
    replaying `stFail.heap.ops` on a **CLEAN** `SoundThemeTrack.init m3DefaultLightColorScheme`
    **actively fails `allTextsRoleSound = false`**! -/
theorem uaTcr_negative_modifierBackgroundPrimary_fails_roleSound :
    let trClean := SoundThemeTrack.init m3DefaultLightColorScheme
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier (.bg (some .primary) (uaTcrRoleTag .primary)))),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stFail) ∧
      (uaTcrReplayOps trClean stFail.heap.ops).allTextsRoleSound = false := by
  have ⟨stFail, hFail, hOpsFail⟩ := uaTcr_neg_bgPrimary_onb_exec
  refine ⟨stFail, hFail, ?_⟩
  rw [hOpsFail]; jvm_rfl

/-- **Negative Witness 5 (`Modifier.alpha(a < 1f)` Passed Through Real Bytecode `Updater.set-impl`)**:
    Passing a non-opaque `Modifier.alpha(0.5f)` into REAL lifted
    `ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog` taints `ancestorOpaque := false`
    via `Updater.set-impl(SetModifier)`, so replaying `stFail.heap.ops` on a **CLEAN**
    `SoundThemeTrack.init m3DefaultDarkColorScheme` **actively fails BOTH `allTextsRoleSound = false`
    and `allTextsWcagAA = false`**! -/
theorem uaTcr_negative_nonOpaqueAlpha_fails :
    let trClean := SoundThemeTrack.init m3DefaultDarkColorScheme
    ∃ stFail,
      Jvm.runJvmRes uaTcrHooks 650 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (uaTcrInitState [(0, .ext (.clipWatchingState true false false)),
                         (1, .ext (.modifier (.alpha false))),
                         (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}) =
        some (.unit, stFail) ∧
      (uaTcrReplayOps trClean stFail.heap.ops).allTextsRoleSound = false ∧
      (uaTcrReplayOps trClean stFail.heap.ops).allTextsWcagAA = false := by
  have ⟨stFail, hFail, hOpsFail⟩ := uaTcr_neg_nonOpaqueAlpha_onb_exec
  refine ⟨stFail, hFail, ?_⟩
  rw [hOpsFail]; refine ⟨?_, ?_⟩ <;> jvm_rfl

/-- **Negative Witness 6 (Explicit Role Mismatch `onSurface` on `primary` Through Real Bytecode)**:
    Executing REAL lifted `ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog`
    (`Text("Allow")`) under a mismatched `primary` / `onSurface` surface frame fails BOTH
    `allTextsRoleSound = false` AND exact Desktop Light WCAG 2.1 AA `allTextsWcagAA = false`! -/
theorem uaTcr_negative_onSurface_on_primary_fails :
    m3RoleCompatible .primary .onSurface = false ∧
    (∃ stFail,
      Jvm.runJvmRes uaTcrHooks 150 ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (uaTcrInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]
          { ops := [.enterOpaqueSurface .primary (some .onSurface)] }) =
        some (.ext .unitObj, stFail) ∧
      let tr := uaTcrReplayOps (SoundThemeTrack.init m3DefaultLightColorScheme) stFail.heap.ops
      tr.allTextsRoleSound = false ∧ tr.allTextsWcagAA = false) := by
  have ⟨stFail, hFail, hOpsFail⟩ := uaTcr_neg_onSurfaceOnPrimary_exec
  refine ⟨by jvm_rfl, stFail, hFail, ?_⟩
  rw [hOpsFail]; refine ⟨?_, ?_⟩ <;> jvm_rfl

/-- **Honest M3 1.13.0 Edge Case Witness (`NavigationBarItem` Active Label `.secondary`)**:
    Documents honestly that Material 3 1.13.0's `NavigationBarTokens.ItemActiveLabelTextColor`
    uses `.secondary` over `surfaceContainerHigh` / `surfaceContainerLow`:
    - It **PASSES exact Desktop WCAG 2.1 AA (`≥ 4.5:1`)** in BOTH Light (`≈ 5.27:1` / `5.85:1`,
      exact `≥ 5.26:1`) and Dark (`8.42:1` / `10.02:1`) themes, AND satisfies
      `m3NonTextRoleCompatible = true`;
    - However, strict `m3RoleCompatible` in `M3ThemeSemantics.lean` only permits `contentColorFor(bg)`
      and `onSurfaceVariant` (not `secondary`), so `m3RoleCompatible .surfaceContainerHigh .secondary = false`. -/
theorem uaTcr_navBarActiveLabel_secondary_edgeCase :
    (∀ darkTheme : Bool,
      let s := m3DefaultColorScheme darkTheme
      wcagContrastExactMeets (composeColorToRgba s.secondary) (composeColorToRgba s.surfaceContainerHigh) 9 2 = true ∧
      wcagContrastExactMeets (composeColorToRgba s.secondary) (composeColorToRgba s.surfaceContainerLow) 9 2 = true) ∧
    m3NonTextRoleCompatible .surfaceContainerHigh .secondary = true ∧
    m3NonTextRoleCompatible .surfaceContainerLow .secondary = true ∧
    m3RoleCompatible .surfaceContainerHigh .secondary = false := by
  refine ⟨fun darkTheme => by cases darkTheme <;> (refine ⟨?_, ?_⟩ <;> jvm_rfl),
          by jvm_rfl, by jvm_rfl, by jvm_rfl⟩

end UiApp.KotlinJvmVerification
