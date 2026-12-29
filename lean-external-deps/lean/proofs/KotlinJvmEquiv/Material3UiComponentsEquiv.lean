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

import proofs.KotlinJvmEquiv.Material3ColorSchemeEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

/-!
# Material 3 1.13.0 UI Components (`CardColors`, `CardDefaults`, `CardKt`, `SurfaceKt`, `TextKt`)

Proves JVM bytecode equivalence for 100% of all 96 lifted Material 3 1.13.0 UI component methods:
1. `androidx/compose/material3/CardColors` (13 methods)
2. `androidx/compose/material3/CardDefaults` (18 methods)
3. `androidx/compose/material3/CardKt` (14 methods)
4. `androidx/compose/material3/SurfaceKt` (19 methods)
5. `androidx/compose/material3/SurfaceKt$Surface$1$3$1` (3 methods)
6. `androidx/compose/material3/TextKt` (29 methods)

Composes the real lifted `ColorScheme`, `ColorSchemeKt`, `MaterialTheme`, `ContentColorKt`,
`CardColors`, `CardDefaults`, `SurfaceKt`, `CardKt`, and `TextKt` bytecode directly and proves:
- `m3_surface_color_and_contentColor_wiring`
- `m3_cardDefaults_and_card_color_wiring`
- `m3_text_color_resolution_wiring`
-/

/-! ### 1. Domain Model, Heap & Observable UI Emission State -/

/-- Exact 4-channel `androidx.compose.material3.CardColors` model. -/
structure M3uiCardColors where
  containerColor : UInt64
  contentColor : UInt64
  disabledContainerColor : UInt64
  disabledContentColor : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Structured external value universe for Material 3 UI component bytecode verification. -/
inductive M3uiExt where
  | composer
  | scopeUpdateScope
  | applier
  | compLocalMap
  | composerEmpty
  | compositionLocal (tag : String)
  | providedVal (tag : String) (colorVal : UInt64) (dpVal : Float32) (styleColor : UInt64)
  | boxedColor (bits : UInt64)
  | boxedDp (v : Float32)
  | boxedAlign (v : UInt32)
  | modifier (bgColor : Option UInt64) (hasClip hasBorder hasShadow hasClick : Bool)
  | shape (id : Nat)
  | borderStroke (width : Float32) (color : UInt64)
  | cardElevation (defElev : Float32)
  | dpState (v : Float32)
  | textStyle (color : UInt64) (tag : Nat)
  | textLinkStyles (id : Nat)
  | spanStyle (color : UInt64)
  | annotatedString (id : Nat)
  | annotatedRange (kind : Nat) (hasStyles : Bool)
  | linkAnnotation (kind : Nat) (hasStyles : Bool)
  | colorProducer (color : UInt64)
  | textAutoSize
  | fontStyle
  | fontWeight
  | fontFamily
  | textDecoration
  | interactionSource
  | indication
  | rippleThemeConfig (isInsetRing : Bool)
  | rippleFocus (isInsetRing : Bool)
  | density (scale : Float32)
  | graphicsLayerScope
  | drawScope
  | semanticsReceiver
  | measurePolicy
  | inlineMap
  | textLayoutResult
  | pointerInputScope
  | continuation
  | mutationPolicy
  | cardDefaults
  | materialTheme
  | colorCompanion
  | colorSchemeKeyTokens
  | shapeKeyTokens
  | filledCardTokens
  | elevatedCardTokens
  | outlinedCardTokens
  | elevationTokens
  | modifierCompanion
  | alignmentCompanion
  | alignmentObj
  | arrangement
  | arrangementVert
  | boxScope
  | columnScope
  | composeUiNodeCompanion
  | textAlignCompanion
  | textDecorationCompanion
  | textOverflowCompanion
  | textUnitCompanion
  | unitVal
  | surface131
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | fn3 (tag : String)
  | surfaceLambda0 (modBg : Option UInt64) (shapeId : Nat) (color : UInt64) (absElev shadowElev : Float32) (hasBorder : Bool) (contentTag : String)
  | surfaceLambda1 (modBg : Option UInt64) (shapeId : Nat) (color : UInt64) (absElev shadowElev : Float32) (hasBorder enabled : Bool) (contentTag : String)
  | surfaceLambda2 (modBg : Option UInt64) (shapeId : Nat) (color : UInt64) (absElev shadowElev : Float32) (hasBorder selected enabled : Bool) (contentTag : String)
  | surfaceLambda3 (modBg : Option UInt64) (shapeId : Nat) (color : UInt64) (absElev shadowElev : Float32) (hasBorder checked enabled : Bool) (contentTag : String)
  | surfaceLambda4 (modBg : Option UInt64) (prodColor : UInt64) (schemeAddr : Nat) (tonalEnabled : Bool) (absElev shadowElev : Float32) (contentTag : String)
  | drawBehindVz10 (prodColor : UInt64) (schemeAddr : Nat) (tonalEnabled : Bool) (absElev : Float32)
  | cardLambda (contentTag : String)
  deriving Repr, Inhabited

/-- Linear-size structural equality on `M3uiExt` (avoids quadratic `DecidableEq` matcher blowup in the kernel). -/
def m3uiExtBeq (a b : M3uiExt) : Bool :=
  match a with
  | .composerEmpty => match b with | .composerEmpty => true | _ => false
  | .composer => match b with | .composer => true | _ => false
  | .scopeUpdateScope => match b with | .scopeUpdateScope => true | _ => false
  | .applier => match b with | .applier => true | _ => false
  | .compLocalMap => match b with | .compLocalMap => true | _ => false
  | .compositionLocal t => match b with | .compositionLocal t' => t == t' | _ => false
  | .providedVal t c d s => match b with | .providedVal t' c' d' s' => t == t' && c == c' && d == d' && s == s' | _ => false
  | .boxedColor x => match b with | .boxedColor x' => x == x' | _ => false
  | .boxedDp x => match b with | .boxedDp x' => x == x' | _ => false
  | .boxedAlign x => match b with | .boxedAlign x' => x == x' | _ => false
  | .modifier bg c bd sh cl => match b with | .modifier bg' c' bd' sh' cl' => bg == bg' && c == c' && bd == bd' && sh == sh' && cl == cl' | _ => false
  | .shape i => match b with | .shape i' => i == i' | _ => false
  | .borderStroke w c => match b with | .borderStroke w' c' => w == w' && c == c' | _ => false
  | .cardElevation d => match b with | .cardElevation d' => d == d' | _ => false
  | .dpState v => match b with | .dpState v' => v == v' | _ => false
  | .textStyle c t => match b with | .textStyle c' t' => c == c' && t == t' | _ => false
  | .textLinkStyles i => match b with | .textLinkStyles i' => i == i' | _ => false
  | .spanStyle c => match b with | .spanStyle c' => c == c' | _ => false
  | .annotatedString i => match b with | .annotatedString i' => i == i' | _ => false
  | .annotatedRange k h => match b with | .annotatedRange k' h' => k == k' && h == h' | _ => false
  | .linkAnnotation k h => match b with | .linkAnnotation k' h' => k == k' && h == h' | _ => false
  | .colorProducer c => match b with | .colorProducer c' => c == c' | _ => false
  | .textAutoSize => match b with | .textAutoSize => true | _ => false
  | .fontStyle => match b with | .fontStyle => true | _ => false
  | .fontWeight => match b with | .fontWeight => true | _ => false
  | .fontFamily => match b with | .fontFamily => true | _ => false
  | .textDecoration => match b with | .textDecoration => true | _ => false
  | .interactionSource => match b with | .interactionSource => true | _ => false
  | .indication => match b with | .indication => true | _ => false
  | .rippleThemeConfig x => match b with | .rippleThemeConfig x' => x == x' | _ => false
  | .rippleFocus x => match b with | .rippleFocus x' => x == x' | _ => false
  | .density s => match b with | .density s' => s == s' | _ => false
  | .graphicsLayerScope => match b with | .graphicsLayerScope => true | _ => false
  | .drawScope => match b with | .drawScope => true | _ => false
  | .semanticsReceiver => match b with | .semanticsReceiver => true | _ => false
  | .measurePolicy => match b with | .measurePolicy => true | _ => false
  | .inlineMap => match b with | .inlineMap => true | _ => false
  | .textLayoutResult => match b with | .textLayoutResult => true | _ => false
  | .pointerInputScope => match b with | .pointerInputScope => true | _ => false
  | .continuation => match b with | .continuation => true | _ => false
  | .mutationPolicy => match b with | .mutationPolicy => true | _ => false
  | .cardDefaults => match b with | .cardDefaults => true | _ => false
  | .materialTheme => match b with | .materialTheme => true | _ => false
  | .colorCompanion => match b with | .colorCompanion => true | _ => false
  | .colorSchemeKeyTokens => match b with | .colorSchemeKeyTokens => true | _ => false
  | .shapeKeyTokens => match b with | .shapeKeyTokens => true | _ => false
  | .filledCardTokens => match b with | .filledCardTokens => true | _ => false
  | .elevatedCardTokens => match b with | .elevatedCardTokens => true | _ => false
  | .outlinedCardTokens => match b with | .outlinedCardTokens => true | _ => false
  | .elevationTokens => match b with | .elevationTokens => true | _ => false
  | .modifierCompanion => match b with | .modifierCompanion => true | _ => false
  | .alignmentCompanion => match b with | .alignmentCompanion => true | _ => false
  | .alignmentObj => match b with | .alignmentObj => true | _ => false
  | .arrangement => match b with | .arrangement => true | _ => false
  | .arrangementVert => match b with | .arrangementVert => true | _ => false
  | .boxScope => match b with | .boxScope => true | _ => false
  | .columnScope => match b with | .columnScope => true | _ => false
  | .composeUiNodeCompanion => match b with | .composeUiNodeCompanion => true | _ => false
  | .textAlignCompanion => match b with | .textAlignCompanion => true | _ => false
  | .textDecorationCompanion => match b with | .textDecorationCompanion => true | _ => false
  | .textOverflowCompanion => match b with | .textOverflowCompanion => true | _ => false
  | .textUnitCompanion => match b with | .textUnitCompanion => true | _ => false
  | .unitVal => match b with | .unitVal => true | _ => false
  | .surface131 => match b with | .surface131 => true | _ => false
  | .fn0 t => match b with | .fn0 t' => t == t' | _ => false
  | .fn1 t => match b with | .fn1 t' => t == t' | _ => false
  | .fn2 t => match b with | .fn2 t' => t == t' | _ => false
  | .fn3 t => match b with | .fn3 t' => t == t' | _ => false
  | .surfaceLambda0 m s c ae se hb ct => match b with
    | .surfaceLambda0 m' s' c' ae' se' hb' ct' => m == m' && s == s' && c == c' && ae == ae' && se == se' && hb == hb' && ct == ct'
    | _ => false
  | .surfaceLambda1 m s c ae se hb en ct => match b with
    | .surfaceLambda1 m' s' c' ae' se' hb' en' ct' => m == m' && s == s' && c == c' && ae == ae' && se == se' && hb == hb' && en == en' && ct == ct'
    | _ => false
  | .surfaceLambda2 m s c ae se hb sl en ct => match b with
    | .surfaceLambda2 m' s' c' ae' se' hb' sl' en' ct' => m == m' && s == s' && c == c' && ae == ae' && se == se' && hb == hb' && sl == sl' && en == en' && ct == ct'
    | _ => false
  | .surfaceLambda3 m s c ae se hb ch en ct => match b with
    | .surfaceLambda3 m' s' c' ae' se' hb' ch' en' ct' => m == m' && s == s' && c == c' && ae == ae' && se == se' && hb == hb' && ch == ch' && en == en' && ct == ct'
    | _ => false
  | .surfaceLambda4 m pc sa te ae se ct => match b with
    | .surfaceLambda4 m' pc' sa' te' ae' se' ct' => m == m' && pc == pc' && sa == sa' && te == te' && ae == ae' && se == se' && ct == ct'
    | _ => false
  | .drawBehindVz10 pc sa te ae => match b with
    | .drawBehindVz10 pc' sa' te' ae' => pc == pc' && sa == sa' && te == te' && ae == ae'
    | _ => false
  | .cardLambda ct => match b with | .cardLambda ct' => ct == ct' | _ => false

instance : BEq M3uiExt := ⟨m3uiExtBeq⟩

/-- Mutable UI runtime state & observable emission log verified by every theorem. -/
structure M3uiHeap where
  traceEnabled : Bool := false
  shouldExecute : Bool := true
  defaultsInvalid : Bool := false
  inserting : Bool := false
  hasEndRestartScope : Bool := false
  tonalElevationEnabled : Bool := true
  themeSchemeAddr : Nat := 0
  localContentColor : UInt64 := m3csColorBlack
  localAbsTonalElevation : Float32 := i32ToFloat32 0
  localTextStyleColor : UInt64 := m3csColorUnspecified
  densityScale : Float32 := i32ToFloat32 1
  rememberedVal : JvmVal M3uiExt := .ext .composerEmpty
  rippleIsInsetRing : Bool := false
  cardShadowElev : Float32 := i32ToFloat32 0
  logFn : Float → Float := fun _ => 0.0
  colorCopyAlphaFn : UInt64 → Float32 → UInt64 := fun c _ => c
  compositeOverFn : UInt64 → UInt64 → UInt64 := fun fg _ => fg
  -- Observable UI emissions recorded by verified calls
  providedContentColor : Option UInt64 := none
  providedAbsElevation : Option Float32 := none
  providedTextStyleColor : Option UInt64 := none
  lastSurfaceColor : Option UInt64 := none
  lastSurfaceContentColor : Option UInt64 := none
  lastSurfaceTonalElev : Option Float32 := none
  lastBackgroundColor : Option UInt64 := none
  lastBasicTextColor : Option UInt64 := none
  lastBasicTextProducerColor : Option UInt64 := none
  lastDelegatedColor : Option UInt64 := none
  lastDelegatedTextStyle : Option UInt64 := none
  lastDelegatedChanged : Option UInt32 := none
  lastDrawRectColor : Option UInt64 := none
  lastUpdateScopeCalled : Bool := false
  lastContentInvoked : Bool := false
  lastSkipped : Bool := false
  lastContainerSemantics : Bool := false
  lastShadowSet : Option Float32 := none

instance : Inhabited M3uiHeap := ⟨{}⟩

def m3uiToM3csHeap (hp : M3uiHeap) : M3csHeap where
  traceEnabled := hp.traceEnabled
  tonalElevationEnabled := hp.tonalElevationEnabled
  localContentColor := hp.localContentColor
  themeSchemeAddr := hp.themeSchemeAddr
  logFn := hp.logFn
  colorCopyAlphaFn := hp.colorCopyAlphaFn
  compositeOverFn := hp.compositeOverFn

def m3uiCardColorsFields (c : M3uiCardColors) : List (String × JvmVal M3uiExt) :=
  [ ("disabledContentColor", .i64 c.disabledContentColor)
  , ("disabledContainerColor", .i64 c.disabledContainerColor)
  , ("contentColor", .i64 c.contentColor)
  , ("containerColor", .i64 c.containerColor)
  ]

def m3uiReadCardColors? (h : JvmHeap M3uiExt) (v : JvmVal M3uiExt) : Option M3uiCardColors :=
  match v with
  | .heapRef addr =>
    match h.get? addr with
    | some (.instance "androidx/compose/material3/CardColors" fields) =>
      let get64 (name : String) : Option UInt64 :=
        match (fields.find? (fun (f, _) => f == name)).map Prod.snd with
        | some (.i64 x) => some x
        | _ => none
      do
        let c1 ← get64 "containerColor"
        let c2 ← get64 "contentColor"
        let c3 ← get64 "disabledContainerColor"
        let c4 ← get64 "disabledContentColor"
        pure { containerColor := c1, contentColor := c2, disabledContainerColor := c3, disabledContentColor := c4 }
    | _ => none
  | _ => none

def m3uiColorSchemeFields (s : M3csColorScheme48)
    (cachedCard cachedElev cachedOut : JvmVal M3uiExt := .null) : List (String × JvmVal M3uiExt) :=
  [ ("defaultOutlinedCardColorsCached", cachedOut)
  , ("defaultElevatedCardColorsCached", cachedElev)
  , ("defaultCardColorsCached", cachedCard)
  , ("onTertiaryFixedVariant", .i64 s.onTertiaryFixedVariant)
  , ("onTertiaryFixed", .i64 s.onTertiaryFixed)
  , ("tertiaryFixedDim", .i64 s.tertiaryFixedDim)
  , ("tertiaryFixed", .i64 s.tertiaryFixed)
  , ("onSecondaryFixedVariant", .i64 s.onSecondaryFixedVariant)
  , ("onSecondaryFixed", .i64 s.onSecondaryFixed)
  , ("secondaryFixedDim", .i64 s.secondaryFixedDim)
  , ("secondaryFixed", .i64 s.secondaryFixed)
  , ("onPrimaryFixedVariant", .i64 s.onPrimaryFixedVariant)
  , ("onPrimaryFixed", .i64 s.onPrimaryFixed)
  , ("primaryFixedDim", .i64 s.primaryFixedDim)
  , ("primaryFixed", .i64 s.primaryFixed)
  , ("surfaceContainerLowest", .i64 s.surfaceContainerLowest)
  , ("surfaceContainerLow", .i64 s.surfaceContainerLow)
  , ("surfaceContainerHighest", .i64 s.surfaceContainerHighest)
  , ("surfaceContainerHigh", .i64 s.surfaceContainerHigh)
  , ("surfaceContainer", .i64 s.surfaceContainer)
  , ("surfaceDim", .i64 s.surfaceDim)
  , ("surfaceBright", .i64 s.surfaceBright)
  , ("scrim", .i64 s.scrim)
  , ("outlineVariant", .i64 s.outlineVariant)
  , ("outline", .i64 s.outline)
  , ("onErrorContainer", .i64 s.onErrorContainer)
  , ("errorContainer", .i64 s.errorContainer)
  , ("onError", .i64 s.onError)
  , ("error", .i64 s.error)
  , ("inverseOnSurface", .i64 s.inverseOnSurface)
  , ("inverseSurface", .i64 s.inverseSurface)
  , ("surfaceTint", .i64 s.surfaceTint)
  , ("onSurfaceVariant", .i64 s.onSurfaceVariant)
  , ("surfaceVariant", .i64 s.surfaceVariant)
  , ("onSurface", .i64 s.onSurface)
  , ("surface", .i64 s.surface)
  , ("onBackground", .i64 s.onBackground)
  , ("background", .i64 s.background)
  , ("onTertiaryContainer", .i64 s.onTertiaryContainer)
  , ("tertiaryContainer", .i64 s.tertiaryContainer)
  , ("onTertiary", .i64 s.onTertiary)
  , ("tertiary", .i64 s.tertiary)
  , ("onSecondaryContainer", .i64 s.onSecondaryContainer)
  , ("secondaryContainer", .i64 s.secondaryContainer)
  , ("onSecondary", .i64 s.onSecondary)
  , ("secondary", .i64 s.secondary)
  , ("inversePrimary", .i64 s.inversePrimary)
  , ("onPrimaryContainer", .i64 s.onPrimaryContainer)
  , ("primaryContainer", .i64 s.primaryContainer)
  , ("onPrimary", .i64 s.onPrimary)
  , ("primary", .i64 s.primary)
  ]

def m3uiColorSchemeFieldsCard (s : M3csColorScheme48) (cachedCard : JvmVal M3uiExt) :
    List (String × JvmVal M3uiExt) :=
  ("defaultCardColorsCached", cachedCard) ::
  ("defaultOutlinedCardColorsCached", .null) ::
  ("defaultElevatedCardColorsCached", .null) ::
  (m3uiColorSchemeFields s).drop 3

def m3uiColorSchemeFieldsElev (s : M3csColorScheme48) (cachedElev : JvmVal M3uiExt) :
    List (String × JvmVal M3uiExt) :=
  ("defaultElevatedCardColorsCached", cachedElev) ::
  ("defaultOutlinedCardColorsCached", .null) ::
  ("defaultCardColorsCached", .null) ::
  (m3uiColorSchemeFields s).drop 3

def m3uiReadScheme48? (h : JvmHeap M3uiExt) (v : JvmVal M3uiExt) : Option M3csColorScheme48 :=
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

def m3uiSchemeHeap (s : M3csColorScheme48)
    (cachedCard cachedElev cachedOut : JvmVal M3uiExt := .null) : JvmHeap M3uiExt :=
  { objects := #[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s cachedCard cachedElev cachedOut)] }

def m3uiCardHeap (c : M3uiCardColors) : JvmHeap M3uiExt :=
  { objects := #[.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c)] }

def m3uiInitState (slots : List (Nat × JvmVal M3uiExt))
    (jh : JvmHeap M3uiExt := {}) (hp : M3uiHeap := {}) : JvmState M3uiExt M3uiHeap :=
  initJvmState slots (.i32 0) hp jh

def m3uiTakeOrElse (c fallback : UInt64) : UInt64 :=
  if c == m3csColorUnspecified then fallback else c

def m3uiResolveTextColor (color styleColor localContent : UInt64) : UInt64 :=
  if color == m3csColorUnspecified then
    if styleColor == m3csColorUnspecified then localContent else styleColor
  else color

def m3uiExpectedDefaultCardColors (hp : M3uiHeap) (s : M3csColorScheme48) : M3uiCardColors :=
  let cont := m3csFromToken48 s 30 -- SurfaceContainerHighest
  let onCont := m3csContentColorFor48 s cont
  let disCont := hp.compositeOverFn (hp.colorCopyAlphaFn (m3csFromToken48 s 26) (Float32.ofBits 1052938076)) cont
  let disOnCont := hp.colorCopyAlphaFn onCont (Float32.ofBits 1052938076)
  ⟨cont, onCont, disCont, disOnCont⟩

def m3uiExpectedDefaultElevatedCardColors (hp : M3uiHeap) (s : M3csColorScheme48) : M3uiCardColors :=
  let cont := m3csFromToken48 s 31 -- SurfaceContainerLow
  let onCont := m3csContentColorFor48 s cont
  let disCont := hp.compositeOverFn (hp.colorCopyAlphaFn (m3csFromToken48 s 25) (Float32.ofBits 1052938076)) (m3csFromToken48 s 25)
  let disOnCont := hp.colorCopyAlphaFn onCont (Float32.ofBits 1052938076)
  ⟨cont, onCont, disCont, disOnCont⟩

def m3uiExpectedDefaultOutlinedCardColors (hp : M3uiHeap) (s : M3csColorScheme48) : M3uiCardColors :=
  let cont := m3csFromToken48 s 25 -- Surface
  let onCont := m3csContentColorFor48 s cont
  let disOnCont := hp.colorCopyAlphaFn onCont (Float32.ofBits 1052938076)
  ⟨cont, onCont, cont, disOnCont⟩

/-! ### 2. Real Lifted Bytecode Executors & O(1) Symbolic Lemmas -/

def m3uiPrim0Hooks : JvmHooks M3uiExt M3uiHeap where
  beqExt := fun a b => a == b
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Long", "hashCode", "(J)I", .i64 v :: rest =>
      let h : UInt32 := (v ^^^ (v >>> 32)).toUInt32
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | "kotlin/ULong", "hashCode-impl", "(J)I", .i64 v :: rest =>
      let h : UInt32 := (v ^^^ (v >>> 32)).toUInt32
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | _, _, _, _ => .inr none

private instance : HasDefaultIsZero m3uiPrim0Hooks := ⟨rfl⟩

/-- Execute real lifted `Color.hashCode-impl(J)I`. -/
def m3uiExecColorHashCode (v : UInt64) : Option UInt32 :=
  match runJvmFast m3uiPrim0Hooks 15 Color_hashCode_impl_prog 0 Color_hashCode_impl_prog
      (initJvmState [(0, .i64 v)] (.i32 0) ({} : M3uiHeap) {}) with
  | some (.i32 h) => some h
  | _ => none

/-- Execute real lifted `RecomposeScopeImplKt.updateChangedFlags(I)I`. -/
def m3uiExecUpdateChangedFlags (flags : UInt32) : Option UInt32 :=
  match runJvmFast m3uiPrim0Hooks 30 RecomposeScopeImplKt_updateChangedFlags_prog 0
      RecomposeScopeImplKt_updateChangedFlags_prog
      (initJvmState [(0, .i32 flags)] (.i32 0) ({} : M3uiHeap) {}) with
  | some (.i32 r) => some r
  | _ => none

/-- Execute real lifted `CardColors.<init>(JJJJ)V` on heap object `addr`. -/
def m3uiExecCardColorsInit (addr : Nat) (c : M3uiCardColors) (jh : JvmHeap M3uiExt) :
    Option (JvmHeap M3uiExt) :=
  match runJvmResFast m3uiPrim0Hooks 30 CardColors_init_prog 0 CardColors_init_prog
      (initJvmState [(0, .heapRef addr), (1, .i64 c.containerColor), (3, .i64 c.contentColor),
        (5, .i64 c.disabledContainerColor), (7, .i64 c.disabledContentColor)]
        (.i32 0) ({} : M3uiHeap) jh) with
  | some (.unit, endSt) => some endSt.jvmHeap
  | _ => none

/-- Execute real lifted `ColorSchemeKt.contentColorFor-4WTKRHQ` via `m3csBaseHooks`! -/
@[irreducible] def m3uiExecContentColorFor (s : M3csColorScheme48) (bg : UInt64) : Option UInt64 :=
  match runJvm m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog
      (m3csInitState [(0, .heapRef 0), (1, .i64 bg)] (m3csSchemeHeap s)) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `ColorSchemeKt.fromToken-_Htp75A` via `m3csBaseHooks`! -/
@[irreducible] def m3uiExecFromToken (s : M3csColorScheme48) (tok : UInt32) : Option UInt64 :=
  match runJvm m3csBaseHooks 500 ColorSchemeKt_fromToken_prog
      (m3csInitState [(0, .heapRef 0), (1, .i32 tok)] (m3csSchemeHeap s)) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `ColorSchemeKt.contentColorFor-ek8zF_U` via `m3csTopHooks`! -/
@[irreducible] def m3uiExecContentColorFor1 (s : M3csColorScheme48) (bg localFg : UInt64) (trace : Bool)
    (changed : UInt32) : Option UInt64 :=
  let hp : M3csHeap := { traceEnabled := trace, themeSchemeAddr := 0, localContentColor := localFg }
  match runJvm m3csTopHooks 100 ColorSchemeKt_contentColorFor_1_prog
      (m3csInitState [(0, .i64 bg), (2, .ext .composer), (3, .i32 changed)] (m3csSchemeHeap s) hp) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `ColorSchemeKt.applyTonalElevation-RFCenO8` via `m3csHooks`! -/
@[irreducible] def m3uiExecApplyTonalElevation (s : M3csColorScheme48) (bg : UInt64) (elev : Float32)
    (hp : M3uiHeap) (changed : UInt32) : Option UInt64 :=
  let csHp : M3csHeap := { m3uiToM3csHeap hp with }
  match runJvm m3csHooks 100 ColorSchemeKt_applyTonalElevation_prog
      (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)]
        (m3csSchemeHeap s) csHp) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `ColorSchemeKt.surfaceColorAtElevation-3ABfNKs` via `m3csBaseHooks`! -/
@[irreducible] def m3uiExecSurfaceColorAtElevation (s : M3csColorScheme48) (elev : Float32) (hp : M3uiHeap) :
    Option UInt64 :=
  match runJvm m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog
      (m3csInitState [(0, .heapRef 0), (1, .f32 elev)] (m3csSchemeHeap s) (m3uiToM3csHeap hp)) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `ColorSchemeKt.getValue` via `m3csTopHooks`! -/
@[irreducible] def m3uiExecGetValue (s : M3csColorScheme48) (tok : UInt32) (trace : Bool) (changed : UInt32) :
    Option UInt64 :=
  let hp : M3csHeap := { traceEnabled := trace, themeSchemeAddr := 0 }
  match runJvm m3csTopHooks 60 ColorSchemeKt_getValue_prog
      (m3csInitState [(0, .i32 tok), (1, .ext .composer), (2, .i32 changed)] (m3csSchemeHeap s) hp) with
  | some (.i64 c) => some c
  | _ => none

/-- Execute real lifted `MaterialTheme.getColorScheme` via `m3csHooks`! -/
@[irreducible] def m3uiExecMaterialThemeGetColorScheme (trace : Bool) (schemeAddr : Nat) (changed : UInt32) :
    Option Nat :=
  let hp : M3csHeap := { traceEnabled := trace, themeSchemeAddr := schemeAddr }
  match runJvm m3csHooks 60 MaterialTheme_getColorScheme_prog
      (m3csInitState [(0, .ext .materialTheme), (1, .ext .composer), (2, .i32 changed)] {} hp) with
  | some (.heapRef addr) => some addr
  | _ => none

theorem m3ui_execContentColorFor_eq (s : M3csColorScheme48) (bg : UInt64) :
    m3uiExecContentColorFor s bg = some (m3csContentColorFor48 s bg) := by
  unfold m3uiExecContentColorFor
  rw [m3_colorSchemeKt_contentColorFor_equiv]

theorem m3ui_execFromToken_eq (s : M3csColorScheme48) (tok : UInt32) :
    m3uiExecFromToken s tok = some (m3csFromToken48 s tok) := by
  unfold m3uiExecFromToken
  rw [m3_colorSchemeKt_fromToken_equiv]

theorem m3ui_execContentColorFor1_eq (s : M3csColorScheme48) (bg localFg : UInt64)
    (trace : Bool) (changed : UInt32) :
    m3uiExecContentColorFor1 s bg localFg trace changed =
      some (let ccf := m3csContentColorFor48 s bg; if ccf == m3csColorUnspecified then localFg else ccf) := by
  unfold m3uiExecContentColorFor1; dsimp only
  rw [m3_colorSchemeKt_contentColorFor_1_equiv]

theorem m3ui_execSurfaceColorAtElevation_eq (s : M3csColorScheme48) (elev : Float32)
    (hp : M3uiHeap) :
    m3uiExecSurfaceColorAtElevation s elev hp = some (m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s elev) := by
  unfold m3uiExecSurfaceColorAtElevation
  rw [m3_colorSchemeKt_surfaceColorAtElevation_equiv]

theorem m3ui_execGetValue_eq (s : M3csColorScheme48) (tok : UInt32) (trace : Bool)
    (changed : UInt32) :
    m3uiExecGetValue s tok trace changed = some (m3csFromToken48 s tok) := by
  unfold m3uiExecGetValue; dsimp only
  rw [m3_colorSchemeKt_getValue_equiv]

theorem m3ui_execMaterialThemeGetColorScheme_eq (trace : Bool) (schemeAddr : Nat)
    (changed : UInt32) :
    m3uiExecMaterialThemeGetColorScheme trace schemeAddr changed = some schemeAddr := by
  unfold m3uiExecMaterialThemeGetColorScheme; dsimp only
  rw [m3_materialTheme_getColorScheme_equiv trace schemeAddr 0 0 0 changed]

theorem m3ui_execColorHashCode_eq (v : UInt64) :
    m3uiExecColorHashCode v = some (v ^^^ (v >>> 32)).toUInt32 := by
  unfold m3uiExecColorHashCode
  jvm_rfl

theorem m3ui_runJvm_of_fast {hooks : JvmHooks M3uiExt M3uiHeap}
    (hz : hooks.iteZero? = fun v jump fall =>
      match v.asI32? with | some x => defaultIteVal (x == 0) jump fall | none => none)
    (hnz : hooks.iteNonZero? = fun v jump fall =>
      match v.asI32? with | some x => defaultIteVal (!(x == 0)) jump fall | none => none)
    (hisz : hooks.isZero? = fun v => v.asI32?.map (· == 0))
    {fuel : Nat} {prog : List JvmInstr} {st : JvmState M3uiExt M3uiHeap} {v : JvmVal M3uiExt}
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

theorem m3ui_runJvmResFast_step (hooks : JvmHooks M3uiExt M3uiHeap)
    {f pc : Nat} {prog rest : List JvmInstr} {instr : JvmInstr}
    {stk : List (JvmVal M3uiExt)} {locs : Nat → JvmVal M3uiExt}
    {jh : JvmHeap M3uiExt} {hp : M3uiHeap}
    {st' : JvmState M3uiExt M3uiHeap}
    (hbr : isBranchInstr instr = false)
    (hno : instr ≠ .i2l)
    (hstep : stepInstr hooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    runJvmResFast hooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      runJvmResFast hooks f prog (pc + 1) rest st' :=
  runJvmResFast_step_of_stepInstr hooks hbr (fun ⟨h, _⟩ => hno h) hstep hpc'

theorem m3ui_runJvmFast_step (hooks : JvmHooks M3uiExt M3uiHeap)
    {f pc : Nat} {prog rest : List JvmInstr} {instr : JvmInstr}
    {stk : List (JvmVal M3uiExt)} {locs : Nat → JvmVal M3uiExt}
    {jh : JvmHeap M3uiExt} {hp : M3uiHeap}
    {st' : JvmState M3uiExt M3uiHeap}
    (hbr : isBranchInstr instr = false)
    (hno : instr ≠ .i2l)
    (hstep : stepInstr hooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    runJvmFast hooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      runJvmFast hooks f prog (pc + 1) rest st' := by
  unfold runJvmFast
  rw [m3ui_runJvmResFast_step hooks hbr hno hstep hpc']

/-! ### 3. Layered Hooks (`m3uiBaseHooks` → `m3uiMidHooks` → `m3uiTopHooks`) -/

private def m3uiPopExact : Nat → List (JvmVal M3uiExt) → Option (List (JvmVal M3uiExt))
  | 0, stk => some stk
  | n + 1, _ :: rest => m3uiPopExact n rest
  | _ + 1, [] => none

private def m3uiResolveStatic (_st : JvmState M3uiExt M3uiHeap) (cls field desc : String) :
    Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/CardDefaults" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/CardDefaults;" then some (.ext .cardDefaults) else none
  | "androidx/compose/material3/MaterialTheme" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/MaterialTheme;" then some (.ext .materialTheme) else none
  | "androidx/compose/material3/SurfaceKt" =>
    if field == "LocalAbsoluteTonalElevation" && desc == "Landroidx/compose/runtime/ProvidableCompositionLocal;" then
      some (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))
    else none
  | "androidx/compose/material3/SurfaceKt$Surface$1$3$1" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/SurfaceKt$Surface$1$3$1;" then some (.ext .surface131) else none
  | "androidx/compose/material3/TextKt" =>
    if field == "LocalTextStyle" && desc == "Landroidx/compose/runtime/ProvidableCompositionLocal;" then
      some (.ext (.compositionLocal "LocalTextStyle"))
    else none
  | "androidx/compose/material3/tokens/ColorSchemeKeyTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ColorSchemeKeyTokens;" then some (.ext .colorSchemeKeyTokens) else none
  | "androidx/compose/material3/tokens/ShapeKeyTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ShapeKeyTokens;" then some (.ext .shapeKeyTokens) else none
  | "androidx/compose/material3/tokens/FilledCardTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/FilledCardTokens;" then some (.ext .filledCardTokens) else none
  | "androidx/compose/material3/tokens/ElevatedCardTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ElevatedCardTokens;" then some (.ext .elevatedCardTokens) else none
  | "androidx/compose/material3/tokens/OutlinedCardTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/OutlinedCardTokens;" then some (.ext .outlinedCardTokens) else none
  | "androidx/compose/material3/tokens/ElevationTokens" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/material3/tokens/ElevationTokens;" then some (.ext .elevationTokens) else none
  | "androidx/compose/foundation/layout/Arrangement" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/foundation/layout/Arrangement;" then some (.ext .arrangement) else none
  | "androidx/compose/foundation/layout/BoxScopeInstance" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/foundation/layout/BoxScopeInstance;" then some (.ext .boxScope) else none
  | "androidx/compose/foundation/layout/ColumnScopeInstance" =>
    if field == "INSTANCE" && desc == "Landroidx/compose/foundation/layout/ColumnScopeInstance;" then some (.ext .columnScope) else none
  | "androidx/compose/runtime/Composer" =>
    if field == "Companion" && desc == "Landroidx/compose/runtime/Composer$Companion;" then some (.ext .composerEmpty) else none
  | "androidx/compose/runtime/ProvidedValue" =>
    if field == "$stable" && desc == "I" then some (.i32 8) else none
  | "androidx/compose/ui/Alignment" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/Alignment$Companion;" then some (.ext .alignmentCompanion) else none
  | "androidx/compose/ui/Modifier" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/Modifier$Companion;" then some (.ext .modifierCompanion) else none
  | "androidx/compose/ui/graphics/Color" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/graphics/Color$Companion;" then some (.ext .colorCompanion) else none
  | "androidx/compose/ui/node/ComposeUiNode" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/node/ComposeUiNode$Companion;" then some (.ext .composeUiNodeCompanion) else none
  | "androidx/compose/ui/text/style/TextAlign" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/text/style/TextAlign$Companion;" then some (.ext .textAlignCompanion) else none
  | "androidx/compose/ui/text/style/TextDecoration" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/text/style/TextDecoration$Companion;" then some (.ext .textDecorationCompanion) else none
  | "androidx/compose/ui/text/style/TextOverflow" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/text/style/TextOverflow$Companion;" then some (.ext .textOverflowCompanion) else none
  | "androidx/compose/ui/unit/TextUnit" =>
    if field == "Companion" && desc == "Landroidx/compose/ui/unit/TextUnit$Companion;" then some (.ext .textUnitCompanion) else none
  | "kotlin/Unit" =>
    if field == "INSTANCE" && desc == "Lkotlin/Unit;" then some (.ext .unitVal) else none
  | _ => none

private def m3uiStepNewClass (st : JvmState M3uiExt M3uiHeap) (cls : String) :
    Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

private def m3uiCheckCast : String → JvmVal M3uiExt → Option (JvmVal M3uiExt) :=
  defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifierCompanion => some (.ext (.modifier none false false false false))
    | "androidx/compose/ui/Modifier", .modifier bg c b s cl => some (.ext (.modifier bg c b s cl))
    | "androidx/compose/runtime/CompositionLocal", .compositionLocal tag => some (.ext (.compositionLocal tag))
    | "androidx/compose/ui/graphics/Color", .boxedColor bits => some (.ext (.boxedColor bits))
    | "androidx/compose/ui/unit/Dp", .boxedDp v => some (.ext (.boxedDp v))
    | "androidx/compose/ui/unit/Density", .density sc => some (.ext (.density sc))
    | "androidx/compose/foundation/BorderStroke", .borderStroke w c => some (.ext (.borderStroke w c))
    | "androidx/compose/foundation/Indication", .indication => some (.ext .indication)
    | "androidx/compose/foundation/interaction/InteractionSource", .interactionSource => some (.ext .interactionSource)
    | "androidx/compose/foundation/interaction/MutableInteractionSource", .interactionSource => some (.ext .interactionSource)
    | "androidx/compose/foundation/layout/BoxScope", .boxScope => some (.ext .boxScope)
    | "androidx/compose/material3/RippleThemeConfiguration", .rippleThemeConfig b => some (.ext (.rippleThemeConfig b))
    | "androidx/compose/material3/RippleThemeConfiguration$Focus$InsetRing", .rippleFocus true => some (.ext (.rippleFocus true))
    | "androidx/compose/runtime/Applier", .applier => some (.ext .applier)
    | "androidx/compose/ui/input/pointer/PointerInputEventHandler", .surface131 => some (.ext .surface131)
    | "androidx/compose/ui/text/AnnotatedString", .annotatedString id => some (.ext (.annotatedString id))
    | "androidx/compose/ui/text/AnnotatedString$Annotation", .linkAnnotation k hs => some (.ext (.linkAnnotation k hs))
    | "androidx/compose/ui/text/LinkAnnotation$Url", .linkAnnotation 1 hs => some (.ext (.linkAnnotation 1 hs))
    | "androidx/compose/ui/text/LinkAnnotation$Clickable", .linkAnnotation 2 hs => some (.ext (.linkAnnotation 2 hs))
    | "androidx/compose/ui/text/TextLinkStyles", .textLinkStyles id => some (.ext (.textLinkStyles id))
    | "androidx/compose/ui/text/TextStyle", .textStyle c t => some (.ext (.textStyle c t))
    | "kotlin/jvm/functions/Function1", .fn1 t => some (.ext (.fn1 t))
    | "kotlin/jvm/functions/Function1", .drawBehindVz10 pc sa te ae => some (.ext (.drawBehindVz10 pc sa te ae))
    | "kotlin/jvm/functions/Function2", .fn2 t => some (.ext (.fn2 t))
    | "kotlin/jvm/functions/Function2", .surfaceLambda0 m sh c ae se b ct => some (.ext (.surfaceLambda0 m sh c ae se b ct))
    | "kotlin/jvm/functions/Function2", .surfaceLambda1 m sh c ae se b en ct => some (.ext (.surfaceLambda1 m sh c ae se b en ct))
    | "kotlin/jvm/functions/Function2", .surfaceLambda2 m sh c ae se b sel en ct => some (.ext (.surfaceLambda2 m sh c ae se b sel en ct))
    | "kotlin/jvm/functions/Function2", .surfaceLambda3 m sh c ae se b ch en ct => some (.ext (.surfaceLambda3 m sh c ae se b ch en ct))
    | "kotlin/jvm/functions/Function2", .surfaceLambda4 m pc sa te ae se ct => some (.ext (.surfaceLambda4 m pc sa te ae se ct))
    | "kotlin/jvm/functions/Function2", .cardLambda ct => some (.ext (.cardLambda ct))
    | "java/lang/Object", v => some (.ext v)
    | _, _ => none

private def m3uiCheckInstanceOf : String → JvmVal M3uiExt → Bool :=
  defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/Applier", .applier => true
    | "androidx/compose/runtime/ProvidedValue", .providedVal _ _ _ _ => true
    | "androidx/compose/ui/text/LinkAnnotation$Url", .linkAnnotation k _ => k == 1
    | "androidx/compose/ui/text/LinkAnnotation$Clickable", .linkAnnotation k _ => k == 2
    | "androidx/compose/material3/RippleThemeConfiguration$Focus$InsetRing", .rippleFocus b => b
    | "androidx/compose/material3/CardColors", _ => false
    | _, _ => false

def m3uiStepInvokeInterface (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) :
    Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/runtime/Composer" =>
    match method, desc, st.stack with
    | "startRestartGroup", "(I)Landroidx/compose/runtime/Composer;", .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "endRestartGroup", "()Landroidx/compose/runtime/ScopeUpdateScope;", .ext .composer :: rest =>
      let res : JvmVal M3uiExt := if st.heap.hasEndRestartScope then .ext .scopeUpdateScope else .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "startReplaceGroup", "(I)V", .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "endReplaceGroup", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "startDefaults", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "endDefaults", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "skipToGroupEnd", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastSkipped := true } })
    | "shouldExecute", "(ZI)Z", .i32 _ :: .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.shouldExecute then 1 else 0) :: rest })
    | "getDefaultsInvalid", "()Z", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.defaultsInvalid then 1 else 0) :: rest })
    | "changed", "(F)Z", .f32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "changed", "(I)Z", .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "changed", "(J)Z", .i64 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "changed", "(Z)Z", .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "changed", "(Ljava/lang/Object;)Z", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "changedInstance", "(Ljava/lang/Object;)Z", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "rememberedValue", "()Ljava/lang/Object;", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.rememberedVal :: rest })
    | "updateRememberedValue", "(Ljava/lang/Object;)V", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "getApplier", "()Landroidx/compose/runtime/Applier;", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
    | "getInserting", "()Z", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
    | "getCurrentCompositionLocalMap", "()Landroidx/compose/runtime/CompositionLocalMap;", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
    | "startReusableNode", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "createNode", "(Lkotlin/jvm/functions/Function0;)V", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "useNode", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "endNode", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "consume", "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
        .ext (.compositionLocal tag) :: .ext .composer :: rest =>
      let res : JvmVal M3uiExt :=
        match tag with
        | "LocalContentColor" => .ext (.boxedColor st.heap.localContentColor)
        | "LocalAbsoluteTonalElevation" => .ext (.boxedDp st.heap.localAbsTonalElevation)
        | "LocalTextStyle" => .ext (.textStyle st.heap.localTextStyleColor 0)
        | "LocalDensity" => .ext (.density st.heap.densityScale)
        | "LocalRippleThemeConfiguration" => .ext (.rippleThemeConfig st.heap.rippleIsInsetRing)
        | "LocalTonalElevationEnabled" => .boxedBool st.heap.tonalElevationEnabled
        | _ => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/ScopeUpdateScope" =>
    match method, desc, st.stack with
    | "updateScope", "(Lkotlin/jvm/functions/Function2;)V", _ :: .ext .scopeUpdateScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastUpdateScopeCalled := true } })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/State" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.dpState v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDp v) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/Modifier" =>
    match method, desc, st.stack with
    | "then", "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .ext (.modifier bg2 c2 b2 s2 cl2) :: .ext (.modifier bg1 c1 b1 s1 cl1) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (bg2.orElse fun _ => bg1) (c1 || c2) (b1 || b2) (s1 || s2) (cl1 || cl2)) :: rest })
    | "then", "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .ext (.modifier bg2 c2 b2 s2 cl2) :: .ext .modifierCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier bg2 c2 b2 s2 cl2) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/ColorProducer" =>
    match method, desc, st.stack with
    | "invoke-0d7_KjU", "()J", .ext (.colorProducer c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/GraphicsLayerScope" =>
    match method, desc, st.stack with
    | "toPx-0680j_4", "(F)F", .f32 v :: .ext .graphicsLayerScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (v * st.heap.densityScale) :: rest })
    | "setShadowElevation", "(F)V", .f32 v :: .ext .graphicsLayerScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastShadowSet := some v } })
    | "setClip", "(Z)V", .i32 _ :: .ext .graphicsLayerScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/Density" =>
    match method, desc, st.stack with
    | "toPx-0680j_4", "(F)F", .f32 v :: .ext (.density sc) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (v * sc) :: rest })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function2" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: .ext (.fn2 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitVal :: rest, heap := { st.heap with lastContentInvoked := true } })
    | "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: .ext (.cardLambda _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitVal :: rest, heap := { st.heap with lastContentInvoked := true } })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function3" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: _ :: .ext (.fn3 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitVal :: rest, heap := { st.heap with lastContentInvoked := true } })
    | _, _, _ => .inr none
  | _ => .inr none

def m3uiIndynCreateLinkArg : String :=
  "REF_invokeStatic androidx/compose/material3/TextKt.createTextWithLinkStyles$lambda$0:(Landroidx/compose/ui/text/TextLinkStyles;Landroidx/compose/ui/text/AnnotatedString$Range;)Landroidx/compose/ui/text/AnnotatedString$Range;"

def m3uiIndynCreateLinkDesc : String :=
  "(Landroidx/compose/ui/text/TextLinkStyles;)Lkotlin/jvm/functions/Function1;"

def m3uiIndynVz10Arg : String :=
  "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_vz2T9sI$lambda$0$1$0:(Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/material3/ColorScheme;ZFLandroidx/compose/ui/graphics/drawscope/DrawScope;)Lkotlin/Unit;"

def m3uiIndynVz10Desc : String :=
  "(Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/material3/ColorScheme;ZF)Lkotlin/jvm/functions/Function1;"

def m3uiIndynSurf010Arg : String :=
  "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_T9BRK9s$lambda$0$1$0:(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

def m3uiIndynSurf010Desc : String :=
  "()Lkotlin/jvm/functions/Function1;"

def m3uiIndynVz00Arg : String :=
  "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_vz2T9sI$lambda$0$0$0:(FLandroidx/compose/ui/graphics/GraphicsLayerScope;)Lkotlin/Unit;"

def m3uiIndynVz00Desc : String :=
  "(F)Lkotlin/jvm/functions/Function1;"

def m3uiIndynUpdSurf4Arg : String :=
  "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_vz2T9sI$lambda$1:(Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;FFLkotlin/jvm/functions/Function2;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
def m3uiIndynUpdSurf4Desc : String :=
  "(Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;FFLkotlin/jvm/functions/Function2;II)Lkotlin/jvm/functions/Function2;"

def m3uiIndynUpdCard0Arg : String :=
  "REF_invokeStatic androidx/compose/material3/CardKt.Card$lambda$1:(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
def m3uiIndynUpdCard0Desc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;"

def m3uiIndynUpdElev0Arg : String :=
  "REF_invokeStatic androidx/compose/material3/CardKt.ElevatedCard$lambda$0:(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
def m3uiIndynUpdElev0Desc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;"

def m3uiIndynUpdOut0Arg : String :=
  "REF_invokeStatic androidx/compose/material3/CardKt.OutlinedCard$lambda$0:(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
def m3uiIndynUpdOut0Desc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;"

def m3uiIndynUpdText0Arg : String :=
  "REF_invokeStatic androidx/compose/material3/TextKt.Text_Nvy7gAk$lambda$1:(Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
def m3uiIndynUpdText0Desc : String :=
  "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;"

def m3uiIndynUpdText2Arg : String :=
  "REF_invokeStatic androidx/compose/material3/TextKt.Text_Z58ophY$lambda$3:(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
def m3uiIndynUpdText2Desc : String :=
  "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;"

def m3uiStepInvokeDynamic (st : JvmState M3uiExt M3uiHeap) (bsmKind bsmArg desc : String) :
    Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  if bsmKind != "LambdaMetafactory" then .inr none
  else if desc == m3uiIndynCreateLinkDesc && bsmArg == m3uiIndynCreateLinkArg then
    match m3uiPopExact 1 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "createTextWithLinkStyles$lambda$0") :: rest })
    | none => .inr none
  else if desc == m3uiIndynVz10Desc && bsmArg == m3uiIndynVz10Arg then
    match st.stack with
    | .f32 absElev :: .i32 tonalEn :: .heapRef schAddr :: .ext (.colorProducer pCol) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.drawBehindVz10 pCol schAddr (tonalEn != 0) absElev) :: rest })
    | _ => .inr none
  else if desc == m3uiIndynSurf010Desc && bsmArg == m3uiIndynSurf010Arg then
    match m3uiPopExact 0 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Surface_T9BRK9s$lambda$0$1$0") :: rest })
    | none => .inr none
  else if desc == m3uiIndynVz00Desc && bsmArg == m3uiIndynVz00Arg then
    match m3uiPopExact 1 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Surface_vz2T9sI$lambda$0$0$0") :: rest })
    | none => .inr none
  else if desc == m3uiIndynUpdSurf4Desc && bsmArg == m3uiIndynUpdSurf4Arg then
    match m3uiPopExact 7 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Surface_vz2T9sI$lambda$1") :: rest })
    | none => .inr none
  else if desc == m3uiIndynUpdCard0Desc && bsmArg == m3uiIndynUpdCard0Arg then
    match m3uiPopExact 8 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Card$lambda$1") :: rest })
    | none => .inr none
  else if desc == m3uiIndynUpdElev0Desc && bsmArg == m3uiIndynUpdElev0Arg then
    match m3uiPopExact 7 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ElevatedCard$lambda$0") :: rest })
    | none => .inr none
  else if desc == m3uiIndynUpdOut0Desc && bsmArg == m3uiIndynUpdOut0Arg then
    match m3uiPopExact 8 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "OutlinedCard$lambda$0") :: rest })
    | none => .inr none
  else if desc == m3uiIndynUpdText0Desc && bsmArg == m3uiIndynUpdText0Arg then
    match m3uiPopExact 21 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_Nvy7gAk$lambda$1") :: rest })
    | none => .inr none
  else if desc == m3uiIndynUpdText2Desc && bsmArg == m3uiIndynUpdText2Arg then
    match m3uiPopExact 22 st.stack with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_Z58ophY$lambda$3") :: rest })
    | none => .inr none
  else match bsmArg, desc, st.stack with
  | "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_T9BRK9s$lambda$0:(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;FLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;FLkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;",
    content :: .f32 shadowElev :: border :: .f32 absElev :: .i64 color :: .ext (.shape shId) :: modVal :: rest =>
    let modBg := match modVal with | .ext (.modifier bg _ _ _ _) => bg | _ => none
    let hasB := match border with | .null => false | _ => true
    let cTag := match content with | .ext (.fn2 t) => t | .ext (.cardLambda t) => t | _ => "content"
    .inl (some { st with pc := st.pc + 1, stack := .ext (.surfaceLambda0 modBg shId color absElev shadowElev hasB cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_o_FOJdg$lambda$1:(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;ZLkotlin/jvm/functions/Function0;FLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;ZLkotlin/jvm/functions/Function0;FLkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;",
    content :: .f32 shadowElev :: _onClick :: .i32 enabled :: border :: .f32 absElev :: .i64 color :: .ext (.shape shId) :: _isrc :: modVal :: rest =>
    let modBg := match modVal with | .ext (.modifier bg _ _ _ _) => bg | _ => none
    let hasB := match border with | .null => false | _ => true
    let cTag := match content with | .ext (.fn2 t) => t | .ext (.cardLambda t) => t | _ => "content"
    .inl (some { st with pc := st.pc + 1, stack := .ext (.surfaceLambda1 modBg shId color absElev shadowElev hasB (enabled != 0) cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_d85dljk$lambda$1:(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;ZZLkotlin/jvm/functions/Function0;FLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;ZZLkotlin/jvm/functions/Function0;FLkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;",
    content :: .f32 shadowElev :: _onClick :: .i32 enabled :: .i32 selected :: border :: .f32 absElev :: .i64 color :: .ext (.shape shId) :: _isrc :: modVal :: rest =>
    let modBg := match modVal with | .ext (.modifier bg _ _ _ _) => bg | _ => none
    let hasB := match border with | .null => false | _ => true
    let cTag := match content with | .ext (.fn2 t) => t | .ext (.cardLambda t) => t | _ => "content"
    .inl (some { st with pc := st.pc + 1, stack := .ext (.surfaceLambda2 modBg shId color absElev shadowElev hasB (selected != 0) (enabled != 0) cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_d85dljk$lambda$3:(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;ZZLkotlin/jvm/functions/Function1;FLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/ui/graphics/Shape;JFLandroidx/compose/foundation/BorderStroke;ZZLkotlin/jvm/functions/Function1;FLkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;",
    content :: .f32 shadowElev :: _onChecked :: .i32 enabled :: .i32 checked :: border :: .f32 absElev :: .i64 color :: .ext (.shape shId) :: _isrc :: modVal :: rest =>
    let modBg := match modVal with | .ext (.modifier bg _ _ _ _) => bg | _ => none
    let hasB := match border with | .null => false | _ => true
    let cTag := match content with | .ext (.fn2 t) => t | .ext (.cardLambda t) => t | _ => "content"
    .inl (some { st with pc := st.pc + 1, stack := .ext (.surfaceLambda3 modBg shId color absElev shadowElev hasB (checked != 0) (enabled != 0) cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/SurfaceKt.Surface_vz2T9sI$lambda$0:(Landroidx/compose/ui/Modifier;FLandroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/material3/ColorScheme;ZFLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Landroidx/compose/ui/Modifier;FLandroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/material3/ColorScheme;ZFLkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;",
    content :: .f32 absElev :: .i32 tonalEn :: .heapRef schAddr :: .ext (.colorProducer pCol) :: .f32 shadowElev :: modVal :: rest =>
    let modBg := match modVal with | .ext (.modifier bg _ _ _ _) => bg | _ => none
    let cTag := match content with | .ext (.fn2 t) => t | .ext (.cardLambda t) => t | _ => "content"
    .inl (some { st with pc := st.pc + 1, stack := .ext (.surfaceLambda4 modBg pCol schAddr (tonalEn != 0) absElev shadowElev cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/CardKt.Card$lambda$0:(Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Lkotlin/jvm/functions/Function3;)Lkotlin/jvm/functions/Function2;",
    .ext (.fn3 cTag) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cardLambda cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/CardKt.Card$lambda$3:(Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
    "(Lkotlin/jvm/functions/Function3;)Lkotlin/jvm/functions/Function2;",
    .ext (.fn3 cTag) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cardLambda cTag) :: rest })
  | "REF_invokeStatic androidx/compose/material3/CardKt.Card$lambda$4:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 11 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Card$lambda$4") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/CardKt.ElevatedCard$lambda$1:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 10 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ElevatedCard$lambda$1") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/CardKt.OutlinedCard$lambda$1:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 11 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "OutlinedCard$lambda$1") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/SurfaceKt.LocalAbsoluteTonalElevation$lambda$0:()Landroidx/compose/ui/unit/Dp;", "()Lkotlin/jvm/functions/Function0;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "LocalAbsoluteTonalElevation$lambda$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.LocalTextStyle$lambda$0:()Landroidx/compose/ui/text/TextStyle;", "()Lkotlin/jvm/functions/Function0;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "LocalTextStyle$lambda$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.ProvideTextStyle$lambda$0:(Landroidx/compose/ui/text/TextStyle;Lkotlin/jvm/functions/Function2;ILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Landroidx/compose/ui/text/TextStyle;Lkotlin/jvm/functions/Function2;I)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 3 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ProvideTextStyle$lambda$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_G6fR4hs$lambda$0$0:(Landroidx/compose/ui/text/TextLayoutResult;)Lkotlin/Unit;", "()Lkotlin/jvm/functions/Function1;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Text_G6fR4hs$lambda$0$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_G6fR4hs$lambda$2:(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 22 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_G6fR4hs$lambda$2") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_IbK3jfQ$lambda$0$0:(Landroidx/compose/ui/text/TextLayoutResult;)Lkotlin/Unit;", "()Lkotlin/jvm/functions/Function1;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Text_IbK3jfQ$lambda$0$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_IbK3jfQ$lambda$1:(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 21 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_IbK3jfQ$lambda$1") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_Z58ophY$lambda$0$0:(Landroidx/compose/ui/text/TextLayoutResult;)Lkotlin/Unit;", "()Lkotlin/jvm/functions/Function1;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Text_Z58ophY$lambda$0$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text__4IGK_g$lambda$0:(Ljava/lang/String;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 20 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text__4IGK_g$lambda$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text__4IGK_g$lambda$1$0:(Landroidx/compose/ui/text/TextLayoutResult;)Lkotlin/Unit;", "()Lkotlin/jvm/functions/Function1;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Text__4IGK_g$lambda$1$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text__4IGK_g$lambda$2:(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 20 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text__4IGK_g$lambda$2") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_eWZoKXM$lambda$0:(Ljava/lang/String;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Ljava/lang/String;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 21 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_eWZoKXM$lambda$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_fLXpl1I$lambda$0$0:(Landroidx/compose/ui/text/TextLayoutResult;)Lkotlin/Unit;", "()Lkotlin/jvm/functions/Function1;", stk =>
    match m3uiPopExact 0 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Text_fLXpl1I$lambda$0$0") :: rest })
    | none => .inr none
  | "REF_invokeStatic androidx/compose/material3/TextKt.Text_fLXpl1I$lambda$1:(Ljava/lang/String;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;", "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;III)Lkotlin/jvm/functions/Function2;", stk =>
    match m3uiPopExact 19 stk with
    | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_fLXpl1I$lambda$1") :: rest })
    | none => .inr none
  | _, _, _ => .inr none

/-- Layer 1 (`m3uiBaseHooks`): composes real lifted `CardColors`, `ColorScheme`, `ColorSchemeKt`,
    `MaterialTheme`, `ContentColorKt`, `Color`, and `RecomposeScopeImplKt` bytecode directly. -/
def m3uiBaseInvokeSpecial (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/CardColors" =>
    match method, desc, st.stack with
    | "<init>", "(JJJJ)V",
        .i64 d4 :: .i64 d3 :: .i64 d2 :: .i64 d1 :: .heapRef addr :: rest =>
      match m3uiExecCardColorsInit addr ⟨d1, d2, d3, d4⟩ st.jvmHeap with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "<init>", "(JJJJLkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: .i64 d4 :: .i64 d3 :: .i64 d2 :: .i64 d1 :: .heapRef addr :: rest =>
      match m3uiExecCardColorsInit addr ⟨d1, d2, d3, d4⟩ st.jvmHeap with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/material3/CardDefaults" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/SurfaceKt$Surface$1$3$1" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/CardElevation" =>
    match method, desc, st.stack with
    | "<init>", "(FFFFFFLkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _m :: .f32 _e6 :: .f32 _e5 :: .f32 _e4 :: .f32 _e3 :: .f32 _e2 :: .f32 e1 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 e1)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/SpanStyle" =>
    match method, desc, st.stack with
    | "<init>", "(JJLandroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontSynthesis;Landroidx/compose/ui/text/font/FontFamily;Ljava/lang/String;JLandroidx/compose/ui/text/style/BaselineShift;Landroidx/compose/ui/text/style/TextGeometricTransform;Landroidx/compose/ui/text/intl/LocaleList;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/graphics/Shadow;Landroidx/compose/ui/text/PlatformSpanStyle;Landroidx/compose/ui/graphics/drawscope/DrawStyle;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _m :: .i32 _mask :: _ds :: _ps :: _sh :: _td :: .i64 _bg :: _ll :: _tgt :: _bs :: .i64 _ls :: _ffS :: _ff :: _fsy :: _fst :: _fw :: .i64 _fsz :: .i64 col :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "androidx/compose/ui/text/SpanStyle" [("color", .i64 col)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/TextLinkStyles" =>
    match method, desc, st.stack with
    | "<init>", "(Landroidx/compose/ui/text/SpanStyle;Landroidx/compose/ui/text/SpanStyle;Landroidx/compose/ui/text/SpanStyle;Landroidx/compose/ui/text/SpanStyle;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _m :: .i32 _mask :: _p :: _h :: _f :: _s :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "androidx/compose/ui/text/TextLinkStyles" [("style", _s)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | _ => .inr none

def m3uiBaseInvokeVirtual (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/CardColors" =>
    match method, desc, st.stack with
    | "containerColor-vNxB06k$org_jetbrains_compose_material3_material3", "(Z)J",
        .i32 en :: .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 15
          CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
          CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr), (1, .i32 en)] (.i32 0) st.heap st.jvmHeap) with
      | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | _ => .inr none
    | "contentColor-vNxB06k$org_jetbrains_compose_material3_material3", "(Z)J",
        .i32 en :: .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 15
          CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
          CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr), (1, .i32 en)] (.i32 0) st.heap st.jvmHeap) with
      | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/material3/ColorScheme" =>
    match method, desc, st.stack with
    | "getSurface-0d7_KjU", "()J", .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 10 ColorScheme_getSurface_prog 0 ColorScheme_getSurface_prog
          (initJvmState [(0, .heapRef addr)] (.i32 0) st.heap st.jvmHeap) with
      | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | _ => .inr none
    | "getPrimary-0d7_KjU", "()J", .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 10 ColorScheme_getPrimary_prog 0 ColorScheme_getPrimary_prog
          (initJvmState [(0, .heapRef addr)] (.i32 0) st.heap st.jvmHeap) with
      | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | _ => .inr none
    | "getDefaultCardColorsCached$org_jetbrains_compose_material3_material3", "()Landroidx/compose/material3/CardColors;",
        .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 10
          ColorScheme_getDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
          ColorScheme_getDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr)] (.i32 0) st.heap st.jvmHeap) with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "setDefaultCardColorsCached$org_jetbrains_compose_material3_material3", "(Landroidx/compose/material3/CardColors;)V",
        v :: .heapRef addr :: rest =>
      match runJvmResFast m3uiPrim0Hooks 10
          ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
          ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr), (1, v)] (.i32 0) st.heap st.jvmHeap) with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "getDefaultElevatedCardColorsCached$org_jetbrains_compose_material3_material3", "()Landroidx/compose/material3/CardColors;",
        .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 10
          ColorScheme_getDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
          ColorScheme_getDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr)] (.i32 0) st.heap st.jvmHeap) with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "setDefaultElevatedCardColorsCached$org_jetbrains_compose_material3_material3", "(Landroidx/compose/material3/CardColors;)V",
        v :: .heapRef addr :: rest =>
      match runJvmResFast m3uiPrim0Hooks 10
          ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
          ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr), (1, v)] (.i32 0) st.heap st.jvmHeap) with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "getDefaultOutlinedCardColorsCached$org_jetbrains_compose_material3_material3", "()Landroidx/compose/material3/CardColors;",
        .heapRef addr :: rest =>
      match runJvmFast m3uiPrim0Hooks 10
          ColorScheme_getDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
          ColorScheme_getDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr)] (.i32 0) st.heap st.jvmHeap) with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "setDefaultOutlinedCardColorsCached$org_jetbrains_compose_material3_material3", "(Landroidx/compose/material3/CardColors;)V",
        v :: .heapRef addr :: rest =>
      match runJvmResFast m3uiPrim0Hooks 10
          ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
          ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef addr), (1, v)] (.i32 0) st.heap st.jvmHeap) with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/material3/MaterialTheme" =>
    match method, desc, st.stack with
    | "getColorScheme", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;",
        .i32 ch :: .ext .composer :: .ext .materialTheme :: rest =>
      match m3uiExecMaterialThemeGetColorScheme st.heap.traceEnabled st.heap.themeSchemeAddr ch with
      | some addr => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/material3/tokens/ColorSchemeKeyTokens" =>
    match desc, st.stack with
    | "()I", .ext .colorSchemeKeyTokens :: rest =>
      match m3csColorSchemeKeyTokenId? method with
      | some tid => .inl (some { st with pc := st.pc + 1, stack := .i32 tid :: rest })
      | none => .inr none
    | _, _ => .inr none
  | "androidx/compose/material3/tokens/ShapeKeyTokens" =>
    match method, desc, st.stack with
    | "getCornerMedium-9JTCj0c", "()I", .ext .shapeKeyTokens :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 7 :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/CardElevation" =>
    match method, desc, st.stack with
    | "shadowElevation$org_jetbrains_compose_material3_material3",
      "(ZLandroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
      .i32 _ch :: .ext .composer :: _isrc :: .i32 _en :: _elev :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dpState st.heap.cardShadowElev) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/RippleThemeConfiguration" =>
    match method, desc, st.stack with
    | "getFocus", "()Landroidx/compose/material3/RippleThemeConfiguration$Focus;",
        .ext (.rippleThemeConfig b) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rippleFocus b) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/Composer$Companion" =>
    match method, desc, st.stack with
    | "getEmpty", "()Ljava/lang/Object;", .ext .composerEmpty :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/ProvidableCompositionLocal" =>
    match method, desc, st.stack with
    | "provides", "(Ljava/lang/Object;)Landroidx/compose/runtime/ProvidedValue;",
        val :: .ext (.compositionLocal tag) :: rest =>
      let pv : M3uiExt :=
        match val with
        | .ext (.boxedColor c) => .providedVal tag c (i32ToFloat32 0) m3csColorUnspecified
        | .ext (.boxedDp d) => .providedVal tag 0 d m3csColorUnspecified
        | .ext (.textStyle c _) => .providedVal tag 0 (i32ToFloat32 0) c
        | _ => .providedVal tag 0 (i32ToFloat32 0) m3csColorUnspecified
      .inl (some { st with pc := st.pc + 1, stack := .ext pv :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/Color" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedColor bits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/Color$Companion" =>
    match method, desc, st.stack with
    | "getUnspecified-0d7_KjU", "()J", .ext .colorCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 m3csColorUnspecified :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/Dp" =>
    match method, desc, st.stack with
    | "unbox-impl", "()F", .ext (.boxedDp v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/TextUnit$Companion" =>
    match method, desc, st.stack with
    | "getUnspecified-XSAIIZE", "()J", .ext .textUnitCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0x000000007FC00000 :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/Alignment$Companion" =>
    match method, desc, st.stack with
    | "getStart", "()Landroidx/compose/ui/Alignment$Horizontal;", .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentObj :: rest })
    | "getTopStart", "()Landroidx/compose/ui/Alignment;", .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentObj :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/layout/Arrangement" =>
    match method, desc, st.stack with
    | "getTop", "()Landroidx/compose/foundation/layout/Arrangement$Vertical;", .ext .arrangement :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .arrangementVert :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
    match method, desc, st.stack with
    | "getConstructor", "()Lkotlin/jvm/functions/Function0;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "ComposeUiNode.ctor") :: rest })
    | "getApplyOnDeactivatedNodeAssertion", "()Lkotlin/jvm/functions/Function1;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "ComposeUiNode.deact") :: rest })
    | "getSetMeasurePolicy", "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ComposeUiNode.mp") :: rest })
    | "getSetResolvedCompositionLocals", "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ComposeUiNode.locals") :: rest })
    | "getSetCompositeKeyHash", "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ComposeUiNode.key") :: rest })
    | "getSetModifier", "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ComposeUiNode.mod") :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/TextStyle" =>
    match method, desc, st.stack with
    | "getColor-0d7_KjU", "()J", .ext (.textStyle c _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
    | "merge", "(Landroidx/compose/ui/text/TextStyle;)Landroidx/compose/ui/text/TextStyle;",
        .ext (.textStyle c2 t2) :: .ext (.textStyle c1 _) :: rest =>
      let merged := if c2 == m3csColorUnspecified then c1 else c2
      .inl (some { st with pc := st.pc + 1, stack := .ext (.textStyle merged t2) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/AnnotatedString" =>
    match method, desc, st.stack with
    | "mapAnnotations", "(Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/text/AnnotatedString;",
        _fn :: .ext (.annotatedString id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.annotatedString id) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/AnnotatedString$Range" =>
    match method, desc, st.stack with
    | "getItem", "()Ljava/lang/Object;", .ext (.annotatedRange k hs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.linkAnnotation k hs) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/LinkAnnotation$Url" =>
    match method, desc, st.stack with
    | "getStyles", "()Landroidx/compose/ui/text/TextLinkStyles;", .ext (.linkAnnotation 1 hs) :: rest =>
      let r : JvmVal M3uiExt := if hs then .ext (.textLinkStyles 1) else .null
      .inl (some { st with pc := st.pc + 1, stack := r :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/LinkAnnotation$Clickable" =>
    match method, desc, st.stack with
    | "getStyles", "()Landroidx/compose/ui/text/TextLinkStyles;", .ext (.linkAnnotation 2 hs) :: rest =>
      let r : JvmVal M3uiExt := if hs then .ext (.textLinkStyles 2) else .null
      .inl (some { st with pc := st.pc + 1, stack := r :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/style/TextAlign" =>
    match method, desc, st.stack with
    | "unbox-impl", "()I", .ext (.boxedAlign v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/style/TextAlign$Companion" =>
    match method, desc, st.stack with
    | "getUnspecified-e0LSkKk", "()I", .ext .textAlignCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0x80000000 :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/style/TextDecoration$Companion" =>
    match method, desc, st.stack with
    | "getUnderline", "()Landroidx/compose/ui/text/style/TextDecoration;", .ext .textDecorationCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .textDecoration :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/style/TextOverflow$Companion" =>
    match method, desc, st.stack with
    | "getClip-gIe3tQ8", "()I", .ext .textOverflowCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
    | _, _, _ => .inr none
  | "java/lang/Boolean" =>
    match method, desc, st.stack with
    | "booleanValue", "()Z", .boxedBool b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

def m3uiBaseInvokeStatic (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/ui/graphics/Color" =>
    match method, desc, st.stack with
    | "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
      match m3csExecColorEquals a b with
      | some eq => .inl (some { st with pc := st.pc + 1, stack := .i32 eq :: rest })
      | none => .inr none
    | "hashCode-impl", "(J)I", .i64 v :: rest =>
      match m3uiExecColorHashCode v with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | "box-impl", "(J)Landroidx/compose/ui/graphics/Color;", .i64 bits :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedColor bits) :: rest })
    | "copy-wmQWz5c$default", "(JFFFFILjava/lang/Object;)J",
        _h :: .i32 _m :: .f32 _b :: .f32 _g :: .f32 _r :: .f32 alpha :: .i64 base :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.colorCopyAlphaFn base alpha) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/ColorKt" =>
    match method, desc, st.stack with
    | "compositeOver--OWjLjI", "(JJ)J", .i64 bg :: .i64 fg :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.compositeOverFn fg bg) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/ColorSchemeKt" =>
    match method, desc, st.stack with
    | "fromToken-_Htp75A", "(Landroidx/compose/material3/ColorScheme;I)J",
        .i32 tok :: .heapRef addr :: rest =>
      match m3uiReadScheme48? st.jvmHeap (.heapRef addr) with
      | some s =>
        match m3uiExecFromToken s tok with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | none => .inr none
    | "contentColorFor-4WTKRHQ", "(Landroidx/compose/material3/ColorScheme;J)J",
        .i64 bg :: .heapRef addr :: rest =>
      match m3uiReadScheme48? st.jvmHeap (.heapRef addr) with
      | some s =>
        match m3uiExecContentColorFor s bg with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | none => .inr none
    | "contentColorFor-ek8zF_U", "(JLandroidx/compose/runtime/Composer;I)J",
        .i32 ch :: .ext .composer :: .i64 bg :: rest =>
      match m3uiReadScheme48? st.jvmHeap (.heapRef st.heap.themeSchemeAddr) with
      | some s =>
        match m3uiExecContentColorFor1 s bg st.heap.localContentColor st.heap.traceEnabled ch with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | none => .inr none
    | "applyTonalElevation-RFCenO8", "(Landroidx/compose/material3/ColorScheme;JFLandroidx/compose/runtime/Composer;I)J",
        .i32 ch :: .ext .composer :: .f32 elev :: .i64 bg :: .heapRef addr :: rest =>
      match m3uiReadScheme48? st.jvmHeap (.heapRef addr) with
      | some s =>
        match m3uiExecApplyTonalElevation s bg elev st.heap ch with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | none => .inr none
    | "surfaceColorAtElevation-3ABfNKs", "(Landroidx/compose/material3/ColorScheme;F)J",
        .f32 elev :: .heapRef addr :: rest =>
      match m3uiReadScheme48? st.jvmHeap (.heapRef addr) with
      | some s =>
        match m3uiExecSurfaceColorAtElevation s elev st.heap with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | none => .inr none
    | "getValue", "(ILandroidx/compose/runtime/Composer;I)J",
        .i32 ch :: .ext .composer :: .i32 tok :: rest =>
      match m3uiReadScheme48? st.jvmHeap (.heapRef st.heap.themeSchemeAddr) with
      | some s =>
        match m3uiExecGetValue s tok st.heap.traceEnabled ch with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | none => .inr none
      | none => .inr none
    | "getLocalTonalElevationEnabled", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalTonalElevationEnabled") :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/material3/ContentColorKt" =>
    match method, desc, st.stack with
    | "getLocalContentColor", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalContentColor") :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/material3/ShapesKt" =>
    match method, desc, st.stack with
    | "getValue", "(ILandroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;",
        .i32 _ch :: .ext .composer :: .i32 shId :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.shape shId.toNat) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/RippleKt" =>
    match method, desc, st.stack with
    | "getLocalRippleThemeConfiguration", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalRippleThemeConfiguration") :: stk })
    | "ripple-Ou1YvPQ$default", "(ZFJLandroidx/compose/ui/graphics/Shape;ZZZZILjava/lang/Object;)Landroidx/compose/foundation/IndicationNodeFactory;",
        _h :: .i32 _m :: .i32 _b4 :: .i32 _b3 :: .i32 _b2 :: .i32 _b1 :: _sh :: .i64 _c :: .f32 _r :: .i32 _bd :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .indication :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/InteractiveComponentSizeKt" =>
    match method, desc, st.stack with
    | "minimumInteractiveComponentSize", "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        mod :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/internal/ChildParentSemanticsKt" =>
    match method, desc, st.stack with
    | "childSemantics$default", "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        _h :: .i32 _m :: _fn :: mod :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/material3/tokens/TypographyTokensKt" =>
    match method, desc, st.stack with
    | "getDefaultTextStyle", "()Landroidx/compose/ui/text/TextStyle;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.textStyle m3csColorUnspecified 0) :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/ComposerKt" =>
    match method, desc, st.stack with
    | "isTraceInProgress", "()Z", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.traceEnabled then 1 else 0) :: stk })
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
    | "traceEventEnd", "()V", stk =>
      .inl (some { st with pc := st.pc + 1, stack := stk })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/ComposablesKt" =>
    match method, desc, st.stack with
    | "getCurrentCompositeKeyHashCode", "(Landroidx/compose/runtime/Composer;I)J",
        .i32 _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "invalidApplier", "()V", stk =>
      .inl (some { st with pc := st.pc + 1, stack := stk })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/CompositionLocalKt" =>
    match method, desc, st.stack with
    | "compositionLocalOf$default", "(Landroidx/compose/runtime/SnapshotMutationPolicy;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
        _h :: .i32 _m :: _fn :: _pol :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalAbsoluteTonalElevation") :: rest })
    | "compositionLocalOf", "(Landroidx/compose/runtime/SnapshotMutationPolicy;Lkotlin/jvm/functions/Function0;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
        _fn :: _pol :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalTextStyle") :: rest })
    | "CompositionLocalProvider", "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        .i32 _ch :: .ext .composer :: _content :: .ext (.providedVal tag c d sc) :: rest =>
      let hp' :=
        if tag == "LocalTextStyle" then { st.heap with localTextStyleColor := sc, providedTextStyleColor := some sc, lastContentInvoked := true }
        else if tag == "LocalContentColor" then { st.heap with localContentColor := c, providedContentColor := some c, lastContentInvoked := true }
        else if tag == "LocalAbsoluteTonalElevation" then { st.heap with localAbsTonalElevation := d, providedAbsElevation := some d, lastContentInvoked := true }
        else { st.heap with lastContentInvoked := true }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "CompositionLocalProvider", "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        .i32 _ch :: .ext .composer :: _content :: .heapRef arrAddr :: rest =>
      let hp' :=
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          elems.foldl (fun acc v =>
            match v with
            | .ext (.providedVal "LocalContentColor" c _ _) =>
              { acc with localContentColor := c, providedContentColor := some c }
            | .ext (.providedVal "LocalAbsoluteTonalElevation" _ d _) =>
              { acc with localAbsTonalElevation := d, providedAbsElevation := some d }
            | .ext (.providedVal "LocalTextStyle" _ _ sc) =>
              { acc with localTextStyleColor := sc, providedTextStyleColor := some sc }
            | _ => acc) { st.heap with lastContentInvoked := true }
        | _ => { st.heap with lastContentInvoked := true }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/RecomposeScopeImplKt" =>
    match method, desc, st.stack with
    | "updateChangedFlags", "(I)I", .i32 f :: rest =>
      match m3uiExecUpdateChangedFlags f with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/runtime/SnapshotStateKt" =>
    match method, desc, st.stack with
    | "structuralEqualityPolicy", "()Landroidx/compose/runtime/SnapshotMutationPolicy;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .mutationPolicy :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/Updater" =>
    match method, desc, st.stack with
    | "constructor-impl", "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "reconcile-impl", "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V",
        _fn :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "set-impl", "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V",
        _fn :: _val :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
    match method, desc, st.stack with
    | "rememberComposableLambda", "(IZLjava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/internal/ComposableLambda;",
        .i32 _ch :: .ext .composer :: fnVal :: .i32 _tracked :: .i32 _key :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := fnVal :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/BackgroundKt" =>
    match method, desc, st.stack with
    | "background-bw27NRU", "(Landroidx/compose/ui/Modifier;JLandroidx/compose/ui/graphics/Shape;)Landroidx/compose/ui/Modifier;",
        _sh :: .i64 bg :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier _ c b s cl) => .modifier (some bg) c b s cl
        | _ => .modifier (some bg) false false false false
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest, heap := { st.heap with lastBackgroundColor := some bg } })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/BorderKt" =>
    match method, desc, st.stack with
    | "border", "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/ui/graphics/Shape;)Landroidx/compose/ui/Modifier;",
        _sh :: _bs :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier bg c _ s cl) => .modifier bg c true s cl
        | _ => .modifier none false true false false
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/BorderStrokeKt" =>
    match method, desc, st.stack with
    | "BorderStroke-cXLIe8U", "(FJ)Landroidx/compose/foundation/BorderStroke;",
        .i64 col :: .f32 w :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.borderStroke w col) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/ClickableKt" =>
    match method, desc, st.stack with
    | "clickable-O2vRcR0$default", "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/foundation/Indication;ZLjava/lang/String;Landroidx/compose/ui/semantics/Role;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        _h :: .i32 _m :: _oc :: _rl :: _lbl :: .i32 _en :: _ind :: _isrc :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier bg c b s _) => .modifier bg c b s true
        | _ => .modifier none false false false true
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/IndicationKt" =>
    match method, desc, st.stack with
    | "indication", "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/foundation/Indication;)Landroidx/compose/ui/Modifier;",
        _ind :: _isrc :: mod :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/interaction/InteractionSourceKt" =>
    match method, desc, st.stack with
    | "MutableInteractionSource", "()Landroidx/compose/foundation/interaction/MutableInteractionSource;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .interactionSource :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/layout/BoxKt" =>
    match method, desc, st.stack with
    | "maybeCachedBoxMeasurePolicy", "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;",
        .i32 _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/layout/ColumnKt" =>
    match method, desc, st.stack with
    | "columnMeasurePolicy", "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/layout/MeasurePolicy;",
        .i32 _ :: .ext .composer :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/selection/SelectableKt" =>
    match method, desc, st.stack with
    | "selectable-O2vRcR0$default", "(Landroidx/compose/ui/Modifier;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/foundation/Indication;ZLandroidx/compose/ui/semantics/Role;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        _h :: .i32 _m :: _oc :: _rl :: .i32 _en :: _ind :: _isrc :: .i32 _sel :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier bg c b s _) => .modifier bg c b s true
        | _ => .modifier none false false false true
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/selection/ToggleableKt" =>
    match method, desc, st.stack with
    | "toggleable-O2vRcR0$default", "(Landroidx/compose/ui/Modifier;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/foundation/Indication;ZLandroidx/compose/ui/semantics/Role;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        _h :: .i32 _m :: _ov :: _rl :: .i32 _en :: _ind :: _isrc :: .i32 _v :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier bg c b s _) => .modifier bg c b s true
        | _ => .modifier none false false false true
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/foundation/text/BasicTextKt" =>
    match method, desc, st.stack with
    | "BasicText-RWo7tUw", "(Ljava/lang/String;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/text/TextStyle;Lkotlin/jvm/functions/Function1;IZIILandroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/foundation/text/TextAutoSize;Landroidx/compose/runtime/Composer;II)V",
        .i32 _ch2 :: .i32 _ch1 :: .ext .composer :: _auto :: prod :: .i32 _minL :: .i32 _maxL :: .i32 _sw :: .i32 _ov :: _onLay :: .ext (.textStyle sc _) :: _mod :: _txt :: rest =>
      let prodCol := match prod with | .ext (.colorProducer c) => some c | _ => none
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastBasicTextColor := some sc, lastBasicTextProducerColor := prodCol } })
    | "BasicText-CL7eQgs", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/text/TextStyle;Lkotlin/jvm/functions/Function1;IZIILjava/util/Map;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/foundation/text/TextAutoSize;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ch3 :: .i32 _ch2 :: .i32 _ch1 :: .ext .composer :: _auto :: prod :: _inlines :: .i32 _minL :: .i32 _maxL :: .i32 _sw :: .i32 _ov :: _onLay :: .ext (.textStyle sc _) :: _mod :: _txt :: rest =>
      let prodCol := match prod with | .ext (.colorProducer c) => some c | _ => none
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastBasicTextColor := some sc, lastBasicTextProducerColor := prodCol } })
    | _, _, _ => .inr none
  | "androidx/compose/ui/ComposedModifierKt" =>
    match method, desc, st.stack with
    | "materializeModifier", "(Landroidx/compose/runtime/Composer;Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        mod :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/draw/ClipKt" =>
    match method, desc, st.stack with
    | "clip", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;)Landroidx/compose/ui/Modifier;",
        _sh :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier bg _ b s cl) => .modifier bg true b s cl
        | _ => .modifier none true false false false
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/draw/DrawModifierKt" =>
    match method, desc, st.stack with
    | "drawBehind", "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        _fn :: mod :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/GraphicsLayerModifierKt" =>
    match method, desc, st.stack with
    | "graphicsLayer", "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        _fn :: mod :: rest =>
      let m' : M3uiExt :=
        match mod with
        | .ext (.modifier bg c b _ cl) => .modifier bg c b true cl
        | _ => .modifier none false false true false
      .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
    | "graphicsLayer-56HxDYs$default", "(Landroidx/compose/ui/Modifier;FFFFFFFFFFJLandroidx/compose/ui/graphics/Shape;ZLandroidx/compose/ui/graphics/RenderEffect;JJIILandroidx/compose/ui/graphics/ColorFilter;Landroidx/compose/ui/graphics/LayerOutsets;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        stk =>
      match m3uiPopExact 22 stk with
      | some (mod :: rest) =>
        let m' : M3uiExt :=
          match mod with
          | .ext (.modifier bg c b _ cl) => .modifier bg c b true cl
          | _ => .modifier none false false true false
        .inl (some { st with pc := st.pc + 1, stack := .ext m' :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/RectangleShapeKt" =>
    match method, desc, st.stack with
    | "getRectangleShape", "()Landroidx/compose/ui/graphics/Shape;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.shape 0) :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/ui/graphics/drawscope/DrawScope" =>
    match method, desc, st.stack with
    | "drawRect-n-J9OG0$default", "(Landroidx/compose/ui/graphics/drawscope/DrawScope;JJJFLandroidx/compose/ui/graphics/drawscope/DrawStyle;Landroidx/compose/ui/graphics/ColorFilter;IILjava/lang/Object;)V",
        _h :: .i32 _m :: .i32 _bm :: _cf :: _ds :: .f32 _al :: .i64 _sz :: .i64 _tl :: .i64 col :: .ext .drawScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastDrawRectColor := some col } })
    | _, _, _ => .inr none
  | "androidx/compose/ui/input/pointer/SuspendingPointerInputFilterKt" =>
    match method, desc, st.stack with
    | "pointerInput", "(Landroidx/compose/ui/Modifier;Ljava/lang/Object;Landroidx/compose/ui/input/pointer/PointerInputEventHandler;)Landroidx/compose/ui/Modifier;",
        _h :: _k :: mod :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/platform/CompositionLocalsKt" =>
    match method, desc, st.stack with
    | "getLocalDensity", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalDensity") :: stk })
    | _, _, _ => .inr none
  | "androidx/compose/ui/semantics/SemanticsModifierKt" =>
    match method, desc, st.stack with
    | "semantics", "(Landroidx/compose/ui/Modifier;ZLkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        _fn :: .i32 _m :: mod :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := mod :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/semantics/SemanticsPropertiesKt" =>
    match method, desc, st.stack with
    | "setContainer", "(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;Z)V",
        .i32 v :: .ext .semanticsReceiver :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContainerSemantics := (v != 0) } })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/TextStyle" =>
    match method, desc, st.stack with
    | "merge-dA7vx0o$default", "(Landroidx/compose/ui/text/TextStyle;JJLandroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontSynthesis;Landroidx/compose/ui/text/font/FontFamily;Ljava/lang/String;JLandroidx/compose/ui/text/style/BaselineShift;Landroidx/compose/ui/text/style/TextGeometricTransform;Landroidx/compose/ui/text/intl/LocaleList;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/graphics/Shadow;Landroidx/compose/ui/graphics/drawscope/DrawStyle;IIJLandroidx/compose/ui/text/style/TextIndent;Landroidx/compose/ui/text/style/LineHeightStyle;IILandroidx/compose/ui/text/PlatformTextStyle;Landroidx/compose/ui/text/style/TextMotion;ILjava/lang/Object;)Landroidx/compose/ui/text/TextStyle;",
        _handler :: .i32 mask :: stk22 =>
      match m3uiPopExact 22 stk22 with
      | some (.i64 _fsz :: .i64 col :: .ext (.textStyle baseCol tag) :: rest) =>
        let effCol := if (mask &&& 1) != 0 then m3csColorUnspecified else col
        let merged := if effCol == m3csColorUnspecified then baseCol else effCol
        .inl (some { st with pc := st.pc + 1, stack := .ext (.textStyle merged tag) :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/AnnotatedString$Range" =>
    match method, desc, st.stack with
    | "copy$default", "(Landroidx/compose/ui/text/AnnotatedString$Range;Ljava/lang/Object;IILjava/lang/String;ILjava/lang/Object;)Landroidx/compose/ui/text/AnnotatedString$Range;",
        _h :: .i32 _m :: _tag :: .i32 _e :: .i32 _s :: .ext (.linkAnnotation k hs) :: .ext (.annotatedRange _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.annotatedRange k hs) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/LinkAnnotation$Url" =>
    match method, desc, st.stack with
    | "copy$default", "(Landroidx/compose/ui/text/LinkAnnotation$Url;Ljava/lang/String;Landroidx/compose/ui/text/TextLinkStyles;Landroidx/compose/ui/text/LinkInteractionListener;ILjava/lang/Object;)Landroidx/compose/ui/text/LinkAnnotation$Url;",
        _h :: .i32 _m :: _l :: _st :: _url :: .ext (.linkAnnotation 1 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.linkAnnotation 1 true) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/text/LinkAnnotation$Clickable" =>
    match method, desc, st.stack with
    | "copy$default", "(Landroidx/compose/ui/text/LinkAnnotation$Clickable;Ljava/lang/String;Landroidx/compose/ui/text/TextLinkStyles;Landroidx/compose/ui/text/LinkInteractionListener;ILjava/lang/Object;)Landroidx/compose/ui/text/LinkAnnotation$Clickable;",
        _h :: .i32 _m :: _l :: _st :: _tag :: .ext (.linkAnnotation 2 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.linkAnnotation 2 true) :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/Dp" =>
    match method, desc, st.stack with
    | "constructor-impl", "(F)F", .f32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
    | "box-impl", "(F)Landroidx/compose/ui/unit/Dp;", .f32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDp v) :: rest })
    | "compareTo-0680j_4", "(FF)I", .f32 b :: .f32 a :: rest =>
      let r : UInt32 := if a < b then 0xFFFFFFFF else if a > b then 1 else 0
      .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
    | _, _, _ => .inr none
  | "java/lang/Integer" =>
    match method, desc, st.stack with
    | "valueOf", "(I)Ljava/lang/Integer;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
    | _, _, _ => .inr none
  | "java/lang/Long" =>
    match method, desc, st.stack with
    | "hashCode", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
    | _, _, _ => .inr none
  | "kotlin/collections/MapsKt" =>
    match method, desc, st.stack with
    | "emptyMap", "()Ljava/util/Map;", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .inlineMap :: stk })
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "checkNotNull", "(Ljava/lang/Object;Ljava/lang/String;)V", .str _ :: v :: rest =>
      match v with
      | .null => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | _ => .inr none

def m3uiBaseHooks : JvmHooks M3uiExt M3uiHeap where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  checkCast := m3uiCheckCast
  checkInstanceOf := m3uiCheckInstanceOf
  resolveStatic := m3uiResolveStatic
  stepNewClass := m3uiStepNewClass
  stepInvokeInterface := m3uiStepInvokeInterface
  stepInvokeDynamic := m3uiStepInvokeDynamic
  stepInvokeSpecial := m3uiBaseInvokeSpecial
  stepInvokeVirtual := m3uiBaseInvokeVirtual
  stepInvokeStatic := m3uiBaseInvokeStatic

private instance : HasDefaultIsZero m3uiBaseHooks := ⟨rfl⟩

/-- Layer 2 (`m3uiMidHooks`): composes real lifted `CardColors.copy`, `CardDefaults.*`,
    `SurfaceKt.surfaceColorAtElevation`, and `SurfaceKt.surface`! -/
@[irreducible] def m3uiExecCardColorsCopy (addr : Nat) (c1 c2 c3 c4 : UInt64)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 150 CardColors_copy_prog 0 CardColors_copy_prog
    (initJvmState [(0, .heapRef addr), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4)] (.i32 0) hp jh)

@[irreducible] def m3uiExecGetDefaultCardColors (sAddr : Nat) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 120
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 0
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .heapRef sAddr)] (.i32 0) hp jh)

@[irreducible] def m3uiExecGetDefaultElevatedCardColors (sAddr : Nat) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 120
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 0
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .heapRef sAddr)] (.i32 0) hp jh)

@[irreducible] def m3uiExecGetDefaultOutlinedCardColors (sAddr : Nat) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 100
    CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 0
    CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .heapRef sAddr)] (.i32 0) hp jh)

@[irreducible] def m3uiExecGetShape (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt) :=
  runJvmFast m3uiBaseHooks 50 CardDefaults_getShape_prog 0 CardDefaults_getShape_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecGetElevatedShape (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt) :=
  runJvmFast m3uiBaseHooks 50 CardDefaults_getElevatedShape_prog 0 CardDefaults_getElevatedShape_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecGetOutlinedShape (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt) :=
  runJvmFast m3uiBaseHooks 50 CardDefaults_getOutlinedShape_prog 0 CardDefaults_getOutlinedShape_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecCardElevation (e1 e2 e3 e4 e5 e6 : Float32) (ch d : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 220 CardDefaults_cardElevation_prog 0 CardDefaults_cardElevation_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4), (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 d)]
      (.i32 0) hp jh)

@[irreducible] def m3uiExecElevatedCardElevation (e1 e2 e3 e4 e5 e6 : Float32) (ch d : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 220 CardDefaults_elevatedCardElevation_prog 0 CardDefaults_elevatedCardElevation_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4), (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 d)]
      (.i32 0) hp jh)

@[irreducible] def m3uiExecOutlinedCardElevation (e1 e2 e3 e4 e5 e6 : Float32) (ch d : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 180 CardDefaults_outlinedCardElevation_prog 0 CardDefaults_outlinedCardElevation_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4), (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 d)]
      (.i32 0) hp jh)

@[irreducible] def m3uiExecOutlinedCardBorder (en ch d : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt) :=
  runJvmFast m3uiBaseHooks 180 CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .i32 en), (2, .ext .composer), (3, .i32 ch), (4, .i32 d)]
      (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceColorAtElevFn (col : UInt64) (elev : Float32) (ch : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt) :=
  runJvmFast m3uiBaseHooks 60 SurfaceKt_surfaceColorAtElevation_prog 0 SurfaceKt_surfaceColorAtElevation_prog
    (initJvmState [(0, .i64 col), (2, .f32 elev), (3, .ext .composer), (4, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceMod (mod sh : JvmVal M3uiExt) (bg : UInt64) (border : JvmVal M3uiExt)
    (shElev : Float32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 80 SurfaceKt_surface_prog 0 SurfaceKt_surface_prog
    (initJvmState [(0, mod), (1, sh), (2, .i64 bg), (4, border), (5, .f32 shElev)] (.i32 0) hp jh)

def m3uiMidInvokeVirtual (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/CardColors" =>
    match method, desc, st.stack with
    | "copy-jRlVdoo", "(JJJJ)Landroidx/compose/material3/CardColors;",
        .i64 c4 :: .i64 c3 :: .i64 c2 :: .i64 c1 :: .heapRef addr :: rest =>
      match m3uiExecCardColorsCopy addr c1 c2 c3 c4 st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => m3uiBaseInvokeVirtual st cls method desc
  | "androidx/compose/material3/CardDefaults" =>
    match method, desc, st.stack with
    | "getDefaultCardColors$org_jetbrains_compose_material3_material3", "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;",
        .heapRef sAddr :: .ext .cardDefaults :: rest =>
      match m3uiExecGetDefaultCardColors sAddr st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "getDefaultElevatedCardColors$org_jetbrains_compose_material3_material3", "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;",
        .heapRef sAddr :: .ext .cardDefaults :: rest =>
      match m3uiExecGetDefaultElevatedCardColors sAddr st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "getDefaultOutlinedCardColors$org_jetbrains_compose_material3_material3", "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;",
        .heapRef sAddr :: .ext .cardDefaults :: rest =>
      match m3uiExecGetDefaultOutlinedCardColors sAddr st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "getShape", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;",
        .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest =>
      match m3uiExecGetShape ch st.heap st.jvmHeap with
      | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | none => .inr none
    | "getElevatedShape", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;",
        .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest =>
      match m3uiExecGetElevatedShape ch st.heap st.jvmHeap with
      | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | none => .inr none
    | "getOutlinedShape", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;",
        .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest =>
      match m3uiExecGetOutlinedShape ch st.heap st.jvmHeap with
      | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | none => .inr none
    | "cardElevation-aqJV_2Y", "(FFFFFFLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardElevation;",
        .i32 d :: .i32 ch :: .ext .composer :: .f32 e6 :: .f32 e5 :: .f32 e4 :: .f32 e3 :: .f32 e2 :: .f32 e1 :: .ext .cardDefaults :: rest =>
      match m3uiExecCardElevation e1 e2 e3 e4 e5 e6 ch d st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "elevatedCardElevation-aqJV_2Y", "(FFFFFFLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardElevation;",
        .i32 d :: .i32 ch :: .ext .composer :: .f32 e6 :: .f32 e5 :: .f32 e4 :: .f32 e3 :: .f32 e2 :: .f32 e1 :: .ext .cardDefaults :: rest =>
      match m3uiExecElevatedCardElevation e1 e2 e3 e4 e5 e6 ch d st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "outlinedCardElevation-aqJV_2Y", "(FFFFFFLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardElevation;",
        .i32 d :: .i32 ch :: .ext .composer :: .f32 e6 :: .f32 e5 :: .f32 e4 :: .f32 e3 :: .f32 e2 :: .f32 e1 :: .ext .cardDefaults :: rest =>
      match m3uiExecOutlinedCardElevation e1 e2 e3 e4 e5 e6 ch d st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "outlinedCardBorder", "(ZLandroidx/compose/runtime/Composer;II)Landroidx/compose/foundation/BorderStroke;",
        .i32 d :: .i32 ch :: .ext .composer :: .i32 en :: .ext .cardDefaults :: rest =>
      match m3uiExecOutlinedCardBorder en ch d st.heap st.jvmHeap with
      | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | none => .inr none
    | _, _, _ => m3uiBaseInvokeVirtual st cls method desc
  | _ => m3uiBaseInvokeVirtual st cls method desc

@[irreducible] def m3uiExecSurfaceVz10 (pCol : UInt64) (schAddr : Nat) (tonalEn : Bool) (absElev : Float32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiBaseHooks 40 SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog
    (initJvmState [(0, .ext (.colorProducer pCol)), (1, .heapRef schAddr),
      (2, .i32 (if tonalEn then 1 else 0)), (3, .f32 absElev), (4, .ext .drawScope)] (.i32 0) hp jh)

def m3uiMidInvokeStatic (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/SurfaceKt" =>
    match method, desc, st.stack with
    | "surfaceColorAtElevation-CLU3JFs", "(JFLandroidx/compose/runtime/Composer;I)J",
        .i32 ch :: .ext .composer :: .f32 elev :: .i64 col :: rest =>
      match m3uiExecSurfaceColorAtElevFn col elev ch st.heap st.jvmHeap with
      | some (.i64 c) => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | _ => .inr none
    | "surface-XO-JAsU", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JLandroidx/compose/foundation/BorderStroke;F)Landroidx/compose/ui/Modifier;",
        .f32 shElev :: border :: .i64 bg :: sh :: mod :: rest =>
      match m3uiExecSurfaceMod mod sh bg border shElev st.heap st.jvmHeap with
      | some (res, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := res :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => m3uiBaseInvokeStatic st cls method desc
  | "androidx/compose/ui/draw/DrawModifierKt" =>
    match method, desc, st.stack with
    | "drawBehind", "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        .ext (.drawBehindVz10 pCol schAddr tonalEn absElev) :: mod :: rest =>
      match m3uiExecSurfaceVz10 pCol schAddr tonalEn absElev st.heap st.jvmHeap with
      | some (_, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := mod :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => m3uiBaseInvokeStatic st cls method desc
  | _ => m3uiBaseInvokeStatic st cls method desc

def m3uiMidHooks : JvmHooks M3uiExt M3uiHeap :=
  { m3uiBaseHooks with
    stepInvokeVirtual := m3uiMidInvokeVirtual
    stepInvokeStatic := m3uiMidInvokeStatic }

private instance : HasDefaultIsZero m3uiMidHooks := ⟨rfl⟩

@[irreducible] def m3uiExecCardColors (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiMidHooks 60 CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecElevatedCardColors (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiMidHooks 60 CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecOutlinedCardColors (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiMidHooks 60 CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog
    (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceLambda0 (modBg : Option UInt64) (shId : Nat) (col : UInt64)
    (absElev shElev : Float32) (hasB : Bool) (cTag : String) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  runJvmResFast m3uiMidHooks 400 SurfaceKt_Surface_T9BRK9s_lambda_0_prog 0 SurfaceKt_Surface_T9BRK9s_lambda_0_prog
    (initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
      (2, .i64 col), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 cTag)),
      (8, .ext .composer), (9, .i32 0)] (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceLambda1 (modBg : Option UInt64) (shId : Nat) (col : UInt64)
    (absElev shElev : Float32) (hasB en : Bool) (cTag : String) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_o_FOJdg_lambda_1_prog 0 SurfaceKt_Surface_o_FOJdg_lambda_1_prog
    (initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext .interactionSource),
      (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal),
      (7, .i32 (if en then 1 else 0)), (8, .ext (.fn0 "onClick")), (9, .f32 shElev),
      (10, .ext (.fn2 cTag)), (11, .ext .composer), (12, .i32 0)] (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceLambda2 (modBg : Option UInt64) (shId : Nat) (col : UInt64)
    (absElev shElev : Float32) (hasB sel en : Bool) (cTag : String) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_d85dljk_lambda_1_prog 0 SurfaceKt_Surface_d85dljk_lambda_1_prog
    (initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext .interactionSource),
      (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal),
      (7, .i32 (if sel then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn0 "onClick")),
      (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)] (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceLambda3 (modBg : Option UInt64) (shId : Nat) (col : UInt64)
    (absElev shElev : Float32) (hasB chk en : Bool) (cTag : String) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_d85dljk_lambda_3_prog 0 SurfaceKt_Surface_d85dljk_lambda_3_prog
    (initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext .interactionSource),
      (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal),
      (7, .i32 (if chk then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn1 "onChecked")),
      (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)] (.i32 0) hp jh)

@[irreducible] def m3uiExecSurfaceLambda4 (modBg : Option UInt64) (pCol : UInt64) (schAddr : Nat)
    (tEn : Bool) (absElev shElev : Float32) (cTag : String) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
    (initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .f32 shElev),
      (2, .ext (.colorProducer pCol)), (3, .heapRef schAddr), (4, .i32 (if tEn then 1 else 0)),
      (5, .f32 absElev), (6, .ext (.fn2 cTag)), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp jh)

@[irreducible] def m3uiExecRememberTextLinkStyles (ch : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiMidHooks 130 TextKt_rememberTextLinkStyles_prog 0 TextKt_rememberTextLinkStyles_prog
    (initJvmState [(0, .ext .composer), (1, .i32 ch)] (.i32 0) hp jh)

@[irreducible] def m3uiExecCreateTextWithLinkStyles (astr tls : JvmVal M3uiExt)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt) :=
  runJvmFast m3uiMidHooks 15 TextKt_createTextWithLinkStyles_prog 0 TextKt_createTextWithLinkStyles_prog
    (initJvmState [(0, astr), (1, tls)] (.i32 0) hp jh)

@[irreducible] def m3uiExecProvideTextStyle (ts ct : JvmVal M3uiExt) (ch : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiMidHooks 150 TextKt_ProvideTextStyle_prog 0 TextKt_ProvideTextStyle_prog
    (initJvmState [(0, ts), (1, ct), (2, .ext .composer), (3, .i32 ch)] (.i32 0) hp jh)

/-- Layer 3 (`m3uiTopHooks`): executes real lifted `CardDefaults.cardColors`, `SurfaceKt.Surface-*`
    (INCLUDING executing the real lifted `Surface*$lambda$*` inside `CompositionLocalProvider`!),
    `TextKt.rememberTextLinkStyles`, `TextKt.createTextWithLinkStyles`, and `TextKt.Text-*` delegators! -/
def m3uiTopInvokeVirtual (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/CardDefaults" =>
    match method, desc, st.stack with
    | "cardColors", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/CardColors;",
        .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest =>
      match m3uiExecCardColors ch st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "elevatedCardColors", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/CardColors;",
        .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest =>
      match m3uiExecElevatedCardColors ch st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "outlinedCardColors", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/CardColors;",
        .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest =>
      match m3uiExecOutlinedCardColors ch st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => m3uiMidInvokeVirtual st cls method desc
  | _ => m3uiMidInvokeVirtual st cls method desc

private def m3uiRecordTextDeleg (st : JvmState M3uiExt M3uiHeap) (ch1 : UInt32) (styleVal : JvmVal M3uiExt)
    (col : Option UInt64) (rest : List (JvmVal M3uiExt)) :
    Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  let stCol := (match styleVal with | .ext (.textStyle sc _) => some sc | _ => none)
  let hp' := { st.heap with lastDelegatedColor := col, lastDelegatedTextStyle := stCol, lastDelegatedChanged := some ch1, lastContentInvoked := true }
  .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })

def m3uiTopInvokeStatic (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/runtime/CompositionLocalKt" =>
    match method, desc, st.stack with
    | "CompositionLocalProvider", "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        .i32 _ch :: .ext .composer :: fnVal :: .heapRef arrAddr :: rest =>
      let hp1 :=
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          elems.foldl (fun acc v =>
            match v with
            | .ext (.providedVal "LocalContentColor" c _ _) =>
              { acc with localContentColor := c, providedContentColor := some c }
            | .ext (.providedVal "LocalAbsoluteTonalElevation" _ d _) =>
              { acc with localAbsTonalElevation := d, providedAbsElevation := some d }
            | _ => acc) st.heap
        | _ => st.heap
      match fnVal with
      | .ext (.surfaceLambda0 modBg shId col absElev shElev hasB cTag) =>
        match m3uiExecSurfaceLambda0 modBg shId col absElev shElev hasB cTag hp1 st.jvmHeap with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | .ext (.surfaceLambda1 modBg shId col absElev shElev hasB en cTag) =>
        match m3uiExecSurfaceLambda1 modBg shId col absElev shElev hasB en cTag hp1 st.jvmHeap with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | .ext (.surfaceLambda2 modBg shId col absElev shElev hasB sel en cTag) =>
        match m3uiExecSurfaceLambda2 modBg shId col absElev shElev hasB sel en cTag hp1 st.jvmHeap with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | .ext (.surfaceLambda3 modBg shId col absElev shElev hasB chk en cTag) =>
        match m3uiExecSurfaceLambda3 modBg shId col absElev shElev hasB chk en cTag hp1 st.jvmHeap with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | .ext (.surfaceLambda4 modBg pCol schAddr tEn absElev shElev cTag) =>
        match m3uiExecSurfaceLambda4 modBg pCol schAddr tEn absElev shElev cTag hp1 st.jvmHeap with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { hp1 with lastContentInvoked := true } })
    | "CompositionLocalProvider", "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        .i32 _ch :: .ext .composer :: fnVal :: .ext (.providedVal tag c d sc) :: rest =>
      let hp1 :=
        if tag == "LocalTextStyle" then { st.heap with localTextStyleColor := sc, providedTextStyleColor := some sc }
        else if tag == "LocalContentColor" then { st.heap with localContentColor := c, providedContentColor := some c }
        else if tag == "LocalAbsoluteTonalElevation" then { st.heap with localAbsTonalElevation := d, providedAbsElevation := some d }
        else st.heap
      match fnVal with
      | .ext (.surfaceLambda4 modBg pCol schAddr tEn absElev shElev cTag) =>
        match m3uiExecSurfaceLambda4 modBg pCol schAddr tEn absElev shElev cTag hp1 st.jvmHeap with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { hp1 with lastContentInvoked := true } })
    | _, _, _ => m3uiMidInvokeStatic st cls method desc
  | "androidx/compose/material3/SurfaceKt" =>
    match method, desc, st.stack with
    | "Surface-vz2T9sI", "(Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;FFLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V",
        .i32 _d :: .i32 _ch :: .ext .composer :: _ct :: .f32 _se :: .f32 _te :: _mod :: .ext (.colorProducer pc) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastSurfaceColor := some pc } })
    | _, _, _ => m3uiMidInvokeStatic st cls method desc
  | "androidx/compose/material3/CardKt" =>
    match method, desc, st.stack with
    | "Card", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        stk =>
      match m3uiPopExact 9 stk with
      | some rest => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContentInvoked := true } })
      | none => .inr none
    | "Card", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        stk =>
      match m3uiPopExact 12 stk with
      | some rest => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContentInvoked := true } })
      | none => .inr none
    | "ElevatedCard", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        stk =>
      match m3uiPopExact 8 stk with
      | some rest => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContentInvoked := true } })
      | none => .inr none
    | "ElevatedCard", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        stk =>
      match m3uiPopExact 11 stk with
      | some rest => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContentInvoked := true } })
      | none => .inr none
    | "OutlinedCard", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        stk =>
      match m3uiPopExact 9 stk with
      | some rest => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContentInvoked := true } })
      | none => .inr none
    | "OutlinedCard", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        stk =>
      match m3uiPopExact 12 stk with
      | some rest => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastContentInvoked := true } })
      | none => .inr none
    | _, _, _ => m3uiMidInvokeStatic st cls method desc
  | "androidx/compose/material3/TextKt" =>
    match method, desc, st.stack with
    | "rememberTextLinkStyles", "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/text/TextLinkStyles;",
        .i32 ch :: .ext .composer :: rest =>
      match m3uiExecRememberTextLinkStyles ch st.heap st.jvmHeap with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "createTextWithLinkStyles", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/text/TextLinkStyles;)Landroidx/compose/ui/text/AnnotatedString;",
        tls :: astr :: rest =>
      match m3uiExecCreateTextWithLinkStyles astr tls st.heap st.jvmHeap with
      | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | none => .inr none
    | "ProvideTextStyle", "(Landroidx/compose/ui/text/TextStyle;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        .i32 ch :: .ext .composer :: ct :: ts :: rest =>
      match m3uiExecProvideTextStyle ts ct ch st.heap st.jvmHeap with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap })
      | _ => .inr none
    | "Text-Nvy7gAk", "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk17 =>
      match m3uiPopExact 14 stk17 with
      | some (.i64 col :: _ :: _ :: rest) => m3uiRecordTextDeleg st ch1 styleVal (some col) rest
      | _ => .inr none
    | "Text-eWZoKXM", "(Ljava/lang/String;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk17 =>
      match m3uiPopExact 14 stk17 with
      | some (_ :: prodVal :: _ :: rest) =>
        m3uiRecordTextDeleg st ch1 styleVal (match prodVal with | .ext (.colorProducer c) => some c | _ => none) rest
      | _ => .inr none
    | "Text-Z58ophY", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk18 =>
      match m3uiPopExact 15 stk18 with
      | some (.i64 col :: _ :: _ :: rest) => m3uiRecordTextDeleg st ch1 styleVal (some col) rest
      | _ => .inr none
    | "Text-G6fR4hs", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/graphics/ColorProducer;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/text/TextAutoSize;JLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk18 =>
      match m3uiPopExact 15 stk18 with
      | some (_ :: prodVal :: _ :: rest) =>
        m3uiRecordTextDeleg st ch1 styleVal (match prodVal with | .ext (.colorProducer c) => some c | _ => none) rest
      | _ => .inr none
    | "Text--4IGK_g", "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk16 =>
      match m3uiPopExact 13 stk16 with
      | some (.i64 col :: _ :: _ :: rest) => m3uiRecordTextDeleg st ch1 styleVal (some col) rest
      | _ => .inr none
    | "Text-IbK3jfQ", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZIILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk17 =>
      match m3uiPopExact 14 stk17 with
      | some (.i64 col :: _ :: _ :: rest) => m3uiRecordTextDeleg st ch1 styleVal (some col) rest
      | _ => .inr none
    | "Text-fLXpl1I", "(Ljava/lang/String;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZILkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk15 =>
      match m3uiPopExact 12 stk15 with
      | some (.i64 col :: _ :: _ :: rest) => m3uiRecordTextDeleg st ch1 styleVal (some col) rest
      | _ => .inr none
    | "Text--4IGK_g", "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/Modifier;JJLandroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontFamily;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/text/style/TextAlign;JIZILjava/util/Map;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/text/TextStyle;Landroidx/compose/runtime/Composer;III)V",
        .i32 _ :: .i32 _ :: .i32 ch1 :: .ext .composer :: styleVal :: stk16 =>
      match m3uiPopExact 13 stk16 with
      | some (.i64 col :: _ :: _ :: rest) => m3uiRecordTextDeleg st ch1 styleVal (some col) rest
      | _ => .inr none
    | _, _, _ => m3uiMidInvokeStatic st cls method desc
  | _ => m3uiMidInvokeStatic st cls method desc

def m3uiTopHooks : JvmHooks M3uiExt M3uiHeap :=
  { m3uiMidHooks with
    stepInvokeVirtual := m3uiTopInvokeVirtual
    stepInvokeStatic := m3uiTopInvokeStatic }

private instance : HasDefaultIsZero m3uiTopHooks := ⟨rfl⟩

@[irreducible] def m3uiExecSurface0 (mod sh : JvmVal M3uiExt) (col contentCol : UInt64)
    (tElev shElev : Float32) (border content : JvmVal M3uiExt) (ch defBits : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiTopHooks 200 SurfaceKt_Surface_prog 0 SurfaceKt_Surface_prog
    (initJvmState [(0, mod), (1, sh), (2, .i64 col), (4, .i64 contentCol), (6, .f32 tElev),
      (7, .f32 shElev), (8, border), (9, content), (10, .ext .composer), (11, .i32 ch), (12, .i32 defBits)]
      (.i32 0) hp jh)

@[irreducible] def m3uiExecSurface1 (onClick mod : JvmVal M3uiExt) (en : UInt32) (sh : JvmVal M3uiExt)
    (col contentCol : UInt64) (tElev shElev : Float32) (border isrc content : JvmVal M3uiExt)
    (ch1 ch2 defBits : UInt32) (hp : M3uiHeap) (jh : JvmHeap M3uiExt) :
    Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiTopHooks 260 SurfaceKt_Surface_1_prog 0 SurfaceKt_Surface_1_prog
    (initJvmState [(0, onClick), (1, mod), (2, .i32 en), (3, sh), (4, .i64 col), (6, .i64 contentCol),
      (8, .f32 tElev), (9, .f32 shElev), (10, border), (11, isrc), (12, content), (13, .ext .composer),
      (14, .i32 ch1), (15, .i32 ch2), (16, .i32 defBits)] (.i32 0) hp jh)

/-- Layer 4 (`m3uiCardHooks`): executes real lifted `SurfaceKt.Surface-T9BRK9s` and `Surface-o_FOJdg`
    under `m3uiTopHooks`, so `CardKt.Card` composes the full real lifted `Surface` → `CompositionLocalProvider`
    → `Surface*$lambda$*` → `surfaceColorAtElevation` → `surface` → `BackgroundKt.background` chain! -/
def m3uiCardInvokeStatic (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/SurfaceKt" =>
    match method, desc, st.stack with
    | "Surface-T9BRK9s", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V",
        .i32 defBits :: .i32 ch :: .ext .composer :: content :: border :: .f32 shElev :: .f32 tElev :: .i64 contentCol :: .i64 col :: sh :: mod :: rest =>
      let hpRec := { st.heap with lastSurfaceColor := some col, lastSurfaceContentColor := some contentCol, lastSurfaceTonalElev := some tElev }
      match m3uiExecSurface0 mod sh col contentCol tElev shElev border content ch defBits hpRec st.jvmHeap with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "Surface-o_FOJdg", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V",
        .i32 defBits :: .i32 ch2 :: .i32 ch1 :: .ext .composer :: content :: isrc :: border :: .f32 shElev :: .f32 tElev :: .i64 contentCol :: .i64 col :: sh :: .i32 en :: mod :: onClick :: rest =>
      let hpRec := { st.heap with lastSurfaceColor := some col, lastSurfaceContentColor := some contentCol, lastSurfaceTonalElev := some tElev }
      match m3uiExecSurface1 onClick mod en sh col contentCol tElev shElev border isrc content ch1 ch2 defBits hpRec st.jvmHeap with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => m3uiTopInvokeStatic st cls method desc
  | _ => m3uiTopInvokeStatic st cls method desc

def m3uiCardHooks : JvmHooks M3uiExt M3uiHeap :=
  { m3uiTopHooks with stepInvokeStatic := m3uiCardInvokeStatic }

private instance : HasDefaultIsZero m3uiCardHooks := ⟨rfl⟩

@[irreducible] def m3uiExecCard0 (mod sh colors elev border content : JvmVal M3uiExt) (ch defBits : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiCardHooks 420 CardKt_Card_prog 0 CardKt_Card_prog
    (initJvmState [(0, mod), (1, sh), (2, colors), (3, elev), (4, border), (5, content),
      (6, .ext .composer), (7, .i32 ch), (8, .i32 defBits)] (.i32 0) hp jh)

@[irreducible] def m3uiExecCard1 (onClick mod : JvmVal M3uiExt) (en : UInt32)
    (sh colors elev border isrc content : JvmVal M3uiExt) (ch defBits : UInt32)
    (hp : M3uiHeap) (jh : JvmHeap M3uiExt) : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap) :=
  runJvmResFast m3uiCardHooks 560 CardKt_Card_1_prog 0 CardKt_Card_1_prog
    (initJvmState [(0, onClick), (1, mod), (2, .i32 en), (3, sh), (4, colors), (5, elev), (6, border),
      (7, isrc), (8, content), (9, .ext .composer), (10, .i32 ch), (11, .i32 defBits)] (.i32 0) hp jh)

/-- Layer 5 (`m3uiCardWrapHooks`): executes real lifted `CardKt.Card` under `m3uiCardHooks`, so
    `CardKt.ElevatedCard` and `CardKt.OutlinedCard` compose the entire real lifted chain down to `BackgroundKt.background`! -/
def m3uiCardWrapInvokeStatic (st : JvmState M3uiExt M3uiHeap) (cls method desc : String) : Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt) :=
  match cls with
  | "androidx/compose/material3/CardKt" =>
    match method, desc, st.stack with
    | "Card", "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        .i32 defBits :: .i32 ch :: .ext .composer :: content :: border :: elev :: colors :: sh :: mod :: rest =>
      match m3uiExecCard0 mod sh colors elev border content ch defBits st.heap st.jvmHeap with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "Card", "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
        .i32 defBits :: .i32 ch :: .ext .composer :: content :: isrc :: border :: elev :: colors :: sh :: .i32 en :: mod :: onClick :: rest =>
      match m3uiExecCard1 onClick mod en sh colors elev border isrc content ch defBits st.heap st.jvmHeap with
      | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => m3uiCardInvokeStatic st cls method desc
  | _ => m3uiCardInvokeStatic st cls method desc

def m3uiCardWrapHooks : JvmHooks M3uiExt M3uiHeap :=
  { m3uiCardHooks with stepInvokeStatic := m3uiCardWrapInvokeStatic }

private instance : HasDefaultIsZero m3uiCardWrapHooks := ⟨rfl⟩

/-! ### Section A: `CardColors` (13 methods) -/

theorem m3ui_cardColors_clinit_equiv :
    runJvm m3uiBaseHooks 5 CardColors_clinit_prog (m3uiInitState []) = some .unit := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardColors_init_equiv (c : M3uiCardColors) :
    ∃ endSt,
      runJvmRes m3uiPrim0Hooks 30 CardColors_init_prog
        (m3uiInitState [(0, .heapRef 0), (1, .i64 c.containerColor), (3, .i64 c.contentColor),
          (5, .i64 c.disabledContainerColor), (7, .i64 c.disabledContentColor)]
          { objects := #[.instance "androidx/compose/material3/CardColors" []] }) =
        some (.unit, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 0) = some c := by
  jvm_prove

theorem m3ui_cardColors_init_1_equiv (c : M3uiCardColors) :
    ∃ endSt,
      runJvmRes m3uiBaseHooks 20 CardColors_init_1_prog
        (m3uiInitState [(0, .heapRef 0), (1, .i64 c.containerColor), (3, .i64 c.contentColor),
          (5, .i64 c.disabledContainerColor), (7, .i64 c.disabledContentColor), (9, .null)]
          { objects := #[.instance "androidx/compose/material3/CardColors" []] }) =
        some (.unit, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 0) = some c := by
  jvm_prove

theorem m3ui_cardColors_getContainerColor_equiv (c : M3uiCardColors) :
    runJvm m3uiBaseHooks 10 CardColors_getContainerColor_prog
      (m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c)) = some (.i64 c.containerColor) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardColors_getContentColor_equiv (c : M3uiCardColors) :
    runJvm m3uiBaseHooks 10 CardColors_getContentColor_prog
      (m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c)) = some (.i64 c.contentColor) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardColors_getDisabledContainerColor_equiv (c : M3uiCardColors) :
    runJvm m3uiBaseHooks 10 CardColors_getDisabledContainerColor_prog
      (m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c)) = some (.i64 c.disabledContainerColor) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardColors_getDisabledContentColor_equiv (c : M3uiCardColors) :
    runJvm m3uiBaseHooks 10 CardColors_getDisabledContentColor_prog
      (m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c)) = some (.i64 c.disabledContentColor) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardColors_containerColor_equiv (c : M3uiCardColors) (enabled : Bool) :
    runJvm m3uiBaseHooks 15
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
      (m3uiInitState [(0, .heapRef 0), (1, .i32 (if enabled then 1 else 0))] (m3uiCardHeap c)) =
      some (.i64 (if enabled then c.containerColor else c.disabledContainerColor)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl
  cases enabled <;> jvm_rfl

theorem m3ui_cardColors_contentColor_equiv (c : M3uiCardColors) (enabled : Bool) :
    runJvm m3uiBaseHooks 15
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
      (m3uiInitState [(0, .heapRef 0), (1, .i32 (if enabled then 1 else 0))] (m3uiCardHeap c)) =
      some (.i64 (if enabled then c.contentColor else c.disabledContentColor)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl
  cases enabled <;> jvm_rfl

theorem m3ui_cardColors_hashCode_equiv (c : M3uiCardColors) :
    let h (v : UInt64) : UInt32 := (v ^^^ (v >>> 32)).toUInt32
    let expected : UInt32 := 31 * (31 * (31 * h c.containerColor + h c.contentColor) + h c.disabledContainerColor) + h c.disabledContentColor
    runJvm m3uiBaseHooks 40 CardColors_hashCode_prog
      (m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c)) = some (.i32 expected) := by
  intro h expected
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl
  let st0 := m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c)
  have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 2) CardColors_hashCode_prog 0 CardColors_hashCode_prog st0 =
      runJvmFast m3uiBaseHooks k CardColors_hashCode_prog 2 (CardColors_hashCode_prog.drop 2)
        ⟨2, [.i64 c.containerColor], st0.locals, m3uiCardHeap c, {}⟩ := by jvm_rfl
  rw [show m3uiInitState [(0, .heapRef 0)] (m3uiCardHeap c) = st0 from rfl, h1 38]
  rw [show CardColors_hashCode_prog.drop 2 = .invokestatic "androidx/compose/ui/graphics/Color" "hashCode-impl" "(J)I" :: CardColors_hashCode_prog.drop 3 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨3, [.i32 (h c.containerColor)], st0.locals, m3uiCardHeap c, {}⟩)
    rfl (by intro hh; cases hh) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3uiExecColorHashCode c.containerColor with | some x => Sum.inl (some (⟨3, [.i32 x], st0.locals, m3uiCardHeap c, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
      rw [m3ui_execColorHashCode_eq]) rfl]
  let locs1 := setLocal st0.locals 1 (.i32 (h c.containerColor))
  have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 6) CardColors_hashCode_prog 3 (CardColors_hashCode_prog.drop 3)
      ⟨3, [.i32 (h c.containerColor)], st0.locals, m3uiCardHeap c, {}⟩ =
      runJvmFast m3uiBaseHooks k CardColors_hashCode_prog 9 (CardColors_hashCode_prog.drop 9)
        ⟨9, [.i64 c.contentColor, .i32 (31 * h c.containerColor)], locs1, m3uiCardHeap c, {}⟩ := by jvm_rfl
  rw [show (37 : Nat) = 31 + 6 from rfl]
  change runJvmFast m3uiBaseHooks (31 + 6) CardColors_hashCode_prog 3 (CardColors_hashCode_prog.drop 3) _ = _
  rw [h2 31]
  rw [show CardColors_hashCode_prog.drop 9 = .invokestatic "androidx/compose/ui/graphics/Color" "hashCode-impl" "(J)I" :: CardColors_hashCode_prog.drop 10 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨10, [.i32 (h c.contentColor), .i32 (31 * h c.containerColor)], locs1, m3uiCardHeap c, {}⟩)
    rfl (by intro hh; cases hh) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3uiExecColorHashCode c.contentColor with | some x => Sum.inl (some (⟨10, [.i32 x, .i32 (31 * h c.containerColor)], locs1, m3uiCardHeap c, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
      rw [m3ui_execColorHashCode_eq]) rfl]
  let r1 := 31 * h c.containerColor + h c.contentColor
  let locs2 := setLocal locs1 1 (.i32 r1)
  have h3 (k : Nat) : runJvmFast m3uiBaseHooks (k + 7) CardColors_hashCode_prog 10 (CardColors_hashCode_prog.drop 10)
      ⟨10, [.i32 (h c.contentColor), .i32 (31 * h c.containerColor)], locs1, m3uiCardHeap c, {}⟩ =
      runJvmFast m3uiBaseHooks k CardColors_hashCode_prog 17 (CardColors_hashCode_prog.drop 17)
        ⟨17, [.i64 c.disabledContainerColor, .i32 (31 * r1)], locs2, m3uiCardHeap c, {}⟩ := by jvm_rfl
  rw [show (30 : Nat) = 23 + 7 from rfl]
  change runJvmFast m3uiBaseHooks (23 + 7) CardColors_hashCode_prog 10 (CardColors_hashCode_prog.drop 10) _ = _
  rw [h3 23]
  rw [show CardColors_hashCode_prog.drop 17 = .invokestatic "androidx/compose/ui/graphics/Color" "hashCode-impl" "(J)I" :: CardColors_hashCode_prog.drop 18 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨18, [.i32 (h c.disabledContainerColor), .i32 (31 * r1)], locs2, m3uiCardHeap c, {}⟩)
    rfl (by intro hh; cases hh) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3uiExecColorHashCode c.disabledContainerColor with | some x => Sum.inl (some (⟨18, [.i32 x, .i32 (31 * r1)], locs2, m3uiCardHeap c, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
      rw [m3ui_execColorHashCode_eq]) rfl]
  let r2 := 31 * r1 + h c.disabledContainerColor
  let locs3 := setLocal locs2 1 (.i32 r2)
  have h4 (k : Nat) : runJvmFast m3uiBaseHooks (k + 7) CardColors_hashCode_prog 18 (CardColors_hashCode_prog.drop 18)
      ⟨18, [.i32 (h c.disabledContainerColor), .i32 (31 * r1)], locs2, m3uiCardHeap c, {}⟩ =
      runJvmFast m3uiBaseHooks k CardColors_hashCode_prog 25 (CardColors_hashCode_prog.drop 25)
        ⟨25, [.i64 c.disabledContentColor, .i32 (31 * r2)], locs3, m3uiCardHeap c, {}⟩ := by jvm_rfl
  rw [show (22 : Nat) = 15 + 7 from rfl]
  change runJvmFast m3uiBaseHooks (15 + 7) CardColors_hashCode_prog 18 (CardColors_hashCode_prog.drop 18) _ = _
  rw [h4 15]
  rw [show CardColors_hashCode_prog.drop 25 = .invokestatic "androidx/compose/ui/graphics/Color" "hashCode-impl" "(J)I" :: CardColors_hashCode_prog.drop 26 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨26, [.i32 (h c.disabledContentColor), .i32 (31 * r2)], locs3, m3uiCardHeap c, {}⟩)
    rfl (by intro hh; cases hh) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3uiExecColorHashCode c.disabledContentColor with | some x => Sum.inl (some (⟨26, [.i32 x, .i32 (31 * r2)], locs3, m3uiCardHeap c, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
      rw [m3ui_execColorHashCode_eq]) rfl]
  jvm_rfl

theorem m3ui_cardColors_equals_equiv (c1 c2 : M3uiCardColors) :
    let jh : JvmHeap M3uiExt :=
      { objects := #[.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c1),
                     .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c2)] }
    runJvm m3uiBaseHooks 60 CardColors_equals_prog (m3uiInitState [(0, .heapRef 0), (1, .heapRef 0)] jh) = some (.i32 1) ∧
    runJvm m3uiBaseHooks 60 CardColors_equals_prog (m3uiInitState [(0, .heapRef 0), (1, .null)] jh) = some (.i32 0) ∧
    runJvm m3uiBaseHooks 60 CardColors_equals_prog (m3uiInitState [(0, .heapRef 0), (1, .ext .unitVal)] jh) = some (.i32 0) ∧
    runJvm m3uiBaseHooks 60 CardColors_equals_prog (m3uiInitState [(0, .heapRef 0), (1, .heapRef 1)] jh) =
      some (.i32 (if c1 == c2 then 1 else 0)) := by
  intro jh
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl
    let st0 := m3uiInitState [(0, .heapRef 0), (1, .heapRef 1)] jh
    have h0 (k : Nat) : runJvmFast m3uiBaseHooks (k + 13) CardColors_equals_prog 0 CardColors_equals_prog st0 =
        runJvmFast m3uiBaseHooks k CardColors_equals_prog 17 (CardColors_equals_prog.drop 17)
          ⟨17, [.i64 c2.containerColor, .i64 c1.containerColor], st0.locals, jh, {}⟩ := by jvm_rfl
    rw [show m3uiInitState [(0, .heapRef 0), (1, .heapRef 1)] jh = st0 from rfl, show (60 : Nat) = 47 + 13 from rfl, h0 47]
    rw [show CardColors_equals_prog.drop 17 = .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" :: CardColors_equals_prog.drop 18 from rfl]
    rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨18, [.i32 (if c1.containerColor == c2.containerColor then 1 else 0)], st0.locals, jh, {}⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals c1.containerColor c2.containerColor with | some eq => Sum.inl (some (⟨18, [.i32 eq], st0.locals, jh, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq]) rfl]
    cases heq1 : (c1.containerColor == c2.containerColor)
    · have hne : (c1 == c2) = false := by cases c1; cases c2; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte, hne]; jvm_rfl
    · simp only [↓reduceIte]
      have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 6) CardColors_equals_prog 18 (CardColors_equals_prog.drop 18)
          ⟨18, [.i32 1], st0.locals, jh, {}⟩ =
          runJvmFast m3uiBaseHooks k CardColors_equals_prog 26 (CardColors_equals_prog.drop 26)
            ⟨26, [.i64 c2.contentColor, .i64 c1.contentColor], st0.locals, jh, {}⟩ := by jvm_rfl
      rw [show (46 : Nat) = 40 + 6 from rfl]
      change runJvmFast m3uiBaseHooks (40 + 6) CardColors_equals_prog 18 (CardColors_equals_prog.drop 18) _ = _
      rw [h1 40]
      rw [show CardColors_equals_prog.drop 26 = .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" :: CardColors_equals_prog.drop 27 from rfl]
      rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨27, [.i32 (if c1.contentColor == c2.contentColor then 1 else 0)], st0.locals, jh, {}⟩)
        rfl (by intro h; cases h) (by
          unfold stepInstr stepInvokeStaticGeneric
          change (match m3csExecColorEquals c1.contentColor c2.contentColor with | some eq => Sum.inl (some (⟨27, [.i32 eq], st0.locals, jh, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
          rw [m3cs_execColorEquals_eq]) rfl]
      cases heq2 : (c1.contentColor == c2.contentColor)
      · have hne : (c1 == c2) = false := by cases c1; cases c2; simp_all
        simp only [Bool.false_eq_true, ↓reduceIte, hne]; jvm_rfl
      · simp only [↓reduceIte]
        have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 6) CardColors_equals_prog 27 (CardColors_equals_prog.drop 27)
            ⟨27, [.i32 1], st0.locals, jh, {}⟩ =
            runJvmFast m3uiBaseHooks k CardColors_equals_prog 35 (CardColors_equals_prog.drop 35)
              ⟨35, [.i64 c2.disabledContainerColor, .i64 c1.disabledContainerColor], st0.locals, jh, {}⟩ := by jvm_rfl
        rw [show (39 : Nat) = 33 + 6 from rfl]
        change runJvmFast m3uiBaseHooks (33 + 6) CardColors_equals_prog 27 (CardColors_equals_prog.drop 27) _ = _
        rw [h2 33]
        rw [show CardColors_equals_prog.drop 35 = .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" :: CardColors_equals_prog.drop 36 from rfl]
        rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨36, [.i32 (if c1.disabledContainerColor == c2.disabledContainerColor then 1 else 0)], st0.locals, jh, {}⟩)
          rfl (by intro h; cases h) (by
            unfold stepInstr stepInvokeStaticGeneric
            change (match m3csExecColorEquals c1.disabledContainerColor c2.disabledContainerColor with | some eq => Sum.inl (some (⟨36, [.i32 eq], st0.locals, jh, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
            rw [m3cs_execColorEquals_eq]) rfl]
        cases heq3 : (c1.disabledContainerColor == c2.disabledContainerColor)
        · have hne : (c1 == c2) = false := by cases c1; cases c2; simp_all
          simp only [Bool.false_eq_true, ↓reduceIte, hne]; jvm_rfl
        · simp only [↓reduceIte]
          have h3 (k : Nat) : runJvmFast m3uiBaseHooks (k + 6) CardColors_equals_prog 36 (CardColors_equals_prog.drop 36)
              ⟨36, [.i32 1], st0.locals, jh, {}⟩ =
              runJvmFast m3uiBaseHooks k CardColors_equals_prog 44 (CardColors_equals_prog.drop 44)
                ⟨44, [.i64 c2.disabledContentColor, .i64 c1.disabledContentColor], st0.locals, jh, {}⟩ := by jvm_rfl
          rw [show (32 : Nat) = 26 + 6 from rfl]
          change runJvmFast m3uiBaseHooks (26 + 6) CardColors_equals_prog 36 (CardColors_equals_prog.drop 36) _ = _
          rw [h3 26]
          rw [show CardColors_equals_prog.drop 44 = .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" :: CardColors_equals_prog.drop 45 from rfl]
          rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨45, [.i32 (if c1.disabledContentColor == c2.disabledContentColor then 1 else 0)], st0.locals, jh, {}⟩)
            rfl (by intro h; cases h) (by
              unfold stepInstr stepInvokeStaticGeneric
              change (match m3csExecColorEquals c1.disabledContentColor c2.disabledContentColor with | some eq => Sum.inl (some (⟨45, [.i32 eq], st0.locals, jh, {}⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
              rw [m3cs_execColorEquals_eq]) rfl]
          cases heq4 : (c1.disabledContentColor == c2.disabledContentColor)
          · have hne : (c1 == c2) = false := by cases c1; cases c2; simp_all
            simp only [Bool.false_eq_true, ↓reduceIte, hne]; jvm_rfl
          · have heq : (c1 == c2) = true := by cases c1; cases c2; simp_all
            simp only [↓reduceIte, heq]; jvm_rfl


theorem m3ui_cardColors_copy_step (orig : M3uiCardColors) (c1 c2 c3 c4 : UInt64)
    (hp : M3uiHeap) (addr newAddr : Nat) (jh jhAlloc jhFinal : JvmHeap M3uiExt)
    (hget : jh.get? addr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields orig)))
    (halloc : jh.allocFast (.instance "androidx/compose/material3/CardColors" []) = (newAddr, jhAlloc))
    (hinit : m3uiExecCardColorsInit newAddr
      ⟨m3uiTakeOrElse c1 orig.containerColor, m3uiTakeOrElse c2 orig.contentColor,
       m3uiTakeOrElse c3 orig.disabledContainerColor, m3uiTakeOrElse c4 orig.disabledContentColor⟩
      jhAlloc = some jhFinal) :
    ∃ endSt,
      runJvmResFast m3uiBaseHooks 150 CardColors_copy_prog 0 CardColors_copy_prog
        (initJvmState [(0, .heapRef addr), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4)]
          (.i32 0) hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap = jhFinal := by
  let r1 := m3uiTakeOrElse c1 orig.containerColor
  let r2 := m3uiTakeOrElse c2 orig.contentColor
  let r3 := m3uiTakeOrElse c3 orig.disabledContainerColor
  let r4 := m3uiTakeOrElse c4 orig.disabledContentColor
  let st0 := initJvmState [(0, .heapRef addr), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4)] (.i32 0) hp jh
  have hstepGet : ∀ (pc : Nat) (fld : String) (v : UInt64) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt),
      ((m3uiCardColorsFields orig).find? (fun x => x.fst == fld)).map Prod.snd = some (.i64 v) →
      stepInstr m3uiBaseHooks (.getfield "androidx/compose/material3/CardColors" fld "J")
        ⟨pc, .heapRef addr :: stkRest, locs, jh, hp⟩ =
        .inl (some ⟨pc + 1, .i64 v :: stkRest, locs, jh, hp⟩) := by
    intro pc fld v stkRest locs hfld
    unfold stepInstr; dsimp only; rw [hget]; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfld]
  -- Block 1 (PC 0..23): pushes r1
  have hb1 : ∀ locs (f : Nat), f ≥ 145 → locs 0 = .heapRef addr → locs 1 = .i64 c1 → locs 3 = .i64 c2 → locs 5 = .i64 c3 → locs 7 = .i64 c4 →
      ∃ locs1 f1, f1 ≥ 115 ∧ locs1 0 = .heapRef addr ∧ locs1 3 = .i64 c2 ∧ locs1 5 = .i64 c3 ∧ locs1 7 = .i64 c4 ∧
      runJvmResFast m3uiBaseHooks f CardColors_copy_prog 0 CardColors_copy_prog ⟨0, [], locs, jh, hp⟩ =
      runJvmResFast m3uiBaseHooks f1 CardColors_copy_prog 23 (CardColors_copy_prog.drop 23) ⟨23, [.i64 r1], locs1, jh, hp⟩ := by
    intro locs f hf h0 h1 h3 h5 h7
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 25 := ⟨f - 25, by omega⟩
    have hp1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 11) CardColors_copy_prog 0 CardColors_copy_prog ⟨0, [], locs, jh, hp⟩ =
        runJvmResFast m3uiBaseHooks m CardColors_copy_prog 11 (CardColors_copy_prog.drop 11)
          ⟨11, [.i32 (if c1 == 16 then 0 else if c1.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1)],
           setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), jh, hp⟩ := by
      rw [show CardColors_copy_prog = .lload 1 :: CardColors_copy_prog.drop 1 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨1, [.i64 c1], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h1]) rfl]
      jvm_rfl
    rw [show k + 25 = (k + 14) + 11 by omega, hp1 (k + 14)]
    cases heq : (c1 == 16)
    · have hr : r1 = c1 := by unfold r1 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hslt : c1.toBitVec.slt (16 : UInt64).toBitVec
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), k + 8, by omega, h0, h3, h5, h7, ?_⟩
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 11 (CardColors_copy_prog.drop 11)
            ⟨11, [.i32 1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 23 (CardColors_copy_prog.drop 23)
            ⟨23, [.i64 c1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        exact hgo (k + 8)
      · simp only [↓reduceIte]
        refine ⟨setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), k + 8, by omega, h0, h3, h5, h7, ?_⟩
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 11 (CardColors_copy_prog.drop 11)
            ⟨11, [.i32 4294967295], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 23 (CardColors_copy_prog.drop 23)
            ⟨23, [.i64 c1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        exact hgo (k + 8)
    · have hr : r1 = orig.containerColor := by unfold r1 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      rw [hr]; simp only [↓reduceIte]
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0)) 15 (.i32 0)
      refine ⟨l1, k + 6, by omega, h0, h3, h5, h7, ?_⟩
      have hgo1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 5) CardColors_copy_prog 11 (CardColors_copy_prog.drop 11)
          ⟨11, [.i32 0], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c1)) 11 (.i32 0)) 12 (.i64 c1)) 14 (.i32 0), jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 20 (CardColors_copy_prog.drop 20)
          ⟨20, [], l1, jh, hp⟩ := by jvm_rfl
      rw [show k + 14 = (k + 9) + 5 by omega, hgo1 (k + 9)]
      have hl10 : l1 0 = .heapRef addr := h0
      rw [show CardColors_copy_prog.drop 20 = .aload 0 :: .getfield "androidx/compose/material3/CardColors" "containerColor" "J" :: CardColors_copy_prog.drop 22 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨21, [.heapRef addr], l1, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hl10]) rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨22, [.i64 orig.containerColor], l1, jh, hp⟩) rfl (by intro h; cases h) (hstepGet 21 "containerColor" orig.containerColor [] l1 rfl) rfl]
      have hgo2 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 1) CardColors_copy_prog 22 (CardColors_copy_prog.drop 22)
          ⟨22, [.i64 orig.containerColor], l1, jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 23 (CardColors_copy_prog.drop 23)
          ⟨23, [.i64 orig.containerColor], l1, jh, hp⟩ := by jvm_rfl
      exact hgo2 (k + 6)
  -- Block 2 (PC 23..50): pushes r2
  have hb2 : ∀ locs (f : Nat), f ≥ 115 → locs 0 = .heapRef addr → locs 3 = .i64 c2 → locs 5 = .i64 c3 → locs 7 = .i64 c4 →
      ∃ locs2 f2, f2 ≥ 85 ∧ locs2 0 = .heapRef addr ∧ locs2 5 = .i64 c3 ∧ locs2 7 = .i64 c4 ∧
      runJvmResFast m3uiBaseHooks f CardColors_copy_prog 23 (CardColors_copy_prog.drop 23) ⟨23, [.i64 r1], locs, jh, hp⟩ =
      runJvmResFast m3uiBaseHooks f2 CardColors_copy_prog 50 (CardColors_copy_prog.drop 50) ⟨50, [.i64 r2, .i64 r1], locs2, jh, hp⟩ := by
    intro locs f hf h0 h3 h5 h7
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 30 := ⟨f - 30, by omega⟩
    have hp1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 11) CardColors_copy_prog 23 (CardColors_copy_prog.drop 23) ⟨23, [.i64 r1], locs, jh, hp⟩ =
        runJvmResFast m3uiBaseHooks m CardColors_copy_prog 34 (CardColors_copy_prog.drop 34)
          ⟨34, [.i32 (if c2 == 16 then 0 else if c2.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1), .i64 r1],
           setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), jh, hp⟩ := by
      rw [show CardColors_copy_prog.drop 23 = .lload 3 :: CardColors_copy_prog.drop 24 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨24, [.i64 c2, .i64 r1], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h3]) rfl]
      jvm_rfl
    rw [show k + 30 = (k + 19) + 11 by omega, hp1 (k + 19)]
    cases heq : (c2 == 16)
    · have hr : r2 = c2 := by unfold r2 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hslt : c2.toBitVec.slt (16 : UInt64).toBitVec
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), k + 13, by omega, h0, h5, h7, ?_⟩
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 34 (CardColors_copy_prog.drop 34)
            ⟨34, [.i32 1, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 50 (CardColors_copy_prog.drop 50)
            ⟨50, [.i64 c2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        exact hgo (k + 13)
      · simp only [↓reduceIte]
        refine ⟨setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), k + 13, by omega, h0, h5, h7, ?_⟩
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 34 (CardColors_copy_prog.drop 34)
            ⟨34, [.i32 4294967295, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 50 (CardColors_copy_prog.drop 50)
            ⟨50, [.i64 c2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        exact hgo (k + 13)
    · have hr : r2 = orig.contentColor := by unfold r2 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      rw [hr]; simp only [↓reduceIte]
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0)) 16 (.i64 r1)) 15 (.i32 0)
      let l2 := setLocal l1 18 (.i64 orig.contentColor)
      refine ⟨l2, k + 7, by omega, h0, h5, h7, ?_⟩
      have hgo1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 34 (CardColors_copy_prog.drop 34)
          ⟨34, [.i32 0, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c2)) 11 (.i32 0)) 12 (.i64 c2)) 14 (.i32 0), jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 44 (CardColors_copy_prog.drop 44) ⟨44, [], l1, jh, hp⟩ := by jvm_rfl
      rw [show k + 19 = (k + 13) + 6 by omega, hgo1 (k + 13)]
      have hl10 : l1 0 = .heapRef addr := h0
      rw [show CardColors_copy_prog.drop 44 = .aload 0 :: .getfield "androidx/compose/material3/CardColors" "contentColor" "J" :: CardColors_copy_prog.drop 46 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨45, [.heapRef addr], l1, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hl10]) rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨46, [.i64 orig.contentColor], l1, jh, hp⟩) rfl (by intro h; cases h) (hstepGet 45 "contentColor" orig.contentColor [] l1 rfl) rfl]
      have hgo2 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 4) CardColors_copy_prog 46 (CardColors_copy_prog.drop 46)
          ⟨46, [.i64 orig.contentColor], l1, jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 50 (CardColors_copy_prog.drop 50)
          ⟨50, [.i64 orig.contentColor, .i64 r1], l2, jh, hp⟩ := by jvm_rfl
      exact hgo2 (k + 7)
  -- Block 3 (PC 50..79): pushes r3
  have hb3 : ∀ locs (f : Nat), f ≥ 85 → locs 0 = .heapRef addr → locs 5 = .i64 c3 → locs 7 = .i64 c4 →
      ∃ locs3 f3, f3 ≥ 55 ∧ locs3 0 = .heapRef addr ∧ locs3 7 = .i64 c4 ∧
      runJvmResFast m3uiBaseHooks f CardColors_copy_prog 50 (CardColors_copy_prog.drop 50) ⟨50, [.i64 r2, .i64 r1], locs, jh, hp⟩ =
      runJvmResFast m3uiBaseHooks f3 CardColors_copy_prog 79 (CardColors_copy_prog.drop 79) ⟨79, [.i64 r3, .i64 r2, .i64 r1], locs3, jh, hp⟩ := by
    intro locs f hf h0 h5 h7
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 30 := ⟨f - 30, by omega⟩
    have hp1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 11) CardColors_copy_prog 50 (CardColors_copy_prog.drop 50) ⟨50, [.i64 r2, .i64 r1], locs, jh, hp⟩ =
        runJvmResFast m3uiBaseHooks m CardColors_copy_prog 61 (CardColors_copy_prog.drop 61)
          ⟨61, [.i32 (if c3 == 16 then 0 else if c3.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1), .i64 r2, .i64 r1],
           setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), jh, hp⟩ := by
      rw [show CardColors_copy_prog.drop 50 = .lload 5 :: CardColors_copy_prog.drop 51 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨51, [.i64 c3, .i64 r2, .i64 r1], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h5]) rfl]
      jvm_rfl
    rw [show k + 30 = (k + 19) + 11 by omega, hp1 (k + 19)]
    cases heq : (c3 == 16)
    · have hr : r3 = c3 := by unfold r3 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hslt : c3.toBitVec.slt (16 : UInt64).toBitVec
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), k + 13, by omega, h0, h7, ?_⟩
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 61 (CardColors_copy_prog.drop 61)
            ⟨61, [.i32 1, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 79 (CardColors_copy_prog.drop 79)
            ⟨79, [.i64 c3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        exact hgo (k + 13)
      · simp only [↓reduceIte]
        refine ⟨setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), k + 13, by omega, h0, h7, ?_⟩
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 61 (CardColors_copy_prog.drop 61)
            ⟨61, [.i32 4294967295, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 79 (CardColors_copy_prog.drop 79)
            ⟨79, [.i64 c3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        exact hgo (k + 13)
    · have hr : r3 = orig.disabledContainerColor := by unfold r3 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      rw [hr]; simp only [↓reduceIte]
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0)) 18 (.i64 r2)) 16 (.i64 r1)) 15 (.i32 0)
      let l2 := setLocal l1 20 (.i64 orig.disabledContainerColor)
      refine ⟨l2, k + 5, by omega, h0, h7, ?_⟩
      have hgo1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 7) CardColors_copy_prog 61 (CardColors_copy_prog.drop 61)
          ⟨61, [.i32 0, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c3)) 11 (.i32 0)) 12 (.i64 c3)) 14 (.i32 0), jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 72 (CardColors_copy_prog.drop 72) ⟨72, [], l1, jh, hp⟩ := by jvm_rfl
      rw [show k + 19 = (k + 12) + 7 by omega, hgo1 (k + 12)]
      have hl10 : l1 0 = .heapRef addr := h0
      rw [show CardColors_copy_prog.drop 72 = .aload 0 :: .getfield "androidx/compose/material3/CardColors" "disabledContainerColor" "J" :: CardColors_copy_prog.drop 74 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨73, [.heapRef addr], l1, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hl10]) rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨74, [.i64 orig.disabledContainerColor], l1, jh, hp⟩) rfl (by intro h; cases h) (hstepGet 73 "disabledContainerColor" orig.disabledContainerColor [] l1 rfl) rfl]
      have hgo2 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 5) CardColors_copy_prog 74 (CardColors_copy_prog.drop 74)
          ⟨74, [.i64 orig.disabledContainerColor], l1, jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 79 (CardColors_copy_prog.drop 79)
          ⟨79, [.i64 orig.disabledContainerColor, .i64 r2, .i64 r1], l2, jh, hp⟩ := by jvm_rfl
      exact hgo2 (k + 5)
  -- Block 4 (PC 79..110) + Tail (PC 110..125)
  have htail : ∀ locs (f : Nat), f ≥ 20 →
      ∃ endSt,
      runJvmResFast m3uiBaseHooks f CardColors_copy_prog 110 (CardColors_copy_prog.drop 110)
        ⟨110, [.i64 r4, .i64 r3, .i64 r2, .i64 r1], locs, jh, hp⟩ =
      some (.heapRef newAddr, endSt) ∧ endSt.jvmHeap = jhFinal := by
    intro locs f hf
    obtain ⟨m, rfl⟩ : ∃ m, f = m + 16 := ⟨f - 16, by omega⟩
    let lT := setLocal (setLocal (setLocal (setLocal (setLocal locs 24 .null) 25 (.i64 r4)) 27 (.i64 r3)) 29 (.i64 r2)) 31 (.i64 r1)
    have hpre (n : Nat) : runJvmResFast m3uiBaseHooks (n + 6) CardColors_copy_prog 110 (CardColors_copy_prog.drop 110)
        ⟨110, [.i64 r4, .i64 r3, .i64 r2, .i64 r1], locs, jh, hp⟩ =
        runJvmResFast m3uiBaseHooks n CardColors_copy_prog 116 (CardColors_copy_prog.drop 116)
          ⟨116, [], lT, jh, hp⟩ := by jvm_rfl
    have hpost (n : Nat) : runJvmResFast m3uiBaseHooks (n + 6) CardColors_copy_prog 117 (CardColors_copy_prog.drop 117)
        ⟨117, [.heapRef newAddr], lT, jhAlloc, hp⟩ =
        runJvmResFast m3uiBaseHooks n CardColors_copy_prog 123 (CardColors_copy_prog.drop 123)
          ⟨123, [.null, .i64 r4, .i64 r3, .i64 r2, .i64 r1, .heapRef newAddr, .heapRef newAddr], lT, jhAlloc, hp⟩ := by jvm_rfl
    refine ⟨⟨124, [.heapRef newAddr], lT, jhFinal, hp⟩, ?_, rfl⟩
    rw [show m + 16 = (m + 10) + 6 by omega, hpre (m + 10)]
    rw [show CardColors_copy_prog.drop 116 = .newClass "androidx/compose/material3/CardColors" :: CardColors_copy_prog.drop 117 from rfl]
    rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨117, [.heapRef newAddr], lT, jhAlloc, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr m3uiBaseHooks m3uiStepNewClass; dsimp only; rw [halloc]; rfl) rfl]
    rw [show m + 9 = (m + 3) + 6 by omega]
    change runJvmResFast m3uiBaseHooks ((m + 3) + 6) CardColors_copy_prog 117 (CardColors_copy_prog.drop 117) _ = _
    rw [hpost (m + 3)]
    rw [show CardColors_copy_prog.drop 123 = .invokespecial "androidx/compose/material3/CardColors" "<init>" "(JJJJLkotlin/jvm/internal/DefaultConstructorMarker;)V" :: CardColors_copy_prog.drop 124 from rfl]
    rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨124, [.heapRef newAddr], lT, jhFinal, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeSpecialGeneric
      change (match m3uiExecCardColorsInit newAddr ⟨r1, r2, r3, r4⟩ jhAlloc with | some jh' => Sum.inl (some (⟨124, [.heapRef newAddr], lT, jh', hp⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
      rw [hinit]) rfl]
    jvm_rfl
  have hb4 : ∀ locs (f : Nat), f ≥ 55 → locs 0 = .heapRef addr → locs 7 = .i64 c4 →
      ∃ endSt,
      runJvmResFast m3uiBaseHooks f CardColors_copy_prog 79 (CardColors_copy_prog.drop 79) ⟨79, [.i64 r3, .i64 r2, .i64 r1], locs, jh, hp⟩ =
      some (.heapRef newAddr, endSt) ∧ endSt.jvmHeap = jhFinal := by
    intro locs f hf h0 h7
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 50 := ⟨f - 50, by omega⟩
    have hp1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 11) CardColors_copy_prog 79 (CardColors_copy_prog.drop 79) ⟨79, [.i64 r3, .i64 r2, .i64 r1], locs, jh, hp⟩ =
        runJvmResFast m3uiBaseHooks m CardColors_copy_prog 90 (CardColors_copy_prog.drop 90)
          ⟨90, [.i32 (if c4 == 16 then 0 else if c4.toBitVec.slt (16 : UInt64).toBitVec then 4294967295 else 1), .i64 r3, .i64 r2, .i64 r1],
           setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0), jh, hp⟩ := by
      rw [show CardColors_copy_prog.drop 79 = .lload 7 :: CardColors_copy_prog.drop 80 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨80, [.i64 c4, .i64 r3, .i64 r2, .i64 r1], locs, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h7]) rfl]
      jvm_rfl
    rw [show k + 50 = (k + 39) + 11 by omega, hp1 (k + 39)]
    cases heq : (c4 == 16)
    · have hr : r4 = c4 := by unfold r4 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hslt : c4.toBitVec.slt (16 : UInt64).toBitVec
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 90 (CardColors_copy_prog.drop 90)
            ⟨90, [.i32 1, .i64 r3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 110 (CardColors_copy_prog.drop 110)
            ⟨110, [.i64 c4, .i64 r3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        rw [show k + 39 = (k + 33) + 6 by omega, hgo (k + 33), ← hr]
        exact htail _ (k + 33) (by omega)
      · simp only [↓reduceIte]
        have hgo (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 90 (CardColors_copy_prog.drop 90)
            ⟨90, [.i32 4294967295, .i64 r3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0), jh, hp⟩ =
            runJvmResFast m3uiBaseHooks m CardColors_copy_prog 110 (CardColors_copy_prog.drop 110)
            ⟨110, [.i64 c4, .i64 r3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0), jh, hp⟩ := by jvm_rfl
        rw [show k + 39 = (k + 33) + 6 by omega, hgo (k + 33), ← hr]
        exact htail _ (k + 33) (by omega)
    · have hr : r4 = orig.disabledContentColor := by unfold r4 m3uiTakeOrElse m3csColorUnspecified; simp [heq]
      simp only [↓reduceIte]
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0)) 20 (.i64 r3)) 18 (.i64 r2)) 16 (.i64 r1)) 15 (.i32 0)
      let l2 := setLocal l1 22 (.i64 orig.disabledContentColor)
      have hgo1 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 8) CardColors_copy_prog 90 (CardColors_copy_prog.drop 90)
          ⟨90, [.i32 0, .i64 r3, .i64 r2, .i64 r1], setLocal (setLocal (setLocal (setLocal locs 9 (.i64 c4)) 11 (.i32 0)) 12 (.i64 c4)) 14 (.i32 0), jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 102 (CardColors_copy_prog.drop 102) ⟨102, [], l1, jh, hp⟩ := by jvm_rfl
      rw [show k + 39 = (k + 31) + 8 by omega, hgo1 (k + 31)]
      have hl10 : l1 0 = .heapRef addr := h0
      rw [show CardColors_copy_prog.drop 102 = .aload 0 :: .getfield "androidx/compose/material3/CardColors" "disabledContentColor" "J" :: CardColors_copy_prog.drop 104 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨103, [.heapRef addr], l1, jh, hp⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hl10]) rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨104, [.i64 orig.disabledContentColor], l1, jh, hp⟩) rfl (by intro h; cases h) (hstepGet 103 "disabledContentColor" orig.disabledContentColor [] l1 rfl) rfl]
      have hgo2 (m : Nat) : runJvmResFast m3uiBaseHooks (m + 6) CardColors_copy_prog 104 (CardColors_copy_prog.drop 104)
          ⟨104, [.i64 orig.disabledContentColor], l1, jh, hp⟩ =
          runJvmResFast m3uiBaseHooks m CardColors_copy_prog 110 (CardColors_copy_prog.drop 110)
          ⟨110, [.i64 orig.disabledContentColor, .i64 r3, .i64 r2, .i64 r1], l2, jh, hp⟩ := by jvm_rfl
      rw [show k + 29 = (k + 23) + 6 by omega, hgo2 (k + 23), ← hr]
      exact htail l2 (k + 23) (by omega)
  rcases hb1 st0.locals 150 (by omega) rfl rfl rfl rfl rfl with ⟨l1, f1, hf1, h10, h13, h15, h17, eq1⟩
  rcases hb2 l1 f1 hf1 h10 h13 h15 h17 with ⟨l2, f2, hf2, h20, h25, h27, eq2⟩
  rcases hb3 l2 f2 hf2 h20 h25 h27 with ⟨l3, f3, hf3, h30, h37, eq3⟩
  rcases hb4 l3 f3 hf3 h30 h37 with ⟨endSt, eq4, hfinal⟩
  refine ⟨endSt, ?_, hfinal⟩
  rw [show initJvmState [(0, .heapRef addr), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4)] (.i32 0) hp jh = ⟨0, [], st0.locals, jh, hp⟩ from rfl]
  rw [eq1, eq2, eq3, eq4]

theorem m3ui_cardColors_copy_equiv (orig : M3uiCardColors) (c1 c2 c3 c4 : UInt64) :
    let expected : M3uiCardColors :=
      ⟨m3uiTakeOrElse c1 orig.containerColor, m3uiTakeOrElse c2 orig.contentColor,
       m3uiTakeOrElse c3 orig.disabledContainerColor, m3uiTakeOrElse c4 orig.disabledContentColor⟩
    ∃ endSt,
      runJvmRes m3uiBaseHooks 150 CardColors_copy_prog
        (m3uiInitState [(0, .heapRef 0), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4)]
          (m3uiCardHeap orig)) = some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro expected
  let jhAlloc : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields orig),
       .instance "androidx/compose/material3/CardColors" []], []⟩
  let jhFinal : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields orig),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
  rcases m3ui_cardColors_copy_step orig c1 c2 c3 c4 {} 0 1 (m3uiCardHeap orig) jhAlloc jhFinal rfl rfl rfl with ⟨endSt, hrun, hfin⟩
  exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hrun, by rw [hfin]; rfl⟩

private theorem m3ui_cardColors_copy_default_step (orig : M3uiCardColors) (c1 c2 c3 c4 : UInt64)
    (mask : UInt32) :
    let e1 := if (mask &&& 1) == 0 then c1 else orig.containerColor
    let e2 := if (mask &&& 2) == 0 then c2 else orig.contentColor
    let e3 := if (mask &&& 4) == 0 then c3 else orig.disabledContainerColor
    let e4 := if (mask &&& 8) == 0 then c4 else orig.disabledContentColor
    let expected : M3uiCardColors :=
      ⟨m3uiTakeOrElse e1 orig.containerColor, m3uiTakeOrElse e2 orig.contentColor,
       m3uiTakeOrElse e3 orig.disabledContainerColor, m3uiTakeOrElse e4 orig.disabledContentColor⟩
    ∃ endSt,
      runJvmRes m3uiMidHooks 60 CardColors_copy_jRlVdoo_default_prog
        (m3uiInitState [(0, .heapRef 0), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4),
          (9, .i32 mask), (10, .null)] (m3uiCardHeap orig)) = some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro e1 e2 e3 e4 expected
  let jhAlloc : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields orig),
       .instance "androidx/compose/material3/CardColors" []], []⟩
  let jhFinal : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields orig),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
  rcases m3ui_cardColors_copy_step orig e1 e2 e3 e4 {} 0 1 (m3uiCardHeap orig) jhAlloc jhFinal rfl rfl rfl with ⟨endStC, hcopy, hfin⟩
  have hread : m3uiReadCardColors? endStC.jvmHeap (.heapRef 1) = some expected := by rw [hfin]; rfl
  let st0 := m3uiInitState [(0, .heapRef 0), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4),
    (9, .i32 mask), (10, .null)] (m3uiCardHeap orig)
  have hbit : ∀ (pc slot : Nat) (bit : UInt32) (fld : String) (curVal origVal : UInt64)
      (rest : List JvmInstr) (locs : Nat → JvmVal M3uiExt) (f : Nat),
      CardColors_copy_jRlVdoo_default_prog.drop pc =
        .iload 9 :: .iconst bit :: .iand :: .ifeq (pc + 7) :: .aload 0 ::
        .getfield "androidx/compose/material3/CardColors" fld "J" :: .lstore slot :: rest →
      locs 0 = .heapRef 0 → locs 9 = .i32 mask → locs slot = .i64 curVal →
      ((m3uiCardColorsFields orig).find? (fun x => x.fst == fld)).map Prod.snd = some (.i64 origVal) →
      ∃ locs' f', f' ≥ f ∧
        locs' slot = .i64 (if (mask &&& bit) == 0 then curVal else origVal) ∧
        (∀ k, k ≠ slot → locs' k = locs k) ∧
        runJvmResFast m3uiMidHooks (f + 7) CardColors_copy_jRlVdoo_default_prog pc
          (CardColors_copy_jRlVdoo_default_prog.drop pc) ⟨pc, [], locs, m3uiCardHeap orig, {}⟩ =
        runJvmResFast m3uiMidHooks f' CardColors_copy_jRlVdoo_default_prog (pc + 7) rest
          ⟨pc + 7, [], locs', m3uiCardHeap orig, {}⟩ := by
    intro pc slot bit fld curVal origVal rest locs f hdp h0 h9 hcur hfld
    have hdrop : CardColors_copy_jRlVdoo_default_prog.drop (pc + 7) = rest := by rw [← List.drop_drop, hdp]; rfl
    rw [hdp]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨pc + 1, [.i32 mask], locs, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h9]) rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨pc + 2, [.i32 bit, .i32 mask], locs, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) rfl rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨pc + 3, [.i32 (mask &&& bit)], locs, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) rfl rfl]
    cases hb : ((mask &&& bit) == 0)
    · rw [runJvmResFast_ifeq_fallthrough m3uiMidHooks hb]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨pc + 5, [.heapRef 0], locs, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨pc + 6, [.i64 origVal], locs, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by
        unfold stepInstr; dsimp only
        rw [show (m3uiCardHeap orig).get? 0 = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields orig)) from rfl]
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfld]) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨pc + 7, [], setLocal locs slot (.i64 origVal), m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) rfl rfl]
      exact ⟨setLocal locs slot (.i64 origVal), f, Nat.le_refl f, by simp [setLocal], fun k hk => by simp [setLocal, hk], rfl⟩
    · rw [runJvmResFast_ifeq_branch m3uiMidHooks (beq_iff_eq.mp hb), hdrop]
      exact ⟨locs, f + 3, by omega, by simp [hcur], fun _ _ => rfl, rfl⟩
  rcases hbit 0 1 1 "containerColor" c1 orig.containerColor (CardColors_copy_jRlVdoo_default_prog.drop 7) st0.locals 53 rfl rfl rfl rfl rfl with ⟨l1, f1, hf1, hl1, hp1, eq1⟩
  have h10 : l1 0 = .heapRef 0 := by rw [hp1 0 (by omega)]; rfl
  have h19 : l1 9 = .i32 mask := by rw [hp1 9 (by omega)]; rfl
  have h13 : l1 3 = .i64 c2 := by rw [hp1 3 (by omega)]; rfl
  rcases hbit 7 3 2 "contentColor" c2 orig.contentColor (CardColors_copy_jRlVdoo_default_prog.drop 14) l1 (f1 - 7) rfl h10 h19 h13 rfl with ⟨l2, f2, hf2, hl2, hp2, eq2⟩
  have h20 : l2 0 = .heapRef 0 := by rw [hp2 0 (by omega)]; exact h10
  have h29 : l2 9 = .i32 mask := by rw [hp2 9 (by omega)]; exact h19
  have h21 : l2 1 = .i64 e1 := by rw [hp2 1 (by omega)]; exact hl1
  have h25 : l2 5 = .i64 c3 := by rw [hp2 5 (by omega), hp1 5 (by omega)]; rfl
  rcases hbit 14 5 4 "disabledContainerColor" c3 orig.disabledContainerColor (CardColors_copy_jRlVdoo_default_prog.drop 21) l2 (f2 - 7) rfl h20 h29 h25 rfl with ⟨l3, f3, hf3, hl3, hp3, eq3⟩
  have h30 : l3 0 = .heapRef 0 := by rw [hp3 0 (by omega)]; exact h20
  have h39 : l3 9 = .i32 mask := by rw [hp3 9 (by omega)]; exact h29
  have h31 : l3 1 = .i64 e1 := by rw [hp3 1 (by omega)]; exact h21
  have h33 : l3 3 = .i64 e2 := by rw [hp3 3 (by omega)]; exact hl2
  have h37 : l3 7 = .i64 c4 := by rw [hp3 7 (by omega), hp2 7 (by omega), hp1 7 (by omega)]; rfl
  rcases hbit 21 7 8 "disabledContentColor" c4 orig.disabledContentColor (CardColors_copy_jRlVdoo_default_prog.drop 28) l3 (f3 - 7) rfl h30 h39 h37 rfl with ⟨l4, f4, hf4, hl4, hp4, eq4⟩
  have h40 : l4 0 = .heapRef 0 := by rw [hp4 0 (by omega)]; exact h30
  have h41 : l4 1 = .i64 e1 := by rw [hp4 1 (by omega)]; exact h31
  have h43 : l4 3 = .i64 e2 := by rw [hp4 3 (by omega)]; exact h33
  have h45 : l4 5 = .i64 e3 := by rw [hp4 5 (by omega)]; exact hl3
  obtain ⟨k, hk⟩ : ∃ k, f4 = k + 7 := ⟨f4 - 7, by omega⟩
  have htail : runJvmResFast m3uiMidHooks f4 CardColors_copy_jRlVdoo_default_prog 28
      (CardColors_copy_jRlVdoo_default_prog.drop 28) ⟨28, [], l4, m3uiCardHeap orig, {}⟩ =
      some (.heapRef 1, ⟨34, [.heapRef 1], l4, endStC.jvmHeap, {}⟩) := by
    rw [hk]
    dsimp only [CardColors_copy_jRlVdoo_default_prog, List.drop]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨29, [.heapRef 0], l4, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h40]) rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨30, [.i64 e1, .heapRef 0], l4, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h41]) rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨31, [.i64 e2, .i64 e1, .heapRef 0], l4, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h43]) rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨32, [.i64 e3, .i64 e2, .i64 e1, .heapRef 0], l4, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h45]) rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨33, [.i64 e4, .i64 e3, .i64 e2, .i64 e1, .heapRef 0], l4, m3uiCardHeap orig, {}⟩) rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [hl4]) rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨34, [.heapRef 1], l4, endStC.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      dsimp only
      have hst : m3uiMidHooks.stepInvokeVirtual
          ⟨33, [.i64 e4, .i64 e3, .i64 e2, .i64 e1, .heapRef 0], l4, m3uiCardHeap orig, {}⟩
          "androidx/compose/material3/CardColors" "copy-jRlVdoo" "(JJJJ)Landroidx/compose/material3/CardColors;" =
          .inl (some ⟨34, [.heapRef 1], l4, endStC.jvmHeap, {}⟩) := by
        change (match m3uiExecCardColorsCopy 0 e1 e2 e3 e4 {} (m3uiCardHeap orig) with
          | some (res, endSt) => Sum.inl (some (⟨34, [res], l4, endSt.jvmHeap, {}⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecCardColorsCopy; rw [hcopy]
      rw [hst]; rfl) rfl]
    jvm_rfl
  refine ⟨⟨34, [.heapRef 1], l4, endStC.jvmHeap, {}⟩, ?_, hread⟩
  apply runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl
  change runJvmResFast m3uiMidHooks (53 + 7) CardColors_copy_jRlVdoo_default_prog 0
    (CardColors_copy_jRlVdoo_default_prog.drop 0) ⟨0, [], st0.locals, m3uiCardHeap orig, {}⟩ = _
  rw [eq1, show f1 = (f1 - 7) + 7 by omega, eq2, show f2 = (f2 - 7) + 7 by omega, eq3, show f3 = (f3 - 7) + 7 by omega, eq4, htail]

theorem m3ui_cardColors_copy_default_equiv (orig : M3uiCardColors) (c1 c2 c3 c4 : UInt64)
    (mask : UInt32) :
    let e1 := if (mask &&& 1) == 0 then c1 else orig.containerColor
    let e2 := if (mask &&& 2) == 0 then c2 else orig.contentColor
    let e3 := if (mask &&& 4) == 0 then c3 else orig.disabledContainerColor
    let e4 := if (mask &&& 8) == 0 then c4 else orig.disabledContentColor
    let expected : M3uiCardColors :=
      ⟨m3uiTakeOrElse e1 orig.containerColor, m3uiTakeOrElse e2 orig.contentColor,
       m3uiTakeOrElse e3 orig.disabledContainerColor, m3uiTakeOrElse e4 orig.disabledContentColor⟩
    ∃ endSt,
      runJvmRes m3uiMidHooks 60 CardColors_copy_jRlVdoo_default_prog
        (m3uiInitState [(0, .heapRef 0), (1, .i64 c1), (3, .i64 c2), (5, .i64 c3), (7, .i64 c4),
          (9, .i32 mask), (10, .null)] (m3uiCardHeap orig)) = some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected :=
  m3ui_cardColors_copy_default_step orig c1 c2 c3 c4 mask

/-! ### Section B: `CardDefaults` (18 methods) -/

theorem m3ui_cardDefaults_init_equiv :
    runJvm m3uiBaseHooks 10 CardDefaults_init_prog
      (m3uiInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/CardDefaults" []] }) =
      some .unit := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardDefaults_clinit_equiv :
    ∃ endSt,
      runJvmRes m3uiBaseHooks 15 CardDefaults_clinit_prog (m3uiInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/CardDefaults" "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem m3ui_cardDefaults_getShape_equiv (trace : Bool) (ch : UInt32) :
    runJvm m3uiBaseHooks 50 CardDefaults_getShape_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] {} { traceEnabled := trace }) =
      some (.ext (.shape 7)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; cases trace <;> jvm_rfl

theorem m3ui_cardDefaults_getElevatedShape_equiv (trace : Bool) (ch : UInt32) :
    runJvm m3uiBaseHooks 50 CardDefaults_getElevatedShape_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] {} { traceEnabled := trace }) =
      some (.ext (.shape 7)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; cases trace <;> jvm_rfl

theorem m3ui_cardDefaults_getOutlinedShape_equiv (trace : Bool) (ch : UInt32) :
    runJvm m3uiBaseHooks 50 CardDefaults_getOutlinedShape_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] {} { traceEnabled := trace }) =
      some (.ext (.shape 7)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; cases trace <;> jvm_rfl

theorem m3ui_cardDefaults_cardElevation_equiv (e1 e2 e3 e4 e5 e6 : Float32) (trace : Bool) (ch : UInt32) :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 220 CardDefaults_cardElevation_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4),
          (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 0)] {} { traceEnabled := trace }) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevation" = some (.f32 e1)) ∧
    (∃ endSt,
      runJvmRes m3uiBaseHooks 220 CardDefaults_cardElevation_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4),
          (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 63)] {} { traceEnabled := trace }) =
        some (.heapRef 0, endSt)) := by
  constructor
  · cases trace <;> jvm_prove
  · cases trace <;> jvm_prove

theorem m3ui_cardDefaults_elevatedCardElevation_equiv (e1 e2 e3 e4 e5 e6 : Float32) (trace : Bool) (ch : UInt32) :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 220 CardDefaults_elevatedCardElevation_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4),
          (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 0)] {} { traceEnabled := trace }) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevation" = some (.f32 e1)) ∧
    (∃ endSt,
      runJvmRes m3uiBaseHooks 220 CardDefaults_elevatedCardElevation_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4),
          (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 63)] {} { traceEnabled := trace }) =
        some (.heapRef 0, endSt)) := by
  constructor
  · cases trace <;> jvm_prove
  · cases trace <;> jvm_prove

theorem m3ui_cardDefaults_outlinedCardElevation_equiv (e1 e2 e3 e4 e5 e6 : Float32) (trace : Bool) (ch : UInt32) :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 180 CardDefaults_outlinedCardElevation_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4),
          (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 0)] {} { traceEnabled := trace }) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevation" = some (.f32 e1)) ∧
    (∃ endSt,
      runJvmRes m3uiBaseHooks 180 CardDefaults_outlinedCardElevation_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .f32 e1), (2, .f32 e2), (3, .f32 e3), (4, .f32 e4),
          (5, .f32 e5), (6, .f32 e6), (7, .ext .composer), (8, .i32 ch), (9, .i32 63)] {} { traceEnabled := trace }) =
        some (.heapRef 0, endSt)) := by
  constructor
  · cases trace <;> jvm_prove
  · cases trace <;> jvm_prove

theorem m3ui_step_fromToken (pc : Nat) (s : M3csColorScheme48) (tok : UInt32)
    (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A"
        "(Landroidx/compose/material3/ColorScheme;I)J")
      ⟨pc, .i32 tok :: .heapRef 0 :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 (m3csFromToken48 s tok) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeStaticGeneric
  change (match m3uiReadScheme48? jh (.heapRef 0) with
    | some s' => match m3uiExecFromToken s' tok with
      | some c => Sum.inl (some (⟨pc + 1, .i64 c :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hread]; dsimp only; rw [m3ui_execFromToken_eq]

theorem m3ui_step_contentColorFor (pc : Nat) (s : M3csColorScheme48) (bg : UInt64)
    (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ"
        "(Landroidx/compose/material3/ColorScheme;J)J")
      ⟨pc, .i64 bg :: .heapRef 0 :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 (m3csContentColorFor48 s bg) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeStaticGeneric
  change (match m3uiReadScheme48? jh (.heapRef 0) with
    | some s' => match m3uiExecContentColorFor s' bg with
      | some c => Sum.inl (some (⟨pc + 1, .i64 c :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hread]; dsimp only; rw [m3ui_execContentColorFor_eq]

theorem m3ui_step_contentColorFor1 {hooks : JvmHooks M3uiExt M3uiHeap}
    (hStat : ∀ st ch bg rest,
      st.stack = .i32 ch :: .ext .composer :: .i64 bg :: rest →
      hooks.stepInvokeStatic st "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" =
        m3uiBaseHooks.stepInvokeStatic st "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J")
    (pc : Nat) (s : M3csColorScheme48) (bg : UInt64) (ch : UInt32)
    (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    let ccf := m3csContentColorFor48 s bg
    let res := if ccf == m3csColorUnspecified then hp.localContentColor else ccf
    stepInstr hooks (.invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U"
        "(JLandroidx/compose/runtime/Composer;I)J")
      ⟨pc, .i32 ch :: .ext .composer :: .i64 bg :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 res :: stkRest, locs, jh, hp⟩) := by
  intro ccf res
  unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
  dsimp only
  rw [hStat _ ch bg stkRest rfl]
  have hst : m3uiBaseHooks.stepInvokeStatic ⟨pc, .i32 ch :: .ext .composer :: .i64 bg :: stkRest, locs, jh, hp⟩
      "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" =
      .inl (some ⟨pc + 1, .i64 res :: stkRest, locs, jh, hp⟩) := by
    change (match m3uiReadScheme48? jh (.heapRef hp.themeSchemeAddr) with
      | some s' => match m3uiExecContentColorFor1 s' bg hp.localContentColor hp.traceEnabled ch with
        | some c => Sum.inl (some (⟨pc + 1, .i64 c :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none
      | none => Sum.inr none) = _
    rw [haddr, hread]; dsimp only; rw [m3ui_execContentColorFor1_eq]
  rw [hst]; rfl

theorem m3ui_step_getColorScheme {hooks : JvmHooks M3uiExt M3uiHeap}
    (hVirt : ∀ st ch rest,
      st.stack = .i32 ch :: .ext .composer :: .ext .materialTheme :: rest →
      hooks.stepInvokeVirtual st "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" =
        m3uiBaseHooks.stepInvokeVirtual st "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;")
    (pc : Nat) (ch : UInt32) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks (.invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme"
        "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, .i32 ch :: .ext .composer :: .ext .materialTheme :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef hp.themeSchemeAddr :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeVirtualGeneric
  dsimp only
  rw [hVirt _ ch stkRest rfl]
  have hst : m3uiBaseHooks.stepInvokeVirtual ⟨pc, .i32 ch :: .ext .composer :: .ext .materialTheme :: stkRest, locs, jh, hp⟩
      "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" =
      .inl (some ⟨pc + 1, .heapRef hp.themeSchemeAddr :: stkRest, locs, jh, hp⟩) := by
    change (match m3uiExecMaterialThemeGetColorScheme hp.traceEnabled hp.themeSchemeAddr ch with
      | some addr => Sum.inl (some (⟨pc + 1, .heapRef addr :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [m3ui_execMaterialThemeGetColorScheme_eq]
  rw [hst]; rfl

theorem m3ui_execApplyTonalElevation_eq (s : M3csColorScheme48) (bg : UInt64)
    (elev : Float32) (hp : M3uiHeap) (ch : UInt32) :
    m3uiExecApplyTonalElevation s bg elev hp ch =
      some (if bg == s.surface && hp.tonalElevationEnabled then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s elev else bg) := by
  unfold m3uiExecApplyTonalElevation
  have hfast : runJvm m3csHooks 100 ColorSchemeKt_applyTonalElevation_prog
      (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)]
        (m3csSchemeHeap s) (m3uiToM3csHeap hp)) =
      some (.i64 (if bg == s.surface && hp.tonalElevationEnabled then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s elev else bg)) := by
    have hElevFast : runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
        (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) (m3uiToM3csHeap hp) (m3csSchemeHeap s)) =
        some (.i64 (m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s elev)) := by
      have hpre (k : Nat) :
          runJvmFast m3csBaseHooks (k + 9) ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
            (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) (m3uiToM3csHeap hp) (m3csSchemeHeap s)) =
          runJvmFast m3csBaseHooks k ColorSchemeKt_surfaceColorAtElevation_prog 9 (ColorSchemeKt_surfaceColorAtElevation_prog.drop 9)
            ⟨9, [.i32 (if elev == i32ToFloat32 0 then 1 else 0)],
             setLocal (setLocal (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) (m3uiToM3csHeap hp) (m3csSchemeHeap s)).locals 2 (.i32 0)) 3 (.i32 0),
             m3csSchemeHeap s, m3uiToM3csHeap hp⟩ := by jvm_rfl
      rw [show (50 : Nat) = 41 + 9 from rfl, hpre 41]
      unfold m3csSurfaceColorAtElevation
      cases heq : (elev == i32ToFloat32 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]; jvm_rfl
      · simp only [↓reduceIte]; jvm_rfl
    apply m3cs_runJvm_of_fast rfl rfl rfl rfl
    let csHp := m3uiToM3csHeap hp
    let st0 := m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp
    let locs1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      7 (.ext (.compositionLocal "LocalTonalElevationEnabled"))) 8 (.ext .composer))
      9 (.i32 6)) 10 (.i32 0)) 11 (.boxedBool hp.tonalElevationEnabled)) 6 (.i32 (if hp.tonalElevationEnabled then 1 else 0))
    cases htr : hp.traceEnabled <;> cases hton : hp.tonalElevationEnabled <;> cases hEq : (bg == s.surface)
    all_goals
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 68]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      simp only [csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 68]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      simp only [locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 68]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      simp only [csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 68]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      have h2 (k : Nat) : runJvmFast m3csHooks (k + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38)
          ⟨38, [.i32 1], locs1, m3csSchemeHeap s, csHp⟩ =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 43 (ColorSchemeKt_applyTonalElevation_prog.drop 43)
            ⟨43, [.f32 elev, .heapRef 0], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show (67 : Nat) = 62 + 5 from rfl]
      change runJvmFast m3csHooks (62 + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38) _ = _
      rw [h2 62]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨44, [.i64 (m3csSurfaceColorAtElevation csHp s elev)], locs1, m3csSchemeHeap s, csHp⟩)
        rfl (by intro h; cases h) (by
          unfold stepInstr stepInvokeStaticGeneric
          change (match runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
              (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) csHp (m3csSchemeHeap s)) with
            | some v => Sum.inl (some (⟨44, [v], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
          rw [hElevFast]) rfl]
      simp only [csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 63]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      simp only [csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 63]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      simp only [locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 63]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      simp only [csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
    · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog st0 =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
            ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [st0, locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 ch)] (m3csSchemeHeap s) csHp = st0 from rfl, h1 63]
      dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, csHp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match m3csExecColorEquals bg s.surface with | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
      have h2 (k : Nat) : runJvmFast m3csHooks (k + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38)
          ⟨38, [.i32 1], locs1, m3csSchemeHeap s, csHp⟩ =
          runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 43 (ColorSchemeKt_applyTonalElevation_prog.drop 43)
            ⟨43, [.f32 elev, .heapRef 0], locs1, m3csSchemeHeap s, csHp⟩ := by
        simp only [locs1, csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
      rw [show (62 : Nat) = 57 + 5 from rfl]
      change runJvmFast m3csHooks (57 + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38) _ = _
      rw [h2 57]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
      rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨44, [.i64 (m3csSurfaceColorAtElevation csHp s elev)], locs1, m3csSchemeHeap s, csHp⟩)
        rfl (by intro h; cases h) (by
          unfold stepInstr stepInvokeStaticGeneric
          change (match runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
              (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) csHp (m3csSchemeHeap s)) with
            | some v => Sum.inl (some (⟨44, [v], locs1, m3csSchemeHeap s, csHp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
          rw [hElevFast]) rfl]
      simp only [csHp, m3uiToM3csHeap, htr, hton]; jvm_rfl
  dsimp only
  rw [hfast]

theorem m3ui_step_applyTonalElevation (pc : Nat) (s : M3csColorScheme48) (bg : UInt64)
    (elev : Float32) (ch : UInt32) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    let res := if bg == s.surface && hp.tonalElevationEnabled then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s elev else bg
    stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/material3/ColorSchemeKt" "applyTonalElevation-RFCenO8"
        "(Landroidx/compose/material3/ColorScheme;JFLandroidx/compose/runtime/Composer;I)J")
      ⟨pc, .i32 ch :: .ext .composer :: .f32 elev :: .i64 bg :: .heapRef 0 :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 res :: stkRest, locs, jh, hp⟩) := by
  intro res
  unfold stepInstr stepInvokeStaticGeneric
  change (match m3uiReadScheme48? jh (.heapRef 0) with
    | some s' => match m3uiExecApplyTonalElevation s' bg elev hp ch with
      | some c => Sum.inl (some (⟨pc + 1, .i64 c :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hread]; dsimp only; rw [m3ui_execApplyTonalElevation_eq]

theorem m3ui_step_getValue (pc : Nat) (s : M3csColorScheme48) (tok ch : UInt32)
    (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0) (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/material3/ColorSchemeKt" "getValue"
        "(ILandroidx/compose/runtime/Composer;I)J")
      ⟨pc, .i32 ch :: .ext .composer :: .i32 tok :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 (m3csFromToken48 s tok) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeStaticGeneric
  change (match m3uiReadScheme48? jh (.heapRef hp.themeSchemeAddr) with
    | some s' => match m3uiExecGetValue s' tok hp.traceEnabled ch with
      | some c => Sum.inl (some (⟨pc + 1, .i64 c :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [haddr, hread]; dsimp only; rw [m3ui_execGetValue_eq]

theorem m3ui_step_surfaceColorAtElevation (pc : Nat) (s : M3csColorScheme48) (elev : Float32)
    (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/material3/ColorSchemeKt" "surfaceColorAtElevation-3ABfNKs"
        "(Landroidx/compose/material3/ColorScheme;F)J")
      ⟨pc, .f32 elev :: .heapRef 0 :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 (m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s elev) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeStaticGeneric
  change (match m3uiReadScheme48? jh (.heapRef 0) with
    | some s' => match m3uiExecSurfaceColorAtElevation s' elev hp with
      | some c => Sum.inl (some (⟨pc + 1, .i64 c :: stkRest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none
    | none => Sum.inr none) = _
  rw [hread]; dsimp only; rw [m3ui_execSurfaceColorAtElevation_eq]

theorem m3ui_step_isTrace {hooks : JvmHooks M3uiExt M3uiHeap}
    (hStat : ∀ st, hooks.stepInvokeStatic st "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" =
      m3uiBaseHooks.stepInvokeStatic st "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z")
    (pc : Nat) (stk : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks (.invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z")
      ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if hp.traceEnabled then 1 else 0) :: stk, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
  dsimp only; rw [hStat]; rfl

theorem m3ui_step_shouldExecute {hooks : JvmHooks M3uiExt M3uiHeap}
    (hInt : ∀ st a b rest,
      st.stack = .i32 a :: .i32 b :: .ext .composer :: rest →
      hooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "shouldExecute" "(ZI)Z" =
        m3uiBaseHooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "shouldExecute" "(ZI)Z")
    (pc : Nat) (a b : UInt32) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks (.invokeinterface "androidx/compose/runtime/Composer" "shouldExecute" "(ZI)Z")
      ⟨pc, .i32 a :: .i32 b :: .ext .composer :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if hp.shouldExecute then 1 else 0) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeInterfaceGeneric
  dsimp only; rw [hInt _ a b stkRest rfl]; rfl

theorem m3ui_step_endRestartGroup {hooks : JvmHooks M3uiExt M3uiHeap}
    (hInt : ∀ st rest,
      st.stack = .ext .composer :: rest →
      hooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" =
        m3uiBaseHooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;")
    (pc : Nat) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks (.invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;")
      ⟨pc, .ext .composer :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, (if hp.hasEndRestartScope then .ext .scopeUpdateScope else .null) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeInterfaceGeneric
  dsimp only; rw [hInt _ stkRest rfl]; rfl

theorem m3ui_step_getDefaultsInvalid {hooks : JvmHooks M3uiExt M3uiHeap}
    (hInt : ∀ st rest,
      st.stack = .ext .composer :: rest →
      hooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "getDefaultsInvalid" "()Z" =
        m3uiBaseHooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "getDefaultsInvalid" "()Z")
    (pc : Nat) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks (.invokeinterface "androidx/compose/runtime/Composer" "getDefaultsInvalid" "()Z")
      ⟨pc, .ext .composer :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if hp.defaultsInvalid then 1 else 0) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeInterfaceGeneric
  dsimp only; rw [hInt _ stkRest rfl]; rfl

theorem m3ui_step_getInserting {hooks : JvmHooks M3uiExt M3uiHeap}
    (hInt : ∀ st rest,
      st.stack = .ext .composer :: rest →
      hooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "getInserting" "()Z" =
        m3uiBaseHooks.stepInvokeInterface st "androidx/compose/runtime/Composer" "getInserting" "()Z")
    (pc : Nat) (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks (.invokeinterface "androidx/compose/runtime/Composer" "getInserting" "()Z")
      ⟨pc, .ext .composer :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if hp.inserting then 1 else 0) :: stkRest, locs, jh, hp⟩) := by
  unfold stepInstr stepInvokeInterfaceGeneric
  dsimp only; rw [hInt _ stkRest rfl]; rfl

/-- Cache-miss & cache-hit proofs for `CardDefaults.getDefaultCardColors` (real lifted `fromToken` + `contentColorFor` + `CardColors.<init>`). -/
theorem m3ui_getDefaultCardColors_miss_fast (s : M3csColorScheme48) (hp : M3uiHeap) :
    let expected := m3uiExpectedDefaultCardColors hp s
    ∃ endSt,
      runJvmResFast m3uiBaseHooks 120
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 0
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .ext .cardDefaults), (1, .heapRef 0)] (.i32 0) hp (m3uiSchemeHeap s)) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1)),
                         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩ ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultCardColorsCached" = some (.heapRef 1) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro expected
  let jh0 := m3uiSchemeHeap s
  let jh1 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s), .instance "androidx/compose/material3/CardColors" []], []⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .heapRef 0)] (.i32 0) hp jh0
  let l1 := setLocal (setLocal st0.locals 2 (.ext .filledCardTokens)) 3 (.i32 0)
  let cCont := m3csFromToken48 s 30
  let cOn := m3csContentColorFor48 s cCont
  let cDisBase := m3csFromToken48 s 26
  let cDisCont := hp.compositeOverFn (hp.colorCopyAlphaFn cDisBase (Float32.ofBits 1052938076)) cCont
  let cDisOn := hp.colorCopyAlphaFn cOn (Float32.ofBits 1052938076)
  have h1 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 14)
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 0
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog st0 =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 14
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 14)
      ⟨14, [.i32 30, .heapRef 0, .heapRef 1, .heapRef 1], l1, jh1, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal l1 2 (.ext .filledCardTokens)) 3 (.i32 0)
  have h2 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 15
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 15)
      ⟨15, [.i64 cCont, .heapRef 1, .heapRef 1], l1, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 23
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 23)
      ⟨23, [.i32 30, .heapRef 0, .heapRef 0, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩ := by jvm_rfl
  let l3 := setLocal (setLocal l2 2 (.ext .filledCardTokens)) 3 (.i32 0)
  have h3 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 7)
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 25
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 25)
      ⟨25, [.i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 32
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 32)
      ⟨32, [.i32 26, .heapRef 0, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩ := by jvm_rfl
  let l4 := setLocal (setLocal l3 2 (.ext .filledCardTokens)) 3 (.i32 0)
  have h4 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 14)
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 33
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 33)
      ⟨33, [.i64 cDisBase, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 47
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 47)
      ⟨47, [.i32 30, .heapRef 0, .i64 (hp.colorCopyAlphaFn cDisBase (Float32.ofBits 1052938076)), .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ := by jvm_rfl
  let l5 := setLocal (setLocal l4 2 (.ext .filledCardTokens)) 3 (.i32 0)
  have h5 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 9)
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 48
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 48)
      ⟨48, [.i64 cCont, .i64 (hp.colorCopyAlphaFn cDisBase (Float32.ofBits 1052938076)), .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 57
      (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 57)
      ⟨57, [.i32 30, .heapRef 0, .heapRef 0, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ := by jvm_rfl
  have htail : ∃ endSt,
      runJvmResFast m3uiBaseHooks 61
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1)),
                         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩ ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultCardColorsCached" = some (.heapRef 1) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
    let jh2 : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
    let jh3 : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1)),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
    let l6 := setLocal (setLocal (setLocal l5 2 (.heapRef 1)) 3 (.heapRef 1)) 4 (.i32 0)
    have h6 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ =
        runJvmResFast m3uiBaseHooks k
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 67
        (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 67)
        ⟨67, [.null, .i64 cDisOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ := by jvm_rfl
    have h7 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 7)
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 68
        (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 68)
        ⟨68, [.heapRef 1], l5, jh2, hp⟩ =
        runJvmResFast m3uiBaseHooks k
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 75
        (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 75)
        ⟨75, [.heapRef 1, .heapRef 0], l6, jh2, hp⟩ := by jvm_rfl
    have hEnd : runJvmResFast m3uiBaseHooks 61
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ =
        some (.heapRef 1, ⟨77, [.heapRef 1], l6, jh3, hp⟩) := by
      rw [show (61 : Nat) = 53 + 8 from rfl, h6 53]
      rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 67 =
        .invokespecial "androidx/compose/material3/CardColors" "<init>" "(JJJJLkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 68 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨68, [.heapRef 1], l5, jh2, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeSpecialGeneric
        change (match m3uiExecCardColorsInit 1 expected jh1 with | some jh' => Sum.inl (some (⟨68, [.heapRef 1], l5, jh', hp⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
        have hi : m3uiExecCardColorsInit 1 expected jh1 = some jh2 := rfl
        rw [hi]) rfl]
      rw [show (52 : Nat) = 45 + 7 from rfl, h7 45]
      rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 75 =
        .invokevirtual "androidx/compose/material3/ColorScheme" "setDefaultCardColorsCached$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/CardColors;)V" ::
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 76 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨76, [], l6, jh3, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match runJvmResFast m3uiPrim0Hooks 10 ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
            ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog
            (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2) with
          | some (.unit, endSt) => Sum.inl (some (⟨76, [], l6, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | _ => Sum.inr none) = _
        have hs : runJvmResFast m3uiPrim0Hooks 10 ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
            ColorScheme_setDefaultCardColorsCached_org_jetbrains_compose_material3_material3_prog
            (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2) =
            some (.unit, ⟨3, [], (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2).locals, jh3, hp⟩) := by jvm_rfl
        rw [hs]) rfl]
      jvm_rfl
    exact ⟨_, hEnd, rfl, rfl, rfl, rfl⟩
  rcases htail with ⟨endSt, hEnd, hRC, hJH, hCache, hRS⟩
  refine ⟨endSt, ?_, hRC, hJH, hCache, hRS⟩
  change runJvmResFast m3uiBaseHooks 120 _ 0 _ st0 = _
  rw [h1 106]
  rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 14 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 15 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨15, [.i64 cCont, .heapRef 1, .heapRef 1], l1, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 14 s 30 _ l1 jh1 hp rfl) rfl]
  rw [show (105 : Nat) = 97 + 8 from rfl]
  rw [h2 97]
  rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 23 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ" "(Landroidx/compose/material3/ColorScheme;J)J" ::
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 25 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨24, [.i64 cCont, .heapRef 0, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 23 s 30 _ l2 jh1 hp rfl) rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨25, [.i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_contentColorFor 24 s cCont _ l2 jh1 hp rfl) rfl]
  rw [show (95 : Nat) = 88 + 7 from rfl]
  rw [h3 88]
  rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 32 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 33 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨33, [.i64 cDisBase, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 32 s 26 _ l3 jh1 hp rfl) rfl]
  rw [show (87 : Nat) = 73 + 14 from rfl]
  rw [h4 73]
  rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 47 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 48 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨48, [.i64 cCont, .i64 (hp.colorCopyAlphaFn cDisBase (Float32.ofBits 1052938076)), .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 47 s 30 _ l4 jh1 hp rfl) rfl]
  rw [show (72 : Nat) = 63 + 9 from rfl]
  rw [h5 63]
  rw [show CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 57 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ" "(Landroidx/compose/material3/ColorScheme;J)J" ::
    CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog.drop 59 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨58, [.i64 cCont, .heapRef 0, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 57 s 30 _ l5 jh1 hp rfl) rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_contentColorFor 58 s cCont _ l5 jh1 hp rfl) rfl]
  exact hEnd

theorem m3ui_cardDefaults_getDefaultCardColors_equiv (s : M3csColorScheme48) (hp : M3uiHeap) :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 120
        CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .heapRef 0)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultCardColors hp s) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultCardColorsCached" = some (.heapRef 1)) ∧
    runJvm m3uiBaseHooks 15
      CardDefaults_getDefaultCardColors_org_jetbrains_compose_material3_material3_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .heapRef 0)] (m3uiSchemeHeap s (.heapRef 9)) hp) =
      some (.heapRef 9) := by
  constructor
  · rcases m3ui_getDefaultCardColors_miss_fast s hp with ⟨endSt, hrun, hRC, _, hCache, _⟩
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hrun, hRC, hCache⟩
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_getDefaultElevatedCardColors_miss_fast (s : M3csColorScheme48) (hp : M3uiHeap) :
    let expected := m3uiExpectedDefaultElevatedCardColors hp s
    ∃ endSt,
      runJvmResFast m3uiBaseHooks 120
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 0
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .ext .cardDefaults), (1, .heapRef 0)] (.i32 0) hp (m3uiSchemeHeap s)) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1)),
                         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩ ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedCardColorsCached" = some (.heapRef 1) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro expected
  let jh0 := m3uiSchemeHeap s
  let jh1 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s), .instance "androidx/compose/material3/CardColors" []], []⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .heapRef 0)] (.i32 0) hp jh0
  let l1 := setLocal (setLocal st0.locals 2 (.ext .elevatedCardTokens)) 3 (.i32 0)
  let cCont := m3csFromToken48 s 31
  let cOn := m3csContentColorFor48 s cCont
  let cSurf := m3csFromToken48 s 25
  let cDisCont := hp.compositeOverFn (hp.colorCopyAlphaFn cSurf (Float32.ofBits 1052938076)) cSurf
  have h1 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 14)
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 0
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog st0 =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 14
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 14)
      ⟨14, [.i32 31, .heapRef 0, .heapRef 1, .heapRef 1], l1, jh1, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal l1 2 (.ext .elevatedCardTokens)) 3 (.i32 0)
  have h2 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 15
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 15)
      ⟨15, [.i64 cCont, .heapRef 1, .heapRef 1], l1, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 23
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 23)
      ⟨23, [.i32 31, .heapRef 0, .heapRef 0, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩ := by jvm_rfl
  let l3 := setLocal (setLocal l2 2 (.ext .elevatedCardTokens)) 3 (.i32 0)
  have h3 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 7)
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 25
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 25)
      ⟨25, [.i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 32
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 32)
      ⟨32, [.i32 25, .heapRef 0, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩ := by jvm_rfl
  let l4 := setLocal (setLocal l3 2 (.ext .elevatedCardTokens)) 3 (.i32 0)
  have h4 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 14)
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 33
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 33)
      ⟨33, [.i64 cSurf, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 47
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 47)
      ⟨47, [.i32 25, .heapRef 0, .i64 (hp.colorCopyAlphaFn cSurf (Float32.ofBits 1052938076)), .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ := by jvm_rfl
  let l5 := setLocal (setLocal l4 2 (.ext .elevatedCardTokens)) 3 (.i32 0)
  have h5 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 9)
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 48
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 48)
      ⟨48, [.i64 cSurf, .i64 (hp.colorCopyAlphaFn cSurf (Float32.ofBits 1052938076)), .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 57
      (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 57)
      ⟨57, [.i32 31, .heapRef 0, .heapRef 0, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ := by jvm_rfl
  have htail : ∃ endSt,
      runJvmResFast m3uiBaseHooks 61
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1)),
                         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩ ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedCardColorsCached" = some (.heapRef 1) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
    let jh2 : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
    let jh3 : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1)),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
    let l6 := setLocal (setLocal (setLocal l5 2 (.heapRef 1)) 3 (.heapRef 1)) 4 (.i32 0)
    have h6 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ =
        runJvmResFast m3uiBaseHooks k
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 67
        (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 67)
        ⟨67, [.null, .i64 (hp.colorCopyAlphaFn cOn (Float32.ofBits 1052938076)), .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ := by jvm_rfl
    have h7 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 7)
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 68
        (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 68)
        ⟨68, [.heapRef 1], l5, jh2, hp⟩ =
        runJvmResFast m3uiBaseHooks k
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 75
        (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 75)
        ⟨75, [.heapRef 1, .heapRef 0], l6, jh2, hp⟩ := by jvm_rfl
    have hEnd : runJvmResFast m3uiBaseHooks 61
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩ =
        some (.heapRef 1, ⟨77, [.heapRef 1], l6, jh3, hp⟩) := by
      rw [show (61 : Nat) = 53 + 8 from rfl, h6 53]
      rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 67 =
        .invokespecial "androidx/compose/material3/CardColors" "<init>" "(JJJJLkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 68 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨68, [.heapRef 1], l5, jh2, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeSpecialGeneric
        change (match m3uiExecCardColorsInit 1 expected jh1 with | some jh' => Sum.inl (some (⟨68, [.heapRef 1], l5, jh', hp⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
        have hi : m3uiExecCardColorsInit 1 expected jh1 = some jh2 := rfl
        rw [hi]) rfl]
      rw [show (52 : Nat) = 45 + 7 from rfl, h7 45]
      rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 75 =
        .invokevirtual "androidx/compose/material3/ColorScheme" "setDefaultElevatedCardColorsCached$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/CardColors;)V" ::
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 76 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨76, [], l6, jh3, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match runJvmResFast m3uiPrim0Hooks 10 ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
            ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog
            (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2) with
          | some (.unit, endSt) => Sum.inl (some (⟨76, [], l6, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | _ => Sum.inr none) = _
        have hs : runJvmResFast m3uiPrim0Hooks 10 ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
            ColorScheme_setDefaultElevatedCardColorsCached_org_jetbrains_compose_material3_material3_prog
            (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2) =
            some (.unit, ⟨3, [], (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2).locals, jh3, hp⟩) := by jvm_rfl
        rw [hs]) rfl]
      jvm_rfl
    exact ⟨_, hEnd, rfl, rfl, rfl, rfl⟩
  rcases htail with ⟨endSt, hEnd, hRC, hJH, hCache, hRS⟩
  refine ⟨endSt, ?_, hRC, hJH, hCache, hRS⟩
  change runJvmResFast m3uiBaseHooks 120 _ 0 _ st0 = _
  rw [h1 106]
  rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 14 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 15 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨15, [.i64 cCont, .heapRef 1, .heapRef 1], l1, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 14 s 31 _ l1 jh1 hp rfl) rfl]
  rw [show (105 : Nat) = 97 + 8 from rfl]
  rw [h2 97]
  rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 23 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ" "(Landroidx/compose/material3/ColorScheme;J)J" ::
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 25 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨24, [.i64 cCont, .heapRef 0, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 23 s 31 _ l2 jh1 hp rfl) rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨25, [.i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_contentColorFor 24 s cCont _ l2 jh1 hp rfl) rfl]
  rw [show (95 : Nat) = 88 + 7 from rfl]
  rw [h3 88]
  rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 32 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 33 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨33, [.i64 cSurf, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 32 s 25 _ l3 jh1 hp rfl) rfl]
  rw [show (87 : Nat) = 73 + 14 from rfl]
  rw [h4 73]
  rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 47 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 48 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨48, [.i64 cSurf, .i64 (hp.colorCopyAlphaFn cSurf (Float32.ofBits 1052938076)), .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 47 s 25 _ l4 jh1 hp rfl) rfl]
  rw [show (72 : Nat) = 63 + 9 from rfl]
  rw [h5 63]
  rw [show CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 57 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ" "(Landroidx/compose/material3/ColorScheme;J)J" ::
    CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog.drop 59 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨58, [.i64 cCont, .heapRef 0, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 57 s 31 _ l5 jh1 hp rfl) rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨59, [.i64 cOn, .i64 cDisCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l5, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_contentColorFor 58 s cCont _ l5 jh1 hp rfl) rfl]
  exact hEnd

theorem m3ui_cardDefaults_getDefaultElevatedCardColors_equiv (s : M3csColorScheme48) (hp : M3uiHeap) :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 120
        CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .heapRef 0)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultElevatedCardColors hp s) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultElevatedCardColorsCached" = some (.heapRef 1)) ∧
    runJvm m3uiBaseHooks 15
      CardDefaults_getDefaultElevatedCardColors_org_jetbrains_compose_material3_material3_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .heapRef 0)] (m3uiSchemeHeap s .null (.heapRef 9)) hp) =
      some (.heapRef 9) := by
  constructor
  · rcases m3ui_getDefaultElevatedCardColors_miss_fast s hp with ⟨endSt, hrun, hRC, _, hCache, _⟩
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hrun, hRC, hCache⟩
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_getDefaultOutlinedCardColors_miss_fast (s : M3csColorScheme48) (hp : M3uiHeap) :
    let expected := m3uiExpectedDefaultOutlinedCardColors hp s
    ∃ endSt,
      runJvmResFast m3uiBaseHooks 100
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 0
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .ext .cardDefaults), (1, .heapRef 0)] (.i32 0) hp (m3uiSchemeHeap s)) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1)),
                         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩ ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedCardColorsCached" = some (.heapRef 1) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  intro expected
  let jh0 := m3uiSchemeHeap s
  let jh1 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s), .instance "androidx/compose/material3/CardColors" []], []⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .heapRef 0)] (.i32 0) hp jh0
  let l1 := setLocal (setLocal st0.locals 2 (.ext .outlinedCardTokens)) 3 (.i32 0)
  let cCont := m3csFromToken48 s 25
  let cOn := m3csContentColorFor48 s cCont
  have h1 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 14)
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 0
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog st0 =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 14
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 14)
      ⟨14, [.i32 25, .heapRef 0, .heapRef 1, .heapRef 1], l1, jh1, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal l1 2 (.ext .outlinedCardTokens)) 3 (.i32 0)
  have h2 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 15
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 15)
      ⟨15, [.i64 cCont, .heapRef 1, .heapRef 1], l1, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 23
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 23)
      ⟨23, [.i32 25, .heapRef 0, .heapRef 0, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩ := by jvm_rfl
  let l3 := setLocal (setLocal l2 2 (.ext .outlinedCardTokens)) 3 (.i32 0)
  have h3 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 7)
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 25
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 25)
      ⟨25, [.i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 32
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 32)
      ⟨32, [.i32 25, .heapRef 0, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩ := by jvm_rfl
  let l4 := setLocal (setLocal l3 2 (.ext .outlinedCardTokens)) 3 (.i32 0)
  have h4 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 33
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 33)
      ⟨33, [.i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩ =
      runJvmResFast m3uiBaseHooks k
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 41
      (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 41)
      ⟨41, [.i32 25, .heapRef 0, .heapRef 0, .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ := by jvm_rfl
  have htail : ∃ endSt,
      runJvmResFast m3uiBaseHooks 57
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 43
        (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 43)
        ⟨43, [.i64 cOn, .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some expected ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1)),
                         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩ ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedCardColorsCached" = some (.heapRef 1) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
    let jh2 : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
    let jh3 : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1)),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
    let l6 := setLocal (setLocal (setLocal l4 2 (.heapRef 1)) 3 (.heapRef 1)) 4 (.i32 0)
    have h6 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 8)
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 43
        (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 43)
        ⟨43, [.i64 cOn, .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ =
        runJvmResFast m3uiBaseHooks k
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 51
        (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 51)
        ⟨51, [.null, .i64 (hp.colorCopyAlphaFn cOn (Float32.ofBits 1052938076)), .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ := by jvm_rfl
    have h7 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 7)
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 52
        (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 52)
        ⟨52, [.heapRef 1], l4, jh2, hp⟩ =
        runJvmResFast m3uiBaseHooks k
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 59
        (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 59)
        ⟨59, [.heapRef 1, .heapRef 0], l6, jh2, hp⟩ := by jvm_rfl
    have hEnd : runJvmResFast m3uiBaseHooks 57
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog 43
        (CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 43)
        ⟨43, [.i64 cOn, .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩ =
        some (.heapRef 1, ⟨61, [.heapRef 1], l6, jh3, hp⟩) := by
      rw [show (57 : Nat) = 49 + 8 from rfl, h6 49]
      rw [show CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 51 =
        .invokespecial "androidx/compose/material3/CardColors" "<init>" "(JJJJLkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 52 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨52, [.heapRef 1], l4, jh2, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeSpecialGeneric
        change (match m3uiExecCardColorsInit 1 expected jh1 with | some jh' => Sum.inl (some (⟨52, [.heapRef 1], l4, jh', hp⟩ : JvmState M3uiExt M3uiHeap)) | none => Sum.inr none) = _
        have hi : m3uiExecCardColorsInit 1 expected jh1 = some jh2 := rfl
        rw [hi]) rfl]
      rw [show (48 : Nat) = 41 + 7 from rfl, h7 41]
      rw [show CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 59 =
        .invokevirtual "androidx/compose/material3/ColorScheme" "setDefaultOutlinedCardColorsCached$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/CardColors;)V" ::
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 60 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨60, [], l6, jh3, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match runJvmResFast m3uiPrim0Hooks 10 ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
            ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog
            (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2) with
          | some (.unit, endSt) => Sum.inl (some (⟨60, [], l6, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | _ => Sum.inr none) = _
        have hs : runJvmResFast m3uiPrim0Hooks 10 ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog 0
            ColorScheme_setDefaultOutlinedCardColorsCached_org_jetbrains_compose_material3_material3_prog
            (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2) =
            some (.unit, ⟨3, [], (initJvmState [(0, .heapRef 0), (1, .heapRef 1)] (.i32 0) hp jh2).locals, jh3, hp⟩) := by jvm_rfl
        rw [hs]) rfl]
      jvm_rfl
    exact ⟨_, hEnd, rfl, rfl, rfl, rfl⟩
  rcases htail with ⟨endSt, hEnd, hRC, hJH, hCache, hRS⟩
  refine ⟨endSt, ?_, hRC, hJH, hCache, hRS⟩
  change runJvmResFast m3uiBaseHooks 100 _ 0 _ st0 = _
  rw [h1 86]
  rw [show CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 14 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 15 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨15, [.i64 cCont, .heapRef 1, .heapRef 1], l1, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 14 s 25 _ l1 jh1 hp rfl) rfl]
  rw [show (85 : Nat) = 77 + 8 from rfl]
  rw [h2 77]
  rw [show CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 23 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ" "(Landroidx/compose/material3/ColorScheme;J)J" ::
    CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 25 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨24, [.i64 cCont, .heapRef 0, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 23 s 25 _ l2 jh1 hp rfl) rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨25, [.i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l2, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_contentColorFor 24 s cCont _ l2 jh1 hp rfl) rfl]
  rw [show (75 : Nat) = 68 + 7 from rfl]
  rw [h3 68]
  rw [show CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 32 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 33 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨33, [.i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l3, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 32 s 25 _ l3 jh1 hp rfl) rfl]
  rw [show (67 : Nat) = 59 + 8 from rfl]
  rw [h4 59]
  rw [show CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 41 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "fromToken-_Htp75A" "(Landroidx/compose/material3/ColorScheme;I)J" ::
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-4WTKRHQ" "(Landroidx/compose/material3/ColorScheme;J)J" ::
    CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog.drop 43 from rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨42, [.i64 cCont, .heapRef 0, .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_fromToken 41 s 25 _ l4 jh1 hp rfl) rfl]
  rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨43, [.i64 cOn, .i64 cCont, .i64 cOn, .i64 cCont, .heapRef 1, .heapRef 1], l4, jh1, hp⟩) rfl (by intro h; cases h) (m3ui_step_contentColorFor 42 s cCont _ l4 jh1 hp rfl) rfl]
  exact hEnd

theorem m3ui_cardDefaults_getDefaultOutlinedCardColors_equiv (s : M3csColorScheme48) (hp : M3uiHeap) :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 100
        CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .heapRef 0)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultOutlinedCardColors hp s) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultOutlinedCardColorsCached" = some (.heapRef 1)) ∧
    runJvm m3uiBaseHooks 15
      CardDefaults_getDefaultOutlinedCardColors_org_jetbrains_compose_material3_material3_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .heapRef 0)] (m3uiSchemeHeap s .null .null (.heapRef 9)) hp) =
      some (.heapRef 9) := by
  constructor
  · rcases m3ui_getDefaultOutlinedCardColors_miss_fast s hp with ⟨endSt, hrun, hRC, _, hCache, _⟩
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hrun, hRC, hCache⟩
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3ui_cardColors_fast (s : M3csColorScheme48) (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (ch : UInt32) :
    ∃ endSt,
      runJvmResFast m3uiMidHooks 60 CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog
        (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultCardColors hp s) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  rcases m3ui_getDefaultCardColors_miss_fast s hp with ⟨endStD, hdef, hRC, _, _, hRS⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  cases htr : hp.traceEnabled
  · have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 10) CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog st0 =
        runJvmResFast m3uiMidHooks k CardDefaults_cardColors_prog 15 (CardDefaults_cardColors_prog.drop 15)
          ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by
      simp only [st0]; cases hp; dsimp only at htr; subst htr; jvm_rfl
    have hrun : runJvmResFast m3uiMidHooks 60 CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog st0 =
        some (.heapRef 1, ⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) := by
      rw [h1 50]
      rw [show CardDefaults_cardColors_prog.drop 15 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
        .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
        CardDefaults_cardColors_prog.drop 17 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
        have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
        rw [haddr] at hg; exact hg) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match m3uiExecGetDefaultCardColors 0 hp (m3uiSchemeHeap s) with
          | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecGetDefaultCardColors; rw [hdef]) rfl]
      clear hdef hRC hRS h1; cases hp; dsimp only at htr; subst htr; jvm_rfl
    exact ⟨_, hrun, hRC, hRS⟩
  · have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 15) CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog st0 =
        runJvmResFast m3uiMidHooks k CardDefaults_cardColors_prog 15 (CardDefaults_cardColors_prog.drop 15)
          ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by
      simp only [st0]; cases hp; dsimp only at htr; subst htr; jvm_rfl
    have hrun : runJvmResFast m3uiMidHooks 60 CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog st0 =
        some (.heapRef 1, ⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) := by
      rw [h1 45]
      rw [show CardDefaults_cardColors_prog.drop 15 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
        .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
        CardDefaults_cardColors_prog.drop 17 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
        have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
        rw [haddr] at hg; exact hg) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match m3uiExecGetDefaultCardColors 0 hp (m3uiSchemeHeap s) with
          | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecGetDefaultCardColors; rw [hdef]) rfl]
      clear hdef hRC hRS h1; cases hp; dsimp only at htr; subst htr; jvm_rfl
    exact ⟨_, hrun, hRC, hRS⟩

theorem m3ui_cardDefaults_cardColors_equiv (s : M3csColorScheme48) (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (ch : UInt32) :
    ∃ endSt,
      runJvmRes m3uiMidHooks 60 CardDefaults_cardColors_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultCardColors hp s) := by
  rcases m3ui_cardColors_fast s hp haddr ch with ⟨endSt, hrun, hRC, _⟩
  exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hrun, hRC⟩

theorem m3ui_elevatedCardColors_fast (s : M3csColorScheme48) (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (ch : UInt32) :
    ∃ endSt,
      runJvmResFast m3uiMidHooks 60 CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog
        (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultElevatedCardColors hp s) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  rcases m3ui_getDefaultElevatedCardColors_miss_fast s hp with ⟨endStD, hdef, hRC, _, _, hRS⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  cases htr : hp.traceEnabled
  · have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 10) CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog st0 =
        runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_prog 15 (CardDefaults_elevatedCardColors_prog.drop 15)
          ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by
      simp only [st0]; cases hp; dsimp only at htr; subst htr; jvm_rfl
    have hrun : runJvmResFast m3uiMidHooks 60 CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog st0 =
        some (.heapRef 1, ⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) := by
      rw [h1 50]
      rw [show CardDefaults_elevatedCardColors_prog.drop 15 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
        .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultElevatedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
        CardDefaults_elevatedCardColors_prog.drop 17 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
        have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
        rw [haddr] at hg; exact hg) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match m3uiExecGetDefaultElevatedCardColors 0 hp (m3uiSchemeHeap s) with
          | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecGetDefaultElevatedCardColors; rw [hdef]) rfl]
      clear hdef hRC hRS h1; cases hp; dsimp only at htr; subst htr; jvm_rfl
    exact ⟨_, hrun, hRC, hRS⟩
  · have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 15) CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog st0 =
        runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_prog 15 (CardDefaults_elevatedCardColors_prog.drop 15)
          ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by
      simp only [st0]; cases hp; dsimp only at htr; subst htr; jvm_rfl
    have hrun : runJvmResFast m3uiMidHooks 60 CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog st0 =
        some (.heapRef 1, ⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) := by
      rw [h1 45]
      rw [show CardDefaults_elevatedCardColors_prog.drop 15 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
        .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultElevatedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
        CardDefaults_elevatedCardColors_prog.drop 17 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
        have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
        rw [haddr] at hg; exact hg) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match m3uiExecGetDefaultElevatedCardColors 0 hp (m3uiSchemeHeap s) with
          | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecGetDefaultElevatedCardColors; rw [hdef]) rfl]
      clear hdef hRC hRS h1; cases hp; dsimp only at htr; subst htr; jvm_rfl
    exact ⟨_, hrun, hRC, hRS⟩

theorem m3ui_cardDefaults_elevatedCardColors_equiv (s : M3csColorScheme48) (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (ch : UInt32) :
    ∃ endSt,
      runJvmRes m3uiMidHooks 60 CardDefaults_elevatedCardColors_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultElevatedCardColors hp s) := by
  rcases m3ui_elevatedCardColors_fast s hp haddr ch with ⟨endSt, hrun, hRC, _⟩
  exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hrun, hRC⟩

theorem m3ui_outlinedCardColors_fast (s : M3csColorScheme48) (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (ch : UInt32) :
    ∃ endSt,
      runJvmResFast m3uiMidHooks 60 CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog
        (initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultOutlinedCardColors hp s) ∧
      m3uiReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  rcases m3ui_getDefaultOutlinedCardColors_miss_fast s hp with ⟨endStD, hdef, hRC, _, _, hRS⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  cases htr : hp.traceEnabled
  · have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 10) CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog st0 =
        runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_prog 15 (CardDefaults_outlinedCardColors_prog.drop 15)
          ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by
      simp only [st0]; cases hp; dsimp only at htr; subst htr; jvm_rfl
    have hrun : runJvmResFast m3uiMidHooks 60 CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog st0 =
        some (.heapRef 1, ⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) := by
      rw [h1 50]
      rw [show CardDefaults_outlinedCardColors_prog.drop 15 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
        .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultOutlinedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
        CardDefaults_outlinedCardColors_prog.drop 17 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
        have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
        rw [haddr] at hg; exact hg) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match m3uiExecGetDefaultOutlinedCardColors 0 hp (m3uiSchemeHeap s) with
          | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecGetDefaultOutlinedCardColors; rw [hdef]) rfl]
      clear hdef hRC hRS h1; cases hp; dsimp only at htr; subst htr; jvm_rfl
    exact ⟨_, hrun, hRC, hRS⟩
  · have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 15) CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog st0 =
        runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_prog 15 (CardDefaults_outlinedCardColors_prog.drop 15)
          ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by
      simp only [st0]; cases hp; dsimp only at htr; subst htr; jvm_rfl
    have hrun : runJvmResFast m3uiMidHooks 60 CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog st0 =
        some (.heapRef 1, ⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) := by
      rw [h1 45]
      rw [show CardDefaults_outlinedCardColors_prog.drop 15 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
        .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultOutlinedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
        CardDefaults_outlinedCardColors_prog.drop 17 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
        have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
        rw [haddr] at hg; exact hg) rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeVirtualGeneric
        change (match m3uiExecGetDefaultOutlinedCardColors 0 hp (m3uiSchemeHeap s) with
          | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
          | none => Sum.inr none) = _
        unfold m3uiExecGetDefaultOutlinedCardColors; rw [hdef]) rfl]
      clear hdef hRC hRS h1; cases hp; dsimp only at htr; subst htr; jvm_rfl
    exact ⟨_, hrun, hRC, hRS⟩

theorem m3ui_cardDefaults_outlinedCardColors_equiv (s : M3csColorScheme48) (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (ch : UInt32) :
    ∃ endSt,
      runJvmRes m3uiMidHooks 60 CardDefaults_outlinedCardColors_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 1, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 1) = some (m3uiExpectedDefaultOutlinedCardColors hp s) := by
  rcases m3ui_outlinedCardColors_fast s hp haddr ch with ⟨endSt, hrun, hRC, _⟩
  exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hrun, hRC⟩

theorem m3ui_step_indyn_createLink (st : JvmState M3uiExt M3uiHeap)
    (a : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt)) (hstk : st.stack = a :: rest) :
    stepInstr m3uiMidHooks (.invokedynamic "LambdaMetafactory" m3uiIndynCreateLinkArg m3uiIndynCreateLinkDesc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "createTextWithLinkStyles$lambda$0") :: rest }) := by
  unfold stepInstr
  dsimp only [m3uiMidHooks, m3uiBaseHooks]
  unfold m3uiStepInvokeDynamic
  have h1 : ("LambdaMetafactory" != "LambdaMetafactory") = false := rfl
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, hstk]
  rfl

theorem m3ui_step_indyn_vz10 (st : JvmState M3uiExt M3uiHeap)
    (absElev : Float32) (tonalEn : UInt32) (schAddr : Nat) (pCol : UInt64) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = .f32 absElev :: .i32 tonalEn :: .heapRef schAddr :: .ext (.colorProducer pCol) :: rest) :
    stepInstr m3uiMidHooks (.invokedynamic "LambdaMetafactory" m3uiIndynVz10Arg m3uiIndynVz10Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.drawBehindVz10 pCol schAddr (tonalEn != 0) absElev) :: rest }) := by
  unfold stepInstr
  dsimp only [m3uiMidHooks, m3uiBaseHooks]
  unfold m3uiStepInvokeDynamic
  have h1 : ("LambdaMetafactory" != "LambdaMetafactory") = false := rfl
  have hne : (m3uiIndynVz10Desc == m3uiIndynCreateLinkDesc) = false := rfl
  rw [h1, hne]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, beq_self_eq_true, Bool.and_self, hstk]
  rfl

theorem m3ui_step_indyn_surf010 (st : JvmState M3uiExt M3uiHeap) :
    stepInstr m3uiMidHooks (.invokedynamic "LambdaMetafactory" m3uiIndynSurf010Arg m3uiIndynSurf010Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Surface_T9BRK9s$lambda$0$1$0") :: st.stack }) := by
  unfold stepInstr
  dsimp only [m3uiMidHooks, m3uiBaseHooks]
  unfold m3uiStepInvokeDynamic
  have h1 : ("LambdaMetafactory" != "LambdaMetafactory") = false := rfl
  have hne1 : (m3uiIndynSurf010Desc == m3uiIndynCreateLinkDesc) = false := rfl
  have hne2 : (m3uiIndynSurf010Desc == m3uiIndynVz10Desc) = false := rfl
  rw [h1, hne1, hne2]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, beq_self_eq_true, Bool.and_self]
  rfl

theorem m3ui_step_indyn_vz00 (st : JvmState M3uiExt M3uiHeap)
    (a : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt)) (hstk : st.stack = a :: rest) :
    stepInstr m3uiMidHooks (.invokedynamic "LambdaMetafactory" m3uiIndynVz00Arg m3uiIndynVz00Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "Surface_vz2T9sI$lambda$0$0$0") :: rest }) := by
  unfold stepInstr
  dsimp only [m3uiMidHooks, m3uiBaseHooks]
  unfold m3uiStepInvokeDynamic
  have h1 : ("LambdaMetafactory" != "LambdaMetafactory") = false := rfl
  have hne1 : (m3uiIndynVz00Desc == m3uiIndynCreateLinkDesc) = false := rfl
  have hne2 : (m3uiIndynVz00Desc == m3uiIndynVz10Desc) = false := rfl
  have hne3 : (m3uiIndynVz00Desc == m3uiIndynSurf010Desc) = false := rfl
  rw [h1, hne1, hne2, hne3]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, beq_self_eq_true, Bool.and_self, hstk]
  rfl


