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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- All 5 `ResourceState<DarkThemeConfig>` cases handled by `shouldUseDarkTheme`. -/
inductive DarkThemeStateCase where
  | loading
  | failure
  | successFollowSystem
  | successDark
  | successLight
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of `shouldUseDarkTheme`. -/
def expectedShouldUseDarkTheme (st : DarkThemeStateCase) (systemDark : Bool) : Bool :=
  match st with
  | .loading | .failure | .successFollowSystem => systemDark
  | .successDark => true
  | .successLight => false

/-- Domain extension for `PlatformSlider_nonAndroidKt` and `ThemeKt`. -/
inductive SliderThemeUserExt where
  | valueRangeObj
  | sliderColorsObj
  | sliderStateObj
  | prefsProvider
  | composeLifePrefs
  | resLoading
  | resFailure
  | resSuccess (cfg : String)
  | darkCfg (cfg : String)
  | themeSingleton
  | colorSchemeTag (tag : String)
  | typographyObj
  | localAppliedKey
  | provided (b : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking slider value updates, theme local/system state, and recompositions. -/
structure SliderThemeUserHeap where
  sliderValueSet : Option UInt32 := none
  themeAlreadyApplied : Bool := false
  systemDark : Bool := false
  darkState : DarkThemeStateCase := .loading
  forwardedDark : Option Bool := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev SliderThemeExt := ComposeExt SliderThemeUserExt
abbrev SliderThemeHeap := ComposeHeap SliderThemeUserExt SliderThemeUserHeap
abbrev SliderThemeVal := Jvm.JvmVal SliderThemeExt

private def sliderLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt.PlatformSlider$lambda$1:(FLkotlin/jvm/functions/Function1;Lkotlin/ranges/ClosedFloatingPointRange;ILkotlin/jvm/functions/Function0;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/material3/SliderColors;Landroidx/compose/ui/Modifier;ZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def themeLocalLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.LocalAppliedComposeLifeTheme$lambda$0:()Z"

private def themeLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$0:(Lcom/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider;Lkotlin/jvm/functions/Function2;ILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def themeLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$1:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def themeLam2Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$2:(ZLkotlin/jvm/functions/Function2;ILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def sliderThemeUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/material3/SliderState", "<init>" => some 3
  | "androidx/compose/material3/SliderState", "setValue" => some 1
  | "androidx/compose/material3/SliderKt", "Slider" => some 12
  | "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt", "PlatformSlider" => some 12
  | "androidx/compose/runtime/Composer", "consume" => some 1
  | "androidx/compose/runtime/ProvidableCompositionLocal", "provides" => some 1
  | "androidx/compose/runtime/CompositionLocalKt", "compositionLocalOf$default" => some 4
  | "androidx/compose/runtime/CompositionLocalKt", "CompositionLocalProvider" => some 4
  | "androidx/compose/material3/Typography", "<init>" => some 17
  | "androidx/compose/material3/MaterialThemeKt", "MaterialTheme" => some 7
  | "androidx/compose/foundation/DarkThemeKt", "isSystemInDarkTheme" => some 2
  | "com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", "getComposeLifePreferences" => some 0
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "getDarkThemeConfigState" => some 1
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "getValue" => some 0
  | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "colorScheme" => some 3
  | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "shouldUseDarkTheme" => some 3
  | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "ComposeLifeTheme" => some 4
  | "java/lang/Boolean", "valueOf" => some 1
  | "java/lang/Boolean", "booleanValue" => some 0
  | "LambdaMetafactory", m =>
    if m == themeLocalLam0Sig then some 0
    else if m == themeLam1Sig then some 2
    else if m == themeLam0Sig || m == themeLam2Sig then some 3
    else if m == sliderLam1Sig then some 11
    else none
  | _, _ => none

/-- Compositional Compose JVM hooks for `PlatformSlider_nonAndroidKt` and `ThemeKt`. -/
def sliderThemeHooks (runProviderBody : String → List SliderThemeVal → List UiNode) :
    Jvm.JvmHooks SliderThemeExt SliderThemeHeap :=
  mkComposeHooks
    (userArity := sliderThemeUserArity)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .resFailure, "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" => true
      | .resSuccess _, "com/alexvanyo/composelife/resourcestate/ResourceState$Success" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .localAppliedKey, "androidx/compose/runtime/CompositionLocal" => some (.ext (.user u))
      | .sliderStateObj, "androidx/compose/material3/SliderState" => some (.ext (.user u))
      | .valueRangeObj, "kotlin/ranges/ClosedRange" => some (.ext (.user u))
      | .resLoading, "com/alexvanyo/composelife/resourcestate/ResourceState"
      | .resFailure, "com/alexvanyo/composelife/resourcestate/ResourceState"
      | .resSuccess _, "com/alexvanyo/composelife/resourcestate/ResourceState"
      | .resSuccess _, "com/alexvanyo/composelife/resourcestate/ResourceState$Success" => some (.ext (.user u))
      | .darkCfg _, "com/alexvanyo/composelife/preferences/DarkThemeConfig" => some (.ext (.user u))
      | _, _ => none)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "androidx/compose/material3/SliderState", "$stable" => some (.i32 0)
      | "androidx/compose/runtime/ProvidedValue", "$stable" => some (.i32 0)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "INSTANCE" => some (.ext (.user .themeSingleton))
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "LocalAppliedComposeLifeTheme" =>
        some (.ext (.user .localAppliedKey))
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", "INSTANCE" =>
        some (.ext (.user .resLoading))
      | "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem", "INSTANCE" =>
        some (.ext (.user (.darkCfg "FollowSystem")))
      | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark", "INSTANCE" =>
        some (.ext (.user (.darkCfg "Dark")))
      | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light", "INSTANCE" =>
        some (.ext (.user (.darkCfg "Light")))
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/Composer", "consume", [_, .ext (.user .localAppliedKey)] =>
        some (some (.boxedBool st.heap.user.themeAlreadyApplied), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", "getComposeLifePreferences", _ =>
        some (some (.ext (.user .composeLifePrefs)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/material3/SliderState", "setValue", [_, .f32 v] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with sliderValueSet := some v.toBits } })
      | "androidx/compose/runtime/ProvidableCompositionLocal", "provides", [_, .boxedBool b] =>
        some (some (.ext (.user (.provided b))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "getValue", [.ext (.user (.resSuccess cfg))] =>
        some (some (.ext (.user (.darkCfg cfg))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "colorScheme", [_, darkVal, _, _] =>
        let tag := if extractBool darkVal then "dark" else "light"
        some (some (.ext (.user (.colorSchemeTag tag))), st.jvmHeap, st.heap)
      | "java/lang/Boolean", "booleanValue", [.boxedBool b] =>
        some (some (.i32 (if b then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "androidx/compose/material3/SliderState", "<init>" =>
        some (some (.ext (.user .sliderStateObj)), st.jvmHeap, st.heap)
      | "androidx/compose/material3/Typography", "<init>" =>
        some (some (.ext (.user .typographyObj)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/material3/SliderKt", "Slider",
          [_, onValChange, modVal, enVal, onFinished, _, _, _, _, _, _, _] =>
        let props :=
          [ ("onValueChange", (extractStr? onValChange).getD ""),
            ("enabled", if extractBool enVal then "true" else "false"),
            ("hasOnFinished", match onFinished with | .null => "false" | _ => "true") ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "Slider" props (extractMods modVal) []))
      | "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt", "PlatformSlider", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "java/lang/Boolean", "valueOf", [b] =>
        some (some (.boxedBool (extractBool b)), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/CompositionLocalKt", "compositionLocalOf$default", _ =>
        some (some (.ext (.user .localAppliedKey)), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/CompositionLocalKt", "CompositionLocalProvider",
          [.ext (.user (.provided b)), .ext (.composableLambda _ t capId), _, _] =>
        let caps := match getLambda? st.heap capId with | some (_, cs) => cs | none => []
        let children := runProviderBody t caps
        some (none, st.jvmHeap,
          emitNode st.heap (.custom "CompositionLocalProvider" [("applied", if b then "true" else "false")] [] children))
      | "androidx/compose/material3/MaterialThemeKt", "MaterialTheme",
          [.ext (.user (.colorSchemeTag tag)), _, _, contentVal, _, _, _] =>
        match contentVal with
        | .ext (.lambda target _) | .ext (.composableLambda _ target _) =>
          let children := if target == "userContent" then [.text "content" []] else []
          some (none, st.jvmHeap, emitNode st.heap (.custom "MaterialTheme" [("colorScheme", tag)] [] children))
        | _ => none
      | "androidx/compose/foundation/DarkThemeKt", "isSystemInDarkTheme", _ =>
        some (some (.i32 (if st.heap.user.systemDark then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "getDarkThemeConfigState", _ =>
        let v : SliderThemeVal :=
          match st.heap.user.darkState with
          | .loading => .ext (.user .resLoading)
          | .failure => .ext (.user .resFailure)
          | .successFollowSystem => .ext (.user (.resSuccess "FollowSystem"))
          | .successDark => .ext (.user (.resSuccess "Dark"))
          | .successLight => .ext (.user (.resSuccess "Light"))
        some (some v, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "shouldUseDarkTheme", _ =>
        let d := expectedShouldUseDarkTheme st.heap.user.darkState st.heap.user.systemDark
        some (some (.i32 (if d then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "ComposeLifeTheme", [.i32 d, _, _, _] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with
            forwardedDark := some (d != 0)
            recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "ComposeLifeTheme", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)
    (invokeComposableLambda := fun target _ _ jh hp =>
      if target == "userContent" then
        some (jh, emitNode hp (.text "content" []))
      else some (jh, hp))

/-- Base hooks for leaf methods and `PlatformSlider`. -/
def sliderThemeBaseHooks : Jvm.JvmHooks SliderThemeExt SliderThemeHeap :=
  sliderThemeHooks (fun _ _ => [])

/-- Real lifted execution of `ComposeLifeTheme`'s `CompositionLocalProvider` content lambda (`lambda$1`). -/
def themeExecProviderBody (target : String) (caps : List SliderThemeVal) : List UiNode :=
  if target == themeLam1Sig then
    match caps with
    | [darkVal, contentVal] =>
      match Jvm.runJvmRes sliderThemeBaseHooks 150 ThemeKt_ComposeLifeTheme_lambda_1_prog
          (initComposeState [(0, darkVal), (1, contentVal), (2, .ext .composer), (3, .i32 0)]) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else []

/-! ### `PlatformSlider_nonAndroidKt` Theorems -/

private def runPlatformSliderCheck (enabled hasOnFinished : Bool) :
    Option (Jvm.JvmVal SliderThemeExt × List UiNode × Bool × Option UInt32) :=
  let valBits : UInt32 := 0x3f000000
  let finArg : SliderThemeVal := if hasOnFinished then .ext (.lambda "onFinished" 0) else .null
  match Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
      PlatformSlider_nonAndroidKt_PlatformSlider_prog
      (initComposeState
        [(0, .f32 (Float32.ofBits valBits)), (1, .ext (.lambda "onValueChange" 0)),
         (2, .ext (.user .valueRangeObj)), (3, .i32 0), (4, finArg),
         (5, .ext .interactionSource), (6, .ext (.user .sliderColorsObj)),
         (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
         (9, .ext .composer), (10, .i32 0), (11, .i32 0)]) with
  | some (ret, endSt) =>
    some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome, endSt.heap.user.sliderValueSet)
  | none => none

/-- `PlatformSlider` updates `sliderState.value = value` and emits `Slider` with matching `enabled` and callbacks. -/
theorem platformSlider_ui_equiv (enabled : Bool) (hasOnFinished : Bool) :
    let valBits : UInt32 := 0x3f000000
    let finArg : SliderThemeVal := if hasOnFinished then .ext (.lambda "onFinished" 0) else .null
    ∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (initComposeState
          [(0, .f32 (Float32.ofBits valBits)), (1, .ext (.lambda "onValueChange" 0)),
           (2, .ext (.user .valueRangeObj)), (3, .i32 0), (4, finArg),
           (5, .ext .interactionSource), (6, .ext (.user .sliderColorsObj)),
           (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
           (9, .ext .composer), (10, .i32 0), (11, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "Slider"
          [("onValueChange", "onValueChange"),
           ("enabled", if enabled then "true" else "false"),
           ("hasOnFinished", if hasOnFinished then "true" else "false")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      endSt.heap.user.sliderValueSet = some valBits := by
  have hcheck : runPlatformSliderCheck enabled hasOnFinished =
      some (.unit,
        [.custom "Slider"
          [("onValueChange", "onValueChange"),
           ("enabled", if enabled then "true" else "false"),
           ("hasOnFinished", if hasOnFinished then "true" else "false")] [] []],
        true, some 0x3f000000) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  unfold runPlatformSliderCheck at hcheck
  cases hr : Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
      PlatformSlider_nonAndroidKt_PlatformSlider_prog
      (initComposeState
        [(0, .f32 (Float32.ofBits 0x3f000000)), (1, .ext (.lambda "onValueChange" 0)),
         (2, .ext (.user .valueRangeObj)), (3, .i32 0),
         (4, if hasOnFinished then .ext (.lambda "onFinished" 0) else .null),
         (5, .ext .interactionSource), (6, .ext (.user .sliderColorsObj)),
         (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
         (9, .ext .composer), (10, .i32 0), (11, .i32 0)]) with
  | none => simp [hr] at hcheck
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at hcheck
      rcases hcheck with ⟨rfl, h1, h2, h3⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, h1, h2, h3⟩

theorem platformSlider_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 30 PlatformSlider_nonAndroidKt_PlatformSlider_lambda_1_prog
        (initComposeState
          [(0, .f32 (Float32.ofBits 0x3f000000)), (1, .ext (.lambda "onValueChange" 0)),
           (2, .ext (.user .valueRangeObj)), (3, .i32 0), (4, .null),
           (5, .ext .interactionSource), (6, .ext (.user .sliderColorsObj)),
           (7, .ext (.modifier [])), (8, .i32 1),
           (9, .i32 0), (10, .i32 0), (11, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

/-! ### `ThemeKt` Theorems -/

/-- Exhaustive `shouldUseDarkTheme` theorem across all 5 `ResourceState × DarkThemeConfig` cases and `systemDark`. -/
theorem theme_shouldUseDarkTheme_equiv (st : DarkThemeStateCase) (systemDark : Bool) :
    Jvm.runJvm sliderThemeBaseHooks 150 ThemeKt_shouldUseDarkTheme_prog
      (initComposeState [(0, .ext (.user .prefsProvider)), (1, .ext .composer), (2, .i32 0)]
        { user := { darkState := st, systemDark := systemDark } }) =
      some (.i32 (if expectedShouldUseDarkTheme st systemDark then 1 else 0)) := by
  cases st <;> cases systemDark <;> rfl

theorem theme_lam1_equiv (darkTheme : Bool) :
    ∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 150 ThemeKt_ComposeLifeTheme_lambda_1_prog
        (initComposeState
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0)),
           (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "MaterialTheme" [("colorScheme", if darkTheme then "dark" else "light")] [] [.text "content" []]] := by
  cases darkTheme <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem theme_outer_equiv (runBody : String → List SliderThemeVal → List UiNode)
    (alreadyApplied darkTheme : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (sliderThemeHooks runBody) 250 ThemeKt_ComposeLifeTheme_1_prog
        (initComposeState
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { themeAlreadyApplied := alreadyApplied } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        (if alreadyApplied then
          [.text "content" []]
        else
          [.custom "CompositionLocalProvider" [("applied", "true")] []
            (runBody themeLam1Sig [.i32 (if darkTheme then 1 else 0), .ext (.lambda "userContent" 0)])]) ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases alreadyApplied <;> cases darkTheme <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private theorem themeExecProviderBody_eq (darkTheme : Bool) :
    themeExecProviderBody themeLam1Sig [.i32 (if darkTheme then 1 else 0), .ext (.lambda "userContent" 0)] =
      [.custom "MaterialTheme" [("colorScheme", if darkTheme then "dark" else "light")] [] [.text "content" []]] := by
  have ⟨s, hr, hn⟩ := theme_lam1_equiv darkTheme
  unfold themeExecProviderBody
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn]

/-- Idempotence of `ComposeLifeTheme`: when `LocalAppliedComposeLifeTheme.current = true`, renders `content`
    directly without nesting `MaterialTheme`; when `false`, wraps in `CompositionLocalProvider` + `MaterialTheme`. -/
theorem theme_composeLifeTheme_idempotent_equiv (alreadyApplied darkTheme : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (sliderThemeHooks themeExecProviderBody) 250 ThemeKt_ComposeLifeTheme_1_prog
        (initComposeState
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { themeAlreadyApplied := alreadyApplied } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        (if alreadyApplied then
          [.text "content" []]
        else
          [.custom "CompositionLocalProvider" [("applied", "true")] []
            [.custom "MaterialTheme" [("colorScheme", if darkTheme then "dark" else "light")] []
              [.text "content" []]]]) ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  have ⟨endSt, hr, hn, hu⟩ := theme_outer_equiv themeExecProviderBody alreadyApplied darkTheme
  refine ⟨endSt, hr, ?_, hu⟩
  rw [hn, themeExecProviderBody_eq]

/-- Context-receiver `ComposeLifeTheme` overload, `<clinit>`, default `LocalAppliedComposeLifeTheme = false`,
    annotation holder, and both `updateScope` recomposition lambdas. -/
theorem theme_wrapper_and_helpers_equiv (st : DarkThemeStateCase) (systemDark : Bool) :
    (∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 150 ThemeKt_ComposeLifeTheme_prog
        (initComposeState
          [(0, .ext (.user .prefsProvider)), (1, .ext (.lambda "userContent" 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { darkState := st, systemDark := systemDark } }) =
        some (.unit, endSt) ∧
      endSt.heap.user.forwardedDark = some (expectedShouldUseDarkTheme st systemDark)) ∧
    Jvm.runJvm sliderThemeBaseHooks 10 ThemeKt_LocalAppliedComposeLifeTheme_lambda_0_prog (initComposeState []) = some (.i32 0) ∧
    Jvm.runJvm sliderThemeBaseHooks 10 ThemeKt_getLocalAppliedComposeLifeTheme_annotations_prog (initComposeState []) = some .unit ∧
    Jvm.runJvm sliderThemeBaseHooks 20 ThemeKt_clinit_prog (initComposeState []) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 30 ThemeKt_ComposeLifeTheme_lambda_0_prog
        (initComposeState [(0, .ext (.user .prefsProvider)), (1, .ext (.lambda "userContent" 0)), (2, .i32 0), (3, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 30 ThemeKt_ComposeLifeTheme_lambda_2_prog
        (initComposeState [(0, .i32 1), (1, .ext (.lambda "userContent" 0)), (2, .i32 0), (3, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) := by
  cases st <;> cases systemDark <;> exact ⟨⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiMobile.KotlinJvmVerification
