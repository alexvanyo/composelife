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

/-- Exact structural model of Material3 `SliderColors` (10 `Color` `ULong` fields compared by `SliderColors.equals`). -/
structure SliderColorsModel where
  thumbColor : UInt64 := 0
  activeTrackColor : UInt64 := 0
  activeTickColor : UInt64 := 0
  inactiveTrackColor : UInt64 := 0
  inactiveTickColor : UInt64 := 0
  disabledThumbColor : UInt64 := 0
  disabledActiveTrackColor : UInt64 := 0
  disabledActiveTickColor : UInt64 := 0
  disabledInactiveTrackColor : UInt64 := 0
  disabledInactiveTickColor : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Render a canonical string summary of `SliderColorsModel` for emitted `Slider` UI-node properties. -/
def SliderColorsModel.toPropString (c : SliderColorsModel) : String :=
  s!"{c.thumbColor},{c.activeTrackColor},{c.activeTickColor},{c.inactiveTrackColor}," ++
  s!"{c.inactiveTickColor},{c.disabledThumbColor},{c.disabledActiveTrackColor}," ++
  s!"{c.disabledActiveTickColor},{c.disabledInactiveTrackColor},{c.disabledInactiveTickColor}"

/-- Render a canonical string summary of `ClosedFloatRange(start, endInclusive)` for emitted `Slider` properties. -/
def formatFloatRange (start endInclusive : Float32) : String :=
  s!"{start.toBits.toNat}..{endInclusive.toBits.toNat}"

/-- Domain extension for `PlatformSlider_nonAndroidKt` and `ThemeKt`. -/
inductive SliderThemeUserExt where
  | valueRangeObj (start endInclusive : Float32)
  | sliderColorsObj (colors : SliderColorsModel)
  | sliderStateObj (initValBits : UInt32) (steps : UInt32) (rangeStart rangeEnd : Float32)
  | prefsProvider (id : Nat)
  | composeLifePrefs (id : Nat)
  | resLoading
  | resFailure
  | resSuccess (cfg : String)
  | darkCfg (cfg : String)
  | themeSingleton
  | colorSchemeTag (tag : String)
  | typographyObj (tag : String)
  | localAppliedKey
  | provided (b : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking slider value updates and theme local/system state. -/
structure SliderThemeUserHeap where
  sliderValueSet : Option UInt32 := none
  themeAlreadyApplied : Bool := false
  systemDark : Bool := false
  darkState : DarkThemeStateCase := .loading
  deriving DecidableEq, Repr, Inhabited

abbrev SliderThemeExt := ComposeExt SliderThemeUserExt
abbrev SliderThemeHeap := ComposeHeap SliderThemeUserExt SliderThemeUserHeap
abbrev SliderThemeVal := Jvm.JvmVal SliderThemeExt

private def themeLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/ThemeKt.ComposeLifeTheme$lambda$1:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda execution inside a parent group. -/
def themeLambdaInitHeap (u : SliderThemeUserHeap := default) : SliderThemeHeap :=
  { composer := Compose.startRestartGroup {} 0, user := u }

/-- Material3 `SliderState` preconditions: `require(steps >= 0)` and non-empty non-NaN `valueRange`. -/
def isValidSliderSteps (steps : UInt32) : Bool :=
  !steps.toBitVec.slt 0#32

def isValidSliderRange (rStart rEnd : Float32) : Bool :=
  !rStart.isNaN && !rEnd.isNaN && decide (rStart ≤ rEnd)

private def sliderUserInvokeVirtual (st : Jvm.JvmState SliderThemeExt SliderThemeHeap)
    (cls method _desc : String) (args : List SliderThemeVal) :
    Option (Option SliderThemeVal × Jvm.JvmHeap SliderThemeExt × SliderThemeHeap) :=
  match cls, method, args with
  | "androidx/compose/material3/SliderState", "setValue",
      [.ext (.user (.sliderStateObj _ _ rStart rEnd)), .f32 v] =>
    if isValidSliderRange rStart rEnd then
      some (none, st.jvmHeap, { st.heap with user := { st.heap.user with sliderValueSet := some v.toBits } })
    else none
  | "androidx/compose/runtime/ProvidableCompositionLocal", "provides",
      [.ext (.user .localAppliedKey), .boxedBool b] =>
    some (some (.ext (.user (.provided b))), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "getValue", [.ext (.user (.resSuccess cfg))] =>
    some (some (.ext (.user (.darkCfg cfg))), st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "colorScheme",
      [.ext (.user .themeSingleton), darkVal, .ext .composer, _] =>
    (extractBool? darkVal).map fun b =>
      (some (.ext (.user (.colorSchemeTag (if b then "dark" else "light")))), st.jvmHeap, st.heap)
  | _, _, _ => none

/-- Local descriptor-arity table for `PlatformSlider_nonAndroidKt` and `ThemeKt` so kernel `whnf`
    does not linearly scan the module-wide 167-method `liftedDescArity` table on every call. -/
private def sliderThemeDescArity (cls method desc : String) : Option Nat :=
  if cls == "<invokedynamic-packed>" then
    match desc with
    | "()Lkotlin/jvm/functions/Function0;" => some 0
    | "(ZLkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;" => some 34
    | "(ZLkotlin/jvm/functions/Function2;I)Lkotlin/jvm/functions/Function2;" => some 50
    | "(Lcom/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider;Lkotlin/jvm/functions/Function2;I)Lkotlin/jvm/functions/Function2;" => some 50
    | "(FLkotlin/jvm/functions/Function1;Lkotlin/ranges/ClosedFloatingPointRange;ILkotlin/jvm/functions/Function0;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/material3/SliderColors;Landroidx/compose/ui/Modifier;ZII)Lkotlin/jvm/functions/Function2;" => some 178
    | _ => none
  else match method with
  | "endReplaceGroup" | "endRestartGroup" | "rememberedValue" | "skipToGroupEnd"
  | "getEmpty" | "isTraceInProgress" | "traceEventEnd" | "getComposeLifePreferences"
  | "getValue" | "booleanValue" => some 0
  | "changed" | "changedInstance" | "consume" | "startReplaceGroup" | "startRestartGroup"
  | "updateRememberedValue" | "sourceInformationMarkerEnd" | "provides"
  | "updateChangedFlags" | "updateScope" | "setValue" | "getDarkThemeConfigState"
  | "valueOf" => some 1
  | "shouldExecute" | "sourceInformation" | "isSystemInDarkTheme" | "invoke"
  | "areEqual" | "checkNotNullParameter" => some 2
  | "sourceInformationMarkerStart" | "colorScheme" | "shouldUseDarkTheme" => some 3
  | "traceEventStart" | "CompositionLocalProvider" | "compositionLocalOf$default"
  | "ComposeLifeTheme" => some 4
  | "rememberComposableLambda" => some 5
  | "MaterialTheme" => some 7
  | "Slider" | "PlatformSlider" => some 12
  | "<init>" =>
    match cls with
    | "kotlin/NoWhenBranchMatchedException" => some 0
    | "androidx/compose/material3/SliderState" => some 3
    | "androidx/compose/material3/Typography" => some 17
    | _ => none
  | _ => none

/-- Compositional Compose JVM hooks for `PlatformSlider_nonAndroidKt` and `ThemeKt`.
    Preserves `steps`, `valueRange`, `sliderState`, `interactionSource`, `colors`, and `typography`,
    threads `(st.jvmHeap, st.heap)` through child lambdas, captures exact `recordRecompose` arguments,
    and fails closed on invalid arguments (including `steps < 0` or empty/NaN `valueRange`) or child failure. -/
def sliderThemeHooks
    (runProviderBody : String → List SliderThemeVal → Jvm.JvmHeap SliderThemeExt → SliderThemeHeap →
      Option (List UiNode × Jvm.JvmHeap SliderThemeExt × SliderThemeHeap))
    (runShouldUseDarkTheme : List SliderThemeVal → Jvm.JvmHeap SliderThemeExt → SliderThemeHeap →
      Option (Option SliderThemeVal × Jvm.JvmHeap SliderThemeExt × SliderThemeHeap) := fun _ _ _ => none)
    (runThemeInner : List SliderThemeVal → Jvm.JvmHeap SliderThemeExt → SliderThemeHeap →
      Option (Option SliderThemeVal × Jvm.JvmHeap SliderThemeExt × SliderThemeHeap) :=
      fun args jh hp => some (none, jh, recordRecompose hp args)) :
    Jvm.JvmHooks SliderThemeExt SliderThemeHeap :=
  mkComposeHooks
    (descArity := sliderThemeDescArity)
    (userEqualsModeled := fun
      | .valueRangeObj s e =>
        !s.isNaN && !e.isNaN && s.toBits != 0x80000000 && e.toBits != 0x80000000 && s ≤ e
      | .sliderColorsObj _ | .darkCfg _ | .resLoading | .resSuccess _ => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .prefsProvider i1, .prefsProvider i2 => some (i1 == i2)
      | .composeLifePrefs i1, .composeLifePrefs i2 => some (i1 == i2)
      | .themeSingleton, .themeSingleton
      | .localAppliedKey, .localAppliedKey => some true
      | _, _ => none)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .resFailure, "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" => true
      | .resSuccess _, "com/alexvanyo/composelife/resourcestate/ResourceState$Success" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .localAppliedKey, "androidx/compose/runtime/CompositionLocal" => some (.ext (.user u))
      | .sliderStateObj _ _ _ _, "androidx/compose/material3/SliderState" => some (.ext (.user u))
      | .valueRangeObj _ _, "kotlin/ranges/ClosedRange" => some (.ext (.user u))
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
      | "androidx/compose/runtime/Composer", "consume", [.ext .composer, .ext (.user .localAppliedKey)] =>
        some (some (.boxedBool st.heap.user.themeAlreadyApplied), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", "getComposeLifePreferences",
          [.ext (.user (.prefsProvider pid))] =>
        some (some (.ext (.user (.composeLifePrefs pid))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := sliderUserInvokeVirtual)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/material3/SliderState", "<init>",
          [.allocRef "androidx/compose/material3/SliderState", .f32 initVal, .i32 steps,
           .ext (.user (.valueRangeObj rStart rEnd))] =>
        if isValidSliderSteps steps && isValidSliderRange rStart rEnd then
          some (some (.ext (.user (.sliderStateObj initVal.toBits steps rStart rEnd))), st.jvmHeap, st.heap)
        else none
      | "androidx/compose/material3/Typography", "<init>",
          .allocRef "androidx/compose/material3/Typography" :: _ =>
        some (some (.ext (.user (.typographyObj "default"))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/jvm/internal/Intrinsics", "areEqual",
          [.ext (.user .resFailure), .ext (.user .resLoading)]
      | "kotlin/jvm/internal/Intrinsics", "areEqual",
          [.ext (.user .resLoading), .ext (.user .resFailure)] =>
        -- `ResourceState.Failure.equals(Loading)` returns `false` by `instanceof` without inspecting `throwable`.
        some (some (.bool false), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SliderKt", "Slider",
          [.ext (.user (.sliderStateObj initValBits steps rStart rEnd)), onValChange, modVal, enVal, onFinished,
           .ext (.user (.sliderColorsObj colors)), .ext (.interactionSource _), _, _, .ext .composer, .i32 _,
           .i32 defaultMask] =>
        -- Bits 0..6 correspond to verified params (state, onValueChange, modifier, enabled, onFinished, colors, interactionSource).
        if (defaultMask &&& 127) != 0 then none
        else match extractStr? onValChange, extractMods? modVal, extractBool? enVal with
        | some cbStr, some ms, some en =>
          let finStr := match onFinished with | .null => "false" | _ => "true"
          let props :=
            [ ("sliderInitValBits", Nat.repr initValBits.toNat),
              ("steps", Nat.repr steps.toNat),
              ("valueRange", formatFloatRange rStart rEnd),
              ("colors", colors.toPropString),
              ("interactionSource", "provided"),
              ("onValueChange", cbStr),
              ("enabled", if en then "true" else "false"),
              ("hasOnFinished", finStr) ]
          some (none, st.jvmHeap, emitNode st.heap (.custom "Slider" props ms []))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt", "PlatformSlider", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "androidx/compose/runtime/CompositionLocalKt", "compositionLocalOf$default", _ =>
        some (some (.ext (.user .localAppliedKey)), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/CompositionLocalKt", "CompositionLocalProvider",
          [.ext (.user (.provided b)), .ext (.composableLambda _ t capId _), .ext .composer, _] =>
        match getLambda? st.heap capId with
        | some (_, caps) =>
          match runProviderBody t caps st.jvmHeap st.heap with
          | some (children, jh', hp') =>
            some (none, jh',
              emitNode hp' (.custom "CompositionLocalProvider" [("applied", if b then "true" else "false")] [] children))
          | none => none
        | none => none
      | "androidx/compose/material3/MaterialThemeKt", "MaterialTheme",
          [.ext (.user (.colorSchemeTag tag)), _, .ext (.user (.typographyObj typoTag)), contentVal,
           .ext .composer, .i32 _, .i32 defaultMask] =>
        -- Bits 0 (colorScheme), 2 (typography), 3 (content) must not be defaulted -> mask 13.
        if (defaultMask &&& 13) != 0 then none
        else match extractStr? contentVal with
        | some target =>
          some (none, st.jvmHeap,
            emitNode st.heap (.custom "MaterialTheme"
              [("colorScheme", tag), ("typography", typoTag)] [] [.text target []]))
        | none => none
      | "androidx/compose/foundation/DarkThemeKt", "isSystemInDarkTheme", [.ext .composer, _] =>
        some (some (.i32 (if st.heap.user.systemDark then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "getDarkThemeConfigState",
          [.ext (.user (.composeLifePrefs _))] =>
        let v : SliderThemeVal :=
          match st.heap.user.darkState with
          | .loading => .ext (.user .resLoading)
          | .failure => .ext (.user .resFailure)
          | .successFollowSystem => .ext (.user (.resSuccess "FollowSystem"))
          | .successDark => .ext (.user (.resSuccess "Dark"))
          | .successLight => .ext (.user (.resSuccess "Light"))
        some (some v, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "shouldUseDarkTheme", args =>
        runShouldUseDarkTheme args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "ComposeLifeTheme", [a@(.i32 _), b, c, d] =>
        runThemeInner [a, b, c, d] st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/ThemeKt", "ComposeLifeTheme", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)
    (invokeComposableLambda := fun target _ _ jh hp =>
      if target.isEmpty then none
      else some (jh, emitNode hp (.text target [])))

/-- Base hooks for leaf methods and `PlatformSlider` (fails closed if `CompositionLocalProvider` body is invoked). -/
def sliderThemeBaseHooks : Jvm.JvmHooks SliderThemeExt SliderThemeHeap :=
  sliderThemeHooks (fun _ _ _ _ => none)

/-- Real lifted execution of `ComposeLifeTheme`'s `CompositionLocalProvider` content lambda (`lambda$1`),
    threading `(jh, hp)` and failing closed (`none`) on unexpected target/capture shape or failure. -/
def themeExecProviderBody (target : String) (caps : List SliderThemeVal)
    (jh : Jvm.JvmHeap SliderThemeExt) (hp : SliderThemeHeap) :
    Option (List UiNode × Jvm.JvmHeap SliderThemeExt × SliderThemeHeap) :=
  if target == themeLam1Sig then
    match caps with
    | [darkVal, contentVal] =>
      let innerHp : SliderThemeHeap := { hp with frameStack := [], rootNodes := [] }
      match Jvm.runJvmRes sliderThemeBaseHooks 150 ThemeKt_ComposeLifeTheme_lambda_1_prog
          (initComposeState [(0, darkVal), (1, contentVal), (2, .ext .composer), (3, .i32 0)] innerHp jh) with
      | some (_, endSt) =>
        let hp' : SliderThemeHeap :=
          { hp with
            composer := endSt.heap.composer
            lambdas := endSt.heap.lambdas
            nextLambdaId := endSt.heap.nextLambdaId
            user := endSt.heap.user }
        some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
      | none => none
    | _ => none
  else none

/-- Hooks for context-receiver `ComposeLifeTheme` that execute lifted `shouldUseDarkTheme`,
    `ComposeLifeTheme_1`, and `lambda$1` bytecode end-to-end. -/
def sliderThemeWrapperHooks : Jvm.JvmHooks SliderThemeExt SliderThemeHeap :=
  sliderThemeHooks (fun _ _ _ _ => none)
    (evalLiftedStatic sliderThemeBaseHooks 150 ThemeKt_shouldUseDarkTheme_prog)
    (evalLiftedVoidStatic (sliderThemeHooks themeExecProviderBody) 250 ThemeKt_ComposeLifeTheme_1_prog)

/-! ### `PlatformSlider_nonAndroidKt` Theorems -/

private def platformSliderInitState (value rangeStart rangeEnd : Float32) (steps : UInt32)
    (colors : SliderColorsModel) (enabled hasOnFinished : Bool)
    (hp : SliderThemeHeap := { user := default })
    (jh : Jvm.JvmHeap SliderThemeExt := {}) :
    Jvm.JvmState SliderThemeExt SliderThemeHeap :=
  let finArg : SliderThemeVal := if hasOnFinished then .ext (.lambda "onFinished" 0) else .null
  initComposeState
    [(0, .f32 value), (1, .ext (.lambda "onValueChange" 0)),
     (2, .ext (.user (.valueRangeObj rangeStart rangeEnd))), (3, .i32 steps), (4, finArg),
     (5, .ext .interactionSource), (6, .ext (.user (.sliderColorsObj colors))),
     (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
     (9, .ext .composer), (10, .i32 0), (11, .i32 0)]
    hp jh

private def expectedSliderNode (value rangeStart rangeEnd : Float32) (steps : UInt32)
    (colors : SliderColorsModel) (enabled hasOnFinished : Bool) : List UiNode :=
  [.custom "Slider"
    [("sliderInitValBits", Nat.repr value.toBits.toNat),
     ("steps", Nat.repr steps.toNat),
     ("valueRange", formatFloatRange rangeStart rangeEnd),
     ("colors", colors.toPropString),
     ("interactionSource", "provided"),
     ("onValueChange", "onValueChange"),
     ("enabled", if enabled then "true" else "false"),
     ("hasOnFinished", if hasOnFinished then "true" else "false")] [] []]

private def stepFastUntil (hooks : Jvm.JvmHooks SliderThemeExt SliderThemeHeap) (stopPc : Nat) :
    Nat → List Jvm.JvmInstr → Nat → List Jvm.JvmInstr →
    Jvm.JvmState SliderThemeExt SliderThemeHeap →
    Option (Nat × List Jvm.JvmInstr × Jvm.JvmState SliderThemeExt SliderThemeHeap)
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, instrs, st =>
    if pc == stopPc then some (fuel + 1, instrs, st)
    else match instrs with
    | [] => none
    | .goto target :: _ =>
      stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target }
    | .ifeq target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | some false => stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .ifne target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | .if_icmpeq target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va == vb then stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_icmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va != vb then stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .ifnull target :: rest =>
      match st.stack with
      | v :: srest =>
        if v.isNull then stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        else stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
      | _ => none
    | .if_acmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => stepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | instr :: rest =>
      if Jvm.isBranchInstr instr then none
      else match instr with
      | .i2l => none
      | _ =>
        match Jvm.stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc == pc + 1 then stepFastUntil hooks stopPc fuel prog (pc + 1) rest st'
          else none
        | _ => none

private theorem runJvmResFast_of_stepFastUntil
    (hooks : Jvm.JvmHooks SliderThemeExt SliderThemeHeap) (stopPc : Nat) :
    ∀ (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
      (st : Jvm.JvmState SliderThemeExt SliderThemeHeap)
      (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : Jvm.JvmState SliderThemeExt SliderThemeHeap),
      stepFastUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc instrs' st'
  | 0, _, _, _, _, _, _, _, h => by simp [stepFastUntil] at h
  | fuel + 1, prog, pc, instrs, st, rem, instrs', st', h => by
    unfold stepFastUntil at h
    split at h
    · rename_i heq
      have hpc : pc = stopPc := by simpa using heq
      injection h with h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      subst hpc
      rfl
    · split at h
      · simp at h
      · rename_i target _
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target)
          { st with pc := target } rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i heq; simp only [heq, ↓reduceIte]
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
                · rename_i hne; simp only [hne]
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                by_cases hcmp : (va == vb) = true
                · simp only [bne, hcmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
                · have hcmpF : (va == vb) = false := Bool.eq_false_iff.mpr hcmp
                  simp only [bne, hcmpF, Bool.not_false, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          split at h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases hr : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
            | none => simp [hr] at h
            | some eq =>
              simp only [hr] at h ⊢
              cases eq with
              | true => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
              | false => exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i instr rest _ _ _ _ _ _ _
        split at h
        · simp at h
        · rename_i hnb
          have hbr : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hnb
          split at h
          · simp at h
          · rename_i hni2l
            cases hs : Jvm.stepInstr hooks instr { st with pc := pc } with
            | inr _ => simp [hs] at h
            | inl o =>
              cases o with
              | none => simp [hs] at h
              | some st1 =>
                simp only [hs] at h
                split at h
                · rename_i hpc1
                  have hpc1' : st1.pc = pc + 1 := by simpa using hpc1
                  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) hbr (fun h2 => hni2l h2.1) hs hpc1']
                  exact runJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest st1 rem instrs' st' h
                · simp at h

private theorem platformSlider_step_init
    (f pc0 : Nat) (rest : List Jvm.JvmInstr) (initVal rStart rEnd : Float32) (steps : UInt32)
    (stk : List SliderThemeVal) (locs : Nat → SliderThemeVal)
    (jh : Jvm.JvmHeap SliderThemeExt) (hp : SliderThemeHeap)
    (hSteps : isValidSliderSteps steps = true) (hRange : isValidSliderRange rStart rEnd = true) :
    Jvm.runJvmResFast sliderThemeBaseHooks (f + 1) PlatformSlider_nonAndroidKt_PlatformSlider_prog 243
      (.invokespecial "androidx/compose/material3/SliderState" "<init>"
        "(FILkotlin/ranges/ClosedFloatingPointRange;)V" :: rest)
      ⟨pc0, .ext (.user (.valueRangeObj rStart rEnd)) :: .i32 steps :: .f32 initVal ::
        .allocRef "androidx/compose/material3/SliderState" ::
        .allocRef "androidx/compose/material3/SliderState" :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast sliderThemeBaseHooks f PlatformSlider_nonAndroidKt_PlatformSlider_prog 244 rest
      ⟨244, .ext (.user (.sliderStateObj initVal.toBits steps rStart rEnd)) :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokespecial_step
  have hCond : (isValidSliderSteps steps && isValidSliderRange rStart rEnd) = true := by
    simp [hSteps, hRange]
  unfold Jvm.stepInvokeSpecialGeneric sliderThemeBaseHooks sliderThemeHooks
  dsimp only [mkComposeHooks]
  have hpop :
      popArgs
        ((sliderThemeDescArity "androidx/compose/material3/SliderState" "<init>"
            "(FILkotlin/ranges/ClosedFloatingPointRange;)V").getD
          (countDescArgs "(FILkotlin/ranges/ClosedFloatingPointRange;)V") + 1)
        (.ext (.user (.valueRangeObj rStart rEnd)) :: .i32 steps :: .f32 initVal ::
          .allocRef "androidx/compose/material3/SliderState" ::
          .allocRef "androidx/compose/material3/SliderState" :: stk) =
      some ([.allocRef "androidx/compose/material3/SliderState", .f32 initVal, .i32 steps,
          .ext (.user (.valueRangeObj rStart rEnd))],
        .allocRef "androidx/compose/material3/SliderState" :: stk) := rfl
  rw [hpop]
  simp [hCond]

private theorem platformSlider_step_setValue
    (f pc0 : Nat) (rest : List Jvm.JvmInstr) (initBits steps : UInt32) (rStart rEnd v : Float32)
    (stk : List SliderThemeVal) (locs : Nat → SliderThemeVal)
    (jh : Jvm.JvmHeap SliderThemeExt) (hp : SliderThemeHeap)
    (hRange : isValidSliderRange rStart rEnd = true) :
    Jvm.runJvmResFast sliderThemeBaseHooks (f + 1) PlatformSlider_nonAndroidKt_PlatformSlider_prog 261
      (.invokevirtual "androidx/compose/material3/SliderState" "setValue" "(F)V" :: rest)
      ⟨pc0, .f32 v :: .ext (.user (.sliderStateObj initBits steps rStart rEnd)) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast sliderThemeBaseHooks f PlatformSlider_nonAndroidKt_PlatformSlider_prog 262 rest
      ⟨262, stk, locs, jh, { hp with user := { hp.user with sliderValueSet := some v.toBits } }⟩ := by
  apply Jvm.runJvmResFast_invokevirtual_step
  have hConst : Jvm.stepInvokeVirtualGeneric sliderThemeBaseHooks
      ⟨261, .f32 v :: .ext (.user (.sliderStateObj initBits steps rStart rEnd)) :: stk, locs, jh, hp⟩
      "androidx/compose/material3/SliderState" "setValue" "(F)V" =
      Jvm.stepInvokeVirtualGeneric
        (mkComposeHooks (descArity := sliderThemeDescArity)
          (userInvokeVirtual := fun _ _ _ _ _ =>
            sliderUserInvokeVirtual
              ⟨261, .f32 v :: .ext (.user (.sliderStateObj initBits steps rStart rEnd)) :: stk, locs, jh, hp⟩
              "androidx/compose/material3/SliderState" "setValue" "(F)V"
              [.ext (.user (.sliderStateObj initBits steps rStart rEnd)), .f32 v]))
        ⟨261, .f32 v :: .ext (.user (.sliderStateObj initBits steps rStart rEnd)) :: stk, locs, jh, hp⟩
        "androidx/compose/material3/SliderState" "setValue" "(F)V" := rfl
  have hU : sliderUserInvokeVirtual
      ⟨261, .f32 v :: .ext (.user (.sliderStateObj initBits steps rStart rEnd)) :: stk, locs, jh, hp⟩
      "androidx/compose/material3/SliderState" "setValue" "(F)V"
      [.ext (.user (.sliderStateObj initBits steps rStart rEnd)), .f32 v] =
      some (none, jh, { hp with user := { hp.user with sliderValueSet := some v.toBits } }) := by
    simp [sliderUserInvokeVirtual, hRange]
  rw [hConst, hU]
  rfl

/-- `PlatformSlider` constructs `SliderState(value, steps, valueRange)`, updates `sliderState.value = value`,
    and emits `Slider` preserving `steps`, `valueRange`, `colors`, `interactionSource`, `enabled`, and callbacks,
    universally over symbolic `value`, valid `rangeStart ≤ rangeEnd` (non-NaN), non-negative `steps`,
    `colors`, `enabled`, and `hasOnFinished`. -/
theorem platformSlider_ui_equiv (value rangeStart rangeEnd : Float32) (steps : UInt32)
    (hSteps : isValidSliderSteps steps = true)
    (hRange : isValidSliderRange rangeStart rangeEnd = true)
    (colors : SliderColorsModel) (enabled hasOnFinished : Bool) :
    ∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (platformSliderInitState value rangeStart rangeEnd steps colors enabled hasOnFinished) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = expectedSliderNode value rangeStart rangeEnd steps colors enabled hasOnFinished ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      endSt.heap.user.sliderValueSet = some value.toBits := by
  have hcheck : ∃ f1 rest1 pc1 stk1 locs1 jh1 hp1 f2 rest2 pc2 stk2 locs2 jh2 hp2,
      stepFastUntil sliderThemeBaseHooks 243 400
        PlatformSlider_nonAndroidKt_PlatformSlider_prog 0 PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (platformSliderInitState value rangeStart rangeEnd steps colors enabled hasOnFinished) =
      some (f1 + 1,
        .invokespecial "androidx/compose/material3/SliderState" "<init>"
          "(FILkotlin/ranges/ClosedFloatingPointRange;)V" :: rest1,
        ⟨pc1, .ext (.user (.valueRangeObj rangeStart rangeEnd)) :: .i32 steps :: .f32 value ::
          .allocRef "androidx/compose/material3/SliderState" ::
          .allocRef "androidx/compose/material3/SliderState" :: stk1, locs1, jh1, hp1⟩) ∧
      stepFastUntil sliderThemeBaseHooks 261 f1
        PlatformSlider_nonAndroidKt_PlatformSlider_prog 244 rest1
        ⟨244, .ext (.user (.sliderStateObj value.toBits steps rangeStart rangeEnd)) :: stk1, locs1, jh1, hp1⟩ =
      some (f2 + 1,
        .invokevirtual "androidx/compose/material3/SliderState" "setValue" "(F)V" :: rest2,
        ⟨pc2, .f32 value :: .ext (.user (.sliderStateObj value.toBits steps rangeStart rangeEnd)) :: stk2,
          locs2, jh2, hp2⟩) ∧
      (match Jvm.runJvmResFast sliderThemeBaseHooks f2 PlatformSlider_nonAndroidKt_PlatformSlider_prog 262 rest2
          ⟨262, stk2, locs2, jh2, { hp2 with user := { hp2.user with sliderValueSet := some value.toBits } }⟩ with
        | some (ret, endSt) =>
          some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome, endSt.heap.user.sliderValueSet)
        | none => none) =
      some (.unit, expectedSliderNode value rangeStart rangeEnd steps colors enabled hasOnFinished,
        true, some value.toBits) := by
    cases enabled <;> cases hasOnFinished <;> exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩
  rcases hcheck with ⟨f1, rest1, pc1, stk1, locs1, jh1, hp1, f2, rest2, pc2, stk2, locs2, jh2, hp2, hs1, hs2, htail⟩
  let st1' : Jvm.JvmState SliderThemeExt SliderThemeHeap :=
    ⟨244, .ext (.user (.sliderStateObj value.toBits steps rangeStart rangeEnd)) :: stk1, locs1, jh1, hp1⟩
  let st2' : Jvm.JvmState SliderThemeExt SliderThemeHeap :=
    ⟨262, stk2, locs2, jh2, { hp2 with user := { hp2.user with sliderValueSet := some value.toBits } }⟩
  have hrun : Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
      PlatformSlider_nonAndroidKt_PlatformSlider_prog
      (platformSliderInitState value rangeStart rangeEnd steps colors enabled hasOnFinished) =
      Jvm.runJvmResFast sliderThemeBaseHooks f2 PlatformSlider_nonAndroidKt_PlatformSlider_prog 262 rest2 st2' := by
    rw [runJvmResFast_of_stepFastUntil sliderThemeBaseHooks 243 400 _ 0 _ _ _ _ _ hs1]
    rw [platformSlider_step_init f1 pc1 rest1 value rangeStart rangeEnd steps stk1 locs1 jh1 hp1 hSteps hRange]
    rw [runJvmResFast_of_stepFastUntil sliderThemeBaseHooks 261 f1 _ 244 rest1 st1' _ _ _ hs2]
    exact platformSlider_step_setValue f2 pc2 rest2 value.toBits steps rangeStart rangeEnd value stk2 locs2 jh2 hp2 hRange
  change (match Jvm.runJvmResFast sliderThemeBaseHooks f2 PlatformSlider_nonAndroidKt_PlatformSlider_prog 262 rest2 st2' with
    | some (ret, endSt) =>
      some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome, endSt.heap.user.sliderValueSet)
    | none => none) = _ at htail
  cases hr : Jvm.runJvmResFast sliderThemeBaseHooks f2 PlatformSlider_nonAndroidKt_PlatformSlider_prog 262 rest2 st2' with
  | none => simp [hr] at htail
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at htail
      rcases htail with ⟨rfl, hn, hu, hv⟩
      rw [← hrun] at hr
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, hn, hu, hv⟩

private def runPlatformSliderSkipAndRecompose (enabled hasOnFinished : Bool) :
    Option (SliderThemeVal × SliderThemeVal × Bool × List UiNode ×
      SliderThemeVal × Bool × List UiNode × Option UInt32) :=
  let v1 := Float32.ofBits 0x3f000000
  let v2 := Float32.ofBits 0x3f400000
  let rStart := Float32.ofBits 0x00000000
  let rEnd := Float32.ofBits 0x3f800000
  let colors : SliderColorsModel := default
  match Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
      PlatformSlider_nonAndroidKt_PlatformSlider_prog
      (platformSliderInitState v1 rStart rEnd 4 colors enabled hasOnFinished) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
        PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (platformSliderInitState v1 rStart rEnd 4 colors enabled hasOnFinished
          (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      match Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
          PlatformSlider_nonAndroidKt_PlatformSlider_prog
          (platformSliderInitState v2 rStart rEnd 4 colors enabled hasOnFinished
            (beginRecomposeHeap st2.heap) st2.jvmHeap) with
      | none => none
      | some (r3, st3) =>
        some (r1, r2, st2.heap.skipped, st2.heap.rootNodes,
          r3, st3.heap.skipped, st3.heap.rootNodes, st3.heap.user.sliderValueSet)

/-- Slot-table recomposition skipping soundness & changed-`value` 3rd-pass recomposition for `PlatformSlider`:
    pass 1 populates the slot table with `v1`, pass 2 with unchanged `v1` skips cleanly (`skipped = true`,
    `rootNodes = []`), and pass 3 with changed `v2` recomposes (`skipped = false`), updates `sliderValueSet`
    to `v2.toBits`, and emits the updated `Slider` node (remembered `SliderState` retains `v1.toBits` init). -/
theorem platformSlider_skipping_soundness (enabled hasOnFinished : Bool) :
    let v1 := Float32.ofBits 0x3f000000
    let v2 := Float32.ofBits 0x3f400000
    let rStart := Float32.ofBits 0x00000000
    let rEnd := Float32.ofBits 0x3f800000
    let colors : SliderColorsModel := default
    ∃ st1 st2 st3,
      Jvm.runJvmRes sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (platformSliderInitState v1 rStart rEnd 4 colors enabled hasOnFinished) = some (.unit, st1) ∧
      Jvm.runJvmRes sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (platformSliderInitState v1 rStart rEnd 4 colors enabled hasOnFinished
          (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] ∧
      Jvm.runJvmRes sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog
        (platformSliderInitState v2 rStart rEnd 4 colors enabled hasOnFinished
          (beginRecomposeHeap st2.heap) st2.jvmHeap) = some (.unit, st3) ∧
      st3.heap.skipped = false ∧
      st3.heap.rootNodes = expectedSliderNode v1 rStart rEnd 4 colors enabled hasOnFinished ∧
      st3.heap.user.sliderValueSet = some v2.toBits := by
  have heval : runPlatformSliderSkipAndRecompose enabled hasOnFinished =
      some (.unit, .unit, true, [], .unit, false,
        expectedSliderNode (Float32.ofBits 0x3f000000) (Float32.ofBits 0x00000000)
          (Float32.ofBits 0x3f800000) 4 default enabled hasOnFinished,
        some (Float32.ofBits 0x3f400000).toBits) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  unfold runPlatformSliderSkipAndRecompose at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
      PlatformSlider_nonAndroidKt_PlatformSlider_prog
      (platformSliderInitState (Float32.ofBits 0x3f000000) (Float32.ofBits 0x00000000)
        (Float32.ofBits 0x3f800000) 4 default enabled hasOnFinished) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
          PlatformSlider_nonAndroidKt_PlatformSlider_prog
          (platformSliderInitState (Float32.ofBits 0x3f000000) (Float32.ofBits 0x00000000)
            (Float32.ofBits 0x3f800000) 4 default enabled hasOnFinished
            (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2] at heval
          cases h3 : Jvm.runJvmResFast sliderThemeBaseHooks 400 PlatformSlider_nonAndroidKt_PlatformSlider_prog 0
              PlatformSlider_nonAndroidKt_PlatformSlider_prog
              (platformSliderInitState (Float32.ofBits 0x3f400000) (Float32.ofBits 0x00000000)
                (Float32.ofBits 0x3f800000) 4 default enabled hasOnFinished
                (beginRecomposeHeap st2.heap) st2.jvmHeap) with
          | none => simp [h3] at heval
          | some p3 =>
            cases p3 with
            | mk r3 st3 =>
              simp only [h3, Option.some.injEq, Prod.mk.injEq] at heval
              rcases heval with ⟨rfl, rfl, hsk2, hn2, rfl, hsk3, hn3, hv3⟩
              exact ⟨st1, st2, st3,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk2, hn2,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h3, hsk3, hn3, hv3⟩

theorem platformSlider_recompose_equiv (value rangeStart rangeEnd : Float32) (steps : UInt32)
    (colors : SliderColorsModel) (enabled : Bool) (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 30 PlatformSlider_nonAndroidKt_PlatformSlider_lambda_1_prog
        (initComposeState
          [(0, .f32 value), (1, .ext (.lambda "onValueChange" 0)),
           (2, .ext (.user (.valueRangeObj rangeStart rangeEnd))), (3, .i32 steps), (4, .null),
           (5, .ext .interactionSource), (6, .ext (.user (.sliderColorsObj colors))),
           (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
           (9, .i32 changed), (10, .i32 defMask), (11, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.f32 value, .ext (.lambda "onValueChange" 0), .ext (.user (.valueRangeObj rangeStart rangeEnd)),
          .i32 steps, .null, .ext .interactionSource, .ext (.user (.sliderColorsObj colors)),
          .ext (.modifier []), .i32 (if enabled then 1 else 0), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]] :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### `ThemeKt` Theorems -/

/-- Exhaustive `shouldUseDarkTheme` theorem across all 5 `ResourceState × DarkThemeConfig` cases and `systemDark`. -/
theorem theme_shouldUseDarkTheme_equiv (provId : Nat) (st : DarkThemeStateCase) (systemDark : Bool) :
    Jvm.runJvm sliderThemeBaseHooks 150 ThemeKt_shouldUseDarkTheme_prog
      (initComposeState [(0, .ext (.user (.prefsProvider provId))), (1, .ext .composer), (2, .i32 0)]
        { user := { darkState := st, systemDark := systemDark } }) =
      some (.i32 (if expectedShouldUseDarkTheme st systemDark then 1 else 0)) := by
  cases st <;> cases systemDark <;> rfl

theorem theme_lam1_equiv (darkTheme : Bool) (contentTarget : String) :
    ∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 150 ThemeKt_ComposeLifeTheme_lambda_1_prog
        (initComposeState
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda contentTarget 0)),
           (2, .ext .composer), (3, .i32 0)]
          (themeLambdaInitHeap default)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "MaterialTheme"
          [("colorScheme", if darkTheme then "dark" else "light"), ("typography", "default")] []
          [.text contentTarget []]] := by
  cases darkTheme <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

/-- Idempotence of `ComposeLifeTheme`: when `LocalAppliedComposeLifeTheme.current = true`, renders `content`
    directly without nesting `MaterialTheme`; when `false`, wraps in `CompositionLocalProvider` + `MaterialTheme`
    (preserving `colorScheme` and `typography`, threading JVM & Compose heaps through lifted `lambda$1`). -/
theorem theme_composeLifeTheme_idempotent_equiv (alreadyApplied darkTheme : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (sliderThemeHooks themeExecProviderBody) 250 ThemeKt_ComposeLifeTheme_1_prog
        (initComposeState
          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
           (2, .ext .composer), (3, .i32 0)]
          { lambdas := [(0, ("userContent", []))], nextLambdaId := 1,
            user := { themeAlreadyApplied := alreadyApplied } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        (if alreadyApplied then
          [.text "userContent" []]
        else
          [.custom "CompositionLocalProvider" [("applied", "true")] []
            [.custom "MaterialTheme"
              [("colorScheme", if darkTheme then "dark" else "light"), ("typography", "default")] []
              [.text "userContent" []]]]) ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases alreadyApplied <;> cases darkTheme <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private def runThemeSkip (alreadyApplied darkTheme : Bool) :
    Option (SliderThemeVal × SliderThemeVal × Bool × List UiNode) :=
  let hooks := sliderThemeHooks themeExecProviderBody
  let initSt (hp : SliderThemeHeap) (jh : Jvm.JvmHeap SliderThemeExt) :=
    initComposeState
      [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
       (2, .ext .composer), (3, .i32 0)]
      hp jh
  match Jvm.runJvmResFast hooks 250 ThemeKt_ComposeLifeTheme_1_prog 0
      ThemeKt_ComposeLifeTheme_1_prog
      (initSt { lambdas := [(0, ("userContent", []))], nextLambdaId := 1,
                user := { themeAlreadyApplied := alreadyApplied } } {}) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast hooks 250 ThemeKt_ComposeLifeTheme_1_prog 0
        ThemeKt_ComposeLifeTheme_1_prog (initSt (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- Slot-table recomposition skipping soundness for `ComposeLifeTheme`. -/
theorem theme_skipping_soundness (alreadyApplied darkTheme : Bool) :
    let hooks := sliderThemeHooks themeExecProviderBody
    let initSt (hp : SliderThemeHeap) (jh : Jvm.JvmHeap SliderThemeExt) :=
      initComposeState
        [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
         (2, .ext .composer), (3, .i32 0)]
        hp jh
    ∃ st1 st2,
      Jvm.runJvmRes hooks 250 ThemeKt_ComposeLifeTheme_1_prog
        (initSt { lambdas := [(0, ("userContent", []))], nextLambdaId := 1,
                  user := { themeAlreadyApplied := alreadyApplied } } {}) = some (.unit, st1) ∧
      Jvm.runJvmRes hooks 250 ThemeKt_ComposeLifeTheme_1_prog
        (initSt (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : runThemeSkip alreadyApplied darkTheme = some (.unit, .unit, true, []) := by
    cases alreadyApplied <;> cases darkTheme <;> rfl
  unfold runThemeSkip at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast (sliderThemeHooks themeExecProviderBody) 250 ThemeKt_ComposeLifeTheme_1_prog 0
      ThemeKt_ComposeLifeTheme_1_prog
      (initComposeState
        [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
         (2, .ext .composer), (3, .i32 0)]
        { lambdas := [(0, ("userContent", []))], nextLambdaId := 1,
          user := { themeAlreadyApplied := alreadyApplied } } {}) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast (sliderThemeHooks themeExecProviderBody) 250 ThemeKt_ComposeLifeTheme_1_prog 0
          ThemeKt_ComposeLifeTheme_1_prog
          (initComposeState
            [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
             (2, .ext .composer), (3, .i32 0)]
            (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk, hn⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk, hn⟩

private abbrev ThemeWrapperRunGoal (provId : Nat) (st : DarkThemeStateCase) (systemDark : Bool) : Prop :=
  ∃ endSt,
    Jvm.runJvmRes sliderThemeWrapperHooks 150 ThemeKt_ComposeLifeTheme_prog
      (initComposeState
        [(0, .ext (.user (.prefsProvider provId))), (1, .ext (.lambda "userContent" 0 2)),
         (2, .ext .composer), (3, .i32 0)]
        { user := { darkState := st, systemDark := systemDark } }) =
      some (.unit, endSt) ∧
    endSt.heap.rootNodes =
      [.custom "CompositionLocalProvider" [("applied", "true")] []
        [.custom "MaterialTheme"
          [("colorScheme", if expectedShouldUseDarkTheme st systemDark then "dark" else "light"),
           ("typography", "default")] []
          [.text "userContent" []]]]

private theorem theme_wrapper_run_loading (provId : Nat) (systemDark : Bool) :
    ThemeWrapperRunGoal provId .loading systemDark := by
  cases systemDark <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem theme_wrapper_run_failure (provId : Nat) (systemDark : Bool) :
    ThemeWrapperRunGoal provId .failure systemDark := by
  cases systemDark <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem theme_wrapper_run_follow (provId : Nat) (systemDark : Bool) :
    ThemeWrapperRunGoal provId .successFollowSystem systemDark := by
  cases systemDark <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem theme_wrapper_run_dark (provId : Nat) (systemDark : Bool) :
    ThemeWrapperRunGoal provId .successDark systemDark := by
  cases systemDark <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem theme_wrapper_run_light (provId : Nat) (systemDark : Bool) :
    ThemeWrapperRunGoal provId .successLight systemDark := by
  cases systemDark <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem theme_wrapper_run_case (provId : Nat) (st : DarkThemeStateCase) (systemDark : Bool) :
    ThemeWrapperRunGoal provId st systemDark := by
  cases st with
  | loading => exact theme_wrapper_run_loading provId systemDark
  | failure => exact theme_wrapper_run_failure provId systemDark
  | successFollowSystem => exact theme_wrapper_run_follow provId systemDark
  | successDark => exact theme_wrapper_run_dark provId systemDark
  | successLight => exact theme_wrapper_run_light provId systemDark

/-- Context-receiver `ComposeLifeTheme` overload executes lifted `shouldUseDarkTheme`, `ComposeLifeTheme_1`,
    and `MaterialTheme` end-to-end, plus `<clinit>`, default `LocalAppliedComposeLifeTheme = false`,
    annotation holder, and both `updateScope` recomposition lambdas with exact argument forwarding. -/
theorem theme_wrapper_and_helpers_equiv (provId : Nat) (st : DarkThemeStateCase)
    (systemDark darkTheme : Bool) (changed : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes sliderThemeWrapperHooks 150 ThemeKt_ComposeLifeTheme_prog
        (initComposeState
          [(0, .ext (.user (.prefsProvider provId))), (1, .ext (.lambda "userContent" 0 2)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { darkState := st, systemDark := systemDark } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "CompositionLocalProvider" [("applied", "true")] []
          [.custom "MaterialTheme"
            [("colorScheme", if expectedShouldUseDarkTheme st systemDark then "dark" else "light"),
             ("typography", "default")] []
            [.text "userContent" []]]]) ∧
    Jvm.runJvm sliderThemeBaseHooks 10 ThemeKt_LocalAppliedComposeLifeTheme_lambda_0_prog (initComposeState []) = some (.i32 0) ∧
    Jvm.runJvm sliderThemeBaseHooks 10 ThemeKt_getLocalAppliedComposeLifeTheme_annotations_prog (initComposeState []) = some .unit ∧
    Jvm.runJvm sliderThemeBaseHooks 20 ThemeKt_clinit_prog (initComposeState []) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 30 ThemeKt_ComposeLifeTheme_lambda_0_prog
        (initComposeState [(0, .ext (.user (.prefsProvider provId))), (1, .ext (.lambda "userContent" 0 2)), (2, .i32 changed), (3, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.prefsProvider provId)), .ext (.lambda "userContent" 0 2), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1))]]) ∧
    (∃ endSt,
      Jvm.runJvmRes sliderThemeBaseHooks 30 ThemeKt_ComposeLifeTheme_lambda_2_prog
        (initComposeState [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)), (2, .i32 changed), (3, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if darkTheme then 1 else 0), .ext (.lambda "userContent" 0 2), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1))]]) :=
  ⟨theme_wrapper_run_case provId st systemDark, rfl, rfl, rfl,
    ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

end UiMobile.KotlinJvmVerification
