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
import AnchorsSliderJvmSemantics
import KotlinJvmBytecode
import models.SliderAndAnchorsModel
import theorems.SliderAndAnchorsModelTheorems

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SliderAndAnchorsModel
open UiMobile.AnchorsSliderJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Target Lambda Signatures & Active-Group Composer Heap -/

def lsLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$1:(Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def lsLam4Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$4:(Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def lsLam800Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$8$0$0:(Ljava/lang/String;Lkotlin/ranges/ClosedFloatingPointRange;ILjava/util/List;FLcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

def lsLam8000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$8$0$0$0:(Lkotlin/ranges/ClosedFloatingPointRange;ILjava/util/List;FLcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlin/jvm/functions/Function1;F)Z"

def lsLam8100Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.LabeledSlider$lambda$8$1$0$0:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;F)Lkotlin/Unit;"

def csLam425Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt._get_lambda__425768715_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def csLam199Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt._get_lambda_1992538633_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda execution inside a parent group. -/
def sliderLambdaInitHeap (u : LabeledSliderUserHeap := default) : LabeledSliderHeap :=
  { composer := Compose.startRestartGroup {} 0, user := u }

private def unboxChangedI32? : LabeledSliderVal → Option UInt32
  | .i32 n => some n
  | .boxedInt n => some n
  | _ => none

/-! ### Layered Fail-Closed Hooks Delegating to Real Lifted Bytecode -/

/-- Layer 0: base hooks for leaf methods (`<init>`, `<clinit>`, `IdentitySliderBijection$1` primitives,
    `stepsToTickFractions`, `lambda$1`, `lambda$4`, `lambda$2`, `lambda$9`, `lambda$8$0$0`,
    `ComposableSingletons` getters & empty lambdas). -/
def labeledSliderBaseHooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  mkLabeledSliderHooks liftedDescArity {}

/-- Layer 1: hooks for `IdentitySliderBijection$1` generic bridges (`valueToSlider_1`, `sliderToValue_1`),
    executing the real lifted primitive `valueToSlider` / `sliderToValue` bytecode. -/
def labeledSliderBijectionBridgeHooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  mkLabeledSliderHooks liftedDescArity
    { runIdValueToSlider := evalLiftedStatic labeledSliderBaseHooks 15
        LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_prog
      runIdSliderToValue := evalLiftedStatic labeledSliderBaseHooks 15
        LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_prog }

/-- Layer 2: hooks for `toSlider`/`toValue` (value overloads), executing the real lifted
    `IdentitySliderBijection$1` bridge methods. -/
def labeledSliderToValHooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  mkLabeledSliderHooks liftedDescArity
    { runIdValueToSliderBridge := evalLiftedStatic labeledSliderBijectionBridgeHooks 20
        LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_1_prog
      runIdSliderToValueBridge := evalLiftedStatic labeledSliderBijectionBridgeHooks 20
        LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_1_prog }

/-- Layer 3: hooks for `toSlider_1`/`toValue_1` (range overloads) and `setProgress` / `onValueChange` lambdas,
    executing the real lifted `toSlider` and `toValue` bytecode. -/
def labeledSliderRangeHooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  mkLabeledSliderHooks liftedDescArity
    { runToSliderVal := evalLiftedStatic labeledSliderToValHooks 25 LabeledSliderKt_toSlider_prog
      runToValueVal := evalLiftedStatic labeledSliderToValHooks 25 LabeledSliderKt_toValue_prog }

/-- Composable lambda dispatcher executing the real lifted `labelSlot` (`lambda$1` / `lambda$4`) and
    default empty `sliderOverlay` (`ComposableSingletons` `lambda$-425768715` / `lambda$1992538633`) bytecode,
    unboxing `java/lang/Integer` changed-flags passed through `Function2.invoke` (matching `LambdaMetafactory`),
    or emitting `.text target []` for caller-supplied custom slots. -/
def execLabeledSliderSlotLambda (target : String) (caps extraArgs : List LabeledSliderVal)
    (jh : Jvm.JvmHeap LabeledSliderExt) (hp : LabeledSliderHeap) :
    Option (Jvm.JvmHeap LabeledSliderExt × LabeledSliderHeap) :=
  if target == lsLam1Sig then
    match caps, extraArgs with
    | [lbl], [comp, chg] =>
      (unboxChangedI32? chg).bind fun n =>
        let st0 := Jvm.initJvmState [(0, lbl), (1, comp), (2, .i32 n)] (.i32 0) hp jh
        match Jvm.runJvmResFast labeledSliderBaseHooks 80 LabeledSliderKt_LabeledSlider_lambda_1_prog 0
            LabeledSliderKt_LabeledSlider_lambda_1_prog st0 with
        | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
        | none => none
    | _, _ => none
  else if target == lsLam4Sig then
    match caps, extraArgs with
    | [lbl], [comp, chg] =>
      (unboxChangedI32? chg).bind fun n =>
        let st0 := Jvm.initJvmState [(0, lbl), (1, comp), (2, .i32 n)] (.i32 0) hp jh
        match Jvm.runJvmResFast labeledSliderBaseHooks 80 LabeledSliderKt_LabeledSlider_lambda_4_prog 0
            LabeledSliderKt_LabeledSlider_lambda_4_prog st0 with
        | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
        | none => none
    | _, _ => none
  else if target == csLam425Sig then
    match caps, extraArgs with
    | [], [comp, chg] =>
      (unboxChangedI32? chg).bind fun n =>
        let st0 := Jvm.initJvmState [(0, comp), (1, .i32 n)] (.i32 0) hp jh
        match Jvm.runJvmResFast labeledSliderBaseHooks 50
            ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog 0
            ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog st0 with
        | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
        | none => none
    | _, _ => none
  else if target == csLam199Sig then
    match caps, extraArgs with
    | [], [comp, chg] =>
      (unboxChangedI32? chg).bind fun n =>
        let st0 := Jvm.initJvmState [(0, comp), (1, .i32 n)] (.i32 0) hp jh
        match Jvm.runJvmResFast labeledSliderBaseHooks 50
            ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog 0
            ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog st0 with
        | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
        | none => none
    | _, _ => none
  else if target.isEmpty then none
  else some (jh, emitNode hp (.text target []))

/-- Layer 4: hooks for generic `LabeledSlider_1_prog`, executing real lifted `stepsToTickFractions`,
    `toSlider` (value & range), `ComposableSingletons.getLambda$1992538633`, and slot lambdas end-to-end. -/
def labeledSliderGenericHooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  mkLabeledSliderHooks liftedDescArity
    { runToSliderVal := evalLiftedStatic labeledSliderToValHooks 25 LabeledSliderKt_toSlider_prog
      runToSliderRange := evalLiftedStatic labeledSliderRangeHooks 40 LabeledSliderKt_toSlider_1_prog
      runStepsToTickFractions := evalLiftedStatic labeledSliderBaseHooks 200 LabeledSliderKt_stepsToTickFractions_prog
      runGetLambda199 := evalLiftedStatic labeledSliderBaseHooks 15
        ComposableSingletons_LabeledSliderKt_getLambda_1992538633_ComposeLife_ui_mobile_prog
      invokeComposable := execLabeledSliderSlotLambda }

/-- Layer 5: hooks for `Float` overload `LabeledSlider_prog`, executing real lifted
    `getIdentitySliderBijection`, `ComposableSingletons.getLambda$-425768715`, and generic
    `LabeledSlider_1_prog` end-to-end. -/
def labeledSliderFloatHooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap :=
  mkLabeledSliderHooks liftedDescArity
    { runGetIdentityBijection := evalLiftedStatic labeledSliderBaseHooks 20
        LabeledSliderKt_getIdentitySliderBijection_prog
      runGetLambda425 := evalLiftedStatic labeledSliderBaseHooks 15
        ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog
      runGenericLabeledSlider := evalLiftedVoidStatic labeledSliderGenericHooks 1500
        LabeledSliderKt_LabeledSlider_1_prog
      invokeComposable := execLabeledSliderSlotLambda }

/-! ### 1. `ComposableSingletons$LabeledSliderKt` Theorems (6 `*_prog`s) -/

theorem composableSingletons_labeledSlider_equiv :
    let csCls := "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$LabeledSliderKt"
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 10 ComposableSingletons_LabeledSliderKt_init_prog
        (initComposeState [(0, .ext (.user .composableSingletonsInstance))]) =
        some (.unit, endSt)) ∧
    (∃ stClinit stG1 stG1Cached stG2 stG2Cached stL1 stL2,
      Jvm.runJvmRes labeledSliderBaseHooks 40 ComposableSingletons_LabeledSliderKt_clinit_prog
        (initComposeState []) = some (.unit, stClinit) ∧
      let jhLazy : Jvm.JvmHeap LabeledSliderExt :=
        { stClinit.jvmHeap with
          statics := (csCls, "lambda$-425768715", .null) ::
            (csCls, "lambda$1992538633", .null) :: stClinit.jvmHeap.statics }
      Jvm.runJvmRes labeledSliderBaseHooks 20
        ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog
        (initComposeState [(0, .ext (.user .composableSingletonsInstance))] stClinit.heap jhLazy) =
        some (.ext (.composableLambda 3869198581 csLam425Sig 0 2), stG1) ∧
      Jvm.runJvmRes labeledSliderBaseHooks 10
        ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog
        (initComposeState [(0, .ext (.user .composableSingletonsInstance))] stG1.heap stG1.jvmHeap) =
        some (.ext (.composableLambda 3869198581 csLam425Sig 0 2), stG1Cached) ∧
      Jvm.runJvmRes labeledSliderBaseHooks 20
        ComposableSingletons_LabeledSliderKt_getLambda_1992538633_ComposeLife_ui_mobile_prog
        (initComposeState [(0, .ext (.user .composableSingletonsInstance))] stG1.heap stG1.jvmHeap) =
        some (.ext (.composableLambda 1992538633 csLam199Sig 1 2), stG2) ∧
      Jvm.runJvmRes labeledSliderBaseHooks 10
        ComposableSingletons_LabeledSliderKt_getLambda_1992538633_ComposeLife_ui_mobile_prog
        (initComposeState [(0, .ext (.user .composableSingletonsInstance))] stG2.heap stG2.jvmHeap) =
        some (.ext (.composableLambda 1992538633 csLam199Sig 1 2), stG2Cached) ∧
      Jvm.runJvmRes labeledSliderBaseHooks 40
        ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] sliderLambdaInitHeap) =
        some (.ext .unitObj, stL1) ∧
      stL1.heap.rootNodes = [] ∧
      Jvm.runJvmRes labeledSliderBaseHooks 40
        ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] sliderLambdaInitHeap) =
        some (.ext .unitObj, stL2) ∧
      stL2.heap.rootNodes = []) :=
  ⟨⟨_, rfl⟩, ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### 2. `IdentitySliderBijection$1` & `SliderBijection` Helpers (10 `*_prog`s) -/

theorem identitySliderBijection_and_helpers_equiv (x lo hi : Float32) :
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 10 LabeledSliderKt_IdentitySliderBijection_1_init_prog
        (initComposeState [(0, .ext (.user .identityBijection))]) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 10 LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .f32 x)]) =
        some (.f32 (identitySliderBijection.valueToSlider x), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 10 LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .f32 x)]) =
        some (.ext (.user (.boxedFloat (identitySliderBijection.sliderToValue x))), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBijectionBridgeHooks 20 LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_1_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .ext (.user (.boxedFloat x)))]) =
        some (.f32 (identitySliderBijection.valueToSlider x), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBijectionBridgeHooks 20 LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_1_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .f32 x)]) =
        some (.ext (.user (.boxedFloat (identitySliderBijection.sliderToValue x))), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 20 LabeledSliderKt_getIdentitySliderBijection_prog
        (initComposeState [(0, .ext (.user .floatCompanion))]) =
        some (.ext (.user .identityBijection), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderToValHooks 25 LabeledSliderKt_toSlider_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .ext (.user (.boxedFloat x)))]) =
        some (.f32 (identitySliderBijection.toSlider x), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderToValHooks 25 LabeledSliderKt_toValue_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .f32 x)]) =
        some (.ext (.user (.boxedFloat (identitySliderBijection.toValue x))), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderRangeHooks 40 LabeledSliderKt_toSlider_1_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .ext (.user (.closedFloatRange lo hi)))]) =
        some (.ext (.user (.closedFloatRange
          (identitySliderBijection.rangeToSlider lo hi).1
          (identitySliderBijection.rangeToSlider lo hi).2)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderRangeHooks 40 LabeledSliderKt_toValue_1_prog
        (initComposeState [(0, .ext (.user .identityBijection)), (1, .ext (.user (.closedFloatRange lo hi)))]) =
        some (.ext (.user (.closedFloatRange
          (identitySliderBijection.rangeToValue lo hi).1
          (identitySliderBijection.rangeToValue lo hi).2)), endSt)) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-! ### 3. `stepsToTickFractions` Universal Loop Verification (1 `*_prog`) -/

private theorem stepFast_iload {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc k : Nat} {prog rest : List Jvm.JvmInstr} {v : Jvm.JvmVal Ext}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (hl : locs k = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iload k :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  have hs : Jvm.stepInstr hooks (.iload k) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
    rw [← hl]; rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) hs rfl

private theorem stepFast_aload {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc k : Nat} {prog rest : List Jvm.JvmInstr} {v : Jvm.JvmVal Ext}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (hl : locs k = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.aload k :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  have hs : Jvm.stepInstr hooks (.aload k) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
    rw [← hl]; rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) hs rfl

private theorem stepFast_istore {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc k : Nat} {prog rest : List Jvm.JvmInstr} {v : UInt32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.istore k :: rest) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, Jvm.setLocal locs k (.i32 v), jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_astore {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc k : Nat} {prog rest : List Jvm.JvmInstr} {v : Jvm.JvmVal Ext}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.astore k :: rest) ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, Jvm.setLocal locs k v, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_iconst {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {c : UInt32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iconst c :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .i32 c :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_iadd {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {a b : UInt32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iadd :: rest) ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_i2f {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {a : UInt32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.i2f :: rest) ⟨pc, .i32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .f32 (Jvm.i32ToFloat32 a) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_fdiv {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {a b : Float32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.fdiv :: rest) ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .f32 (a / b) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_swap_ref_ext {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc addr : Nat} {prog rest : List Jvm.JvmInstr} {e : Ext}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.swap :: rest) ⟨pc, .heapRef addr :: .ext e :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .ext e :: .heapRef addr :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_pop_i32 {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {c : UInt32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.pop :: rest) ⟨pc, .i32 c :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_iinc {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc k : Nat} {delta : Int32} {prog rest : List Jvm.JvmInstr} {v : UInt32}
    {stk : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (hl : locs k = .i32 v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iinc k delta :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      ⟨pc + 1, stk, Jvm.setLocal locs k (.i32 (v + delta.toUInt32)), jh, hp⟩ := by
  have hs : Jvm.stepInstr hooks (.iinc k delta) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, Jvm.setLocal locs k (.i32 (v + delta.toUInt32)), jh, hp⟩) := by
    change (match (locs k).asI32? with
      | some cur =>
        Sum.inl (some (⟨pc + 1, stk, Jvm.setLocal locs k (.i32 (cur + delta.toUInt32)), jh, hp⟩ :
          Jvm.JvmState Ext Heap))
      | none => Sum.inr none) = _
    rw [hl]
    rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) hs rfl

private theorem stepFast_floatValueOf_base
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {v : Float32}
    {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap} :
    Jvm.runJvmResFast labeledSliderBaseHooks (f + 1) prog pc
      (.invokestatic "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;" :: rest)
      ⟨pc, .f32 v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast labeledSliderBaseHooks f prog (pc + 1) rest
      ⟨pc + 1, .ext (.user (.boxedFloat v)) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderBaseHooks) rfl (fun h => by cases h.1) rfl rfl

private theorem stepFast_arrayListAdd_base
    {f pc listAddr arrAddr : Nat} {prog rest : List Jvm.JvmInstr}
    {elem : LabeledSliderVal} {elems : Array LabeledSliderVal}
    {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap}
    (hLst : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hArr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hRef : elem.isRef = true) :
    Jvm.runJvmResFast labeledSliderBaseHooks (f + 1) prog pc
      (.invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" :: rest)
      ⟨pc, elem :: .heapRef listAddr :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast labeledSliderBaseHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 1 :: stk, locs, jh.set arrAddr (.objArray "java/lang/Object" (elems.push elem)), hp⟩ :=
  Jvm.runJvmResFast_invokevirtual_step labeledSliderBaseHooks
    (mkLabeledSliderHooks_stepInvokeVirtual_arrayListAdd liftedDescArity {} hLst hArr hRef)

private theorem stepFast_checkcast_list_base
    {f pc listAddr arrAddr : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap}
    (hLst : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])) :
    Jvm.runJvmResFast labeledSliderBaseHooks (f + 1) prog pc
      (.checkcast "java/util/List" :: rest)
      ⟨pc, .heapRef listAddr :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast labeledSliderBaseHooks f prog (pc + 1) rest
      ⟨pc + 1, .heapRef listAddr :: stk, locs, jh, hp⟩ := by
  have hsub : labeledSliderBaseHooks.isSubtypeOf = Jvm.defaultIsSubtypeOf := rfl
  have hmatch : Jvm.HeapObj.matchesType Jvm.defaultIsSubtypeOf "java/util/List"
      (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)] : Jvm.HeapObj LabeledSliderExt) = true := rfl
  have hs : Jvm.stepInstr labeledSliderBaseHooks (.checkcast "java/util/List")
      ⟨pc, .heapRef listAddr :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .heapRef listAddr :: stk, locs, jh, hp⟩) := by
    unfold Jvm.stepInstr
    simp [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, hLst, hsub, hmatch]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderBaseHooks) rfl (fun h => by cases h.1) hs rfl

private theorem stepsToTickFractions_loop_inv (steps : Nat) (hBound : steps + 2 < 2 ^ 31) :
    ∀ (rem : Nat) (i : Nat) (_hSum : i + rem = steps + 2)
      (elems : Array LabeledSliderVal)
      (locs : Nat → LabeledSliderVal)
      (_hLoc0 : locs 0 = .i32 (UInt32.ofNat steps))
      (_hLoc1 : locs 1 = .i32 (UInt32.ofNat (steps + 2)))
      (_hLoc2 : locs 2 = .heapRef 1)
      (_hLoc3 : locs 3 = .i32 (UInt32.ofNat i))
      (jh : Jvm.JvmHeap LabeledSliderExt)
      (_hArr : jh.get? 0 = some (.objArray "java/lang/Object" elems))
      (_hLst : jh.get? 1 = some (.instance "java/util/ArrayList" [("arr", .heapRef 0)])),
      ∃ endSt,
        Jvm.runJvmResFast labeledSliderBaseHooks (rem * 25 + 10)
          LabeledSliderKt_stepsToTickFractions_prog 15
          (LabeledSliderKt_stepsToTickFractions_prog.drop 15)
          ⟨15, [], locs, jh, default⟩ = some (.heapRef 1, endSt) ∧
        endSt.jvmHeap.get? 0 = some (.objArray "java/lang/Object"
          (elems ++ ((List.range rem).map fun k =>
            .ext (.user (.boxedFloat
              (Jvm.i32ToFloat32 (UInt32.ofNat (i + k)) / Jvm.i32ToFloat32 (UInt32.ofNat (steps + 1)))))).toArray)) ∧
        endSt.jvmHeap.get? 1 = some (.instance "java/util/ArrayList" [("arr", .heapRef 0)]) := by
  intro rem
  induction rem with
  | zero =>
    intro i hSum elems locs _ hLoc1 hLoc2 hLoc3 jh hArr hLst
    have hi : i = steps + 2 := by omega
    subst hi
    have hsle : ((UInt32.ofNat (steps + 2)).toBitVec.sle (UInt32.ofNat (steps + 2)).toBitVec) = true := by
      rw [BitVec.sle_iff_toInt_le]; omega
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks (9 + 1) _ 15
      (.iload 3 :: .iload 1 :: .if_icmpge 40 :: _) _ = _ ∧ _
    rw [stepFast_iload labeledSliderBaseHooks hLoc3]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks (8 + 1) _ 16 (.iload 1 :: .if_icmpge 40 :: _) _ = _ ∧ _
    rw [stepFast_iload labeledSliderBaseHooks hLoc1]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks (7 + 1) _ 17 (.if_icmpge 40 :: _) _ = _ ∧ _
    rw [Jvm.runJvmResFast_at_branch_cons labeledSliderBaseHooks (hbr := rfl)]
    simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch,
      Jvm.JvmVal.asI32?, hsle, ↓reduceIte]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks (6 + 1) _ 40
      (.aload 2 :: .checkcast "java/util/List" :: .areturn :: []) _ = _ ∧ _
    rw [stepFast_aload labeledSliderBaseHooks hLoc2]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks (5 + 1) _ 41
      (.checkcast "java/util/List" :: .areturn :: []) _ = _ ∧ _
    rw [stepFast_checkcast_list_base hLst]
    refine ⟨⟨42, [.heapRef 1], locs, jh, default⟩, rfl, ?_, hLst⟩
    simp [hArr]
  | succ rem ih =>
    intro i hSum elems locs hLoc0 hLoc1 hLoc2 hLoc3 jh hArr hLst
    have hltNat : i < steps + 2 := by omega
    have hiBound : i < 2 ^ 31 := by omega
    have hsleF : ((UInt32.ofNat (steps + 2)).toBitVec.sle (UInt32.ofNat i).toBitVec) = false := by
      rw [Bool.eq_false_iff]
      intro hle
      rw [BitVec.sle_iff_toInt_le] at hle
      have h1 : (UInt32.ofNat i).toBitVec.toInt = (i : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp; omega
      have h2 : (UInt32.ofNat (steps + 2)).toBitVec.toInt = ((steps + 2 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp; omega
      omega
    have hFuel : (rem + 1) * 25 + 10 = rem * 25 + 10 + 25 := by omega
    rw [hFuel]
    let fVal : Float32 := Jvm.i32ToFloat32 (UInt32.ofNat i) / Jvm.i32ToFloat32 (UInt32.ofNat (steps + 1))
    let locs4 := Jvm.setLocal locs 4 (.i32 (UInt32.ofNat i))
    let locs5 := Jvm.setLocal locs4 5 (.i32 (UInt32.ofNat i))
    let locs7 := Jvm.setLocal locs5 7 (.heapRef 1)
    let locs6 := Jvm.setLocal locs7 6 (.i32 0)
    have hStepsPlus1 : UInt32.ofNat steps + 1 = UInt32.ofNat (steps + 1) := by simp [UInt32.ofNat_add]
    have hiPlus1 : UInt32.ofNat i + (1 : Int32).toUInt32 = UInt32.ofNat (i + 1) := by
      change UInt32.ofNat i + 1 = UInt32.ofNat (i + 1); simp [UInt32.ofNat_add]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks ((rem * 25 + 10 + 24) + 1) _ 15
      (.iload 3 :: .iload 1 :: .if_icmpge 40 :: _) _ = _ ∧ _
    rw [stepFast_iload labeledSliderBaseHooks hLoc3]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks ((rem * 25 + 10 + 23) + 1) _ 16
      (.iload 1 :: .if_icmpge 40 :: _) _ = _ ∧ _
    rw [stepFast_iload labeledSliderBaseHooks hLoc1]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks ((rem * 25 + 10 + 22) + 1) _ 17
      (.if_icmpge 40 :: _) _ = _ ∧ _
    rw [Jvm.runJvmResFast_at_branch_cons labeledSliderBaseHooks (hbr := rfl)]
    simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch,
      Jvm.JvmVal.asI32?, hsleF, Bool.false_eq_true, ↓reduceIte]
    change ∃ endSt, Jvm.runJvmResFast labeledSliderBaseHooks ((rem * 25 + 10 + 21) + 1) _ 18
      (.iload 3 :: .istore 4 :: .aload 2 :: .iload 4 :: .istore 5 :: .astore 7 :: .iconst 0 :: .istore 6 ::
       .iload 5 :: .i2f :: .iload 0 :: .iconst 1 :: .iadd :: .i2f :: .fdiv ::
       .invokestatic "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;" ::
       .aload 7 :: .swap :: .invokevirtual "java/util/ArrayList" "add" "(Ljava/lang/Object;)Z" ::
       .pop :: .iinc 3 1 :: .goto 15 :: _) _ = _ ∧ _
    rw [stepFast_iload labeledSliderBaseHooks hLoc3]
    rw [stepFast_istore labeledSliderBaseHooks]
    rw [stepFast_aload labeledSliderBaseHooks (by simp [locs4, Jvm.setLocal, hLoc2] : locs4 2 = .heapRef 1)]
    rw [stepFast_iload labeledSliderBaseHooks (by simp [locs4, Jvm.setLocal] : locs4 4 = .i32 (UInt32.ofNat i))]
    rw [stepFast_istore labeledSliderBaseHooks]
    rw [stepFast_astore labeledSliderBaseHooks]
    rw [stepFast_iconst labeledSliderBaseHooks]
    rw [stepFast_istore labeledSliderBaseHooks]
    rw [stepFast_iload labeledSliderBaseHooks (by simp [locs6, locs7, locs5, Jvm.setLocal] : locs6 5 = .i32 (UInt32.ofNat i))]
    rw [stepFast_i2f labeledSliderBaseHooks]
    rw [stepFast_iload labeledSliderBaseHooks (by simp [locs6, locs7, locs5, locs4, Jvm.setLocal, hLoc0] : locs6 0 = .i32 (UInt32.ofNat steps))]
    rw [stepFast_iconst labeledSliderBaseHooks]
    rw [stepFast_iadd labeledSliderBaseHooks]
    rw [hStepsPlus1]
    rw [stepFast_i2f labeledSliderBaseHooks]
    rw [stepFast_fdiv labeledSliderBaseHooks]
    rw [stepFast_floatValueOf_base]
    rw [stepFast_aload labeledSliderBaseHooks (by simp [locs6, locs7, Jvm.setLocal] : locs6 7 = .heapRef 1)]
    rw [stepFast_swap_ref_ext labeledSliderBaseHooks]
    rw [stepFast_arrayListAdd_base hLst hArr rfl]
    rw [stepFast_pop_i32 labeledSliderBaseHooks]
    rw [stepFast_iinc labeledSliderBaseHooks (by simp [locs6, locs7, locs5, locs4, Jvm.setLocal, hLoc3] : locs6 3 = .i32 (UInt32.ofNat i))]
    rw [hiPlus1]
    rw [Jvm.runJvmResFast_goto (hooks := labeledSliderBaseHooks)]
    let jh' := jh.set 0 (.objArray "java/lang/Object" (elems.push (.ext (.user (.boxedFloat fVal)))))
    let locsNext := Jvm.setLocal locs6 3 (.i32 (UInt32.ofNat (i + 1)))
    have hArr' : jh'.get? 0 = some (.objArray "java/lang/Object" (elems.push (.ext (.user (.boxedFloat fVal))))) :=
      Jvm.jvmHeap_get?_set_self hArr
    have hLst' : jh'.get? 1 = some (.instance "java/util/ArrayList" [("arr", .heapRef 0)]) := by
      dsimp only [jh']
      rw [Jvm.jvmHeap_get?_set_ne jh _ (by decide)]
      exact hLst
    have ⟨endSt, hRun, hEndArr, hEndLst⟩ :=
      ih (i + 1) (by omega) (elems.push (.ext (.user (.boxedFloat fVal)))) locsNext
        (by simp [locsNext, locs6, locs7, locs5, locs4, Jvm.setLocal, hLoc0])
        (by simp [locsNext, locs6, locs7, locs5, locs4, Jvm.setLocal, hLoc1])
        (by simp [locsNext, locs6, locs7, locs5, locs4, Jvm.setLocal, hLoc2])
        (by simp [locsNext, Jvm.setLocal])
        jh' hArr' hLst'
    refine ⟨endSt, hRun, ?_, hEndLst⟩
    rw [hEndArr]
    congr 1
    congr 1
    simp only [Array.push_eq_append, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.add_zero, Array.append_assoc, Nat.succ_eq_add_one]
    have hMapEq : ((List.range rem).map fun x =>
        (Jvm.JvmVal.ext (.user (.boxedFloat
          (Jvm.i32ToFloat32 (UInt32.ofNat (i + 1 + x)) / Jvm.i32ToFloat32 (UInt32.ofNat (steps + 1))))) : LabeledSliderVal)) =
        ((List.range rem).map fun x =>
        (Jvm.JvmVal.ext (.user (.boxedFloat
          (Jvm.i32ToFloat32 (UInt32.ofNat (i + (x + 1))) / Jvm.i32ToFloat32 (UInt32.ofNat (steps + 1))))) : LabeledSliderVal)) := by
      congr 1
      funext x
      have hx : i + 1 + x = i + (x + 1) := by omega
      rw [hx]
    rw [hMapEq]
    congr 1
    show #[Jvm.JvmVal.ext (ComposeExt.user (LabeledSliderUserExt.boxedFloat fVal))] ++ _ = _
    simp [fVal]

/-- `stepsToTickFractions(steps)` returns `[]` for `steps = 0`, and a `List<Float>` of exact length `steps + 2`
    containing `[i.toFloat() / (steps + 1).toFloat() | i ∈ 0..steps+1]` for all `0 < steps` with `steps + 2 < 2^31`. -/
theorem stepsToTickFractions_equiv (steps : Nat) (hBound : steps + 2 < 2 ^ 31) :
    ∃ addr endSt,
      Jvm.runJvmRes labeledSliderBaseHooks ((steps + 2) * 25 + 23) LabeledSliderKt_stepsToTickFractions_prog
        (initComposeState [(0, .i32 (UInt32.ofNat steps))]) = some (.heapRef addr, endSt) ∧
      readBoxedFloatList? endSt.jvmHeap addr = some (stepsToTickFractions steps) := by
  cases steps with
  | zero =>
    exact ⟨1, _, rfl, rfl⟩
  | succ k =>
    have hNeZero : (UInt32.ofNat (k + 1) == 0) = false := by
      rw [Bool.eq_false_iff]
      intro h
      have h1 : UInt32.ofNat (k + 1) = 0 := eq_of_beq h
      have h2 : (UInt32.ofNat (k + 1)).toNat = k + 1 :=
        UInt32.toNat_ofNat_of_lt (by change k + 1 < 2 ^ 32; omega)
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h1, h0] at h2
      omega
    have hNonNeg : ((UInt32.ofNat (k + 1 + 2)).toBitVec.slt 0#32) = false := by
      rw [Bool.eq_false_iff]
      intro hlt
      rw [BitVec.slt_iff_toInt_lt] at hlt
      have h1 : (UInt32.ofNat (k + 1 + 2)).toBitVec.toInt = ((k + 1 + 2 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp; omega
      have h0 : (0#32).toInt = 0 := rfl
      omega
    let st0 : Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
      initComposeState [(0, .i32 (UInt32.ofNat (k + 1)))] (hp := default)
    have hAdd2 : UInt32.ofNat (k + 1) + 2 = UInt32.ofNat (k + 1 + 2) := by simp [UInt32.ofNat_add]
    let jhInit : Jvm.JvmHeap LabeledSliderExt :=
      { objects := #[.objArray "java/lang/Object" #[], .instance "java/util/ArrayList" [("arr", .heapRef 0)]] }
    let locsInit :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat (k + 1 + 2)))) 2 (.heapRef 1))
        3 (.i32 0)
    have hFuelSplit : (k + 1 + 2) * 25 + 23 = ((k + 1 + 2) * 25 + 10) + 13 := by omega
    have hPre : Jvm.runJvmResFast labeledSliderBaseHooks ((k + 1 + 2) * 25 + 23)
        LabeledSliderKt_stepsToTickFractions_prog 0 LabeledSliderKt_stepsToTickFractions_prog st0 =
        Jvm.runJvmResFast labeledSliderBaseHooks ((k + 1 + 2) * 25 + 10)
          LabeledSliderKt_stepsToTickFractions_prog 15 (LabeledSliderKt_stepsToTickFractions_prog.drop 15)
          ⟨15, [], locsInit, jhInit, default⟩ := by
      rw [hFuelSplit]
      change Jvm.runJvmResFast labeledSliderBaseHooks (((k + 1 + 2) * 25 + 10 + 12) + 1) _ 0
        (.iload 0 :: .ifne 4 :: _) ⟨0, [], st0.locals, {}, default⟩ = _
      rw [stepFast_iload labeledSliderBaseHooks (by rfl : st0.locals 0 = .i32 (UInt32.ofNat (k + 1)))]
      change Jvm.runJvmResFast labeledSliderBaseHooks (((k + 1 + 2) * 25 + 10 + 11) + 1) _ 1 (.ifne 4 :: _) _ = _
      rw [Jvm.runJvmResFast_at_branch_cons labeledSliderBaseHooks (hbr := rfl)]
      simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch,
        show labeledSliderBaseHooks.isZero? (.i32 (UInt32.ofNat (k + 1))) = some (UInt32.ofNat (k + 1) == 0) from rfl,
        hNeZero, Bool.false_eq_true, ↓reduceIte]
      change Jvm.runJvmResFast labeledSliderBaseHooks (((k + 1 + 2) * 25 + 10 + 10) + 1) _ 4
        (.iload 0 :: .iconst 2 :: .iadd :: .istore 1 :: .newClass "java/util/ArrayList" :: .dup ::
         .iload 1 :: .invokespecial "java/util/ArrayList" "<init>" "(I)V" :: .astore 2 ::
         .iconst 0 :: .istore 3 :: _) _ = _
      rw [stepFast_iload labeledSliderBaseHooks (by rfl : st0.locals 0 = .i32 (UInt32.ofNat (k + 1)))]
      rw [stepFast_iconst labeledSliderBaseHooks]
      rw [stepFast_iadd labeledSliderBaseHooks]
      rw [hAdd2]
      rw [stepFast_istore labeledSliderBaseHooks]
      rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderBaseHooks) rfl (fun h => by cases h.1) rfl rfl]
      rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderBaseHooks) rfl (fun h => by cases h.1) rfl rfl]
      rw [stepFast_iload labeledSliderBaseHooks (by simp [Jvm.setLocal] :
        Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat (k + 1 + 2))) 1 = .i32 (UInt32.ofNat (k + 1 + 2)))]
      have hsInit : Jvm.stepInstr labeledSliderBaseHooks
          (.invokespecial "java/util/ArrayList" "<init>" "(I)V")
          ⟨11, [.i32 (UInt32.ofNat (k + 1 + 2)), .allocRef "java/util/ArrayList", .allocRef "java/util/ArrayList"],
            Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat (k + 1 + 2))), {}, default⟩ =
          Sum.inl (some ⟨12, [.heapRef 1], Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat (k + 1 + 2))), jhInit, default⟩) := by
        change (if (UInt32.ofNat (k + 1 + 2)).toBitVec.slt 0#32 then Sum.inr none
          else Sum.inl (some (⟨12, [.heapRef 1], Jvm.setLocal st0.locals 1 (.i32 (UInt32.ofNat (k + 1 + 2))),
            jhInit, default⟩ : Jvm.JvmState LabeledSliderExt LabeledSliderHeap))) = _
        simp only [hNonNeg, Bool.false_eq_true, ↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderBaseHooks) rfl (fun h => by cases h.1) hsInit rfl]
      rw [stepFast_astore labeledSliderBaseHooks]
      rw [stepFast_iconst labeledSliderBaseHooks]
      rw [stepFast_istore labeledSliderBaseHooks]
      rfl
    have ⟨endSt, hLoop, hEndArr, hEndLst⟩ :=
      stepsToTickFractions_loop_inv (k + 1) hBound (k + 1 + 2) 0 (by omega) #[] locsInit
        (by simp [locsInit, st0, initComposeState, Jvm.initJvmState, Jvm.setLocal])
        (by simp [locsInit, Jvm.setLocal])
        (by simp [locsInit, Jvm.setLocal])
        (by simp [locsInit, Jvm.setLocal])
        jhInit rfl rfl
    have hTotal : Jvm.runJvmResFast labeledSliderBaseHooks ((k + 1 + 2) * 25 + 23)
        LabeledSliderKt_stepsToTickFractions_prog 0 LabeledSliderKt_stepsToTickFractions_prog st0 =
        some (.heapRef 1, endSt) :=
      hPre.trans hLoop
    refine ⟨1, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hTotal, ?_⟩
    simp only [readBoxedFloatList?, hEndLst, hEndArr, List.find?, beq_self_eq_true, Option.map_some,
      Array.empty_append]
    have hMapGen : ∀ (g : LabeledSliderVal → Option Float32)
        (_hg : ∀ f, g (.ext (.user (.boxedFloat f))) = some f) (l : List Nat),
        (l.map fun x =>
          (Jvm.JvmVal.ext (.user (.boxedFloat
            (Jvm.i32ToFloat32 (UInt32.ofNat x) / Jvm.i32ToFloat32 (UInt32.ofNat (k + 1 + 1))))) : LabeledSliderVal)).mapM g =
        some (l.map fun x =>
          Jvm.i32ToFloat32 (UInt32.ofNat x) / Jvm.i32ToFloat32 (UInt32.ofNat (k + 1 + 1))) := by
      intro g hg l
      induction l with
      | nil => rfl
      | cons a as ihL => simp only [List.map_cons, List.mapM_cons, hg, ihL, bind, Option.bind_some, pure]
    simpa only [stepsToTickFractions, stepsToTickFractionsRat, Nat.zero_add, beq_iff_eq,
      Nat.add_one_ne_zero, Bool.or_true, ↓reduceIte, List.map_map, Function.comp_def] using
      hMapGen _ (fun _ => rfl) (List.range (k + 1 + 2))

/-! ### 4. Default Label Slot, Semantics, `onValueChange` Adapter, and Recompose Lambdas (6 `*_prog`s) -/

theorem labeledSlider_slot_and_recompose_lambdas_equiv
    (label : String) (v rStart rEnd : Float32) (steps changed changed1 defMask : UInt32)
    (enabled : Bool) (colorsTag : String) :
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 80 LabeledSliderKt_LabeledSlider_lambda_1_prog
        (initComposeState [(0, .str label), (1, .ext .composer), (2, .i32 0)] sliderLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text label [.fillMaxWidth none]]) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 80 LabeledSliderKt_LabeledSlider_lambda_4_prog
        (initComposeState [(0, .str label), (1, .ext .composer), (2, .i32 0)] sliderLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text label [.fillMaxWidth none]]) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 30 LabeledSliderKt_LabeledSlider_lambda_2_prog
        (initComposeState
          [(0, .str label), (1, .f32 v), (2, .ext (.lambda "onValueChange" 0 1)),
           (3, .ext (.modifier [])), (4, .i32 (if enabled then 1 else 0)),
           (5, .ext (.user (.closedFloatRange rStart rEnd))), (6, .ext (.user .identityBijection)),
           (7, .i32 steps), (8, .null), (9, .ext .interactionSource),
           (10, .ext (.user (.sliderColors colorsTag))),
           (11, .ext (.lambda "labelSlot" 1 2)), (12, .ext (.lambda "sliderOverlay" 2 2)),
           (13, .i32 changed), (14, .i32 changed1), (15, .i32 defMask), (16, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 30 LabeledSliderKt_LabeledSlider_lambda_9_prog
        (initComposeState
          [(0, .str label), (1, .ext (.user (.boxedFloat v))), (2, .ext (.lambda "onValueChange" 0 1)),
           (3, .ext (.user (.closedFloatRange rStart rEnd))), (4, .ext (.user .identityBijection)),
           (5, .ext (.modifier [])), (6, .i32 (if enabled then 1 else 0)),
           (7, .i32 steps), (8, .null), (9, .ext .interactionSource),
           (10, .ext (.user (.sliderColors colorsTag))),
           (11, .ext (.lambda "labelSlot" 1 2)), (12, .ext (.lambda "sliderOverlay" 2 2)),
           (13, .i32 changed), (14, .i32 changed1), (15, .i32 defMask), (16, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderRangeHooks 30 LabeledSliderKt_LabeledSlider_lambda_8_1_0_0_prog
        (initComposeState
          [(0, .ext (.lambda "onValueChange" 0 1)), (1, .ext (.user .identityBijection)), (2, .f32 v)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.onValueChangeCalls = [v]) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderBaseHooks 30 LabeledSliderKt_LabeledSlider_lambda_8_0_0_prog
        (initComposeState
          [(0, .str label), (1, .ext (.user (.closedFloatRange rStart rEnd))), (2, .i32 steps),
           (3, .heapRef 0), (4, .f32 v), (5, .ext (.user .identityBijection)),
           (6, .ext (.lambda "onValueChange" 0 1)), (7, .ext (.user .semanticsReceiver))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentDesc = some label ∧
      endSt.heap.user.setProgressLabel = some label ∧
      endSt.heap.user.setProgressAction = some lsLam8000Sig) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-! ### 5. `setProgress` Semantics Action (`lambda$8$0$0$0`, 1 `*_prog`) -/

private theorem setProgress_step_coerceIn
    {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {v lo hi : Float32} {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap} (hRange : ¬(lo > hi)) :
    Jvm.runJvmResFast labeledSliderRangeHooks (f + 1) prog pc
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: rest)
      ⟨pc, .f32 hi :: .f32 lo :: .f32 v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast labeledSliderRangeHooks f prog (pc + 1) rest
      ⟨pc + 1, .f32 (coerceInFloat32 v lo hi) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_invokestatic_step labeledSliderRangeHooks
    (mkLabeledSliderHooks_stepInvokeStatic_coerceIn liftedDescArity _ hRange)

private theorem setProgress_step_fcmpg
    {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : Float32} {stk : List LabeledSliderVal} {locs : Nat → LabeledSliderVal}
    {jh : Jvm.JvmHeap LabeledSliderExt} {hp : LabeledSliderHeap} :
    Jvm.runJvmResFast labeledSliderRangeHooks (f + 1) prog pc (.fcmpg :: rest)
      ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast labeledSliderRangeHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 (if a < b then 4294967295 else if a == b then 0 else 1) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderRangeHooks) rfl (fun h => by cases h.1) rfl rfl

/-- Symbolic `setProgress` (`lambda$8$0$0$0`) verification for continuous sliders (`steps = 0`):
    clamps `targetValue` to `[rStart, rEnd]`, returns `false` (`0`) without calling `onValueChange` when
    unchanged (`resolved == sliderValue`), and calls `onValueChange(toValue(resolved))` returning `true` (`1`)
    otherwise — matching `runSetProgress` universally over all `rStart ≤ rEnd`, `sliderValue`, `targetValue`. -/
theorem labeledSlider_setProgress_continuous_equiv
    (rStart rEnd sliderValue targetValue : Float32)
    (hRange : decide (rStart > rEnd) = false) :
    let expected := runSetProgress identitySliderBijection rStart rEnd 0 [] sliderValue targetValue
    ∃ endSt,
      Jvm.runJvmRes labeledSliderRangeHooks 60 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange rStart rEnd))), (1, .i32 0), (2, .heapRef 0),
           (3, .f32 sliderValue), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 targetValue)]) =
        some (.i32 (if expected.changed then 1 else 0), endSt) ∧
      endSt.heap.user.onValueChangeCalls = expected.emittedValue.toList := by
  have hnotgt : ¬(rStart > rEnd) := of_decide_eq_false hRange
  let st0 : Jvm.JvmState LabeledSliderExt LabeledSliderHeap := initComposeState
    [(0, .ext (.user (.closedFloatRange rStart rEnd))), (1, .i32 0), (2, .heapRef 0),
     (3, .f32 sliderValue), (4, .ext (.user .identityBijection)),
     (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 targetValue)]
  let resolved := coerceInFloat32 targetValue rStart rEnd
  have hs1 : stepFastUntil labeledSliderRangeHooks 9 60 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
      LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog st0 =
      some (51, LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog.drop 9,
        ⟨9, [.f32 rEnd, .f32 rStart, .f32 targetValue], st0.locals, st0.jvmHeap, st0.heap⟩) := rfl
  let locs2 := Jvm.setLocal (Jvm.setLocal st0.locals 7 (.f32 resolved)) 8 (.f32 resolved)
  have hs2 : stepFastUntil labeledSliderRangeHooks 140 50 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 10
      (LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog.drop 10)
      ⟨10, [.f32 resolved], st0.locals, st0.jvmHeap, st0.heap⟩ =
      some (43, LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog.drop 140,
        ⟨140, [.f32 sliderValue, .f32 resolved], locs2, st0.jvmHeap, st0.heap⟩) := rfl
  have hCheck :
      (Jvm.runJvmResFast labeledSliderRangeHooks 60 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
          LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog st0).map
        (fun p => (p.1, p.2.heap.user.onValueChangeCalls)) =
      some (.i32 (if (runSetProgress identitySliderBijection rStart rEnd 0 [] sliderValue targetValue).changed
              then 1 else 0),
        (runSetProgress identitySliderBijection rStart rEnd 0 [] sliderValue targetValue).emittedValue.toList) := by
    rw [runJvmResFast_of_stepFastUntil labeledSliderRangeHooks 9 60 _ 0 _ _ _ _ _ hs1]
    change (Jvm.runJvmResFast labeledSliderRangeHooks (50 + 1) LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 9
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: _) _).map _ = _
    rw [setProgress_step_coerceIn hnotgt]
    change (Jvm.runJvmResFast labeledSliderRangeHooks 50 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 10
      (LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog.drop 10) _).map _ = _
    rw [runJvmResFast_of_stepFastUntil labeledSliderRangeHooks 140 50 _ 10 _ _ _ _ _ hs2]
    change (Jvm.runJvmResFast labeledSliderRangeHooks (42 + 1) LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 140
      (.fcmpg :: _) _).map _ = _
    rw [setProgress_step_fcmpg]
    by_cases hlt : resolved < sliderValue
    · have hneq : (resolved == sliderValue) = false := by
        cases hc : resolved.toModel.unpack.compare sliderValue.toModel.unpack with
        | none =>
          have : resolved.toModel.lt sliderValue.toModel = false := by
            change (resolved.toModel.unpack.compare sliderValue.toModel.unpack == some .lt) = false
            simp [hc]
          exact absurd hlt (by simp [LT.lt, Float32.lt, this])
        | some o =>
          cases o with
          | lt =>
            change (resolved.toModel.unpack.compare sliderValue.toModel.unpack == some .eq) = false
            simp [hc]
          | eq =>
            have : resolved.toModel.lt sliderValue.toModel = false := by
              change (resolved.toModel.unpack.compare sliderValue.toModel.unpack == some .lt) = false
              simp [hc]
            exact absurd hlt (by simp [LT.lt, Float32.lt, this])
          | gt =>
            change (resolved.toModel.unpack.compare sliderValue.toModel.unpack == some .eq) = false
            simp [hc]
      simp only [hlt, ↓reduceIte, runSetProgress, resolveSliderProgressValue,
        show ((0#32).slt (0 : UInt32).toBitVec) = false from rfl, Bool.false_eq_true, hneq,
        identitySliderBijection, id, Option.toList, resolved]
      rfl
    · by_cases heq : (resolved == sliderValue) = true
      · simp only [hlt, heq, ↓reduceIte, runSetProgress, resolveSliderProgressValue,
          show ((0#32).slt (0 : UInt32).toBitVec) = false from rfl, Bool.false_eq_true,
          Option.toList, resolved]
        rfl
      · have heqF : (resolved == sliderValue) = false := Bool.eq_false_iff.mpr heq
        simp only [hlt, heqF, Bool.false_eq_true, ↓reduceIte, runSetProgress, resolveSliderProgressValue,
          show ((0#32).slt (0 : UInt32).toBitVec) = false from rfl, identitySliderBijection, id,
          Option.toList, resolved]
        rfl
  cases hr : Jvm.runJvmResFast labeledSliderRangeHooks 60 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
      LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog st0 with
  | none => simp [hr] at hCheck
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hCheck
      rcases hCheck with ⟨rfl, hcalls⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hcalls⟩

/-- Discrete tick-snapping verification of `setProgress` (`lambda$8$0$0$0`) with `steps = 1`
    (ticks `[0.0f, 0.5f, 1.0f]`): exercises both `map { lerp(...) }` and `minByOrNull { abs(it - newValue) }`
    loops, snapping `0.4f → 0.5f` (emitting `0.5f` and returning `true`) and rejecting unchanged `0.5f`
    (returning `false` with no callback). -/
theorem labeledSlider_setProgress_discrete_ticks_equiv :
    let rStart := Float32.ofBits 0x00000000
    let rEnd := Float32.ofBits 0x3f800000
    let ticks := [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]
    let (listAddr, jh0) := allocBoxedFloatList {} ticks
    let target := Float32.ofBits 0x3ecccccd
    let half := Float32.ofBits 0x3f000000
    (∃ endSt,
      Jvm.runJvmRes labeledSliderRangeHooks 250 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange rStart rEnd))), (1, .i32 1), (2, .heapRef listAddr),
           (3, .f32 rStart), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 target)] default jh0) =
        some (.i32 1, endSt) ∧
      endSt.heap.user.onValueChangeCalls = [half]) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSliderRangeHooks 250 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange rStart rEnd))), (1, .i32 1), (2, .heapRef listAddr),
           (3, .f32 half), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 target)] default jh0) =
        some (.i32 0, endSt) ∧
      endSt.heap.user.onValueChangeCalls = []) := by
  refine ⟨?_, ?_⟩
  · have h1 : (Jvm.runJvmResFast labeledSliderRangeHooks 250 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
        LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange (Float32.ofBits 0x00000000) (Float32.ofBits 0x3f800000)))),
           (1, .i32 1),
           (2, .heapRef (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).1),
           (3, .f32 (Float32.ofBits 0x00000000)), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 (Float32.ofBits 0x3ecccccd))]
          default
          (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).2)).map
        (fun p => (p.1, p.2.heap.user.onValueChangeCalls)) =
        some (.i32 1, [Float32.ofBits 0x3f000000]) := rfl
    cases hr : Jvm.runJvmResFast labeledSliderRangeHooks 250 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
        LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange (Float32.ofBits 0x00000000) (Float32.ofBits 0x3f800000)))),
           (1, .i32 1),
           (2, .heapRef (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).1),
           (3, .f32 (Float32.ofBits 0x00000000)), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 (Float32.ofBits 0x3ecccccd))]
          default
          (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).2) with
    | none => simp [hr] at h1
    | some p =>
      cases p with
      | mk r endSt =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, hc⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hc⟩
  · have h2 : (Jvm.runJvmResFast labeledSliderRangeHooks 250 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
        LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange (Float32.ofBits 0x00000000) (Float32.ofBits 0x3f800000)))),
           (1, .i32 1),
           (2, .heapRef (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).1),
           (3, .f32 (Float32.ofBits 0x3f000000)), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 (Float32.ofBits 0x3ecccccd))]
          default
          (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).2)).map
        (fun p => (p.1, p.2.heap.user.onValueChangeCalls)) =
        some (.i32 0, []) := rfl
    cases hr : Jvm.runJvmResFast labeledSliderRangeHooks 250 LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog 0
        LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
        (initComposeState
          [(0, .ext (.user (.closedFloatRange (Float32.ofBits 0x00000000) (Float32.ofBits 0x3f800000)))),
           (1, .i32 1),
           (2, .heapRef (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).1),
           (3, .f32 (Float32.ofBits 0x3f000000)), (4, .ext (.user .identityBijection)),
           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 (Float32.ofBits 0x3ecccccd))]
          default
          (allocBoxedFloatList {} [Float32.ofBits 0x00000000, Float32.ofBits 0x3f000000, Float32.ofBits 0x3f800000]).2) with
    | none => simp [hr] at h2
    | some p =>
      cases p with
      | mk r endSt =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, hc⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hc⟩

end UiMobile.KotlinJvmVerification
