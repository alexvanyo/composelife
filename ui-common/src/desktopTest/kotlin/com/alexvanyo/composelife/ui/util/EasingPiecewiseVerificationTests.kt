/*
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
 */

package com.alexvanyo.composelife.ui.util

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying hand-written Kotlin code in `EasingPiecewise.kt` by lifting the actual compiled
 * `EasingPiecewiseKt.class` JVM bytecode from the test runtime classpath into Lean 4 and proving theorems about that
 * real bytecode with `lake env lean`.
 */
class EasingPiecewiseVerificationTests {
    @Test
    fun floorBinarySearch_bytecode_finds_floor_index_and_traps_on_empty_keys() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_floorBinarySearch_finds_floor_index",
            leanBody = """
                |theorem real_floorBinarySearch_finds_floor_index
                |    (resolveProg : String → Option (List JvmInstr)) (d sf : Nat)
                |    (k0 : Float32) (rest : List Float32) (hlen : rest.length + 1 < 2 ^ 30) (value t : Float32)
                |    (hp : UiHeap) (jh : Jvm.JvmHeap UiExt) :
                |    (∃ idx : Int,
                |      (∃ endSt,
                |        Jvm.runJvmRes (mkUiCommonHooks resolveProg d sf) (21 * (rest.length + 1) + 20)
                |            UiCommon.RealJvmBytecode.EasingPiecewiseKt_floorBinarySearch_prog
                |            (initUiJvmState [(0, .ext (.floatList (k0 :: rest))), (1, .ext (.boxedFloat value))]
                |              hp jh) =
                |          some (.i32 (Int32.ofInt idx).toUInt32, endSt) ∧
                |        endSt.jvmHeap = jh ∧ endSt.heap = hp) ∧
                |      (idx = -1 ↔ floatCompare value k0 < 0) ∧
                |      (¬ floatCompare value k0 < 0 →
                |        ∃ i : Nat, idx = (i : Int) ∧ i < rest.length + 1 ∧
                |          floatCompare (k0 :: rest)[i]! value ≤ 0 ∧
                |          (i + 1 = rest.length + 1 ∨
                |            (i + 1 < rest.length + 1 ∧ floatCompare value (k0 :: rest)[i + 1]! < 0)))) ∧
                |    Jvm.runJvmRes (mkUiCommonHooks resolveProg d sf) 10 UiCommon.RealJvmBytecode.EasingPiecewiseKt_floorBinarySearch_prog
                |      (initUiJvmState [(0, .ext (.floatList [])), (1, .ext (.boxedFloat t))] hp jh) = none := by
                |  have hF : UiCommon.RealJvmBytecode.EasingPiecewiseKt_floorBinarySearch_prog =
                |      UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_floorBinarySearch_prog := rfl
                |  rw [hF]
                |  have hne : 0 < (k0 :: rest).length := Nat.succ_pos _
                |  exact ⟨⟨_, floorBinarySearch_equiv resolveProg d sf _ (k0 :: rest) value (List.cons_ne_nil _ _) hlen
                |      (Nat.le_refl _) hp jh,
                |    floorBinarySearch_neg_one_iff (k0 :: rest) value hne,
                |    fun hge => floorBinarySearch_nonneg_bounds (k0 :: rest) value hne hge⟩,
                |    floorBinarySearch_empty_trap resolveProg d sf 10 (Nat.le_refl _) t hp jh⟩
            """.trimMargin(),
        )
    }

    @Test
    fun easing_lambda_bytecode_evaluates_piecewise_model() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_easing_lambda_evaluates_piecewise_model",
            leanBody = """
                |theorem real_easing_lambda_evaluates_piecewise_model
                |    (resolveProg : String → Option (List JvmInstr)) (d sf fuel : Nat)
                |    (hext : ExtendsUiProgs resolveProg) (keys : List Float32) (es : List UiEasing) (t : Float32)
                |    (hp : UiHeap) (jh : Jvm.JvmHeap UiExt) (hlen : keys.length < 2 ^ 30)
                |    (hes : ∀ e ∈ es, ∃ eid, e = .const eid ∧ eid < hp.easings.size)
                |    (hsf : 21 * keys.length + 20 ≤ sf) (hf : 60 ≤ fuel) :
                |    (∃ v endSt,
                |      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) 50) 60
                |          UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog
                |          (initUiJvmState [(0, .ext (.floatList [Float32.ofBits 0])),
                |            (1, .ext (.easingList [.const 0])), (2, .f32 (Float32.ofBits 0))]
                |            { easings := #[fun x => x] } jh) =
                |        some (.f32 v, endSt)) ∧
                |    (∀ v, evalPiecewiseEasing (constEasingTransform hp) keys es t = some v →
                |      (Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |          UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog
                |          (initUiJvmState [(0, .ext (.floatList keys)), (1, .ext (.easingList es)), (2, .f32 t)]
                |            hp jh)).map
                |        (fun r => (r.1, r.2.jvmHeap, r.2.heap)) =
                |        some (.f32 v, jh, hp)) ∧
                |    (evalPiecewiseEasing (constEasingTransform hp) keys es t = none →
                |      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |        UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog
                |        (initUiJvmState [(0, .ext (.floatList keys)), (1, .ext (.easingList es)), (2, .f32 t)]
                |          hp jh) = none) := by
                |  have hL : UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog =
                |      UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog := rfl
                |  rw [hL]
                |  have hEq := Easing_lambda_3_equiv resolveProg d sf fuel hext keys es t hp jh hlen hes hsf hf
                |  refine ⟨?_, fun v hev => ?_, fun hev => ?_⟩
                |  · have hPos := Easing_lambda_3_equiv resolveProg d 50 60 hext [Float32.ofBits 0] [.const 0]
                |      (Float32.ofBits 0) { easings := #[fun x => x] } jh (by decide)
                |      (fun e he => by simp at he; subst he; exact ⟨0, rfl, by decide⟩) (by decide) (by decide)
                |    have hEval : evalPiecewiseEasing (constEasingTransform { easings := #[fun x => x] })
                |        [Float32.ofBits 0] [.const 0] (Float32.ofBits 0) =
                |        some ((Float32.ofBits 0 - Float32.ofBits 0) / (Float32.ofBits 0x3f800000 - Float32.ofBits 0)) := rfl
                |    rw [hEval] at hPos
                |    cases hRun : Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) 50) 60
                |        UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog
                |        (initUiJvmState [(0, .ext (.floatList [Float32.ofBits 0])),
                |          (1, .ext (.easingList [.const 0])), (2, .f32 (Float32.ofBits 0))]
                |          { easings := #[fun x => x] } jh) with
                |    | none => simp [hRun] at hPos
                |    | some res =>
                |      rcases res with ⟨rv, endSt⟩
                |      simp only [hRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPos
                |      rcases hPos with ⟨hrv, _, _⟩
                |      exact ⟨_, endSt, by rw [← hrv]⟩
                |  · rw [hev] at hEq
                |    exact hEq
                |  · rw [hev, Option.map_none] at hEq
                |    exact Option.map_eq_none_iff.mp hEq
            """.trimMargin(),
        )
    }

    @Test
    fun easing_factory_bytecode_validates_keyframes_and_allocates_closure() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_easing_factory_validates_keyframes",
            leanBody = """
                |theorem real_easing_factory_validates_keyframes
                |    (resolveProg : String → Option (List JvmInstr)) (hext : ExtendsUiProgs resolveProg)
                |    (d sf fuel : Nat) (hsf : 25 ≤ sf)
                |    (e0 : UiEasing) (ps : List (Float32 × UiEasing)) (arrAddr : Nat) (cls : String)
                |    (hp : UiHeap) (jh : Jvm.JvmHeap UiExt)
                |    (hget : jh.get? arrAddr = some (.objArray cls (ps.map encodeEasingPair).toArray))
                |    (hlen : ps.length < 2 ^ 30) (hf : 90 ≤ fuel) :
                |    let cmpObj : Jvm.HeapObj UiExt :=
                |      .instance "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt${'$'}Easing${'$'}${'$'}inlined${'$'}sortedBy${'$'}1" []
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |          UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog
                |          (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef 0)] hp
                |            { objects := #[.objArray "kotlin/Pair" #[]] }) =
                |        some (.ext (.easing (.piecewise hp.closures.size)), endSt)) ∧
                |    (∀ ke, validateEasingKeyframes e0 ps = some ke →
                |      (Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |          UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog
                |          (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef arrAddr)] hp jh)).map
                |        (fun r => (r.1, r.2.jvmHeap, r.2.heap)) =
                |        some (.ext (.easing (.piecewise hp.closures.size)), (jh.alloc cmpObj).2,
                |          { hp with
                |            maps := hp.maps.push (buildKeyframeMap e0 ps)
                |            closures := hp.closures.push
                |              ("EasingPiecewiseKt.Easing${'$'}lambda${'$'}3",
                |                [.ext (.floatList ke.1), .ext (.easingList ke.2)]) })) ∧
                |    (validateEasingKeyframes e0 ps = none →
                |      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |        UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog
                |        (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef arrAddr)] hp jh) = none) ∧
                |    (isSortedByKeyframe ps = false →
                |      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |        UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog
                |        (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef arrAddr)] hp jh) = none) ∧
                |    (∀ x y : Float32 × UiEasing, ∀ thisVal : JvmVal,
                |      ∃ endSt,
                |        Jvm.runJvmRes (mkUiCommonHooks resolveProg d sf) 25
                |            UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog
                |            (initUiJvmState [(0, thisVal), (1, encodeEasingPair x), (2, encodeEasingPair y)] hp jh) =
                |          some (.i32 (Model.floatCompare x.1 y.1).toUInt32, endSt) ∧
                |        endSt.jvmHeap = jh ∧ endSt.heap = hp) := by
                |  have hE : UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog = UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing_prog := rfl
                |  have hI : UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing__inlined_sortedBy_1_init_prog =
                |      UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing__inlined_sortedBy_1_init_prog := rfl
                |  have hC : UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog =
                |      UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog := rfl
                |  rw [hE, hC]
                |  have hEq := Easing_equiv resolveProg d sf fuel hext hsf e0 ps arrAddr cls hp jh hget hlen hf
                |  dsimp only at hEq
                |  refine ⟨?_, fun ke hval => ?_, fun hval => ?_, fun hunsorted => ?_, fun x y thisVal =>
                |    sortedBy_compare_equiv resolveProg d sf 25 (Nat.le_refl _) thisVal x y jh hp⟩
                |  · have hPos := Easing_equiv resolveProg d sf fuel hext hsf e0 [] 0 "kotlin/Pair" hp
                |      { objects := #[.objArray "kotlin/Pair" #[]] } rfl (by decide) hf
                |    have hVal0 : validateEasingKeyframes e0 [] = some ([(0.0 : Float32)], [e0]) := by
                |      simp [validateEasingKeyframes, isSortedByKeyframe, buildKeyframeMap]
                |    rw [hVal0] at hPos
                |    cases hRun : Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel
                |        UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing_prog
                |        (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef 0)] hp
                |          { objects := #[.objArray "kotlin/Pair" #[]] }) with
                |    | none => simp [hRun] at hPos
                |    | some res =>
                |      rcases res with ⟨rv, endSt⟩
                |      simp only [hRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPos
                |      rcases hPos with ⟨hrv, _, _⟩
                |      exact ⟨endSt, by rw [← hrv]⟩
                |  · rw [hval] at hEq
                |    exact hEq
                |  · rw [hval, Option.map_none] at hEq
                |    exact Option.map_eq_none_iff.mp hEq
                |  · have hnone : validateEasingKeyframes e0 ps = none := by
                |      simp [validateEasingKeyframes, hunsorted]
                |    rw [hnone, Option.map_none] at hEq
                |    exact Option.map_eq_none_iff.mp hEq
            """.trimMargin(),
        )
    }

    @Test
    fun easing_factory_then_lambda_bytecode_evaluates_validated_keyframes() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_easing_factory_then_lambda",
            leanBody = """
                |theorem real_easing_factory_then_lambda
                |    (resolveProg : String → Option (List JvmInstr)) (hext : ExtendsUiProgs resolveProg)
                |    (d sf : Nat) (eid0 : Nat) (ps : List (Float32 × UiEasing)) (arrAddr : Nat) (cls : String)
                |    (hp : UiHeap) (jh : Jvm.JvmHeap UiExt)
                |    (hget : jh.get? arrAddr = some (.objArray cls (ps.map encodeEasingPair).toArray))
                |    (hlen : ps.length + 1 < 2 ^ 30) (hsf : 21 * ps.length + 41 ≤ sf)
                |    (keys : List Float32) (es : List UiEasing)
                |    (hval : validateEasingKeyframes (.const eid0) ps = some (keys, es))
                |    (hes : ∀ e ∈ es, ∃ eid, e = .const eid ∧ eid < hp.easings.size) (t : Float32) :
                |    ∃ res st,
                |      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) 90 UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog
                |          (initUiJvmState [(0, .ext (.easing (.const eid0))), (1, .heapRef arrAddr)] hp jh) =
                |        some (res, st) ∧
                |      st.heap.closures.back? =
                |        some ("EasingPiecewiseKt.Easing${'$'}lambda${'$'}3",
                |          [.ext (.floatList keys), .ext (.easingList es)]) ∧
                |      (Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) 60
                |          UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog
                |          (initUiJvmState [(0, .ext (.floatList keys)), (1, .ext (.easingList es)), (2, .f32 t)]
                |            st.heap st.jvmHeap)).map Prod.fst =
                |        (evalPiecewiseEasing (constEasingTransform hp) keys es t).map .f32 := by
                |  have hE : UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_prog = UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing_prog := rfl
                |  have hL : UiCommon.RealJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog =
                |      UiCommon.KotlinJvmBytecode.EasingPiecewiseKt_Easing_lambda_3_prog := rfl
                |  rw [hE, hL]
                |  obtain ⟨hkeys, -, -, -, -, -⟩ := validateEasingKeyframes_strict_increasing _ ps keys es hval
                |  have hklen : keys.length = ps.length + 1 := by rw [hkeys]; simp
                |  have hfac := Easing_equiv resolveProg d sf 90 hext (by omega) (.const eid0) ps arrAddr cls hp jh hget
                |    (by omega) (Nat.le_refl _)
                |  rw [hval] at hfac
                |  obtain ⟨⟨res, st⟩, hrun, hproj⟩ := Option.map_eq_some_iff.mp hfac
                |  simp only [Prod.mk.injEq] at hproj
                |  obtain ⟨-, -, hheap⟩ := hproj
                |  have hlam := Easing_lambda_3_equiv resolveProg d sf 60 hext keys es t st.heap st.jvmHeap
                |    (by omega) (by rw [hheap]; exact hes) (by omega) (Nat.le_refl _)
                |  have hT : constEasingTransform st.heap = constEasingTransform hp := by
                |    rw [hheap]; rfl
                |  refine ⟨res, st, hrun, by rw [hheap]; exact Array.back?_push, ?_⟩
                |  have hfst := congrArg (Option.map Prod.fst) hlam
                |  simp only [Option.map_map] at hfst
                |  rw [hT] at hfst
                |  exact hfst
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt\$Easing\$\$inlined\$sortedBy\$1.class",
            ),
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "UiCommon.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "EasingPiecewiseKt_Easing_prog",
                "EasingPiecewiseKt_floorBinarySearch_prog",
                "EasingPiecewiseKt_Easing_lambda_3_prog",
                "EasingPiecewiseKt_Easing__inlined_sortedBy_1_init_prog",
                "EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog",
            ),
            defaultImports = listOf(
                "JvmSemantics",
                "models.EasingPiecewiseModel",
                "theorems.EasingPiecewiseModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.EasingPiecewise",
                "proofs.KotlinJvmEquiv.EasingLambda",
                "proofs.KotlinJvmEquiv.EasingFactory",
            ),
            defaultOpens = listOf(
                "UiCommon",
                "UiCommon.JvmVerification",
                "UiCommon.Model",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}
