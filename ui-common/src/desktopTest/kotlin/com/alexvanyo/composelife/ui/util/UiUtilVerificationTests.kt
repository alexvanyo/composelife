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
 * Standard `@Test` suite verifying `WindowInsetsLerp.kt`, `PaddingValuesExtensions.kt`,
 * `NonNegativeLong.kt`, and `NonNegativeDouble.kt` against their live compiled JVM bytecode.
 */
class UiUtilVerificationTests {
    @Test
    fun nonNegativeDouble_rejects_nan_and_negative_bytecode() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_nonNegativeDouble_nan_guard",
            leanBody = """
                |theorem real_nonNegativeDouble_nan_guard
                |    (v : UInt64)
                |    (s t : UInt32 × UInt32 × UInt32 × UInt32)
                |    (lerpInt : UInt32 → UInt32 → Float32 → UInt32)
                |    (frac : Float32)
                |    (a b : Float32 × Float32 × Float32 × Float32) :
                |    UiCommon.RealJvmBytecode.NonNegativeDouble_init_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeDouble_init_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeDouble_getKeyboardOptions_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeDouble_getKeyboardOptions_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeDouble_applySemantics_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeDouble_applySemantics_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeDouble_clinit_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeDouble_clinit_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeDoubleKt_nonNegativeDouble_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeDoubleKt_nonNegativeDouble_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeLong_init_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeLong_init_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeLong_getKeyboardOptions_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeLong_getKeyboardOptions_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeLong_applySemantics_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeLong_applySemantics_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeLong_clinit_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeLong_clinit_prog ∧
                |    UiCommon.RealJvmBytecode.NonNegativeLongKt_nonNegativeLong_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeLongKt_nonNegativeLong_prog ∧
                |    UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_prog =
                |      UiCommon.KotlinJvmBytecode.WindowInsetsLerpKt_lerp_prog ∧
                |    UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_init_prog =
                |      UiCommon.KotlinJvmBytecode.WindowInsetsLerpKt_lerp_1_init_prog ∧
                |    UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_prog =
                |      UiCommon.KotlinJvmBytecode.PaddingValuesExtensionsKt_plus_prog ∧
                |    UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_init_prog =
                |      UiCommon.KotlinJvmBytecode.PaddingValuesExtensionsKt_plus_1_init_prog ∧
                |    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc
                |       (.instance "TextFieldBuffer" [("text", .str "NaN"), ("reverted", .i32 0)])
                |     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (0.0 / 0.0))) 50
                |       UiCommon.RealJvmBytecode.NonNegativeDouble_transformInput_prog
                |       (Jvm.initJvmState [(0, .allocRef "com/alexvanyo/composelife/ui/util/NonNegativeDouble"),
                |         (1, .heapRef buf)] (.i32 0) () h) = some (.unit, endSt) ∧
                |       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
                |    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc
                |       (.instance "TextFieldBuffer" [("text", .str "-1.5"), ("reverted", .i32 0)])
                |     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some (-1.5))) 50
                |       UiCommon.RealJvmBytecode.NonNegativeDouble_transformInput_prog
                |       (Jvm.initJvmState [(0, .allocRef "com/alexvanyo/composelife/ui/util/NonNegativeDouble"),
                |         (1, .heapRef buf)] (.i32 0) () h) = some (.unit, endSt) ∧
                |       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 1)) ∧
                |    (let (buf, h) := ({} : Jvm.JvmHeap UtilExt).alloc
                |       (.instance "TextFieldBuffer" [("text", .str "3.5"), ("reverted", .i32 0)])
                |     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseDouble := fun _ => some 3.5)) 50
                |       UiCommon.RealJvmBytecode.NonNegativeDouble_transformInput_prog
                |       (Jvm.initJvmState [(0, .allocRef "com/alexvanyo/composelife/ui/util/NonNegativeDouble"),
                |         (1, .heapRef buf)] (.i32 0) () h) = some (.unit, endSt) ∧
                |       utilGetField? endSt.jvmHeap buf "TextFieldBuffer" "reverted" = some (.i32 0)) ∧
                |    (let alloc := ({} : Jvm.JvmHeap UtilExt).alloc
                |       (.instance "TextFieldBuffer" [("text", .str "x"), ("reverted", .i32 0)])
                |     ∃ endSt, Jvm.runJvmRes (mkUiUtilHooks (parseLong := fun _ => some v)) 40
                |       UiCommon.RealJvmBytecode.NonNegativeLong_transformInput_prog
                |       (Jvm.initJvmState [(0, .allocRef "com/alexvanyo/composelife/ui/util/NonNegativeLong"),
                |         (1, .heapRef alloc.1)] (.i32 0) () alloc.2) = some (.unit, endSt) ∧
                |       utilGetField? endSt.jvmHeap alloc.1 "TextFieldBuffer" "reverted" =
                |         some (.i32 (if v.toBitVec.slt 0#64 then 1 else 0))) ∧
                |    (let alloc := ({} : Jvm.JvmHeap UtilExt).alloc
                |       (.instance "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt${'$'}lerp${'$'}1"
                |         [("${'$'}start", .allocRef "start"), ("${'$'}stop", .allocRef "stop"),
                |          ("${'$'}fraction", .f32 frac)])
                |     let hooks := mkUiUtilHooks (insetsStart := s) (insetsStop := t) (lerpInt := lerpInt)
                |     Jvm.runJvm hooks 25 UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getLeft_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1), (1, .allocRef "D"), (2, .allocRef "LD")]
                |         (.i32 0) () alloc.2) = some (.i32 (lerpInt s.1 t.1 frac)) ∧
                |     Jvm.runJvm hooks 25 UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getTop_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1), (1, .allocRef "D")]
                |         (.i32 0) () alloc.2) = some (.i32 (lerpInt s.2.1 t.2.1 frac)) ∧
                |     Jvm.runJvm hooks 25 UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getRight_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1), (1, .allocRef "D"), (2, .allocRef "LD")]
                |         (.i32 0) () alloc.2) = some (.i32 (lerpInt s.2.2.1 t.2.2.1 frac)) ∧
                |     Jvm.runJvm hooks 25 UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getBottom_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1), (1, .allocRef "D")]
                |         (.i32 0) () alloc.2) = some (.i32 (lerpInt s.2.2.2 t.2.2.2 frac))) ∧
                |    (let alloc := ({} : Jvm.JvmHeap UtilExt).alloc
                |       (.instance "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt${'$'}plus${'$'}1"
                |         [("${'$'}this_plus", .allocRef "a"), ("${'$'}other", .allocRef "b")])
                |     let hooks := mkUiUtilHooks (padA := a) (padB := b)
                |     Jvm.runJvm hooks 30
                |       UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateLeftPadding_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1), (1, .allocRef "LD")]
                |         (.i32 0) () alloc.2) = some (.f32 (a.1 + b.1 + (0.0 : Float32))) ∧
                |     Jvm.runJvm hooks 30
                |       UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateTopPadding_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1)]
                |         (.i32 0) () alloc.2) = some (.f32 (a.2.1 + b.2.1 + (0.0 : Float32))) ∧
                |     Jvm.runJvm hooks 30
                |       UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateRightPadding_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1), (1, .allocRef "LD")]
                |         (.i32 0) () alloc.2) = some (.f32 (a.2.2.1 + b.2.2.1 + (0.0 : Float32))) ∧
                |     Jvm.runJvm hooks 30
                |       UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateBottomPadding_prog
                |       (Jvm.initJvmState [(0, .heapRef alloc.1)]
                |         (.i32 0) () alloc.2) = some (.f32 (a.2.2.2 + b.2.2.2 + (0.0 : Float32)))) := by
                |  rw [
                |    show UiCommon.RealJvmBytecode.NonNegativeDouble_transformInput_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeDouble_transformInput_prog from rfl,
                |    show UiCommon.RealJvmBytecode.NonNegativeLong_transformInput_prog =
                |      UiCommon.KotlinJvmBytecode.NonNegativeLong_transformInput_prog from rfl,
                |    show UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getLeft_prog =
                |      UiCommon.KotlinJvmBytecode.WindowInsetsLerpKt_lerp_1_getLeft_prog from rfl,
                |    show UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getTop_prog =
                |      UiCommon.KotlinJvmBytecode.WindowInsetsLerpKt_lerp_1_getTop_prog from rfl,
                |    show UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getRight_prog =
                |      UiCommon.KotlinJvmBytecode.WindowInsetsLerpKt_lerp_1_getRight_prog from rfl,
                |    show UiCommon.RealJvmBytecode.WindowInsetsLerpKt_lerp_1_getBottom_prog =
                |      UiCommon.KotlinJvmBytecode.WindowInsetsLerpKt_lerp_1_getBottom_prog from rfl,
                |    show UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateLeftPadding_prog =
                |      UiCommon.KotlinJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateLeftPadding_prog from rfl,
                |    show UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateTopPadding_prog =
                |      UiCommon.KotlinJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateTopPadding_prog from rfl,
                |    show UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateRightPadding_prog =
                |      UiCommon.KotlinJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateRightPadding_prog from rfl,
                |    show UiCommon.RealJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateBottomPadding_prog =
                |      UiCommon.KotlinJvmBytecode.PaddingValuesExtensionsKt_plus_1_calculateBottomPadding_prog from rfl]
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    nonNegativeDouble_transformInput_equiv.2.2.1,
                |    nonNegativeDouble_transformInput_equiv.2.2.2.1,
                |    nonNegativeDouble_transformInput_equiv.2.2.2.2.2.2.2,
                |    nonNegativeLong_transformInput_symbolic v,
                |    windowInsetsLerp_1_sides_equiv s t lerpInt frac,
                |    paddingValues_plus_1_sides_equiv a b⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/NonNegativeDouble.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt.class",
                "com/alexvanyo/composelife/ui/util/NonNegativeLong.class",
                "com/alexvanyo/composelife/ui/util/NonNegativeLongKt.class",
                "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt.class",
                "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt\$lerp\$1.class",
                "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt.class",
                "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt\$plus\$1.class",
            ),
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "NonNegativeDouble_init_prog",
                "NonNegativeDouble_getKeyboardOptions_prog",
                "NonNegativeDouble_transformInput_prog",
                "NonNegativeDouble_applySemantics_prog",
                "NonNegativeDouble_clinit_prog",
                "NonNegativeDoubleKt_nonNegativeDouble_prog",
                "NonNegativeLong_init_prog",
                "NonNegativeLong_getKeyboardOptions_prog",
                "NonNegativeLong_transformInput_prog",
                "NonNegativeLong_applySemantics_prog",
                "NonNegativeLong_clinit_prog",
                "NonNegativeLongKt_nonNegativeLong_prog",
                "WindowInsetsLerpKt_lerp_prog",
                "WindowInsetsLerpKt_lerp_1_init_prog",
                "WindowInsetsLerpKt_lerp_1_getLeft_prog",
                "WindowInsetsLerpKt_lerp_1_getTop_prog",
                "WindowInsetsLerpKt_lerp_1_getRight_prog",
                "WindowInsetsLerpKt_lerp_1_getBottom_prog",
                "PaddingValuesExtensionsKt_plus_prog",
                "PaddingValuesExtensionsKt_plus_1_init_prog",
                "PaddingValuesExtensionsKt_plus_1_calculateLeftPadding_prog",
                "PaddingValuesExtensionsKt_plus_1_calculateTopPadding_prog",
                "PaddingValuesExtensionsKt_plus_1_calculateRightPadding_prog",
                "PaddingValuesExtensionsKt_plus_1_calculateBottomPadding_prog",
            ),
            defaultImports = listOf(
                "models.UiUtilModel",
                "theorems.UiUtilModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.UiUtil",
            ),
            defaultOpens = listOf(
                "UiCommon.KotlinModel",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}
