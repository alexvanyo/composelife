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

package com.alexvanyo.composelife.timeutil

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

class PeriodUntilCoroutinesVerificationTests {

    @Test
    fun periodUntil_coroutines_bytecode_schedule_resume_and_trap() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_periodUntil_coroutines_equiv",
            leanBody = """
                |theorem real_periodUntil_coroutines_equiv :
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
                |        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .unit)] .null
                |          { stateVal := .ext (.period { days := 3, months := 2, nanoseconds := 500 }),
                |            activeSteps := 1, suspendOnDelay := true, clockNow := fun _ => 200 }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}2${'$'}1"
                |            [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("L${'$'}2", .null),
                |             ("${'$'}unit", .ext (.timeUnit (.timeBased ⟨1000⟩))),
                |             ("${'$'}this_periodUntil", .ext (.instant 100)),
                |             ("${'$'}timeZone", .ext (.timeZone "UTC")),
                |             ("${'$'}clock", .ext (.clock 0)), ("label", .i32 0)]] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧
                |      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
                |      endSt.heap.lastDelayDur = some (Duration.ofLongUnit 1400 .nanoseconds).rawValue) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
                |        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .unit)] .null
                |          { stateVal := .ext (.period { nanoseconds := 500 }),
                |            activeSteps := 1, suspendOnDelay := true, clockNow := fun _ => 200 }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}4${'$'}1"
                |            [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null),
                |             ("${'$'}this_periodUntil", .ext (.instant 100)),
                |             ("${'$'}unit", .ext (.timeUnit (.timeBased ⟨1000⟩))),
                |             ("${'$'}clock", .ext (.clock 0)), ("label", .i32 0)]] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧
                |      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
                |      endSt.heap.lastDelayDur = some (Duration.ofLongUnit 1400 .nanoseconds).rawValue) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
                |        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .unit)] .null
                |          { stateVal := .pair (.ext (.timeUnit (.timeBased ⟨1000⟩)))
                |              (.ext (.period { nanoseconds := 2000 })),
                |            activeSteps := 1, suspendOnDelay := true, clockNow := fun _ => 500 }
                |          { objects := #[
                |              .instance
                |                "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}progressivePeriodUntil${'$'}2${'$'}1"
                |                [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("I${'$'}0", .i32 0),
                |                 ("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock 0)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant 100)),
                |                 ("${'$'}timeZone", .ext (.timeZone "UTC")), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit"
                |                #[.ext (.timeUnit (.timeBased ⟨10000⟩)), .ext (.timeUnit (.timeBased ⟨1000⟩))],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧
                |      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
                |      endSt.heap.lastDelayDur = some (Duration.ofLongUnit 2600 .nanoseconds).rawValue) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
                |        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .unit)] .null
                |          { stateVal := .pair (.ext (.timeUnit (.timeBased ⟨1000⟩)))
                |              (.ext (.period { nanoseconds := 2000 })),
                |            activeSteps := 1, suspendOnDelay := true, clockNow := fun _ => 500 }
                |          { objects := #[
                |              .instance
                |                "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}progressivePeriodUntil${'$'}4${'$'}1"
                |                [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("I${'$'}0", .i32 0),
                |                 ("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock 0)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant 100)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |                #[.ext (.timeUnit (.timeBased ⟨10000⟩)), .ext (.timeUnit (.timeBased ⟨1000⟩))],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧
                |      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
                |      endSt.heap.lastDelayDur = some (Duration.ofLongUnit 2600 .nanoseconds).rawValue) := by
                |  have h1 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_init_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_2_1_init_prog := rfl
                |  have h2 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_create_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_2_1_create_prog := rfl
                |  have h3 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invoke_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_2_1_invoke_prog := rfl
                |  have h4 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invoke_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_2_1_invoke_1_prog := rfl
                |  have h5 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog := rfl
                |  have h6 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_init_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_4_1_init_prog := rfl
                |  have h7 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_create_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_4_1_create_prog := rfl
                |  have h8 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invoke_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_4_1_invoke_prog := rfl
                |  have h9 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invoke_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_4_1_invoke_1_prog := rfl
                |  have h10 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog := rfl
                |  have h11 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_init_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_init_prog := rfl
                |  have h12 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_create_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_create_prog := rfl
                |  have h13 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog := rfl
                |  have h14 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog := rfl
                |  have h15 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog := rfl
                |  have h16 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_init_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_init_prog := rfl
                |  have h17 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_create_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_create_prog := rfl
                |  have h18 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog := rfl
                |  have h19 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog := rfl
                |  have h20 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog := rfl
                |  rw [h5, h10, h15, h20]
                |  exact ⟨periodUntil_2_1_invokeSuspend_schedule_resume_trap_equiv.1,
                |    periodUntil_4_1_invokeSuspend_schedule_resume_trap_equiv.1,
                |    progressivePeriodUntil_2_1_invokeSuspend_minOf_resume_trap_equiv.1,
                |    progressivePeriodUntil_4_1_invokeSuspend_minOf_resume_trap_equiv.1⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "time-util",
            classResourcePath = "com/alexvanyo/composelife/timeutil/PeriodUntilKt\$periodUntil\$2\$1.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/timeutil/PeriodUntilKt\$periodUntil\$4\$1.class",
                "com/alexvanyo/composelife/timeutil/PeriodUntilKt\$progressivePeriodUntil\$2\$1.class",
                "com/alexvanyo/composelife/timeutil/PeriodUntilKt\$progressivePeriodUntil\$4\$1.class",
            ),
            realBytecodeNamespace = "TimeUtil.RealJvmBytecode",
            instrType = "TimeUtil.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "PeriodUntilKt_periodUntil_2_1_init_prog",
                "PeriodUntilKt_periodUntil_2_1_create_prog",
                "PeriodUntilKt_periodUntil_2_1_invoke_prog",
                "PeriodUntilKt_periodUntil_2_1_invoke_1_prog",
                "PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog",
                "PeriodUntilKt_periodUntil_4_1_init_prog",
                "PeriodUntilKt_periodUntil_4_1_create_prog",
                "PeriodUntilKt_periodUntil_4_1_invoke_prog",
                "PeriodUntilKt_periodUntil_4_1_invoke_1_prog",
                "PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog",
                "PeriodUntilKt_progressivePeriodUntil_2_1_init_prog",
                "PeriodUntilKt_progressivePeriodUntil_2_1_create_prog",
                "PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog",
                "PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog",
                "PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog",
                "PeriodUntilKt_progressivePeriodUntil_4_1_init_prog",
                "PeriodUntilKt_progressivePeriodUntil_4_1_create_prog",
                "PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog",
                "PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog",
                "PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog",
            ),
            defaultImports = listOf(
                "JvmSemantics",
                "models.PeriodUntilModel",
                "proofs.KotlinJvmEquiv.PeriodUntilCoroutines",
            ),
            defaultOpens = listOf(
                "TimeUtil.JvmVerification",
                "TimeUtil.Model",
                "TimeUtil.KotlinJvmVerification",
            ),
        )
    }
}
