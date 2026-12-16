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
                |theorem real_periodUntil_coroutines_equiv
                |    (u u1 u2 uMiss uRes : DateTimeUnit)
                |    (tu tu1 tu2 tuMiss tuRes : TimeBasedUnit)
                |    (pInit pRes pResT : DateTimePeriodModel)
                |    (start now0 now1 : Int64) (tz : String) (clk listAddr : Nat)
                |    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
                |    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64)
                |    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64)
                |    (dSum d1 d2 : Duration)
                |    (huNz : coroUnitNonZero u = true)
                |    (htuNz : tu.nanoseconds ≠ 0)
                |    (hSum : Duration.plus? (timeComponentDurationModel pInit)
                |      (Duration.ofLongUnit tu.nanoseconds .nanoseconds) = some dSum)
                |    (hNe : u1 ≠ u2) (hMiss1 : u1 ≠ uMiss) (hMiss2 : u2 ≠ uMiss)
                |    (hu1Nz : coroUnitNonZero u1 = true) (hu2Nz : coroUnitNonZero u2 = true)
                |    (hOk1 : coroPeriodNoAbsMin (periodUntilWithUnitModel (untilTz start now1 u1 tz) u1) u1 = true)
                |    (hOk2 : coroPeriodNoAbsMin (periodUntilWithUnitModel (untilTz start now1 u2 tz) u2) u2 = true)
                |    (hProg : periodUntilWithProgressiveUnitsModel
                |      [(u1, periodUntilWithUnitModel (untilTz start now1 u1 tz) u1),
                |       (u2, periodUntilWithUnitModel (untilTz start now1 u2 tz) u2)] = some (uRes, pRes))
                |    (hNeT : tu1 ≠ tu2) (hMiss1T : tu1 ≠ tuMiss) (hMiss2T : tu2 ≠ tuMiss)
                |    (hNz1 : tu1.nanoseconds ≠ 0) (hNz2 : tu2.nanoseconds ≠ 0)
                |    (hSum1 : Duration.plus? (timeComponentDurationModel pInit)
                |      (Duration.ofLongUnit tu1.nanoseconds .nanoseconds) = some d1)
                |    (hSum2 : Duration.plus? (timeComponentDurationModel pInit)
                |      (Duration.ofLongUnit tu2.nanoseconds .nanoseconds) = some d2)
                |    (hOk1T : coroTimePeriodNoAbsMin
                |      (periodUntilWithUnitTimeModel (untilTime start now1 tu1) tu1) tu1 = true)
                |    (hOk2T : coroTimePeriodNoAbsMin
                |      (periodUntilWithUnitTimeModel (untilTime start now1 tu2) tu2) tu2 = true)
                |    (hProgT : periodUntilWithProgressiveUnitsTimeModel
                |      [(tu1, periodUntilWithUnitTimeModel (untilTime start now1 tu1) tu1),
                |       (tu2, periodUntilWithUnitTimeModel (untilTime start now1 tu2) tu2)] =
                |      some (tuRes, pResT))
                |    (hM21 : instantMinusNoOverflow
                |      (plusTz start (nextTargetPeriod pInit u) tz) now0 = true)
                |    (hP41 : instantPlusValid start dSum = true)
                |    (hM41 : instantMinusNoOverflow (start + dSum.inWholeNanoseconds) now0 = true)
                |    (hMP21 : instantMinusNoOverflow
                |      (if plusTz start (nextTargetPeriod pInit u2) tz <
                |          plusTz start (nextTargetPeriod pInit u1) tz
                |       then plusTz start (nextTargetPeriod pInit u2) tz
                |       else plusTz start (nextTargetPeriod pInit u1) tz) now0 = true)
                |    (hPP1 : instantPlusValid start d1 = true)
                |    (hPP2 : instantPlusValid start d2 = true)
                |    (hMP41 : instantMinusNoOverflow
                |      (if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
                |       then start + d2.inWholeNanoseconds
                |       else start + d1.inWholeNanoseconds) now0 = true) :
                |    let expD21 := (Duration.ofLongUnit
                |      (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue
                |    let expP21 := periodUntilWithUnitModel (untilTz start now1 u tz) u
                |    let expD41 := (Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue
                |    let expP41 := periodUntilWithUnitTimeModel (untilTime start now1 tu) tu
                |    let t1 := plusTz start (nextTargetPeriod pInit u1) tz
                |    let t2 := plusTz start (nextTargetPeriod pInit u2) tz
                |    let expDP21 := (Duration.ofLongUnit
                |      ((if t2 < t1 then t2 else t1) - now0) .nanoseconds).rawValue
                |    let t1T := start + d1.inWholeNanoseconds
                |    let t2T := start + d2.inWholeNanoseconds
                |    let expDP41 := (Duration.ofLongUnit
                |      ((if t2T < t1T then t2T else t1T) - now0) .nanoseconds).rawValue
                |    let cP21 :=
                |      "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}progressivePeriodUntil${'$'}2${'$'}1"
                |    let cP41 :=
                |      "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}progressivePeriodUntil${'$'}4${'$'}1"
                |    -- 1. periodUntil${'$'}2${'$'}1: init, create, invoke, invoke_1, invokeSuspend
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_init_prog
                |        (initCoroState
                |          [(0, .heapRef 0), (1, .ext (.timeUnit u)), (2, .ext (.instant start)),
                |           (3, .ext (.timeZone tz)), (4, .ext (.clock clk)), (5, .ext .continuation)]
                |          {} { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}2${'$'}1" []] }) =
                |        some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_create_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] {}
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}2${'$'}1"
                |            [("${'$'}unit", .ext (.timeUnit u)), ("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}timeZone", .ext (.timeZone tz)), ("${'$'}clock", .ext (.clock clk)),
                |             ("label", .i32 0)]] }) = some (.heapRef 1, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 4 160) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invoke_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
                |            clockNow := fun _ => now0, plusTz := plusTz }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}2${'$'}1"
                |            [("${'$'}unit", .ext (.timeUnit u)), ("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}timeZone", .ext (.timeZone tz)), ("${'$'}clock", .ext (.clock clk)),
                |             ("label", .i32 0)]] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expD21) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 5 160) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invoke_1_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
                |            clockNow := fun _ => now0, plusTz := plusTz }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}2${'$'}1"
                |            [("${'$'}unit", .ext (.timeUnit u)), ("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}timeZone", .ext (.timeZone tz)), ("${'$'}clock", .ext (.clock clk)),
                |             ("label", .i32 0)]] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expD21) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
                |          { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := false,
                |            clockNow := fun i => if i == 0 then now0 else now1,
                |            plusTz := plusTz, untilTz := untilTz }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}2${'$'}1"
                |            [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("L${'$'}2", .null),
                |             ("${'$'}unit", .ext (.timeUnit u)), ("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}timeZone", .ext (.timeZone tz)), ("${'$'}clock", .ext (.clock clk)),
                |             ("label", .i32 0)]] }) =
                |        some (.ext .unit, endSt) ∧
                |      endSt.heap.lastDelayDur = some expD21 ∧ endSt.heap.stateVal = .ext (.period expP21)) ∧
                |    -- 2. periodUntil${'$'}4${'$'}1: init, create, invoke, invoke_1, invokeSuspend
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_init_prog
                |        (initCoroState
                |          [(0, .heapRef 0), (1, .ext (.instant start)), (2, .ext (.timeUnit (.timeBased tu))),
                |           (3, .ext (.clock clk)), (4, .ext .continuation)] {}
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}4${'$'}1" []] }) =
                |        some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_create_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] {}
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}4${'$'}1"
                |            [("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}unit", .ext (.timeUnit (.timeBased tu))),
                |             ("${'$'}clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
                |        some (.heapRef 1, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invoke_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
                |            clockNow := fun _ => now0 }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}4${'$'}1"
                |            [("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}unit", .ext (.timeUnit (.timeBased tu))),
                |             ("${'$'}clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expD41) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invoke_1_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
                |            clockNow := fun _ => now0 }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}4${'$'}1"
                |            [("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}unit", .ext (.timeUnit (.timeBased tu))),
                |             ("${'$'}clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expD41) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
                |          { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := false,
                |            clockNow := fun i => if i == 0 then now0 else now1, untilTime := untilTime }
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/timeutil/PeriodUntilKt${'$'}periodUntil${'$'}4${'$'}1"
                |            [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null),
                |             ("${'$'}this_periodUntil", .ext (.instant start)),
                |             ("${'$'}unit", .ext (.timeUnit (.timeBased tu))),
                |             ("${'$'}clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
                |        some (.ext .unit, endSt) ∧
                |      endSt.heap.lastDelayDur = some expD41 ∧ endSt.heap.stateVal = .ext (.period expP41)) ∧
                |    -- 3. progressivePeriodUntil${'$'}2${'$'}1: init, create, invoke, invoke_1, invokeSuspend + trap
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_init_prog
                |        (initCoroState
                |          [(0, .heapRef 0), (1, .heapRef listAddr), (2, .ext (.clock clk)),
                |           (3, .ext (.instant start)), (4, .ext (.timeZone tz)), (5, .ext .continuation)] {}
                |          { objects := #[.instance cP21 []] }) = some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_create_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] {}
                |          { objects := #[.instance cP21
                |            [("${'$'}unitProgression", .heapRef listAddr), ("${'$'}clock", .ext (.clock clk)),
                |             ("${'$'}this_progressivePeriodUntil", .ext (.instant start)),
                |             ("${'$'}timeZone", .ext (.timeZone tz)), ("label", .i32 0)]] }) =
                |        some (.heapRef 1, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 4 350) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
                |            activeSteps := 1, suspendOnDelay := true,
                |            clockNow := fun _ => now0, plusTz := plusTz }
                |          { objects := #[
                |              .instance cP21
                |                [("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)),
                |                 ("${'$'}timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expDP21) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 5 350) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
                |            activeSteps := 1, suspendOnDelay := true,
                |            clockNow := fun _ => now0, plusTz := plusTz }
                |          { objects := #[
                |              .instance cP21
                |                [("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)),
                |                 ("${'$'}timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expDP21) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
                |          { stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
                |            activeSteps := 1, suspendOnDelay := false,
                |            clockNow := fun i => if i == 0 then now0 else now1,
                |            plusTz := plusTz, untilTz := untilTz }
                |          { objects := #[
                |              .instance cP21
                |                [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("I${'$'}0", .i32 0),
                |                 ("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)),
                |                 ("${'$'}timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .unit, endSt) ∧
                |      endSt.heap.lastDelayDur = some expDP21 ∧
                |      endSt.heap.stateVal = .pair (.ext (.timeUnit uRes)) (.ext (.period pRes))) ∧
                |    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350
                |      TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
                |      (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
                |        { stateVal := .pair (.ext (.timeUnit uMiss)) (.ext (.period pInit)),
                |          activeSteps := 1, suspendOnDelay := true,
                |          clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz }
                |        { objects := #[
                |            .instance cP21
                |              [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("I${'$'}0", .i32 0),
                |               ("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |               ("${'$'}this_progressivePeriodUntil", .ext (.instant start)),
                |               ("${'$'}timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
                |            .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
                |            .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |          ] }) = none ∧
                |    -- 4. progressivePeriodUntil${'$'}4${'$'}1: init, create, invoke, invoke_1, invokeSuspend + trap
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_init_prog
                |        (initCoroState
                |          [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.clock clk)),
                |           (3, .ext (.instant start)), (4, .ext .continuation)] {}
                |          { objects := #[.instance cP41 []] }) = some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_create_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] {}
                |          { objects := #[
                |              .instance cP41
                |                [("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |                #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) = some (.heapRef 3, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 4 350) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
                |            activeSteps := 1, suspendOnDelay := true, clockNow := fun _ => now0 }
                |          { objects := #[
                |              .instance cP41
                |                [("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |                #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expDP41) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 5 350) 40
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)]
                |          { stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
                |            activeSteps := 1, suspendOnDelay := true, clockNow := fun _ => now0 }
                |          { objects := #[
                |              .instance cP41
                |                [("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |                #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .coroutineSuspended, endSt) ∧ endSt.heap.lastDelayDur = some expDP41) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
                |        (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
                |          { stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
                |            activeSteps := 1, suspendOnDelay := false,
                |            clockNow := fun i => if i == 0 then now0 else now1, untilTime := untilTime }
                |          { objects := #[
                |              .instance cP41
                |                [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("I${'$'}0", .i32 0),
                |                 ("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |                 ("${'$'}this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
                |              .objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |                #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
                |              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |            ] }) =
                |        some (.ext .unit, endSt) ∧
                |      endSt.heap.lastDelayDur = some expDP41 ∧
                |      endSt.heap.stateVal = .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pResT))) ∧
                |    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350
                |      TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
                |      (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
                |        { stateVal := .pair (.ext (.timeUnit (.timeBased tuMiss))) (.ext (.period pInit)),
                |          activeSteps := 1, suspendOnDelay := true,
                |          clockNow := fun _ => now0, untilTime := untilTime }
                |        { objects := #[
                |            .instance cP41
                |              [("L${'$'}0", .ext .produceStateScope), ("L${'$'}1", .null), ("I${'$'}0", .i32 0),
                |               ("${'$'}unitProgression", .heapRef 2), ("${'$'}clock", .ext (.clock clk)),
                |               ("${'$'}this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
                |            .objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |              #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
                |            .instance "java/util/ArrayList" [("arr", .heapRef 1)]
                |          ] }) = none := by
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
                |  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
                |  rcases periodUntil_2_1_init_equiv u start tz clk with ⟨s21i, h21i, _⟩
                |  rcases periodUntil_2_1_create_equiv u start tz clk with ⟨s21c, h21c, _⟩
                |  have h21b := periodUntil_2_1_invoke_and_bridge_equiv u start now0 tz clk pInit plusTz hM21
                |  have h21s := periodUntil_2_1_invokeSuspend_schedule_resume_trap_equiv
                |    u start now0 now1 tz clk pInit plusTz untilTz huNz hM21
                |  have h41b := periodUntil_4_1_init_create_invoke_equiv
                |    start now0 tu clk pInit dSum hSum hP41 hM41
                |  rcases h41b.1 with ⟨s41i, h41i, _⟩
                |  rcases h41b.2.1 with ⟨s41c, h41c, _⟩
                |  have h41s := periodUntil_4_1_invokeSuspend_schedule_resume_trap_equiv
                |    tu start now0 now1 clk pInit untilTime dSum htuNz hSum hP41 hM41
                |  rcases progressivePeriodUntil_2_1_init_equiv listAddr clk start tz with ⟨sp21i, hp21i, _⟩
                |  rcases progressivePeriodUntil_2_1_create_equiv listAddr clk start tz with ⟨sp21c, hp21c, _⟩
                |  have hp21b := progressivePeriodUntil_2_1_invoke_and_bridge_equiv
                |    u1 u2 hNe start now0 tz clk pInit plusTz hMP21
                |  have hp21s := progressivePeriodUntil_2_1_invokeSuspend_minOf_resume_trap_equiv
                |    u1 u2 uMiss uRes pInit pRes start now0 now1 tz clk plusTz untilTz
                |    hNe hMiss1 hMiss2 hu1Nz hu2Nz hOk1 hOk2 hProg hMP21
                |  have hp41b := progressivePeriodUntil_4_1_init_create_invoke_equiv
                |    tu1 tu2 hNeT start now0 clk pInit d1 d2 hSum1 hSum2 hPP1 hPP2 hMP41
                |  rcases hp41b.1 with ⟨sp41i, hp41i, _⟩
                |  rcases hp41b.2.1 with ⟨sp41c, hp41c, _⟩
                |  have hp41s := progressivePeriodUntil_4_1_invokeSuspend_minOf_resume_trap_equiv
                |    tu1 tu2 tuMiss tuRes pInit pResT start now0 now1 clk untilTime d1 d2
                |    hNeT hMiss1T hMiss2T hNz1 hNz2 hSum1 hSum2 hOk1T hOk2T hProgT hPP1 hPP2 hMP41
                |  exact ⟨⟨s21i, h21i⟩, ⟨s21c, h21c⟩, h21b.2.2.1, h21b.2.2.2, h21s.2.1,
                |    ⟨s41i, h41i⟩, ⟨s41c, h41c⟩, h41b.2.2.2.2.1, h41b.2.2.2.2.2, h41s.2.1,
                |    ⟨sp21i, hp21i⟩, ⟨sp21c, hp21c⟩, hp21b.2.2.1, hp21b.2.2.2, hp21s.2.1, hp21s.2.2.2.1,
                |    ⟨sp41i, hp41i⟩, ⟨sp41c, hp41c⟩, hp41b.2.2.2.2.1, hp41b.2.2.2.2.2, hp41s.2.1, hp41s.2.2.2.1⟩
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
                "proofs.KotlinJvmEquiv.PeriodUntilCoroutinesProgressive",
            ),
            defaultOpens = listOf(
                "TimeUtil.JvmVerification",
                "TimeUtil.Model",
                "TimeUtil.KotlinJvmVerification",
            ),
        )
    }
}
