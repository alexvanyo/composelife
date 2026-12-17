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

import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying the composable `progressivePeriodUntil` and `periodUntil` recomposition
 * overloads in `PeriodUntil.kt` against the live compiled `PeriodUntilKt.class` JVM bytecode lifted into Lean 4.
 */
class ProgressivePeriodUntilVerificationTests {
    @Test
    fun progressivePeriodUntil_composables_bytecode_initial_composition() {
        PeriodUntilVerificationTests.spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_progressivePeriodUntil_composable_initial_composition",
            leanBody = """
                |theorem real_progressivePeriodUntil_composable_initial_composition
                |    (resolveProg : String → Option (List JvmInstr)) (hext : ExtendsTimeProgs resolveProg)
                |    (d : Nat) (hd : 4 ≤ d) (clockId : Nat) (start : Int64) (units : List DateTimeUnit)
                |    (tz : String) (changed : UInt32) (hne : units ≠ []) (hlen : units.length < 2 ^ 31)
                |    (hp : TimeHeap)
                |    (hNotMin : ∀ u ∈ units, periodNoAbsMin
                |      (periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u) u)
                |    (listAddr arrAddr : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
                |    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
                |    (harr : jh.get? arrAddr = some (.objArray "kotlinx/datetime/DateTimeUnit"
                |      (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray))
                |    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
                |    ∃ resPair endSt,
                |      periodUntilWithProgressiveUnitsModel (units.map fun u =>
                |        (u, periodUntilWithUnitModel (hp.untilTz start (hp.clockNow hp.clockReads) u tz) u)) =
                |          some resPair ∧
                |      Jvm.runJvmRes (mkTimeHooks resolveProg d (70 * units.length + 70)) 220
                |          TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog
                |          (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
                |            (2, .heapRef listAddr), (3, .ext (.timeZone tz)), (4, .ext .composer),
                |            (5, .i32 changed)] hp jh) =
                |        some (unitPairVal resPair.1 resPair.2, endSt) ∧
                |      HasTimeStaticsClean endSt.jvmHeap ∧
                |      endSt.heap.clockReads = hp.clockReads + 1 ∧
                |      endSt.heap.closures = hp.closures.push
                |        ("PeriodUntilKt${'$'}progressivePeriodUntil${'$'}2${'$'}1",
                |          [.heapRef listAddr, .ext (.clock clockId), .ext (.instant start), .ext (.timeZone tz)]) ∧
                |      endSt.heap.composer.stateCells =
                |        (hp.composer.nextStateId, unitPairVal resPair.1 resPair.2) :: hp.composer.stateCells ∧
                |      endSt.heap.composer.groupStack = [] := by
                |  have hP : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog := rfl
                |  rw [hP]
                |  exact progressivePeriodUntil_initialComposition_equiv resolveProg hext d _ 220 hd (Nat.le_refl _)
                |    start clockId units tz changed hne hlen (Nat.le_refl _) hp hNotMin listAddr arrAddr jh hc
                |    hlist harr hgroups hstack
            """.trimMargin(),
        )
    }

    @Test
    fun progressivePeriodUntil_timeBased_composable_bytecode_initial_composition() {
        PeriodUntilVerificationTests.spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_progressivePeriodUntil_timeBased_composable_initial_composition",
            leanBody = """
                |theorem real_progressivePeriodUntil_timeBased_composable_initial_composition
                |    (resolveProg : String → Option (List JvmInstr)) (hext : ExtendsTimeProgs resolveProg)
                |    (d : Nat) (hd : 4 ≤ d) (clockId : Nat) (start : Int64) (units : List TimeBasedUnit)
                |    (changed : UInt32) (hne : units ≠ []) (hlen : units.length < 2 ^ 31)
                |    (hp : TimeHeap)
                |    (hNotMin : ∀ u ∈ units, timePeriodNoAbsMin
                |      (periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) u) u) u)
                |    (listAddr arrAddr : Nat) (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
                |    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
                |    (harr : jh.get? arrAddr = some (.objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |      (units.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray))
                |    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
                |    ∃ resPair endSt,
                |      periodUntilWithProgressiveUnitsTimeModel (units.map fun u =>
                |        (u, periodUntilWithUnitTimeModel (hp.untilTime start (hp.clockNow hp.clockReads) u) u)) =
                |          some resPair ∧
                |      Jvm.runJvmRes (mkTimeHooks resolveProg d (70 * units.length + 70)) 220
                |          TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog
                |          (initTimeJvmState [(0, .ext (.instant start)), (1, .ext (.clock clockId)),
                |            (2, .heapRef listAddr), (3, .ext .composer), (4, .i32 changed)] hp jh) =
                |        some (unitTimePairVal resPair.1 resPair.2, endSt) ∧
                |      HasTimeStaticsClean endSt.jvmHeap ∧
                |      endSt.heap.clockReads = hp.clockReads + 1 ∧
                |      endSt.heap.closures = hp.closures.push
                |        ("PeriodUntilKt${'$'}progressivePeriodUntil${'$'}4${'$'}1",
                |          [.heapRef listAddr, .ext (.clock clockId), .ext (.instant start)]) ∧
                |      endSt.heap.composer.stateCells =
                |        (hp.composer.nextStateId, unitTimePairVal resPair.1 resPair.2) :: hp.composer.stateCells ∧
                |      endSt.heap.composer.groupStack = [] := by
                |  have hP1 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog := rfl
                |  rw [hP1]
                |  exact progressivePeriodUntil_1_initialComposition_equiv resolveProg hext d _ 220 hd (Nat.le_refl _)
                |    start clockId units changed hne hlen (Nat.le_refl _) hp hNotMin listAddr arrAddr jh hc
                |    hlist harr hgroups hstack
            """.trimMargin(),
        )
    }

    @Test
    fun periodUntil_1_composable_bytecode_recomposition() {
        PeriodUntilVerificationTests.spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_periodUntil_1_composable_recomposition",
            leanBody = """
                |theorem real_periodUntil_1_composable_recomposition
                |    (resolveProg : String → Option (List JvmInstr)) (hext : ExtendsTimeProgs resolveProg)
                |    (d subFuel : Nat) (hd : 2 ≤ d) (hsf : 40 ≤ subFuel)
                |    (start1 start2 : Int64) (clockId1 clockId2 : Nat)
                |    (tu1 tu2 : TimeBasedUnit) (changed1 changed2 : UInt32)
                |    (hnotForce : ((changed1 &&& 48) == 32) = false)
                |    (hp : TimeHeap)
                |    (hKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨ tu1 ≠ tu2)
                |    (hSameInst : hp.sameInstance (.instant start1) = true)
                |    (hSameUnit : hp.sameInstance (.timeUnit (.timeBased tu1)) = true)
                |    (jh : Jvm.JvmHeap TimeExt) (hc : HasTimeStaticsClean jh)
                |    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = []) :
                |    let p1 :=
                |      periodUntilWithUnitTimeModel (hp.untilTime start1 (hp.clockNow hp.clockReads) tu1) tu1
                |    let p2 :=
                |      periodUntilWithUnitTimeModel (hp.untilTime start2 (hp.clockNow (hp.clockReads + 1)) tu2) tu2
                |    (∃ endSt1 endSt2,
                |      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 200
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_1_prog
                |        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
                |          (2, .ext (.timeUnit (.timeBased tu1))), (3, .ext .composer),
                |          (4, .i32 changed1)] hp jh) = some (.ext (.period p1), endSt1) ∧
                |      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 200
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_1_prog
                |        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
                |          (2, .ext (.timeUnit (.timeBased tu1))), (3, .ext .composer),
                |          (4, .i32 changed1)] endSt1.heap endSt1.jvmHeap) = some (.ext (.period p1), endSt2) ∧
                |      endSt2.heap.clockReads = hp.clockReads + 1 ∧
                |      endSt2.heap.closures = endSt1.heap.closures ∧
                |      endSt2.heap.composer.stateCells = endSt1.heap.composer.stateCells ∧
                |      endSt2.heap.composer.groupStack = []) ∧
                |    (∃ endSt1 endSt2,
                |      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 200
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_1_prog
                |        (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
                |          (2, .ext (.timeUnit (.timeBased tu1))), (3, .ext .composer),
                |          (4, .i32 changed1)] hp jh) = some (.ext (.period p1), endSt1) ∧
                |      Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 200
                |        TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_1_prog
                |        (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)),
                |          (2, .ext (.timeUnit (.timeBased tu2))), (3, .ext .composer),
                |          (4, .i32 changed2)] endSt1.heap endSt1.jvmHeap) = some (.ext (.period p2), endSt2) ∧
                |      endSt2.heap.clockReads = hp.clockReads + 2 ∧
                |      endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
                |      endSt2.heap.composer.groupStack = []) := by
                |  have hC1 : TimeUtil.RealJvmBytecode.PeriodUntilKt_periodUntil_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_periodUntil_1_prog := rfl
                |  rw [hC1]
                |  obtain ⟨e1, e2, hr1, hr2, -, hreads, hcl, hcells, -, -, hgst⟩ :=
                |    periodUntil_1_sameKey_recompose_equiv resolveProg hext d subFuel 200 hd hsf (Nat.le_refl _)
                |      start1 clockId1 tu1 changed1 hnotForce hp hSameInst hSameUnit jh hc hgroups hstack
                |  obtain ⟨f1, f2, gr1, gr2, -, greads, -, -, gnid, ggst⟩ :=
                |    periodUntil_1_changedKey_recompose_equiv resolveProg hext d subFuel 200 hd hsf (Nat.le_refl _)
                |      start1 start2 clockId1 clockId2 tu1 tu2 changed1 changed2 hp hKeyChanged
                |      jh hc hgroups hstack
                |  exact ⟨⟨e1, e2, hr1, hr2, hreads, hcl, hcells, hgst⟩,
                |    ⟨f1, f2, gr1, gr2, greads, gnid, ggst⟩⟩
            """.trimMargin(),
        )
    }

    @Test
    fun progressivePeriodUntil_composables_bytecode_recomposition() {
        PeriodUntilVerificationTests.spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_progressivePeriodUntil_composables_recomposition",
            leanBody = """
                |theorem real_progressivePeriodUntil_composables_recomposition
                |    (resolveProg : String → Option (List JvmInstr)) (hext : ExtendsTimeProgs resolveProg)
                |    (d subFuel : Nat) (hd : 4 ≤ d)
                |    (start1 start2 : Int64) (clockId1 clockId2 : Nat)
                |    (units1 units2 : List DateTimeUnit) (tunits1 tunits2 : List TimeBasedUnit)
                |    (tz1 tz2 : String) (changed1 changed2 : UInt32)
                |    (hne1 : units1 ≠ []) (hlen1 : units1.length < 2 ^ 31)
                |    (hfuel1 : 70 * units1.length + 70 ≤ subFuel)
                |    (hne2 : units2 ≠ []) (hlen2 : units2.length < 2 ^ 31)
                |    (hfuel2 : 70 * units2.length + 70 ≤ subFuel)
                |    (htne1 : tunits1 ≠ []) (htlen1 : tunits1.length < 2 ^ 31)
                |    (htfuel1 : 70 * tunits1.length + 70 ≤ subFuel)
                |    (htne2 : tunits2 ≠ []) (htlen2 : tunits2.length < 2 ^ 31)
                |    (htfuel2 : 70 * tunits2.length + 70 ≤ subFuel)
                |    (hp : TimeHeap)
                |    (hNotMin1 : ∀ u ∈ units1,
                |      periodNoAbsMin (periodUntilWithUnitModel
                |        (hp.untilTz start1 (hp.clockNow hp.clockReads) u tz1) u) u)
                |    (hNotMin2 : ∀ u ∈ units2,
                |      periodNoAbsMin (periodUntilWithUnitModel
                |        (hp.untilTz start2 (hp.clockNow (hp.clockReads + 1)) u tz2) u) u)
                |    (htNotMin1 : ∀ u ∈ tunits1,
                |      timePeriodNoAbsMin (periodUntilWithUnitTimeModel
                |        (hp.untilTime start1 (hp.clockNow hp.clockReads) u) u) u)
                |    (htNotMin2 : ∀ u ∈ tunits2,
                |      timePeriodNoAbsMin (periodUntilWithUnitTimeModel
                |        (hp.untilTime start2 (hp.clockNow (hp.clockReads + 1)) u) u) u)
                |    (listAddr1 arrAddr1 listAddr2 arrAddr2 : Nat)
                |    (tlistAddr1 tarrAddr1 tlistAddr2 tarrAddr2 : Nat)
                |    (jh jht : Jvm.JvmHeap TimeExt)
                |    (hc : HasTimeStaticsClean jh) (hct : HasTimeStaticsClean jht)
                |    (hlist1 : jh.get? listAddr1 =
                |      some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr1)]))
                |    (harr1 : jh.get? arrAddr1 =
                |      some (.objArray "kotlinx/datetime/DateTimeUnit"
                |        (units1.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray))
                |    (htlist1 : jht.get? tlistAddr1 =
                |      some (.instance "java/util/ArrayList" [("arr", .heapRef tarrAddr1)]))
                |    (htarr1 : jht.get? tarrAddr1 =
                |      some (.objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |        (tunits1.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray))
                |    (hKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨
                |      units1 ≠ units2 ∨ tz1 ≠ tz2)
                |    (htKeyChanged : start1 ≠ start2 ∨ clockEqWith hp.clockEq clockId1 clockId2 = false ∨
                |      tunits1 ≠ tunits2)
                |    (hgroups : hp.composer.groups = []) (hstack : hp.composer.groupStack = [])
                |    (hlist2 : jh.get? listAddr2 =
                |      some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr2)]))
                |    (harr2 : jh.get? arrAddr2 =
                |      some (.objArray "kotlinx/datetime/DateTimeUnit"
                |        (units2.map fun u => Jvm.JvmVal.ext (TimeExt.timeUnit u)).toArray))
                |    (htlist2 : jht.get? tlistAddr2 =
                |      some (.instance "java/util/ArrayList" [("arr", .heapRef tarrAddr2)]))
                |    (htarr2 : jht.get? tarrAddr2 =
                |      some (.objArray "kotlinx/datetime/DateTimeUnit${'$'}TimeBased"
                |        (tunits2.map fun u =>
                |          Jvm.JvmVal.ext (TimeExt.timeUnit (.timeBased u))).toArray)) :
                |    (let pairs1 := units1.map fun u =>
                |      (u, periodUntilWithUnitModel (hp.untilTz start1 (hp.clockNow hp.clockReads) u tz1) u)
                |     let pairs2 := units2.map fun u =>
                |      (u, periodUntilWithUnitModel (hp.untilTz start2 (hp.clockNow (hp.clockReads + 1)) u tz2) u)
                |     ∃ resPair1 resPair2 endSt1 endSt2,
                |       periodUntilWithProgressiveUnitsModel pairs1 = some resPair1 ∧
                |       periodUntilWithProgressiveUnitsModel pairs2 = some resPair2 ∧
                |       Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 220
                |         TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog
                |         (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
                |           (2, .heapRef listAddr1), (3, .ext (.timeZone tz1)), (4, .ext .composer),
                |           (5, .i32 changed1)] hp jh) = some (unitPairVal resPair1.1 resPair1.2, endSt1) ∧
                |       Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 220
                |         TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog
                |         (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)),
                |           (2, .heapRef listAddr2), (3, .ext (.timeZone tz2)), (4, .ext .composer),
                |           (5, .i32 changed2)] endSt1.heap endSt1.jvmHeap) =
                |         some (unitPairVal resPair2.1 resPair2.2, endSt2) ∧
                |       endSt2.heap.clockReads = hp.clockReads + 2 ∧
                |       endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
                |       endSt2.heap.composer.groupStack = []) ∧
                |    (let tpairs1 := tunits1.map fun u =>
                |      (u, periodUntilWithUnitTimeModel (hp.untilTime start1 (hp.clockNow hp.clockReads) u) u)
                |     let tpairs2 := tunits2.map fun u =>
                |      (u, periodUntilWithUnitTimeModel (hp.untilTime start2 (hp.clockNow (hp.clockReads + 1)) u) u)
                |     ∃ resPair1 resPair2 endSt1 endSt2,
                |       periodUntilWithProgressiveUnitsTimeModel tpairs1 = some resPair1 ∧
                |       periodUntilWithProgressiveUnitsTimeModel tpairs2 = some resPair2 ∧
                |       Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 220
                |         TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog
                |         (initTimeJvmState [(0, .ext (.instant start1)), (1, .ext (.clock clockId1)),
                |           (2, .heapRef tlistAddr1), (3, .ext .composer), (4, .i32 changed1)] hp jht) =
                |         some (unitTimePairVal resPair1.1 resPair1.2, endSt1) ∧
                |       Jvm.runJvmRes (mkTimeHooks resolveProg d subFuel) 220
                |         TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog
                |         (initTimeJvmState [(0, .ext (.instant start2)), (1, .ext (.clock clockId2)),
                |           (2, .heapRef tlistAddr2), (3, .ext .composer), (4, .i32 changed2)]
                |           endSt1.heap endSt1.jvmHeap) =
                |         some (unitTimePairVal resPair2.1 resPair2.2, endSt2) ∧
                |       endSt2.heap.clockReads = hp.clockReads + 2 ∧
                |       endSt2.heap.composer.nextStateId = hp.composer.nextStateId + 2 ∧
                |       endSt2.heap.composer.groupStack = []) := by
                |  have hP : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_prog := rfl
                |  have hP1 : TimeUtil.RealJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog =
                |      TimeUtil.KotlinJvmBytecode.PeriodUntilKt_progressivePeriodUntil_1_prog := rfl
                |  rw [hP, hP1]
                |  obtain ⟨rp1, rp2, e1, e2, hm1, hm2, hr1, hr2, -, hreads, -, -, hnid, hgst⟩ :=
                |    progressivePeriodUntil_changedKey_recompose_equiv resolveProg hext d subFuel 220 hd
                |      (Nat.le_refl _) start1 start2 clockId1 clockId2 units1 units2 tz1 tz2 changed1 changed2
                |      hne1 hlen1 hfuel1 hne2 hlen2 hfuel2 hp hNotMin1 hNotMin2 listAddr1 arrAddr1 listAddr2
                |      arrAddr2 jh hc hlist1 harr1 hKeyChanged hgroups hstack hlist2 harr2
                |  obtain ⟨trp1, trp2, f1, f2, thm1, thm2, thr1, thr2, -, threads, -, -, thnid, thgst⟩ :=
                |    progressivePeriodUntil_1_changedKey_recompose_equiv resolveProg hext d subFuel 220 hd
                |      (Nat.le_refl _) start1 start2 clockId1 clockId2 tunits1 tunits2 changed1 changed2
                |      htne1 htlen1 htfuel1 htne2 htlen2 htfuel2 hp htNotMin1 htNotMin2 tlistAddr1 tarrAddr1
                |      tlistAddr2 tarrAddr2 jht hct htlist1 htarr1 htKeyChanged hgroups hstack htlist2 htarr2
                |  exact ⟨⟨rp1, rp2, e1, e2, hm1, hm2, hr1, hr2, hreads, hnid, hgst⟩,
                |    ⟨trp1, trp2, f1, f2, thm1, thm2, thr1, thr2, threads, thnid, thgst⟩⟩
            """.trimMargin(),
        )
    }
}
