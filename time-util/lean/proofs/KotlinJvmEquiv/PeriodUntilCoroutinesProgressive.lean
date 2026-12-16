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

import proofs.KotlinJvmEquiv.PeriodUntilCoroutines

namespace TimeUtil.KotlinJvmVerification

open TimeUtil.JvmVerification
open TimeUtil.KotlinJvmBytecode
open TimeUtil.Model

set_option maxRecDepth 12000

/-! # Progressive Coroutine `produceState` Producer Verification

Verifies all 10 lifted JVM methods across the 2 progressive `produceState` `SuspendLambda` classes:
* `PeriodUntilKt$progressivePeriodUntil$2$1` (`<init>`, `create`, `invoke`, `invoke_1`, `invokeSuspend`)
* `PeriodUntilKt$progressivePeriodUntil$4$1` (`<init>`, `create`, `invoke`, `invoke_1`, `invokeSuspend`)
-/

private def isCoroWhenStop : JvmInstr → Bool
  | .aload 2 => true
  | .aload 9 => true
  | .aload 10 => true
  | .aload 11 => true
  | .aload 12 => true
  | i => isCoroStop i

local macro "coro_wchunk" : conv =>
  `(conv| (coro_drop; rw [Jvm.runJvmResFast_stepBlockChunkWith _ isCoroWhenStop 64]; (conv => arg 2; coro_whnf_blk); rw [Jvm.afterResBlockChunk_cont]))

local macro "coro_chunk8" : conv =>
  `(conv| (coro_drop; rw [Jvm.runJvmResFast_stepBlockChunkWith _ isCoroStop 8]; (conv => arg 2; coro_whnf_blk); rw [Jvm.afterResBlockChunk_cont]))

open Lean Meta Elab Tactic in
local elab "coro_eq_drop" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← g.getType
  if let some (_, lhs, _) := ty.eq? then
    if lhs.isAppOfArity ``List.drop 3 then
      let da := lhs.getAppArgs
      if let some n ← Jvm.Tactics.evalNatLit? da[1]! then
        let (_, eqP) ← Jvm.Tactics.fastDropListEq da[2]! n
        g.assign eqP
        return
  throwError "coro_eq_drop: expected `List.drop n prog = tail`"

private def whenUnitRem : DateTimeUnit → Nat
  | .timeBased _ => 7
  | .dateBased (.dayBased _) => 4
  | .dateBased (.monthBased _) => 1

private theorem step_coro_aload {d subFuel pc idx : Nat} {v : CoroVal}
    {stk : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hL : locs idx = v) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel) (.aload idx)
      ⟨pc, stk, locs, jh, hp⟩ = .inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  dsimp only [Jvm.stepInstr]; rw [hL]

/-! ### 3. `PeriodUntilKt$progressivePeriodUntil$2$1` (5 methods) -/

theorem progressivePeriodUntil_2_1_init_equiv (listAddr : Nat) (clk : Nat) (start : Int64) (tz : String) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" []] }
    ∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_progressivePeriodUntil_2_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .heapRef listAddr), (2, .ext (.clock clk)),
          (3, .ext (.instant start)), (4, .ext (.timeZone tz)), (5, .ext .continuation)] {} jh0) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$unitProgression" = some (.heapRef listAddr) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk)) ∧
      coroGetField? endSt.jvmHeap 0 "$this_progressivePeriodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 0 "$timeZone" = some (.ext (.timeZone tz)) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 0) := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem progressivePeriodUntil_2_1_create_equiv (listAddr : Nat) (clk : Nat) (start : Int64) (tz : String) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
      [("$unitProgression", .heapRef listAddr), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)),
       ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_progressivePeriodUntil_2_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] {} jh0) =
        some (.heapRef 1, endSt) ∧
      coroGetField? endSt.jvmHeap 1 "L$0" = some (.ext .produceStateScope) ∧
      coroGetField? endSt.jvmHeap 1 "$unitProgression" = some (.heapRef listAddr) ∧
      coroGetField? endSt.jvmHeap 1 "$clock" = some (.ext (.clock clk)) ∧
      coroGetField? endSt.jvmHeap 1 "$this_progressivePeriodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 1 "$timeZone" = some (.ext (.timeZone tz)) := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Symbolic `when (unit)` reduction for the first element (`u1`, PC 56 -> PC 129) in `progressivePeriodUntil$2$1`. -/
private theorem prog_2_1_when1 {d subFuel : Nat}
    {u1 : DateTimeUnit} {uCur : CoroVal} {pInit : DateTimePeriodModel}
    {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    {tail : List JvmInstr} (k : Nat)
    (hL2 : locs 2 = .ext .produceStateScope)
    (hL9 : locs 9 = .ext (.timeUnit u1))
    (hL11 : locs 11 = .ext (.timeUnit u1))
    (hSv : hp.stateVal = .pair uCur (.ext (.period pInit)))
    (htail : PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog.drop 56 = tail) :
    Jvm.runJvmResFast (mkTimeCoroHooks (d + 1) subFuel) (k + 30)
      PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 56 tail
      { pc := 56, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast (mkTimeCoroHooks (d + 1) subFuel) (whenUnitRem u1 + k)
      PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 129
      (PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog.drop 129)
      { pc := 129, stack := [.ext (.period (nextTargetPeriod pInit u1))],
        locals := locs, jvmHeap := jh, heap := hp } := by
  subst htail
  cases hp with
  | mk sv act sd ld cr cn pt ut utt =>
    dsimp only at hSv; subst hSv
    cases u1 with
    | timeBased tb =>
      conv => lhs; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL11) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL2) rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL9) rfl]; coro_wchunk; rw [coro_goto_step]
      dsimp only [nextTargetPeriod, whenUnitRem]; rw [Nat.add_comm 7 k, u64_add_toInt64]
    | dateBased du =>
      cases du with
      | dayBased day =>
        conv => lhs; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL11) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL11) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL2) rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL9) rfl]; coro_wchunk; rw [coro_goto_step]
        dsimp only [nextTargetPeriod, whenUnitRem]; rw [Nat.add_comm 4 k, u32_add_toInt32]
      | monthBased mon =>
        conv => lhs; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL11) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL11) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL11) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL2) rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL9) rfl]; coro_wchunk; rw [coro_goto_step]
        dsimp only [nextTargetPeriod, whenUnitRem]; rw [Nat.add_comm 1 k, u32_add_toInt32]

/-- Symbolic `when (unit)` reduction for the second element (`u2`, PC 147 -> PC 220) in `progressivePeriodUntil$2$1`. -/
private theorem prog_2_1_when2 {d subFuel : Nat}
    {u2 : DateTimeUnit} {uCur : CoroVal} {pInit : DateTimePeriodModel}
    {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    {tail : List JvmInstr} (k : Nat)
    (hL2 : locs 2 = .ext .produceStateScope)
    (hL10 : locs 10 = .ext (.timeUnit u2))
    (hL12 : locs 12 = .ext (.timeUnit u2))
    (hSv : hp.stateVal = .pair uCur (.ext (.period pInit)))
    (htail : PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog.drop 147 = tail) :
    Jvm.runJvmResFast (mkTimeCoroHooks (d + 1) subFuel) (k + 30)
      PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 147 tail
      { pc := 147, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast (mkTimeCoroHooks (d + 1) subFuel) (whenUnitRem u2 + k)
      PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 220
      (PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog.drop 220)
      { pc := 220, stack := [.ext (.period (nextTargetPeriod pInit u2))],
        locals := locs, jvmHeap := jh, heap := hp } := by
  subst htail
  cases hp with
  | mk sv act sd ld cr cn pt ut utt =>
    dsimp only at hSv; subst hSv
    cases u2 with
    | timeBased tb =>
      conv => lhs; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL12) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL2) rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL10) rfl]; coro_wchunk; rw [coro_goto_step]
      dsimp only [nextTargetPeriod, whenUnitRem]; rw [Nat.add_comm 7 k, u64_add_toInt64]
    | dateBased du =>
      cases du with
      | dayBased day =>
        conv => lhs; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL12) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL12) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL2) rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL10) rfl]; coro_wchunk; rw [coro_goto_step]
        dsimp only [nextTargetPeriod, whenUnitRem]; rw [Nat.add_comm 4 k, u32_add_toInt32]
      | monthBased mon =>
        conv => lhs; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL12) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL12) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL12) rfl]; coro_wchunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL2) rfl]; coro_wchunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_aload hL10) rfl]; coro_wchunk; rw [coro_goto_step]
        dsimp only [nextTargetPeriod, whenUnitRem]; rw [Nat.add_comm 1 k, u32_add_toInt32]

/-- Shared tail from PC 284 (`periodUntilWithProgressiveUnits`) to `Unit` return when `activeSteps = 0`. -/
private theorem prog_2_1_from284
    (u1 u2 uRes : DateTimeUnit) (pRes : DateTimePeriodModel)
    (start now1 : Int64) (tz : String) (listAddr : Nat)
    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64)
    (hp : TimeCoroHeap) (jh : Jvm.JvmHeap TimeCoroExt) (locs : Nat → CoroVal)
    (hAct : hp.activeSteps = 0) (hUntil : hp.untilTz = untilTz)
    (hL2 : locs 2 = .ext .produceStateScope)
    (hUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hList : Jvm.extractListArray? jh listAddr = some #[.ext (.timeUnit u1), .ext (.timeUnit u2)])
    (hu1Nz : coroUnitNonZero u1 = true) (hu2Nz : coroUnitNonZero u2 = true)
    (hOk1 : coroPeriodNoAbsMin (periodUntilWithUnitModel (untilTz start now1 u1 tz) u1) u1 = true)
    (hOk2 : coroPeriodNoAbsMin (periodUntilWithUnitModel (untilTz start now1 u2 tz) u2) u2 = true)
    (hProg : periodUntilWithProgressiveUnitsModel
      [(u1, periodUntilWithUnitModel (untilTz start now1 u1 tz) u1),
       (u2, periodUntilWithUnitModel (untilTz start now1 u2 tz) u2)] = some (uRes, pRes))
    (f : Nat) (hf : 10 ≤ f) (tail : List JvmInstr)
    (htail : tail =
      [.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;",
       .invokeinterface "androidx/compose/runtime/ProduceStateScope" "setValue" "(Ljava/lang/Object;)V",
       .goto 11,
       .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
       .areturn,
       .newClass "java/lang/IllegalStateException",
       .dup,
       .ldcStr "call to 'resume' before 'invoke' with coroutine",
       .invokespecial "java/lang/IllegalStateException" "<init>" "(Ljava/lang/String;)V",
       .athrow]) :
    ∃ endSt,
      Jvm.runJvmResFast (mkTimeCoroHooks 2 350) f PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 284
        tail
        { pc := 284
          stack := [.ext (.timeZone tz), .heapRef listAddr, .ext (.instant now1),
                    .ext (.instant start), .ext .produceStateScope]
          locals := locs, jvmHeap := jh, heap := hp } = some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = hp.lastDelayDur ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit uRes)) (.ext (.period pRes)) := by
  subst htail
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  cases hp with
  | mk sv act sd ld cr cn pt ut utt =>
    dsimp only at hAct hUntil; subst hAct; subst hUntil
    have hstep := step_coro_progressive_tz2 (d := 1) (subFuel := 350) (pc := 284)
      (locs := locs) (rest := [.ext .produceStateScope])
      (hp := ⟨sv, 0, sd, ld, cr, cn, pt, ut, utt⟩) hList hu1Nz hu2Nz hOk1 hOk2 hProg
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]
    conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_goto_step]; coro_drop
    have hl : Jvm.stepInstr (mkTimeCoroHooks 2 350) (.aload 2)
        ⟨11, [], locs, jh, ⟨.pair (.ext (.timeUnit uRes)) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨12, [.ext .produceStateScope], locs, jh,
          ⟨.pair (.ext (.timeUnit uRes)) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hL2]
    have hgs : Jvm.stepInstr (mkTimeCoroHooks 2 350) (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;")
        ⟨287, [], locs, jh, ⟨.pair (.ext (.timeUnit uRes)) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨288, [.ext .unit], locs, jh,
          ⟨.pair (.ext (.timeUnit uRes)) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hUnit]; rfl
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hl rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) hgs rfl]; coro_done
    exact ⟨_, rfl, rfl, rfl⟩

/-- Direct symbolic `minOf` + suspension proof at `selfRef = 0` (`jh0`) for `progressivePeriodUntil$2$1`. -/
private theorem prog_2_1_susp_fast_0
    (u1 u2 : DateTimeUnit) (hNe : u1 ≠ u2)
    (start now0 : Int64) (tz : String) (clk : Nat) (pInit : DateTimePeriodModel)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64)
    (hMinus : instantMinusNoOverflow
      (if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
       then plusTz start (nextTargetPeriod pInit u2) tz
       else plusTz start (nextTargetPeriod pInit u1) tz) now0 = true) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
         ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz
    }
    let t1 := plusTz start (nextTargetPeriod pInit u1) tz
    let t2 := plusTz start (nextTargetPeriod pInit u2) tz
    let minT := if t2 < t1 then t2 else t1
    let expDelay := (Model.Duration.ofLongUnit (minT - now0) .nanoseconds).rawValue
    ∃ endSt,
      Jvm.runJvmResFast (mkTimeCoroHooks 2 350) 350
        PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
        PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay := by
  dsimp only
  conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_indexOf2_hit rfl hNe) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifne_branch _ rfl]; coro_chunk8
  conv => arg 1; intro _; arg 1; lhs; rw [prog_2_1_when1 (d := 1) (subFuel := 350) (u1 := u1) (uCur := .ext (.timeUnit u2)) (pInit := pInit) 268 rfl rfl rfl rfl (by coro_eq_drop)]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk8
  conv => arg 1; intro _; arg 1; lhs; rw [prog_2_1_when2 (d := 1) (subFuel := 350) (u2 := u2) (uCur := .ext (.timeUnit u2)) (pInit := pInit) (whenUnitRem u1 + 220) rfl rfl rfl rfl (by coro_eq_drop)]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) step_coro_compareTo rfl, show (whenUnitRem u2).add (whenUnitRem u1 + 210) = (whenUnitRem u2 + (whenUnitRem u1 + 209)) + 1 from rfl]
  by_cases hlt : plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
  · have hM : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u2) tz) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if plusTz start (nextTargetPeriod pInit u1) tz < plusTz start (nextTargetPeriod pInit u2) tz
        then (4294967295 : UInt32)
        else if (plusTz start (nextTargetPeriod pInit u1) tz == plusTz start (nextTargetPeriod pInit u2) tz) = true
        then 0 else 1).toBitVec.sle 0#32) = false := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_fallthrough _ hsle]; coro_chunk; rw [coro_goto_step]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩
  · have hM : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u1) tz) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if plusTz start (nextTargetPeriod pInit u1) tz < plusTz start (nextTargetPeriod pInit u2) tz
        then (4294967295 : UInt32)
        else if (plusTz start (nextTargetPeriod pInit u1) tz == plusTz start (nextTargetPeriod pInit u2) tz) = true
        then 0 else 1).toBitVec.sle 0#32) = true := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_branch _ hsle]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩

private theorem prog_2_1_created_susp_fast
    (u1 u2 : DateTimeUnit) (hNe : u1 ≠ u2)
    (start now0 : Int64) (tz : String) (clk : Nat) (pInit : DateTimePeriodModel)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (hMinus : instantMinusNoOverflow
      (if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
       then plusTz start (nextTargetPeriod pInit u2) tz
       else plusTz start (nextTargetPeriod pInit u1) tz) now0 = true) :
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$timeZone", .ext (.timeZone tz)),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$clock", .ext (.clock clk)), ("$unitProgression", .heapRef 2)]
    ] }
    let hpAct : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz
    }
    ∃ subEnd,
      Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
        PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpAct jhCreated) =
        some (.ext .coroutineSuspended, subEnd) ∧
      subEnd.heap.lastDelayDur = some
        (Model.Duration.ofLongUnit
          ((if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
            then plusTz start (nextTargetPeriod pInit u2) tz
            else plusTz start (nextTargetPeriod pInit u1) tz) - now0) .nanoseconds).rawValue := by
  dsimp only
  conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_indexOf2_hit rfl hNe) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifne_branch _ rfl]; coro_chunk8
  conv => arg 1; intro _; arg 1; lhs; rw [prog_2_1_when1 (d := 2) (subFuel := 350) (u1 := u1) (uCur := .ext (.timeUnit u2)) (pInit := pInit) 268 rfl rfl rfl rfl (by coro_eq_drop)]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk8
  conv => arg 1; intro _; arg 1; lhs; rw [prog_2_1_when2 (d := 2) (subFuel := 350) (u2 := u2) (uCur := .ext (.timeUnit u2)) (pInit := pInit) (whenUnitRem u1 + 220) rfl rfl rfl rfl (by coro_eq_drop)]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) step_coro_compareTo rfl, show (whenUnitRem u2).add (whenUnitRem u1 + 210) = (whenUnitRem u2 + (whenUnitRem u1 + 209)) + 1 from rfl]
  by_cases hlt : plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
  · have hM : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u2) tz) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if plusTz start (nextTargetPeriod pInit u1) tz < plusTz start (nextTargetPeriod pInit u2) tz
        then (4294967295 : UInt32)
        else if (plusTz start (nextTargetPeriod pInit u1) tz == plusTz start (nextTargetPeriod pInit u2) tz) = true
        then 0 else 1).toBitVec.sle 0#32) = false := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_fallthrough _ hsle]; coro_chunk; rw [coro_goto_step]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩
  · have hM : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u1) tz) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if plusTz start (nextTargetPeriod pInit u1) tz < plusTz start (nextTargetPeriod pInit u2) tz
        then (4294967295 : UInt32)
        else if (plusTz start (nextTargetPeriod pInit u1) tz == plusTz start (nextTargetPeriod pInit u2) tz) = true
        then 0 else 1).toBitVec.sle 0#32) = true := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_branch _ hsle]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩

theorem progressivePeriodUntil_2_1_invoke_and_bridge_equiv
    (u1 u2 : DateTimeUnit) (hNe : u1 ≠ u2)
    (start now0 : Int64) (tz : String) (clk : Nat) (pInit : DateTimePeriodModel)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (hMinus : instantMinusNoOverflow
      (if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
       then plusTz start (nextTargetPeriod pInit u2) tz
       else plusTz start (nextTargetPeriod pInit u1) tz) now0 = true) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    let hpAct : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz
    }
    let t1 := plusTz start (nextTargetPeriod pInit u1) tz
    let t2 := plusTz start (nextTargetPeriod pInit u2) tz
    let minT := if t2 < t1 then t2 else t1
    let expDelay := (Model.Duration.ofLongUnit (minT - now0) .nanoseconds).rawValue
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 350) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 350) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) := by
  let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[
    .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
      [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)),
       ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
    .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
    .instance "java/util/ArrayList" [("arr", .heapRef 1)]
  ] }
  let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
    .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
      [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)),
       ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
    .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
    .instance "java/util/ArrayList" [("arr", .heapRef 1)],
    .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
      [("L$0", .ext .produceStateScope), ("label", .i32 0),
       ("$timeZone", .ext (.timeZone tz)),
       ("$this_progressivePeriodUntil", .ext (.instant start)),
       ("$clock", .ext (.clock clk)), ("$unitProgression", .heapRef 2)]
  ] }
  let hpIdle : TimeCoroHeap := { activeSteps := 0 }
  let hpAct : TimeCoroHeap := {
    stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
    activeSteps := 1, suspendOnDelay := true,
    clockNow := fun _ => now0, plusTz := plusTz
  }
  have hIdleInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 350) fInv PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
          some (.ext .unit, endSt) := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    have hsub : ∃ subEnd,
        Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpIdle jhCreated) =
          some (.ext .unit, subEnd) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_done
      exact ⟨_, rfl⟩
    rcases hsub with ⟨subEnd, hsub⟩
    conv => arg 1; intro _; lhs; coro_chunk
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 3],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
            jvmHeap := jhCreated, heap := hpIdle } =
          .inl (some { pc := 7, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 3],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
              jvmHeap := jhCreated, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350
                PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
                PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpIdle jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
    exact ⟨_, rfl⟩
  have hActInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 350) fInv PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit
            ((if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
              then plusTz start (nextTargetPeriod pInit u2) tz
              else plusTz start (nextTargetPeriod pInit u1) tz) - now0) .nanoseconds).rawValue := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    have hsub := prog_2_1_created_susp_fast u1 u2 hNe start now0 tz clk pInit plusTz hMinus
    rcases hsub with ⟨subEnd, hsub, hld⟩
    conv => arg 1; intro _; arg 1; lhs; coro_chunk
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 3],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
            jvmHeap := jhCreated, heap := hpAct } =
          .inl (some { pc := 7, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 3],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
              jvmHeap := jhCreated, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350
                PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
                PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpAct jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
    exact ⟨_, rfl, hld⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hIdleInv 40 (by omega) with ⟨endSt, hr⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr⟩
  · rcases hIdleInv 350 (by omega) with ⟨subEnd, hsub⟩
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
            jvmHeap := jh0, heap := hpIdle } =
          .inl (some { pc := 6, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
              jvmHeap := jh0, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 350) 350
                PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog 0
                PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
          some (.ext .unit, endSt) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl⟩
    rcases h1 with ⟨endSt, h1⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1⟩
  · rcases hActInv 40 (by omega) with ⟨endSt, hr, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld⟩
  · rcases hActInv 350 (by omega) with ⟨subEnd, hsub, hld⟩
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
            jvmHeap := jh0, heap := hpAct } =
          .inl (some { pc := 6, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
              jvmHeap := jh0, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 350) 350
                PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog 0
                PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit
            ((if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
              then plusTz start (nextTargetPeriod pInit u2) tz
              else plusTz start (nextTargetPeriod pInit u1) tz) - now0) .nanoseconds).rawValue := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl, hld⟩
    rcases h1 with ⟨endSt, h1, hld'⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hld'⟩

theorem progressivePeriodUntil_2_1_invokeSuspend_minOf_resume_trap_equiv
    (u1 u2 uMiss uRes : DateTimeUnit) (pInit pRes : DateTimePeriodModel)
    (start now0 now1 : Int64) (tz : String) (clk : Nat)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64)
    (hNe : u1 ≠ u2) (hMiss1 : u1 ≠ uMiss) (hMiss2 : u2 ≠ uMiss)
    (hu1Nz : coroUnitNonZero u1 = true) (hu2Nz : coroUnitNonZero u2 = true)
    (hOk1 : coroPeriodNoAbsMin (periodUntilWithUnitModel (untilTz start now1 u1 tz) u1) u1 = true)
    (hOk2 : coroPeriodNoAbsMin (periodUntilWithUnitModel (untilTz start now1 u2 tz) u2) u2 = true)
    (hProg : periodUntilWithProgressiveUnitsModel
      [(u1, periodUntilWithUnitModel (untilTz start now1 u1 tz) u1),
       (u2, periodUntilWithUnitModel (untilTz start now1 u2 tz) u2)] = some (uRes, pRes))
    (hMinus : instantMinusNoOverflow
      (if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
       then plusTz start (nextTargetPeriod pInit u2) tz
       else plusTz start (nextTargetPeriod pInit u1) tz) now0 = true) :
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
         ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("label", .i32 lbl)],
      .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz
    }
    let hpNoSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := false,
      clockNow := fun i => if i == 0 then now0 else now1, plusTz := plusTz, untilTz := untilTz
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
      activeSteps := 0, clockNow := fun _ => now1, plusTz := plusTz, untilTz := untilTz
    }
    let hpMiss : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit uMiss)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz
    }
    let t1 := plusTz start (nextTargetPeriod pInit u1) tz
    let t2 := plusTz start (nextTargetPeriod pInit u2) tz
    let minT := if t2 < t1 then t2 else t1
    let expDelay := (Model.Duration.ofLongUnit (minT - now0) .nanoseconds).rawValue
    -- 1. Suspends on delay with exact minOf across both DateTimeUnit candidates (all 3 unit kinds, both winners)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    -- 2. Non-suspending delay loops back, recomputes progressive units, exits with Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpNoSusp (mkJh 0)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit uRes)) (.ext (.period pRes))) ∧
    -- 3. Resumes at label = 1, updates stateVal, and returns Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit uRes)) (.ext (.period pRes))) ∧
    -- 4. unitIndex = -1 (unit not in progression) traps with NoSuchElementException
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpMiss (mkJh 0)) = none ∧
    -- 5. Result$Failure throwOnFailure traps at label = 0 and label = 1
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpSusp (mkJh 0)) = none ∧
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpRes (mkJh 1)) = none ∧
    -- 6. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rcases prog_2_1_susp_fast_0 u1 u2 hNe start now0 tz clk pInit plusTz untilTz hMinus with ⟨endSt, hr, hlbl, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hlbl, hld⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
              activeSteps := 1, suspendOnDelay := false,
              clockNow := fun i => if i == 0 then now0 else now1, plusTz := plusTz, untilTz := untilTz }
            { objects := #[
              .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
                [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
                 ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
                 ("$this_progressivePeriodUntil", .ext (.instant start)),
                 ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
              .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
            ] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit
            ((if plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
              then plusTz start (nextTargetPeriod pInit u2) tz
              else plusTz start (nextTargetPeriod pInit u1) tz) - now0) .nanoseconds).rawValue ∧
        endSt.heap.stateVal = .pair (.ext (.timeUnit uRes)) (.ext (.period pRes)) := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
      conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_indexOf2_hit rfl hNe) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifne_branch _ rfl]; coro_chunk8
      conv => arg 1; intro _; arg 1; lhs; rw [prog_2_1_when1 (d := 1) (subFuel := 350) (u1 := u1) (uCur := .ext (.timeUnit u2)) (pInit := pInit) 268 rfl rfl rfl rfl (by coro_eq_drop)]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk8
      conv => arg 1; intro _; arg 1; lhs; rw [prog_2_1_when2 (d := 1) (subFuel := 350) (u2 := u2) (uCur := .ext (.timeUnit u2)) (pInit := pInit) (whenUnitRem u1 + 220) rfl rfl rfl rfl (by coro_eq_drop)]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) step_coro_compareTo rfl, show (whenUnitRem u2).add (whenUnitRem u1 + 210) = (whenUnitRem u2 + (whenUnitRem u1 + 209)) + 1 from rfl]
      have h00 : ((0 : Nat) == 0) = true := rfl
      have h10 : ((1 : Nat) == 0) = false := rfl
      by_cases hlt : plusTz start (nextTargetPeriod pInit u2) tz < plusTz start (nextTargetPeriod pInit u1) tz
      · have hM0 : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u2) tz)
            (if ((0 : Nat) == 0) = true then now0 else now1) = true := by
          simpa only [hlt, h00, ↓reduceIte] using hMinus
        have hsle : ((if plusTz start (nextTargetPeriod pInit u1) tz < plusTz start (nextTargetPeriod pInit u2) tz
            then (4294967295 : UInt32)
            else if (plusTz start (nextTargetPeriod pInit u1) tz == plusTz start (nextTargetPeriod pInit u2) tz) = true
            then 0 else 1).toBitVec.sle 0#32) = false := by
          rw [int64_compare_sle]; simp [hlt]
        conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_fallthrough _ hsle]; coro_chunk; rw [coro_goto_step]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM0) rfl]; coro_chunk; rw [coro_if_acmpne_branch rfl]; coro_chunk
        simpa only [hlt, h00, h10, ↓reduceIte, Bool.false_eq_true, i64_toUInt64_toInt64] using
          prog_2_1_from284 u1 u2 uRes pRes start now1 tz 2 untilTz _ _ _ rfl rfl rfl rfl rfl hu1Nz hu2Nz hOk1 hOk2 hProg _ (by change 10 ≤ whenUnitRem u2 + (whenUnitRem u1 + 164) + 1; omega) _ rfl
      · have hM0 : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u1) tz)
            (if ((0 : Nat) == 0) = true then now0 else now1) = true := by
          simpa only [hlt, h00, ↓reduceIte] using hMinus
        have hsle : ((if plusTz start (nextTargetPeriod pInit u1) tz < plusTz start (nextTargetPeriod pInit u2) tz
            then (4294967295 : UInt32)
            else if (plusTz start (nextTargetPeriod pInit u1) tz == plusTz start (nextTargetPeriod pInit u2) tz) = true
            then 0 else 1).toBitVec.sle 0#32) = true := by
          rw [int64_compare_sle]; simp [hlt]
        conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_branch _ hsle]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM0) rfl]; coro_chunk; rw [coro_if_acmpne_branch rfl]; coro_chunk
        simpa only [hlt, h00, h10, ↓reduceIte, Bool.false_eq_true, i64_toUInt64_toInt64] using
          prog_2_1_from284 u1 u2 uRes pRes start now1 tz 2 untilTz _ _ _ rfl rfl rfl rfl rfl hu1Nz hu2Nz hOk1 hOk2 hProg _ (by change 10 ≤ whenUnitRem u2 + (whenUnitRem u1 + 167) + 1; omega) _ rfl
    rcases h with ⟨endSt, hr, hld, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld, hsv⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .pair (.ext (.timeUnit u2)) (.ext (.period pInit)),
              activeSteps := 0, clockNow := fun _ => now1, plusTz := plusTz, untilTz := untilTz }
            { objects := #[
              .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
                [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
                 ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
                 ("$this_progressivePeriodUntil", .ext (.instant start)),
                 ("$timeZone", .ext (.timeZone tz)), ("label", .i32 1)],
              .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
            ] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = none ∧
        endSt.heap.stateVal = .pair (.ext (.timeUnit uRes)) (.ext (.period pRes)) := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk
      exact prog_2_1_from284 u1 u2 uRes pRes start now1 tz 2 untilTz _ _ _ rfl rfl rfl rfl rfl hu1Nz hu2Nz hOk1 hOk2 hProg _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, _, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hsv⟩
  · -- unitIndex = -1 trap (`uMiss` absent from `[u1, u2]`)
    dsimp only
    let jhM : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
         ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit u1), .ext (.timeUnit u2)],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpM : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit uMiss)) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz
    }
    let locs21 :=
      Jvm.setLocal
        (Jvm.setLocal (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpM jhM).locals
          2 (.ext .produceStateScope))
        14 (.ext .coroutineSuspended)
    have h0_21 :
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpM jhM) =
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 329 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          { pc := 21, stack := [.ext (.timeUnit uMiss), .heapRef 2], locals := locs21,
            jvmHeap := jhM, heap := { hpM with activeSteps := 0 } } := rfl
    have h21 :
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 329 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          { pc := 21, stack := [.ext (.timeUnit uMiss), .heapRef 2], locals := locs21,
            jvmHeap := jhM, heap := { hpM with activeSteps := 0 } } =
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 328 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
          { pc := 22, stack := [.i32 (-1 : Int32).toUInt32], locals := locs21,
            jvmHeap := jhM, heap := { hpM with activeSteps := 0 } } := by
      rw [Jvm.runJvmRes_nonbranch _ 328 _ _ _ rfl rfl,
        step_coro_indexOf2_miss (d := 1) (subFuel := 350) rfl hMiss1 hMiss2]
    exact h0_21.trans (h21.trans rfl)

/-! ### 4. `PeriodUntilKt$progressivePeriodUntil$4$1` (5 methods) -/

private theorem prog_4_1_from143
    (tu1 tu2 tuRes : TimeBasedUnit) (pRes : DateTimePeriodModel)
    (start now1 : Int64) (listAddr : Nat)
    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64)
    (hp : TimeCoroHeap) (jh : Jvm.JvmHeap TimeCoroExt) (locs : Nat → CoroVal)
    (hAct : hp.activeSteps = 0) (hUntil : hp.untilTime = untilTime)
    (hL2 : locs 2 = .ext .produceStateScope)
    (hUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hList : Jvm.extractListArray? jh listAddr =
      some #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))])
    (hNz1 : tu1.nanoseconds ≠ 0) (hNz2 : tu2.nanoseconds ≠ 0)
    (hOk1 : coroTimePeriodNoAbsMin (periodUntilWithUnitTimeModel (untilTime start now1 tu1) tu1) tu1 = true)
    (hOk2 : coroTimePeriodNoAbsMin (periodUntilWithUnitTimeModel (untilTime start now1 tu2) tu2) tu2 = true)
    (hProg : periodUntilWithProgressiveUnitsTimeModel
      [(tu1, periodUntilWithUnitTimeModel (untilTime start now1 tu1) tu1),
       (tu2, periodUntilWithUnitTimeModel (untilTime start now1 tu2) tu2)] = some (tuRes, pRes))
    (f : Nat) (hf : 10 ≤ f) (tail : List JvmInstr)
    (htail : tail =
      [.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;",
       .invokeinterface "androidx/compose/runtime/ProduceStateScope" "setValue" "(Ljava/lang/Object;)V",
       .goto 11,
       .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
       .areturn,
       .newClass "java/lang/IllegalStateException",
       .dup,
       .ldcStr "call to 'resume' before 'invoke' with coroutine",
       .invokespecial "java/lang/IllegalStateException" "<init>" "(Ljava/lang/String;)V",
       .athrow]) :
    ∃ endSt,
      Jvm.runJvmResFast (mkTimeCoroHooks 2 350) f PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 143
        tail
        { pc := 143
          stack := [.heapRef listAddr, .ext (.instant now1), .ext (.instant start), .ext .produceStateScope]
          locals := locs, jvmHeap := jh, heap := hp } = some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = hp.lastDelayDur ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)) := by
  subst htail
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  cases hp with
  | mk sv act sd ld cr cn pt ut utt =>
    dsimp only at hAct hUntil; subst hAct; subst hUntil
    have hstep := step_coro_progressive_time2 (d := 1) (subFuel := 350) (pc := 143)
      (locs := locs) (rest := [.ext .produceStateScope])
      (hp := ⟨sv, 0, sd, ld, cr, cn, pt, ut, utt⟩) hList hNz1 hNz2 hOk1 hOk2 hProg
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]
    conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_goto_step]; coro_drop
    have hl : Jvm.stepInstr (mkTimeCoroHooks 2 350) (.aload 2)
        ⟨11, [], locs, jh, ⟨.pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨12, [.ext .produceStateScope], locs, jh,
          ⟨.pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hL2]
    have hgs : Jvm.stepInstr (mkTimeCoroHooks 2 350) (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;")
        ⟨146, [], locs, jh, ⟨.pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨147, [.ext .unit], locs, jh,
          ⟨.pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hUnit]; rfl
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hl rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) hgs rfl]; coro_done
    exact ⟨_, rfl, rfl, rfl⟩

private theorem prog_4_1_susp_fast_0
    (tu1 tu2 : TimeBasedUnit) (hNe : tu1 ≠ tu2)
    (start now0 : Int64) (clk : Nat) (pInit : DateTimePeriodModel)
    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64)
    (d1 d2 : Model.Duration)
    (hSum1 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu1.nanoseconds .nanoseconds) = some d1)
    (hSum2 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu2.nanoseconds .nanoseconds) = some d2)
    (hPlus1 : instantPlusValid start d1 = true)
    (hPlus2 : instantPlusValid start d2 = true)
    (hMinus : instantMinusNoOverflow
      (if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
       then start + d2.inWholeNanoseconds
       else start + d1.inWholeNanoseconds) now0 = true) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
         ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, untilTime := untilTime
    }
    let t1 := start + d1.inWholeNanoseconds
    let t2 := start + d2.inWholeNanoseconds
    let minT := if t2 < t1 then t2 else t1
    let expDelay := (Model.Duration.ofLongUnit (minT - now0) .nanoseconds).rawValue
    ∃ endSt,
      Jvm.runJvmResFast (mkTimeCoroHooks 2 350) 350
        PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
        PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay := by
  dsimp only
  have hNeU : DateTimeUnit.timeBased tu1 ≠ DateTimeUnit.timeBased tu2 := fun h => hNe (DateTimeUnit.timeBased.inj h)
  cases d1 with | mk r1 =>
  cases d2 with | mk r2 =>
  conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_indexOf2_hit rfl hNeU) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifne_branch _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum1) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus1) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum2) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus2) rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) step_coro_compareTo rfl]
  by_cases hlt : start + (Model.Duration.mk r2).inWholeNanoseconds < start + (Model.Duration.mk r1).inWholeNanoseconds
  · have hM : instantMinusNoOverflow (start + (Model.Duration.mk r2).inWholeNanoseconds) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if start + (Model.Duration.mk r1).inWholeNanoseconds < start + (Model.Duration.mk r2).inWholeNanoseconds
        then (4294967295 : UInt32)
        else if (start + (Model.Duration.mk r1).inWholeNanoseconds == start + (Model.Duration.mk r2).inWholeNanoseconds) = true
        then 0 else 1).toBitVec.sle 0#32) = false := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_fallthrough _ hsle]; coro_chunk; rw [coro_goto_step]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩
  · have hM : instantMinusNoOverflow (start + (Model.Duration.mk r1).inWholeNanoseconds) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if start + (Model.Duration.mk r1).inWholeNanoseconds < start + (Model.Duration.mk r2).inWholeNanoseconds
        then (4294967295 : UInt32)
        else if (start + (Model.Duration.mk r1).inWholeNanoseconds == start + (Model.Duration.mk r2).inWholeNanoseconds) = true
        then 0 else 1).toBitVec.sle 0#32) = true := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_branch _ hsle]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩

private theorem prog_4_1_created_susp_fast
    (tu1 tu2 : TimeBasedUnit) (hNe : tu1 ≠ tu2)
    (start now0 : Int64) (clk : Nat) (pInit : DateTimePeriodModel)
    (d1 d2 : Model.Duration)
    (hSum1 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu1.nanoseconds .nanoseconds) = some d1)
    (hSum2 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu2.nanoseconds .nanoseconds) = some d2)
    (hPlus1 : instantPlusValid start d1 = true)
    (hPlus2 : instantPlusValid start d2 = true)
    (hMinus : instantMinusNoOverflow
      (if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
       then start + d2.inWholeNanoseconds
       else start + d1.inWholeNanoseconds) now0 = true) :
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
        [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$this_progressivePeriodUntil", .ext (.instant start)),
         ("$clock", .ext (.clock clk)), ("$unitProgression", .heapRef 2)]
    ] }
    let hpAct : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0
    }
    ∃ subEnd,
      Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
        PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpAct jhCreated) =
        some (.ext .coroutineSuspended, subEnd) ∧
      subEnd.heap.lastDelayDur = some
        (Model.Duration.ofLongUnit
          ((if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
            then start + d2.inWholeNanoseconds
            else start + d1.inWholeNanoseconds) - now0) .nanoseconds).rawValue := by
  dsimp only
  have hNeU : DateTimeUnit.timeBased tu1 ≠ DateTimeUnit.timeBased tu2 := fun h => hNe (DateTimeUnit.timeBased.inj h)
  cases d1 with | mk r1 =>
  cases d2 with | mk r2 =>
  conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_indexOf2_hit rfl hNeU) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifne_branch _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum1) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus1) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum2) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus2) rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) step_coro_compareTo rfl]
  by_cases hlt : start + (Model.Duration.mk r2).inWholeNanoseconds < start + (Model.Duration.mk r1).inWholeNanoseconds
  · have hM : instantMinusNoOverflow (start + (Model.Duration.mk r2).inWholeNanoseconds) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if start + (Model.Duration.mk r1).inWholeNanoseconds < start + (Model.Duration.mk r2).inWholeNanoseconds
        then (4294967295 : UInt32)
        else if (start + (Model.Duration.mk r1).inWholeNanoseconds == start + (Model.Duration.mk r2).inWholeNanoseconds) = true
        then 0 else 1).toBitVec.sle 0#32) = false := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_fallthrough _ hsle]; coro_chunk; rw [coro_goto_step]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩
  · have hM : instantMinusNoOverflow (start + (Model.Duration.mk r1).inWholeNanoseconds) now0 = true := by
      simpa only [hlt, ↓reduceIte] using hMinus
    have hsle : ((if start + (Model.Duration.mk r1).inWholeNanoseconds < start + (Model.Duration.mk r2).inWholeNanoseconds
        then (4294967295 : UInt32)
        else if (start + (Model.Duration.mk r1).inWholeNanoseconds == start + (Model.Duration.mk r2).inWholeNanoseconds) = true
        then 0 else 1).toBitVec.sle 0#32) = true := by
      rw [int64_compare_sle]; simp [hlt]
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_branch _ hsle]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]; coro_done
    exact ⟨_, rfl, by simp only [hlt, ↓reduceIte, i64_toUInt64_toInt64]⟩

theorem progressivePeriodUntil_4_1_init_create_invoke_equiv
    (tu1 tu2 : TimeBasedUnit) (hNe : tu1 ≠ tu2)
    (start now0 : Int64) (clk : Nat) (pInit : DateTimePeriodModel)
    (d1 d2 : Model.Duration)
    (hSum1 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu1.nanoseconds .nanoseconds) = some d1)
    (hSum2 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu2.nanoseconds .nanoseconds) = some d2)
    (hPlus1 : instantPlusValid start d1 = true)
    (hPlus2 : instantPlusValid start d2 = true)
    (hMinus : instantMinusNoOverflow
      (if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
       then start + d2.inWholeNanoseconds
       else start + d1.inWholeNanoseconds) now0 = true) :
    let jhBlank : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" []] }
    let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
        [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    let hpAct : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0
    }
    let t1 := start + d1.inWholeNanoseconds
    let t2 := start + d2.inWholeNanoseconds
    let minT := if t2 < t1 then t2 else t1
    let expDelay := (Model.Duration.ofLongUnit (minT - now0) .nanoseconds).rawValue
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_progressivePeriodUntil_4_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.clock clk)),
          (3, .ext (.instant start)), (4, .ext .continuation)] hpIdle jhBlank) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$unitProgression" = some (.heapRef 2) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk)) ∧
      coroGetField? endSt.jvmHeap 0 "$this_progressivePeriodUntil" = some (.ext (.instant start))) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_progressivePeriodUntil_4_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
        some (.heapRef 3, endSt) ∧
      coroGetField? endSt.jvmHeap 3 "L$0" = some (.ext .produceStateScope)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 350) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 350) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) := by
  have hNeU : DateTimeUnit.timeBased tu1 ≠ DateTimeUnit.timeBased tu2 := fun h => hNe (DateTimeUnit.timeBased.inj h)
  let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[
    .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
      [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
    .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
      #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
    .instance "java/util/ArrayList" [("arr", .heapRef 1)]
  ] }
  let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
    .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
      [("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
    .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
      #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
    .instance "java/util/ArrayList" [("arr", .heapRef 1)],
    .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
      [("L$0", .ext .produceStateScope), ("label", .i32 0),
       ("$this_progressivePeriodUntil", .ext (.instant start)),
       ("$clock", .ext (.clock clk)), ("$unitProgression", .heapRef 2)]
  ] }
  let hpIdle : TimeCoroHeap := { activeSteps := 0 }
  let hpAct : TimeCoroHeap := {
    stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
    activeSteps := 1, suspendOnDelay := true,
    clockNow := fun _ => now0
  }
  have hIdleInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 350) fInv PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
          some (.ext .unit, endSt) := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    have hsub : ∃ subEnd,
        Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpIdle jhCreated) =
          some (.ext .unit, subEnd) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_done
      exact ⟨_, rfl⟩
    rcases hsub with ⟨subEnd, hsub⟩
    conv => arg 1; intro _; lhs; coro_chunk
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 3],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
            jvmHeap := jhCreated, heap := hpIdle } =
          .inl (some { pc := 7, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 3],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
              jvmHeap := jhCreated, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350
                PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
                PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpIdle jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
    exact ⟨_, rfl⟩
  have hActInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 350) fInv PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit
            ((if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
              then start + d2.inWholeNanoseconds
              else start + d1.inWholeNanoseconds) - now0) .nanoseconds).rawValue := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    have hsub := prog_4_1_created_susp_fast tu1 tu2 hNe start now0 clk pInit d1 d2 hSum1 hSum2 hPlus1 hPlus2 hMinus
    rcases hsub with ⟨subEnd, hsub, hld⟩
    conv => arg 1; intro _; arg 1; lhs; coro_chunk
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 3],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
            jvmHeap := jhCreated, heap := hpAct } =
          .inl (some { pc := 7, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 3],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
              jvmHeap := jhCreated, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 350) 350
                PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
                PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 3), (1, .ext .unit)] hpAct jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
    exact ⟨_, rfl, hld⟩
  refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rcases hIdleInv 40 (by omega) with ⟨endSt, hr⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr⟩
  · rcases hIdleInv 350 (by omega) with ⟨subEnd, hsub⟩
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
            jvmHeap := jhReady, heap := hpIdle } =
          .inl (some { pc := 6, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
              jvmHeap := jhReady, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 350) 350
                PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog 0
                PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
          some (.ext .unit, endSt) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl⟩
    rcases h1 with ⟨endSt, h1⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1⟩
  · rcases hActInv 40 (by omega) with ⟨endSt, hr, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld⟩
  · rcases hActInv 350 (by omega) with ⟨subEnd, hsub, hld⟩
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 350)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
            jvmHeap := jhReady, heap := hpAct } =
          .inl (some { pc := 6, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 350)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
              jvmHeap := jhReady, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 350) 350
                PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog 0
                PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 350) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit
            ((if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
              then start + d2.inWholeNanoseconds
              else start + d1.inWholeNanoseconds) - now0) .nanoseconds).rawValue := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl, hld⟩
    rcases h1 with ⟨endSt, h1, hld'⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hld'⟩

theorem progressivePeriodUntil_4_1_invokeSuspend_minOf_resume_trap_equiv
    (tu1 tu2 tuMiss tuRes : TimeBasedUnit) (pInit pRes : DateTimePeriodModel)
    (start now0 now1 : Int64) (clk : Nat)
    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64)
    (d1 d2 : Model.Duration)
    (hNe : tu1 ≠ tu2) (hMiss1 : tu1 ≠ tuMiss) (hMiss2 : tu2 ≠ tuMiss)
    (hNz1 : tu1.nanoseconds ≠ 0) (hNz2 : tu2.nanoseconds ≠ 0)
    (hSum1 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu1.nanoseconds .nanoseconds) = some d1)
    (hSum2 : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu2.nanoseconds .nanoseconds) = some d2)
    (hOk1 : coroTimePeriodNoAbsMin (periodUntilWithUnitTimeModel (untilTime start now1 tu1) tu1) tu1 = true)
    (hOk2 : coroTimePeriodNoAbsMin (periodUntilWithUnitTimeModel (untilTime start now1 tu2) tu2) tu2 = true)
    (hProg : periodUntilWithProgressiveUnitsTimeModel
      [(tu1, periodUntilWithUnitTimeModel (untilTime start now1 tu1) tu1),
       (tu2, periodUntilWithUnitTimeModel (untilTime start now1 tu2) tu2)] = some (tuRes, pRes))
    (hPlus1 : instantPlusValid start d1 = true)
    (hPlus2 : instantPlusValid start d2 = true)
    (hMinus : instantMinusNoOverflow
      (if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
       then start + d2.inWholeNanoseconds
       else start + d1.inWholeNanoseconds) now0 = true) :
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
         ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 lbl)],
      .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, untilTime := untilTime
    }
    let hpNoSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := false,
      clockNow := fun i => if i == 0 then now0 else now1, untilTime := untilTime
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
      activeSteps := 0, clockNow := fun _ => now1, untilTime := untilTime
    }
    let hpMiss : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tuMiss))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, untilTime := untilTime
    }
    let t1 := start + d1.inWholeNanoseconds
    let t2 := start + d2.inWholeNanoseconds
    let minT := if t2 < t1 then t2 else t1
    let expDelay := (Model.Duration.ofLongUnit (minT - now0) .nanoseconds).rawValue
    -- 1. Suspends on delay with exact minOf across both TimeBased candidates (both winners)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    -- 2. Non-suspending delay loops back, recomputes progressive units, exits with Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpNoSusp (mkJh 0)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes))) ∧
    -- 3. Resumes at label = 1, updates stateVal, and returns Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes))) ∧
    -- 4. unitIndex = -1 (unit not in progression) traps with NoSuchElementException
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpMiss (mkJh 0)) = none ∧
    -- 5. Result$Failure throwOnFailure traps at label = 0 and label = 1
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpSusp (mkJh 0)) = none ∧
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpRes (mkJh 1)) = none ∧
    -- 6. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  have hNeU : DateTimeUnit.timeBased tu1 ≠ DateTimeUnit.timeBased tu2 := fun h => hNe (DateTimeUnit.timeBased.inj h)
  have hMiss1U : DateTimeUnit.timeBased tu1 ≠ DateTimeUnit.timeBased tuMiss := fun h => hMiss1 (DateTimeUnit.timeBased.inj h)
  have hMiss2U : DateTimeUnit.timeBased tu2 ≠ DateTimeUnit.timeBased tuMiss := fun h => hMiss2 (DateTimeUnit.timeBased.inj h)
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rcases prog_4_1_susp_fast_0 tu1 tu2 hNe start now0 clk pInit untilTime d1 d2 hSum1 hSum2 hPlus1 hPlus2 hMinus with ⟨endSt, hr, hlbl, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hlbl, hld⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
              activeSteps := 1, suspendOnDelay := false,
              clockNow := fun i => if i == 0 then now0 else now1, untilTime := untilTime }
            { objects := #[
              .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
                [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
                 ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
                 ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
              .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
                #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
            ] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit
            ((if start + d2.inWholeNanoseconds < start + d1.inWholeNanoseconds
              then start + d2.inWholeNanoseconds
              else start + d1.inWholeNanoseconds) - now0) .nanoseconds).rawValue ∧
        endSt.heap.stateVal = .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)) := by
      cases d1 with | mk r1 =>
      cases d2 with | mk r2 =>
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
      conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_indexOf2_hit rfl hNeU) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifne_branch _ rfl]; coro_chunk
      conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum1) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus1) rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
      conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum2) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus2) rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) step_coro_compareTo rfl]
      have h00 : ((0 : Nat) == 0) = true := rfl
      have h10 : ((1 : Nat) == 0) = false := rfl
      by_cases hlt : start + (Model.Duration.mk r2).inWholeNanoseconds < start + (Model.Duration.mk r1).inWholeNanoseconds
      · have hM0 : instantMinusNoOverflow (start + (Model.Duration.mk r2).inWholeNanoseconds)
            (if ((0 : Nat) == 0) = true then now0 else now1) = true := by
          simpa only [hlt, h00, ↓reduceIte] using hMinus
        have hsle : ((if start + (Model.Duration.mk r1).inWholeNanoseconds < start + (Model.Duration.mk r2).inWholeNanoseconds
            then (4294967295 : UInt32)
            else if (start + (Model.Duration.mk r1).inWholeNanoseconds == start + (Model.Duration.mk r2).inWholeNanoseconds) = true
            then 0 else 1).toBitVec.sle 0#32) = false := by
          rw [int64_compare_sle]; simp [hlt]
        conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_fallthrough _ hsle]; coro_chunk; rw [coro_goto_step]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM0) rfl]; coro_chunk; rw [coro_if_acmpne_branch rfl]; coro_chunk
        simpa only [hlt, h00, h10, ↓reduceIte, Bool.false_eq_true, i64_toUInt64_toInt64] using
          prog_4_1_from143 tu1 tu2 tuRes pRes start now1 2 untilTime _ _ _ rfl rfl rfl rfl rfl hNz1 hNz2 hOk1 hOk2 hProg _ (by omega) _ rfl
      · have hM0 : instantMinusNoOverflow (start + (Model.Duration.mk r1).inWholeNanoseconds)
            (if ((0 : Nat) == 0) = true then now0 else now1) = true := by
          simpa only [hlt, h00, ↓reduceIte] using hMinus
        have hsle : ((if start + (Model.Duration.mk r1).inWholeNanoseconds < start + (Model.Duration.mk r2).inWholeNanoseconds
            then (4294967295 : UInt32)
            else if (start + (Model.Duration.mk r1).inWholeNanoseconds == start + (Model.Duration.mk r2).inWholeNanoseconds) = true
            then 0 else 1).toBitVec.sle 0#32) = true := by
          rw [int64_compare_sle]; simp [hlt]
        conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_ifle_branch _ hsle]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hM0) rfl]; coro_chunk; rw [coro_if_acmpne_branch rfl]; coro_chunk
        simpa only [hlt, h00, h10, ↓reduceIte, Bool.false_eq_true, i64_toUInt64_toInt64] using
          prog_4_1_from143 tu1 tu2 tuRes pRes start now1 2 untilTime _ _ _ rfl rfl rfl rfl rfl hNz1 hNz2 hOk1 hOk2 hProg _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, hld, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld, hsv⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .pair (.ext (.timeUnit (.timeBased tu2))) (.ext (.period pInit)),
              activeSteps := 0, clockNow := fun _ => now1, untilTime := untilTime }
            { objects := #[
              .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
                [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
                 ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
                 ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 1)],
              .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
                #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
              .instance "java/util/ArrayList" [("arr", .heapRef 1)]
            ] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = none ∧
        endSt.heap.stateVal = .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)) := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk
      exact prog_4_1_from143 tu1 tu2 tuRes pRes start now1 2 untilTime _ _ _ rfl rfl rfl rfl rfl hNz1 hNz2 hOk1 hOk2 hProg _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, _, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hsv⟩
  · -- unitIndex = -1 trap (`tuMiss` absent from `[tu1, tu2]`)
    dsimp only
    let jhM : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
         ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock clk)),
         ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)],
      .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
        #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))],
      .instance "java/util/ArrayList" [("arr", .heapRef 1)]
    ] }
    let hpM : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tuMiss))) (.ext (.period pInit)),
      activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, untilTime := untilTime
    }
    let locs21 :=
      Jvm.setLocal
        (Jvm.setLocal (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpM jhM).locals
          2 (.ext .produceStateScope))
        11 (.ext .coroutineSuspended)
    have h0_21 :
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpM jhM) =
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 329 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          { pc := 21, stack := [.ext (.timeUnit (.timeBased tuMiss)), .heapRef 2], locals := locs21,
            jvmHeap := jhM, heap := { hpM with activeSteps := 0 } } := rfl
    have h21 :
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 329 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          { pc := 21, stack := [.ext (.timeUnit (.timeBased tuMiss)), .heapRef 2], locals := locs21,
            jvmHeap := jhM, heap := { hpM with activeSteps := 0 } } =
        Jvm.runJvmRes (mkTimeCoroHooks 2 350) 328 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
          { pc := 22, stack := [.i32 (-1 : Int32).toUInt32], locals := locs21,
            jvmHeap := jhM, heap := { hpM with activeSteps := 0 } } := by
      rw [Jvm.runJvmRes_nonbranch _ 328 _ _ _ rfl rfl,
        step_coro_indexOf2_miss (d := 1) (subFuel := 350) rfl hMiss1U hMiss2U]
    exact h0_21.trans (h21.trans rfl)

end TimeUtil.KotlinJvmVerification
