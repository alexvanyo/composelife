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

import Jvm
import Jvm.Tactics
import KotlinJvmBytecode
import JvmSemantics
import models.PeriodUntilModel

namespace TimeUtil.KotlinJvmVerification

open TimeUtil.JvmVerification
open TimeUtil.KotlinJvmBytecode
open TimeUtil.Model

set_option maxRecDepth 12000

/-! # Coroutine `produceState` Producer Verification (`PeriodUntilKt$*`)

Verifies all 20 lifted JVM methods across the 4 `produceState` `SuspendLambda` classes:
* `PeriodUntilKt$periodUntil$2$1` (`<init>`, `create`, `invoke`, `invoke_1`, `invokeSuspend`)
* `PeriodUntilKt$periodUntil$4$1` (`<init>`, `create`, `invoke`, `invoke_1`, `invokeSuspend`)
* `PeriodUntilKt$progressivePeriodUntil$2$1` (`<init>`, `create`, `invoke`, `invoke_1`, `invokeSuspend`)
* `PeriodUntilKt$progressivePeriodUntil$4$1` (`<init>`, `create`, `invoke`, `invoke_1`, `invokeSuspend`)

Covers constructor field wiring, `create`/`invoke`/`invoke_1` coroutine dispatch, active scheduling
steps (including `DateTimeUnit` dispatch, `unitProgression.indexOf`, `subList(0, unitIndex + 1).minOf`,
and `delay(targetInstant - clock.now())` suspension), resumption state updates (`ProduceStateScope.setValue`),
inactive termination (`!isActive` -> `Unit`), and invalid-label `IllegalStateException` traps (`label ∉ {0, 1}`).
-/

inductive TimeCoroExt where
  | period (p : DateTimePeriodModel)
  | timeUnit (u : DateTimeUnit)
  | instant (epochNs : Int64)
  | timeZone (tzId : String)
  | clock (id : Nat)
  | produceStateScope
  | continuation
  | coroutineSuspended
  | resultFailure
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- Decidable non-zero unit divisor guard matching `PeriodUntilKt` runtime requirements. -/
def coroUnitNonZero : DateTimeUnit → Bool
  | .timeBased tb => tb.nanoseconds != 0
  | .dateBased (.dayBased d) => d != 0
  | .dateBased (.monthBased m) => m != 0

/-- Decidable `periodNoAbsMin` guard matching `PeriodUntil.lean`'s overflow/zero-divisor domain. -/
def coroPeriodNoAbsMin (p : DateTimePeriodModel) (u : DateTimeUnit) : Bool :=
  match u with
  | .timeBased tu =>
    match timeComponentInWholeUnitsModel p tu with
    | some q => q != (-9223372036854775808 : Int64)
    | none => false
  | .dateBased du =>
    match dateComponentInWholeUnitsModel p du with
    | some q => q != (-2147483648 : Int32)
    | none => false

/-- Decidable `timePeriodNoAbsMin` guard matching `PeriodUntil.lean`'s `TimeBased` overflow/zero-divisor domain. -/
def coroTimePeriodNoAbsMin (p : DateTimePeriodModel) (tu : TimeBasedUnit) : Bool :=
  match timeComponentInWholeUnitsModel p tu with
  | some q => q != (-9223372036854775808 : Int64)
  | none => false

/-- Exact nanosecond-range non-overflow guard for `kotlin.time.Instant.minus`.
Ensures `|a - b| ≤ 4_611_686_017_000_000_000` so `|epochSeconds_a - epochSeconds_b| ≤ 4_611_686_018`
even across second boundaries, keeping both operands of `Instant.minus` in exact nanosecond encoding
without entering `Duration.addValuesMixedRanges`. -/
def instantMinusNoOverflow (a b : Int64) : Bool :=
  decide ((-4611686017000000000 : Int) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt ≤ 4611686017000000000)

/-- Finite exact-nanosecond non-overflow guard for `kotlin.time.Instant.plus(Duration)`.
Ensures `d` is finite, converts to nanoseconds without saturation, and `base + ns` fits in `Int64`. -/
def instantPlusValid (base : Int64) (d : Model.Duration) : Bool :=
  !d.isInfinite &&
  (d.isInNanos ||
    decide ((-9223372036854 : Int) ≤ d.rawUnits.toInt ∧ d.rawUnits.toInt ≤ 9223372036854)) &&
  decide (Int64.minValue.toInt ≤ base.toInt + d.inWholeNanoseconds.toInt ∧
          base.toInt + d.inWholeNanoseconds.toInt ≤ Int64.maxValue.toInt)

/-- Pure specification of the next target `DateTimePeriod` computed in `periodUntil$2$1` and
    `progressivePeriodUntil$2$1` for any `DateTimeUnit`. -/
def nextTargetPeriod (p : DateTimePeriodModel) : DateTimeUnit → DateTimePeriodModel
  | .timeBased tb => Model.DateTimePeriodModel.ofNanoseconds (totalNanosecondsModel p + tb.nanoseconds)
  | .dateBased (.dayBased d) => Model.DateTimePeriodModel.ofDays (p.days + d)
  | .dateBased (.monthBased m) => Model.DateTimePeriodModel.ofMonths (p.months + m)

abbrev CoroVal := Jvm.JvmVal TimeCoroExt

structure TimeCoroHeap where
  stateVal : CoroVal := .ext .unit
  activeSteps : Nat := 0
  suspendOnDelay : Bool := true
  lastDelayDur : Option Int64 := none
  clockReads : Nat := 0
  clockNow : Nat → Int64 := fun _ => 0
  plusTz : Int64 → DateTimePeriodModel → String → Int64 :=
    fun base p _ => base + totalNanosecondsModel p
  untilTz : Int64 → Int64 → DateTimeUnit → String → Int64 := defaultUntilTz
  untilTime : Int64 → Int64 → TimeBasedUnit → Int64 := defaultUntilTime
  deriving Inhabited

abbrev CoroState := Jvm.JvmState TimeCoroExt TimeCoroHeap

private def coroSupertypes : String → List String
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" =>
      ["kotlin/coroutines/jvm/internal/SuspendLambda", "kotlin/coroutines/Continuation",
       "kotlin/jvm/functions/Function2", "java/lang/Object"]
  | "java/util/ArrayList" => ["java/util/List", "java/lang/Iterable", "java/lang/Object"]
  | "java/util/List" => ["java/lang/Iterable", "java/lang/Object"]
  | _ => []

private def isCoroSubtypeOf (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" || (coroSupertypes sub).contains sup ||
    Jvm.defaultIsSubtypeOf sub sup

private def checkCoroInstanceOf (cls : String) : CoroVal → Bool
  | .ext (.timeUnit u) =>
      if cls == "kotlinx/datetime/DateTimeUnit" || cls == "java/lang/Object" then true
      else match u with
        | .timeBased _ => cls == "kotlinx/datetime/DateTimeUnit$TimeBased"
        | .dateBased (.dayBased _) =>
            cls == "kotlinx/datetime/DateTimeUnit$DayBased" || cls == "kotlinx/datetime/DateTimeUnit$DateBased"
        | .dateBased (.monthBased _) =>
            cls == "kotlinx/datetime/DateTimeUnit$MonthBased" || cls == "kotlinx/datetime/DateTimeUnit$DateBased"
  | .ext (.period _) => cls == "kotlinx/datetime/DateTimePeriod" || cls == "java/lang/Object"
  | .ext (.instant _) => cls == "kotlin/time/Instant" || cls == "java/lang/Comparable" || cls == "java/lang/Object"
  | .ext (.timeZone _) => cls == "kotlinx/datetime/TimeZone" || cls == "java/lang/Object"
  | .ext (.clock _) => cls == "kotlin/time/Clock" || cls == "java/lang/Object"
  | .ext .produceStateScope =>
      cls == "androidx/compose/runtime/ProduceStateScope" ||
        cls == "kotlinx/coroutines/CoroutineScope" || cls == "java/lang/Object"
  | .ext .continuation => cls == "kotlin/coroutines/Continuation" || cls == "java/lang/Object"
  | .ext .coroutineSuspended => cls == "java/lang/Object"
  | .ext .resultFailure => cls == "kotlin/Result$Failure" || cls == "java/lang/Object"
  | .ext .unit => cls == "kotlin/Unit" || cls == "java/lang/Object"
  | v => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def checkCoroCast (cls : String) (v : CoroVal) : Option CoroVal :=
  match v with
  | .null => some .null
  | .ext _ => if checkCoroInstanceOf cls v then some v else none
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def beqCoroExt : TimeCoroExt → TimeCoroExt → Bool
  | .period a, .period b => decide (a = b)
  | .timeUnit a, .timeUnit b => decide (a = b)
  | .instant a, .instant b => a == b
  | .timeZone a, .timeZone b => a == b
  | .coroutineSuspended, .coroutineSuspended => true
  | .unit, .unit => true
  | _, _ => false

private def beqRefCoroExt : TimeCoroExt → TimeCoroExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

private def coroExtDisjointFromHeap : TimeCoroExt → Bool
  | .coroutineSuspended | .unit => true
  | _ => false

private def coroResolveStatic (_st : CoroState) (cls field _desc : String) : Option CoroVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
  | _, _ => none

private def extractCoroUnits? (jh : Jvm.JvmHeap TimeCoroExt) (listAddr : Nat) :
    Option (List DateTimeUnit) :=
  match Jvm.extractListArray? jh listAddr with
  | some elems =>
    elems.toList.mapM fun
      | .ext (.timeUnit u) => some u
      | _ => none
  | none => none

private def extractCoroTimeUnits? (jh : Jvm.JvmHeap TimeCoroExt) (listAddr : Nat) :
    Option (List TimeBasedUnit) :=
  match Jvm.extractListArray? jh listAddr with
  | some elems =>
    elems.toList.mapM fun
      | .ext (.timeUnit (.timeBased tu)) => some tu
      | _ => none
  | none => none

private def findListIndex? (jh : Jvm.JvmHeap TimeCoroExt) (target : CoroVal) : List CoroVal → Nat → Option Int32
  | [], _ => some (-1)
  | x :: xs, idx =>
    if x.equalsModeled jh (fun e => beqCoroExt e e) && target.equalsModeled jh (fun e => beqCoroExt e e) then
      if Jvm.JvmVal.beqVal beqCoroExt x target then some (Int32.ofNat idx)
      else findListIndex? jh target xs (idx + 1)
    else none

def coroGetField? (jh : Jvm.JvmHeap TimeCoroExt) (addr : Nat) (field : String) : Option CoroVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

private def coroSetField (jh : Jvm.JvmHeap TimeCoroExt) (addr : Nat) (field : String) (v : CoroVal) :
    Option (Jvm.JvmHeap TimeCoroExt) :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    let fields' := (field, v) :: fields.filter (fun p => p.1 != field)
    some (jh.set addr (.instance cls fields'))
  | _ => none

private def coroRunSub (hooks : Jvm.JvmHooks TimeCoroExt TimeCoroHeap) (fuel : Nat)
    (prog : List JvmInstr) (args : List CoroVal) (st : CoroState) :
    Option (CoroVal × CoroState) :=
  let locs := (args.zipIdx).foldl (fun l (v, i) => setLocal l i v) (fun _ => .null)
  let subSt : CoroState := { pc := 0, stack := [], locals := locs, jvmHeap := st.jvmHeap, heap := st.heap }
  Jvm.runJvmResFast hooks fuel prog 0 prog subSt

private def coroStepNewClass (st : CoroState) (cls : String) :
    Option CoroState ⊕ Option CoroVal :=
  match cls with
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" =>
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [("label", .i32 0)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  | _ => .inr none

private def coroStepInvokeStatic (st : CoroState) (cls method desc : String) :
    Option CoroState ⊕ Option CoroVal :=
  match cls, method, desc, st.stack with
  | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
  | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", .ext .unit :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
      "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
  | "kotlinx/coroutines/CoroutineScopeKt", "isActive", "(Lkotlinx/coroutines/CoroutineScope;)Z",
      .ext .produceStateScope :: rest =>
    match st.heap.activeSteps with
    | 0 => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | n + 1 =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .i32 1 :: rest
        heap := { st.heap with activeSteps := n }
      })
  | "kotlinx/coroutines/DelayKt", "delay-VtjQ1oo", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      .heapRef _ :: .i64 durRaw :: rest =>
    let hp' := { st.heap with lastDelayDur := some durRaw.toInt64 }
    let ret : CoroVal := if st.heap.suspendOnDelay then .ext .coroutineSuspended else .ext .unit
    .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
  | "kotlinx/datetime/DateTimePeriodKt", "DateTimePeriod$default",
      "(IIIIIIJILjava/lang/Object;)Lkotlinx/datetime/DateTimePeriod;",
      marker :: maskV :: nsV :: secV :: minV :: hrV :: dayV :: monV :: yrV :: rest =>
    if !marker.isNull then .inr none
    else
      match maskV.asI32?, nsV.asI64?, secV.asI32?, minV.asI32?,
          hrV.asI32?, dayV.asI32?, monV.asI32?, yrV.asI32? with
      | some mask, some ns, some sec, some min, some hr, some day, some mon, some yr =>
        match applyDateTimePeriodDefault mask yr mon day hr min sec ns with
        | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.period p) :: rest })
        | none => .inr none
      | _, _, _, _, _, _, _, _ => .inr none
  | "kotlinx/datetime/InstantKt", "plus",
      "(Lkotlin/time/Instant;Lkotlinx/datetime/DateTimePeriod;Lkotlinx/datetime/TimeZone;)Lkotlin/time/Instant;",
      .ext (.timeZone tz) :: .ext (.period p) :: .ext (.instant base) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.instant (st.heap.plusTz base p tz)) :: rest })
  | "kotlin/time/Duration", "plus-LRDsOJo", "(JJ)J", .i64 b :: .i64 a :: rest =>
    match Model.Duration.plus? ⟨a.toInt64⟩ ⟨b.toInt64⟩ with
    | some dur => .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "getTotalNanoseconds",
      "(Lkotlinx/datetime/DateTimePeriod;)J", .ext (.period p) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 (totalNanosecondsModel p).toUInt64 :: rest })
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "getTimeComponentDuration",
      "(Lkotlinx/datetime/DateTimePeriod;)J", .ext (.period p) :: rest =>
    let dur := timeComponentDurationModel p
    .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "periodUntilWithUnit",
      "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit;Lkotlinx/datetime/TimeZone;)Lkotlinx/datetime/DateTimePeriod;",
      .ext (.timeZone tz) :: .ext (.timeUnit u) :: .ext (.instant other) :: .ext (.instant start) :: rest =>
    if !coroUnitNonZero u then .inr none
    else
      let p := periodUntilWithUnitModel (st.heap.untilTz start other u tz) u
      .inl (some { st with pc := st.pc + 1, stack := .ext (.period p) :: rest })
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "periodUntilWithUnit",
      "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;)Lkotlinx/datetime/DateTimePeriod;",
      .ext (.timeUnit (.timeBased tu)) :: .ext (.instant other) :: .ext (.instant start) :: rest =>
    if tu.nanoseconds == 0 then .inr none
    else
      let p := periodUntilWithUnitTimeModel (st.heap.untilTime start other tu) tu
      .inl (some { st with pc := st.pc + 1, stack := .ext (.period p) :: rest })
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "periodUntilWithProgressiveUnits",
      "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;",
      .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest =>
    match extractCoroUnits? st.jvmHeap listAddr with
    | some units =>
      let pairs := units.map fun u => (u, periodUntilWithUnitModel (st.heap.untilTz start other u tz) u)
      if !(units.length < 2 ^ 31) ||
          !pairs.all (fun (u, p) => coroUnitNonZero u && coroPeriodNoAbsMin p u) then
        .inr none
      else
        match periodUntilWithProgressiveUnitsModel pairs with
        | some (u, p) =>
          .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.timeUnit u)) (.ext (.period p)) :: rest })
        | none => .inr none
    | none => .inr none
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "periodUntilWithProgressiveUnits",
      "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;",
      .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest =>
    match extractCoroTimeUnits? st.jvmHeap listAddr with
    | some units =>
      let pairs := units.map fun u => (u, periodUntilWithUnitTimeModel (st.heap.untilTime start other u) u)
      if !(units.length < 2 ^ 31) ||
          !pairs.all (fun (tu, p) => tu.nanoseconds != 0 && coroTimePeriodNoAbsMin p tu) then
        .inr none
      else
        match periodUntilWithProgressiveUnitsTimeModel pairs with
        | some (tu, p) =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .pair (.ext (.timeUnit (.timeBased tu))) (.ext (.period p)) :: rest
          })
        | none => .inr none
    | none => .inr none
  | _, _, _, _ => .inr none

private def coroStepInvokeInterface (st : CoroState) (cls method desc : String) :
    Option CoroState ⊕ Option CoroVal :=
  match cls, method, desc, st.stack with
  | "kotlin/time/Clock", "now", "()Lkotlin/time/Instant;", .ext (.clock _) :: rest =>
    let ns := st.heap.clockNow st.heap.clockReads
    let hp' := { st.heap with clockReads := st.heap.clockReads + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.instant ns) :: rest, heap := hp' })
  | "androidx/compose/runtime/ProduceStateScope", "getValue", "()Ljava/lang/Object;",
      .ext .produceStateScope :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := st.heap.stateVal :: rest })
  | "androidx/compose/runtime/ProduceStateScope", "setValue", "(Ljava/lang/Object;)V",
      v :: .ext .produceStateScope :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with stateVal := v } })
  | "java/util/List", "indexOf", "(Ljava/lang/Object;)I", target :: .heapRef listAddr :: rest =>
    match Jvm.extractListArray? st.jvmHeap listAddr with
    | some elems =>
      if !(elems.size < 2 ^ 31) then .inr none
      else
        match findListIndex? st.jvmHeap target elems.toList 0 with
        | some idx => .inl (some { st with pc := st.pc + 1, stack := .i32 idx.toUInt32 :: rest })
        | none => .inr none
    | none => .inr none
  | "java/util/List", "subList", "(II)Ljava/util/List;", .i32 toV :: .i32 fromV :: .heapRef listAddr :: rest =>
    match Jvm.extractListArray? st.jvmHeap listAddr with
    | some elems =>
      let f := fromV.toBitVec.toInt
      let t := toV.toBitVec.toInt
      if f < 0 || t < f || t > elems.size then .inr none
      else
        let sliced := elems.extract f.toNat t.toNat
        let (arrAddr, h1) := st.jvmHeap.alloc (.objArray "java/lang/Object" sliced)
        let (subAddr, h2) := h1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef subAddr :: rest, jvmHeap := h2 })
    | none => .inr none
  | "java/lang/Comparable", "compareTo", "(Ljava/lang/Object;)I",
      .ext (.instant b) :: .ext (.instant a) :: rest =>
    let cmp : UInt32 := if a < b then 4294967295 else if a == b then 0 else 1
    .inl (some { st with pc := st.pc + 1, stack := .i32 cmp :: rest })
  | _, _, _, _ => .inr none

def mkTimeCoroHooks (depth fuel : Nat) : Jvm.JvmHooks TimeCoroExt TimeCoroHeap :=
  match depth with
  | 0 => {
      isSubtypeOf := isCoroSubtypeOf
      beqExt := beqCoroExt
      beqRefExt := beqRefCoroExt
      extDisjointFromHeap := coroExtDisjointFromHeap
      checkInstanceOf := checkCoroInstanceOf
      checkCast := checkCoroCast
      resolveStatic := coroResolveStatic
    }
  | d + 1 =>
    {
      isSubtypeOf := isCoroSubtypeOf
      beqExt := beqCoroExt
      beqRefExt := beqRefCoroExt
      extDisjointFromHeap := coroExtDisjointFromHeap
      checkInstanceOf := checkCoroInstanceOf
      checkCast := checkCoroCast
      resolveStatic := coroResolveStatic
      stepNewClass := coroStepNewClass
      stepInvokeSpecial := fun st cls method desc =>
        let subHooks := mkTimeCoroHooks d fuel
        match cls, method, desc, st.stack with
        | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
            _cont :: .i32 arity :: .heapRef addr :: rest =>
          if arity == 2 then
            match st.jvmHeap.get? addr with
            | some (.instance objCls _) =>
              if isCoroSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
                match coroSetField st.jvmHeap addr "label" (.i32 0) with
                | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
                | none => .inr none
              else .inr none
            | _ => .inr none
          else .inr none
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1", "<init>",
            "(Lkotlinx/datetime/DateTimeUnit;Lkotlin/time/Instant;Lkotlinx/datetime/TimeZone;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
            cont :: clk :: tz :: inst :: unitV :: .heapRef addr :: rest =>
          match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_2_1_init_prog
              [.heapRef addr, unitV, inst, tz, clk, cont] st with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1", "<init>",
            "(Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
            cont :: clk :: unitV :: inst :: .heapRef addr :: rest =>
          match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_4_1_init_prog
              [.heapRef addr, inst, unitV, clk, cont] st with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1", "<init>",
            "(Ljava/util/List;Lkotlin/time/Clock;Lkotlin/time/Instant;Lkotlinx/datetime/TimeZone;Lkotlin/coroutines/Continuation;)V",
            cont :: tz :: inst :: clk :: listV :: .heapRef addr :: rest =>
          match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_2_1_init_prog
              [.heapRef addr, listV, clk, inst, tz, cont] st with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1", "<init>",
            "(Ljava/util/List;Lkotlin/time/Clock;Lkotlin/time/Instant;Lkotlin/coroutines/Continuation;)V",
            cont :: inst :: clk :: listV :: .heapRef addr :: rest =>
          match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_4_1_init_prog
              [.heapRef addr, listV, clk, inst, cont] st with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _, _, _ => .inr none
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "kotlinx/datetime/DateTimePeriod", "getDays", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.days.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getMonths", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.months.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimeUnit$DayBased", "getDays", "()I",
            .ext (.timeUnit (.dateBased (.dayBased days))) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 days.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimeUnit$MonthBased", "getMonths", "()I",
            .ext (.timeUnit (.dateBased (.monthBased months))) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 months.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimeUnit$TimeBased", "getNanoseconds", "()J",
            .ext (.timeUnit (.timeBased u)) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 u.nanoseconds.toUInt64 :: rest })
        | "kotlinx/datetime/DateTimeUnit$TimeBased", "getDuration-UwyO8pc", "()J",
            .ext (.timeUnit (.timeBased u)) :: rest =>
          let dur := Model.Duration.ofLongUnit u.nanoseconds .nanoseconds
          .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
        | "kotlin/time/Instant", "minus-UwyO8pc", "(Lkotlin/time/Instant;)J",
            .ext (.instant b) :: .ext (.instant a) :: rest =>
          if instantMinusNoOverflow a b then
            let dur := Model.Duration.ofLongUnit (a - b) .nanoseconds
            .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
          else .inr none
        | "kotlin/time/Instant", "plus-LRDsOJo", "(J)Lkotlin/time/Instant;",
            .i64 durRaw :: .ext (.instant base) :: rest =>
          let dur := Model.Duration.mk durRaw.toInt64
          if instantPlusValid base dur then
            let ns := dur.inWholeNanoseconds
            .inl (some { st with pc := st.pc + 1, stack := .ext (.instant (base + ns)) :: rest })
          else .inr none
        | cls, method, desc, stk =>
          let subHooks := mkTimeCoroHooks d fuel
          match cls, method, desc, stk with
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1", "create",
              "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
              cont :: v :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_2_1_create_prog
                [.heapRef addr, v, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1", "invokeSuspend",
              "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
                [.heapRef addr, arg] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1", "invoke",
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
              cont :: scope :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_2_1_invoke_prog
                [.heapRef addr, scope, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1", "create",
              "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
              cont :: v :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_4_1_create_prog
                [.heapRef addr, v, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1", "invokeSuspend",
              "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
                [.heapRef addr, arg] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1", "invoke",
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
              cont :: scope :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_periodUntil_4_1_invoke_prog
                [.heapRef addr, scope, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1", "create",
              "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
              cont :: v :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_2_1_create_prog
                [.heapRef addr, v, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1", "invokeSuspend",
              "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
                [.heapRef addr, arg] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1", "invoke",
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
              cont :: scope :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
                [.heapRef addr, scope, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1", "create",
              "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
              cont :: v :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_4_1_create_prog
                [.heapRef addr, v, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1", "invokeSuspend",
              "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
                [.heapRef addr, arg] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1", "invoke",
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
              cont :: scope :: .heapRef addr :: rest =>
            match coroRunSub subHooks fuel PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
                [.heapRef addr, scope, cont] st with
            | some (res, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | _, _, _, _ => .inr none
      stepInvokeStatic := coroStepInvokeStatic
      stepInvokeInterface := coroStepInvokeInterface
    }

def initCoroState (slots : List (Nat × CoroVal))
    (hp : TimeCoroHeap := {}) (jh : Jvm.JvmHeap TimeCoroExt := {}) : CoroState :=
  Jvm.initJvmState slots .null hp jh

/-- Stop predicate for `stepResBlockChunkWith`: halts right before symbolic hook calls. -/
def isCoroStop : JvmInstr → Bool
  | .invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit" _ => true
  | .invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits" _ => true
  | .invokestatic "kotlin/time/Duration" "plus-LRDsOJo" _ => true
  | .invokevirtual "kotlin/time/Instant" "minus-UwyO8pc" _ => true
  | .invokevirtual "kotlin/time/Instant" "plus-LRDsOJo" _ => true
  | .invokeinterface "java/util/List" "indexOf" _ => true
  | .invokeinterface "java/lang/Comparable" "compareTo" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invokeSuspend" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invokeSuspend" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invokeSuspend" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invokeSuspend" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invoke" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invoke" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" "invoke" _ => true
  | .invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" "invoke" _ => true
  | _ => false

theorem int64_compare_sle (a b : Int64) :
    ((if a < b then (4294967295 : UInt32) else if a == b then 0 else 1).toBitVec.sle 0#32) =
      !(decide (b < a)) := by
  by_cases h1 : a < b
  · have h1i : a.toInt < b.toInt := by simpa [Int64.lt_iff_toInt_lt] using h1
    have h2 : ¬ (b < a) := by
      intro hba
      have h2i : b.toInt < a.toInt := by simpa [Int64.lt_iff_toInt_lt] using hba
      omega
    simp [h1, h2]
  · by_cases h2 : a == b
    · have heq : a = b := eq_of_beq h2
      subst heq
      simp [h1]
    · have h1i : ¬ (a.toInt < b.toInt) := fun h => h1 (by simpa [Int64.lt_iff_toInt_lt] using h)
      have hne : a.toInt ≠ b.toInt := by
        intro heq
        have hab : a = b := Int64.toInt_inj.mp heq
        subst hab
        exact h2 (beq_self_eq_true a)
      have hba : b < a := by
        rw [Int64.lt_iff_toInt_lt]
        omega
      simp [h1, h2, hba]

theorem beqCoroExt_timeUnit_false {u1 u2 : DateTimeUnit} (h : u1 ≠ u2) :
    beqCoroExt (.timeUnit u1) (.timeUnit u2) = false := by
  unfold beqCoroExt
  simp [h]

theorem beqCoroExt_timeUnit_true (u : DateTimeUnit) :
    beqCoroExt (.timeUnit u) (.timeUnit u) = true := by
  unfold beqCoroExt
  simp

theorem i64_toUInt64_toInt64 (x : Int64) : x.toUInt64.toInt64 = x := by
  cases x; rfl

theorem u64_add_toInt64 (a b : Int64) : (a.toUInt64 + b.toUInt64).toInt64 = a + b := by
  cases a; cases b; rfl

theorem u32_add_toInt32 (a b : Int32) : (a.toUInt32 + b.toUInt32).toInt32 = a + b := by
  cases a; cases b; rfl

theorem coro_step_nonbranch {hooks : Jvm.JvmHooks TimeCoroExt TimeCoroHeap}
    {f pc : Nat} {prog : List JvmInstr} {instr : JvmInstr} {rest : List JvmInstr}
    {st st' : CoroState}
    (hbr : Jvm.isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr hooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (instr :: rest) st =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest st' := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks f prog pc instr rest st hbr hno, hstep]
  simp [hpc]

instance (d f : Nat) : Jvm.HasDefaultIsZero (mkTimeCoroHooks d f) where
  isZero?_eq := by cases d <;> rfl

theorem coro_tableswitch_step {hooks : Jvm.JvmHooks TimeCoroExt TimeCoroHeap}
    {f pc dflt target : Nat} {low : Int32} {targets : List Nat} {prog rest : List JvmInstr}
    {kv : UInt32} {srest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (ht : Jvm.tableswitchTarget kv low targets dflt = target) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.tableswitch low targets dflt :: rest)
        ⟨pc, .i32 kv :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ht]

theorem coro_goto_step {hooks : Jvm.JvmHooks TimeCoroExt TimeCoroHeap}
    {f pc target : Nat} {prog rest : List JvmInstr}
    {s : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.goto target :: rest) ⟨pc, s, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog target (prog.drop target) ⟨target, s, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch]

theorem coro_if_acmpne_branch {d subFuel f pc target : Nat} {prog rest : List JvmInstr}
    {a b : CoroVal} {srest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hne : Jvm.JvmVal.refEq? beqRefCoroExt a b coroExtDisjointFromHeap = some false) :
    Jvm.runJvmResFast (mkTimeCoroHooks d subFuel) (f + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc, b :: a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeCoroHooks d subFuel) f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl)]
  have hdef : (mkTimeCoroHooks d subFuel).beqRefExt = beqRefCoroExt := by cases d <;> rfl
  have hdisj : (mkTimeCoroHooks d subFuel).extDisjointFromHeap = coroExtDisjointFromHeap := by cases d <;> rfl
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hdef, hdisj, hne]

theorem coro_if_acmpne_fallthrough {d subFuel f pc target : Nat} {prog rest : List JvmInstr}
    {a b : CoroVal} {srest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (heq : Jvm.JvmVal.refEq? beqRefCoroExt a b coroExtDisjointFromHeap = some true) :
    Jvm.runJvmResFast (mkTimeCoroHooks d subFuel) (f + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc, b :: a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkTimeCoroHooks d subFuel) f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl)]
  have hdef : (mkTimeCoroHooks d subFuel).beqRefExt = beqRefCoroExt := by cases d <;> rfl
  have hdisj : (mkTimeCoroHooks d subFuel).extDisjointFromHeap = coroExtDisjointFromHeap := by cases d <;> rfl
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hdef, hdisj, heq]

section CoroTactics
open Lean Meta Elab Tactic

private def coroOpaqueConsts : NameSet :=
  ({} : NameSet)
    |>.insert ``Model.totalNanosecondsModel
    |>.insert ``Model.timeComponentDurationModel
    |>.insert ``Model.periodUntilWithUnitModel
    |>.insert ``Model.periodUntilWithUnitTimeModel
    |>.insert ``Model.periodUntilWithProgressiveUnitsModel
    |>.insert ``Model.periodUntilWithProgressiveUnitsTimeModel
    |>.insert ``Model.Duration.ofIntUnit
    |>.insert ``Model.Duration.ofLongUnit
    |>.insert ``Model.Duration.inWholeNanoseconds
    |>.insert ``Model.Duration.plus?
    |>.insert ``Model.Duration.plus
    |>.insert ``Model.DateTimePeriodModel.ofNanoseconds
    |>.insert ``Model.DateTimePeriodModel.ofDays
    |>.insert ``Model.DateTimePeriodModel.ofMonths
    |>.insert ``nextTargetPeriod
    |>.insert ``coroUnitNonZero
    |>.insert ``coroPeriodNoAbsMin
    |>.insert ``coroTimePeriodNoAbsMin

private def coroInitConsts : List Name :=
  [``initCoroState, ``Jvm.initJvmState]

private partial def coroNormVal (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``Jvm.JvmVal.heapRef 2 then
    let a := e.getAppArgs
    return mkAppN e.getAppFn #[a[0]!, ← Jvm.Tactics.normJvmNatWith {} a[1]!]
  if e.isAppOfArity ``Jvm.JvmVal.i32 2 then
    let a := e.getAppArgs
    if !a[1]!.hasFVar || a[1]!.isAppOf ``ite || a[1]!.isAppOf ``dite || a[1]!.isAppOf ``cond then
      let v ← whnf a[1]!
      if let some n ← Jvm.Tactics.evalNatLit? (mkApp (mkConst ``UInt32.toNat) v) then
        return mkAppN e.getAppFn #[a[0]!, ← Lean.Meta.mkNumeral (mkConst ``UInt32) n]
      return mkAppN e.getAppFn #[a[0]!, v]
  if e.isAppOfArity ``Jvm.JvmVal.ext 2 then
    let a := e.getAppArgs
    let inner ← whnf a[1]!
    let inner' ← if inner.isAppOfArity ``TimeCoroExt.instant 1 then
      let arg := inner.getArg! 0
      let fn := arg.getAppFn
      if fn.isProj || fn.isConstOf ``TimeCoroHeap.plusTz || fn.isConstOf ``TimeCoroHeap.clockNow ||
          fn.isConstOf ``TimeCoroHeap.untilTz || fn.isConstOf ``TimeCoroHeap.untilTime then
        pure (mkApp inner.getAppFn (← whnf arg))
      else pure inner
    else pure inner
    return mkAppN e.getAppFn #[a[0]!, inner']
  if e.isAppOfArity ``Jvm.JvmVal.pair 3 then
    let a := e.getAppArgs
    return mkAppN e.getAppFn #[a[0]!, ← coroNormVal a[1]!, ← coroNormVal a[2]!]
  return e

private partial def coroNormStack (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let a := e.getAppArgs
    return mkAppN e.getAppFn #[a[0]!, ← coroNormVal a[1]!, ← coroNormStack a[2]!]
  return e

private partial def coroNormFields (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let a := e.getAppArgs
    let hd ← whnf a[1]!
    let hd' ← if hd.isAppOfArity ``Prod.mk 4 then
      let pa := hd.getAppArgs
      pure (mkAppN hd.getAppFn #[pa[0]!, pa[1]!, ← whnf pa[2]!, ← coroNormVal pa[3]!])
    else pure hd
    return mkAppN e.getAppFn #[a[0]!, hd', ← coroNormFields a[2]!]
  return e

private partial def coroNormObjsList (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let a := e.getAppArgs
    let hd ← whnf a[1]!
    let hd' ← if hd.isAppOfArity ``Jvm.HeapObj.instance 3 then
      let ha := hd.getAppArgs
      pure (mkAppN hd.getAppFn #[ha[0]!, ← whnf ha[1]!, ← coroNormFields ha[2]!])
    else if hd.isAppOfArity ``Jvm.HeapObj.objArray 3 then
      let ha := hd.getAppArgs
      let arr ← whnf ha[2]!
      let arr' ← if arr.isAppOfArity ``Array.mk 2 then
        pure (mkAppN arr.getAppFn #[arr.getArg! 0, ← coroNormStack (arr.getArg! 1)])
      else pure arr
      pure (mkAppN hd.getAppFn #[ha[0]!, ← whnf ha[1]!, arr'])
    else pure hd
    return mkAppN e.getAppFn #[a[0]!, hd', ← coroNormObjsList a[2]!]
  return e

private def coroNormJvmHeap (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``Jvm.JvmHeap.mk 3 then
    let a := e.getAppArgs
    let objs ← whnf a[1]!
    let objs' ← if objs.isAppOfArity ``Array.mk 2 then
      pure (mkAppN objs.getAppFn #[objs.getArg! 0, ← coroNormObjsList (objs.getArg! 1)])
    else pure objs
    return mkAppN e.getAppFn #[a[0]!, objs', ← whnf a[2]!]
  return e

private def coroNormHeap (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``TimeCoroHeap.mk 9 then
    let a := e.getAppArgs
    let sv ← coroNormVal a[0]!
    let act ← Jvm.Tactics.normJvmNatWith {} a[1]!
    let sd ← whnf a[2]!
    let ld ← whnf a[3]!
    let cr ← Jvm.Tactics.normJvmNatWith {} a[4]!
    let cn ← whnf a[5]!
    let pt ← whnf a[6]!
    let ut ← whnf a[7]!
    let utt ← whnf a[8]!
    return mkAppN e.getAppFn #[sv, act, sd, ld, cr, cn, pt, ut, utt]
  return e

private partial def coroNormLocals (e : Expr) : MetaM Expr := do
  let e ← Jvm.Tactics.reduceJvmStateProj coroInitConsts (fun _ => pure none) e
  if e.isAppOfArity ``Jvm.setLocal 4 then
    let a := e.getAppArgs
    return mkAppN e.getAppFn #[a[0]!, ← coroNormLocals a[1]!, ← Jvm.Tactics.normJvmNatWith {} a[2]!, ← coroNormVal a[3]!]
  return e

private def coroNormState (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``Jvm.JvmState.mk 7 then
    let a := e.getAppArgs
    let pc' ← Jvm.Tactics.normJvmNatWith {} a[2]!
    let stk' ← coroNormStack a[3]!
    let locs' ← coroNormLocals a[4]!
    let jh' ← coroNormJvmHeap a[5]!
    let hp' ← coroNormHeap a[6]!
    return mkAppN e.getAppFn #[a[0]!, a[1]!, pc', stk', locs', jh', hp']
  return e

private partial def coroNormFuel (e : Expr) : MetaM Expr := do
  if let some n ← Jvm.Tactics.evalNatLit? e then
    return mkNatLit n
  let rec peel (cur : Expr) (acc : Nat) : MetaM (Expr × Nat) := do
    if cur.isAppOfArity ``Nat.succ 1 then
      peel (cur.getArg! 0) (acc + 1)
    else if cur.isAppOfArity ``HAdd.hAdd 6 then
      if let some k ← Jvm.Tactics.evalNatLit? (cur.getArg! 5) then
        peel (cur.getArg! 4) (acc + k)
      else return (cur, acc)
    else if cur.isAppOfArity ``Nat.add 2 then
      if let some k ← Jvm.Tactics.evalNatLit? (cur.getArg! 1) then
        peel (cur.getArg! 0) (acc + k)
      else return (cur, acc)
    else
      let c ← whnf cur
      if c.isAppOfArity ``Nat.succ 1 then
        peel (c.getArg! 0) (acc + 1)
      else
        return (cur, acc)
  let (base, n) ← peel e 0
  if n > 0 then
    return ← mkAppM ``HAdd.hAdd #[base, mkNatLit n]
  return e

elab "coro_whnf_blk" : conv => withMainContext do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  let e ← whnf lhs
  let res ←
    if e.isAppOfArity ``Jvm.BlockResChunkRes.cont 6 then
      let a := e.getAppArgs
      let f' ← coroNormFuel a[2]!
      let pc' ← Jvm.Tactics.normJvmNatWith {} a[3]!
      let st' ← coroNormState a[5]!
      pure (mkAppN e.getAppFn #[a[0]!, a[1]!, f', pc', a[4]!, st'])
    else if e.isAppOfArity ``Jvm.BlockResChunkRes.done 3 then
      let a := e.getAppArgs
      let r ← whnf a[2]!
      let r' ← if r.isAppOfArity ``Option.some 2 then
        let p ← whnf (r.getArg! 1)
        if p.isAppOfArity ``Prod.mk 4 then
          let pa := p.getAppArgs
          pure (mkApp2 r.getAppFn (r.getArg! 0) (mkAppN p.getAppFn #[pa[0]!, pa[1]!, ← coroNormVal pa[2]!, ← coroNormState pa[3]!]))
        else pure r
      else pure r
      pure (mkAppN e.getAppFn #[a[0]!, a[1]!, r'])
    else pure e
  Lean.Elab.Tactic.Conv.changeLhs res

elab "coro_drop" : conv => withMainContext do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  if lhs.isAppOfArity ``Jvm.runJvmResFast 8 then
    let ba := lhs.getAppArgs
    if ba[6]!.isAppOfArity ``List.drop 3 then
      let da := ba[6]!.getAppArgs
      if let some n ← Jvm.Tactics.evalNatLit? da[1]! then
        let (rhs, eqP) ← Jvm.Tactics.fastDropListEq da[2]! n
        let newLhs := mkAppN lhs.getAppFn #[ba[0]!, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[5]!, rhs, ba[7]!]
        let lam := mkLambda `x .default (← inferType ba[6]!)
          (mkAppN lhs.getAppFn #[ba[0]!, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[5]!, Expr.bvar 0, ba[7]!])
        Lean.Elab.Tactic.Conv.updateLhs newLhs (← mkCongrArg lam eqP)

macro "coro_chunk" : conv =>
  `(conv| (coro_drop; rw [Jvm.runJvmResFast_stepBlockChunkWith _ isCoroStop 64]; (conv => arg 2; coro_whnf_blk); rw [Jvm.afterResBlockChunk_cont]))

macro "coro_done" : conv =>
  `(conv| (coro_drop; rw [Jvm.runJvmResFast_stepBlockChunkWith _ isCoroStop 64]; (conv => arg 2; coro_whnf_blk); rw [Jvm.afterResBlockChunk_done]))

end CoroTactics

/-! ### Definitional single-step lemmas for symbolic hook calls (never unfold `mkTimeCoroHooks` in `simp`) -/

private theorem step_coro_periodUntilWithUnit_tz {d subFuel pc : Nat}
    {start other : Int64} {u : DateTimeUnit} {tz : String}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (huNz : coroUnitNonZero u = true) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit"
        "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit;Lkotlinx/datetime/TimeZone;)Lkotlinx/datetime/DateTimePeriod;")
      { pc := pc
        stack := .ext (.timeZone tz) :: .ext (.timeUnit u) :: .ext (.instant other) :: .ext (.instant start) :: rest
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1
                   stack := .ext (.period (periodUntilWithUnitModel (hp.untilTz start other u tz) u)) :: rest
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit;Lkotlinx/datetime/TimeZone;)Lkotlinx/datetime/DateTimePeriod;")
        { pc := pc
          stack := .ext (.timeZone tz) :: .ext (.timeUnit u) :: .ext (.instant other) :: .ext (.instant start) :: rest
          locals := locs, jvmHeap := jh, heap := hp } =
        (if !coroUnitNonZero u then .inr none
         else .inl (some { pc := pc + 1
                           stack := .ext (.period (periodUntilWithUnitModel (hp.untilTz start other u tz) u)) :: rest
                           locals := locs, jvmHeap := jh, heap := hp })) := rfl
  rw [hdef, huNz]
  rfl

private theorem step_coro_periodUntilWithUnit_time {d subFuel pc : Nat}
    {start other : Int64} {tu : TimeBasedUnit}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (htuNz : tu.nanoseconds ≠ 0) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit"
        "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;)Lkotlinx/datetime/DateTimePeriod;")
      { pc := pc
        stack := .ext (.timeUnit (.timeBased tu)) :: .ext (.instant other) :: .ext (.instant start) :: rest
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1
                   stack := .ext (.period (periodUntilWithUnitTimeModel (hp.untilTime start other tu) tu)) :: rest
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  have hbeq : (tu.nanoseconds == 0) = false := beq_false_of_ne htuNz
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;)Lkotlinx/datetime/DateTimePeriod;")
        { pc := pc
          stack := .ext (.timeUnit (.timeBased tu)) :: .ext (.instant other) :: .ext (.instant start) :: rest
          locals := locs, jvmHeap := jh, heap := hp } =
        (if tu.nanoseconds == 0 then .inr none
         else .inl (some { pc := pc + 1
                           stack := .ext (.period (periodUntilWithUnitTimeModel (hp.untilTime start other tu) tu)) :: rest
                           locals := locs, jvmHeap := jh, heap := hp })) := rfl
  rw [hdef, hbeq]
  rfl

theorem step_coro_duration_plus {d subFuel pc : Nat}
    {a b dSum : Model.Duration}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hSum : Model.Duration.plus? a b = some dSum) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokestatic "kotlin/time/Duration" "plus-LRDsOJo" "(JJ)J")
      { pc := pc, stack := .i64 b.rawValue.toUInt64 :: .i64 a.rawValue.toUInt64 :: rest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := .i64 dSum.rawValue.toUInt64 :: rest,
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokestatic "kotlin/time/Duration" "plus-LRDsOJo" "(JJ)J")
        { pc := pc, stack := .i64 rb.toUInt64 :: .i64 ra.toUInt64 :: rest,
          locals := locs, jvmHeap := jh, heap := hp } =
        (match Model.Duration.plus? ⟨ra.toUInt64.toInt64⟩ ⟨rb.toUInt64.toInt64⟩ with
         | some dur => .inl (some { pc := pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest,
                                    locals := locs, jvmHeap := jh, heap := hp })
         | none => .inr none) := rfl
  have hra : ra.toUInt64.toInt64 = ra := rfl
  have hrb : rb.toUInt64.toInt64 = rb := rfl
  rw [hdef, hra, hrb, hSum]

theorem step_coro_instant_minus {d subFuel pc : Nat}
    {a b : Int64}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hNoOv : instantMinusNoOverflow a b = true) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokevirtual "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J")
      { pc := pc, stack := .ext (.instant b) :: .ext (.instant a) :: rest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1,
                   stack := .i64 (Model.Duration.ofLongUnit (a - b) .nanoseconds).rawValue.toUInt64 :: rest,
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokevirtual "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J")
        { pc := pc, stack := .ext (.instant b) :: .ext (.instant a) :: rest,
          locals := locs, jvmHeap := jh, heap := hp } =
        (if instantMinusNoOverflow a b then
           let dur := Model.Duration.ofLongUnit (a - b) .nanoseconds
           .inl (some { pc := pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest,
                        locals := locs, jvmHeap := jh, heap := hp })
         else .inr none) := rfl
  rw [hdef, hNoOv]
  rfl

theorem step_coro_instant_plus {d subFuel pc : Nat}
    {base : Int64} {dur : Model.Duration}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hOk : instantPlusValid base dur = true) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokevirtual "kotlin/time/Instant" "plus-LRDsOJo" "(J)Lkotlin/time/Instant;")
      { pc := pc, stack := .i64 dur.rawValue.toUInt64 :: .ext (.instant base) :: rest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1,
                   stack := .ext (.instant (base + dur.inWholeNanoseconds)) :: rest,
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  cases dur with | mk raw =>
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokevirtual "kotlin/time/Instant" "plus-LRDsOJo" "(J)Lkotlin/time/Instant;")
        { pc := pc, stack := .i64 raw.toUInt64 :: .ext (.instant base) :: rest,
          locals := locs, jvmHeap := jh, heap := hp } =
        (let dur := Model.Duration.mk raw.toUInt64.toInt64
         if instantPlusValid base dur then
           .inl (some { pc := pc + 1, stack := .ext (.instant (base + dur.inWholeNanoseconds)) :: rest,
                        locals := locs, jvmHeap := jh, heap := hp })
         else .inr none) := rfl
  have hraw : raw.toUInt64.toInt64 = raw := rfl
  rw [hdef, hraw]
  dsimp only
  rw [hOk]
  rfl

theorem step_coro_indexOf2_hit {d subFuel pc listAddr : Nat}
    {u1 u2 : DateTimeUnit}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hList : Jvm.extractListArray? jh listAddr = some #[.ext (.timeUnit u1), .ext (.timeUnit u2)])
    (hNe : u1 ≠ u2) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokeinterface "java/util/List" "indexOf" "(Ljava/lang/Object;)I")
      { pc := pc, stack := .ext (.timeUnit u2) :: .heapRef listAddr :: rest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := .i32 1 :: rest, locals := locs, jvmHeap := jh, heap := hp }) := by
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokeinterface "java/util/List" "indexOf" "(Ljava/lang/Object;)I")
        { pc := pc, stack := .ext (.timeUnit u2) :: .heapRef listAddr :: rest,
          locals := locs, jvmHeap := jh, heap := hp } =
        (match Jvm.extractListArray? jh listAddr with
         | some elems =>
           if !(elems.size < 2 ^ 31) then .inr none
           else
             match findListIndex? jh (.ext (.timeUnit u2)) elems.toList 0 with
             | some idx =>
               .inl (some { pc := pc + 1, stack := .i32 idx.toUInt32 :: rest,
                            locals := locs, jvmHeap := jh, heap := hp })
             | none => .inr none
         | none => .inr none) := rfl
  rw [hdef, hList]
  have h1 := beqCoroExt_timeUnit_false hNe
  have h2 := beqCoroExt_timeUnit_true u2
  have hm1 := beqCoroExt_timeUnit_true u1
  simp [findListIndex?, Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, h1, h2, hm1]; rfl

theorem step_coro_indexOf2_miss {d subFuel pc listAddr : Nat}
    {u1 u2 uMiss : DateTimeUnit}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hList : Jvm.extractListArray? jh listAddr = some #[.ext (.timeUnit u1), .ext (.timeUnit u2)])
    (hMiss1 : u1 ≠ uMiss) (hMiss2 : u2 ≠ uMiss) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokeinterface "java/util/List" "indexOf" "(Ljava/lang/Object;)I")
      { pc := pc, stack := .ext (.timeUnit uMiss) :: .heapRef listAddr :: rest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := .i32 (-1 : Int32).toUInt32 :: rest,
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokeinterface "java/util/List" "indexOf" "(Ljava/lang/Object;)I")
        { pc := pc, stack := .ext (.timeUnit uMiss) :: .heapRef listAddr :: rest,
          locals := locs, jvmHeap := jh, heap := hp } =
        (match Jvm.extractListArray? jh listAddr with
         | some elems =>
           if !(elems.size < 2 ^ 31) then .inr none
           else
             match findListIndex? jh (.ext (.timeUnit uMiss)) elems.toList 0 with
             | some idx =>
               .inl (some { pc := pc + 1, stack := .i32 idx.toUInt32 :: rest,
                            locals := locs, jvmHeap := jh, heap := hp })
             | none => .inr none
         | none => .inr none) := rfl
  rw [hdef, hList]
  have h1 := beqCoroExt_timeUnit_false hMiss1
  have h2 := beqCoroExt_timeUnit_false hMiss2
  have hm1 := beqCoroExt_timeUnit_true u1
  have hm2 := beqCoroExt_timeUnit_true u2
  have hmm := beqCoroExt_timeUnit_true uMiss
  simp [findListIndex?, Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, h1, h2, hm1, hm2, hmm]

theorem step_coro_progressive_tz2 {d subFuel pc listAddr : Nat}
    {start other : Int64} {tz : String} {u1 u2 uRes : DateTimeUnit} {pRes : DateTimePeriodModel}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hList : Jvm.extractListArray? jh listAddr = some #[.ext (.timeUnit u1), .ext (.timeUnit u2)])
    (hu1Nz : coroUnitNonZero u1 = true) (hu2Nz : coroUnitNonZero u2 = true)
    (hOk1 : coroPeriodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start other u1 tz) u1) u1 = true)
    (hOk2 : coroPeriodNoAbsMin (periodUntilWithUnitModel (hp.untilTz start other u2 tz) u2) u2 = true)
    (hProg : periodUntilWithProgressiveUnitsModel
      [(u1, periodUntilWithUnitModel (hp.untilTz start other u1 tz) u1),
       (u2, periodUntilWithUnitModel (hp.untilTz start other u2 tz) u2)] = some (uRes, pRes)) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
        "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;")
      { pc := pc
        stack := .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1
                   stack := .pair (.ext (.timeUnit uRes)) (.ext (.period pRes)) :: rest
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  have hEx : extractCoroUnits? jh listAddr = some [u1, u2] := by
    simp [extractCoroUnits?, hList]
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;")
        { pc := pc
          stack := .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest
          locals := locs, jvmHeap := jh, heap := hp } =
        (match extractCoroUnits? jh listAddr with
         | some units =>
           let pairs := units.map fun u => (u, periodUntilWithUnitModel (hp.untilTz start other u tz) u)
           if !(units.length < 2 ^ 31) ||
               !pairs.all (fun (u, p) => coroUnitNonZero u && coroPeriodNoAbsMin p u) then
             .inr none
           else
             match periodUntilWithProgressiveUnitsModel pairs with
             | some (u, p) =>
               .inl (some { pc := pc + 1, stack := .pair (.ext (.timeUnit u)) (.ext (.period p)) :: rest,
                            locals := locs, jvmHeap := jh, heap := hp })
             | none => .inr none
         | none => .inr none) := rfl
  rw [hdef, hEx]
  simp only [List.map, List.length, List.all_cons, List.all_nil, hu1Nz, hu2Nz, hOk1, hOk2,
    Bool.and_true, Bool.not_true, hProg]
  rfl

theorem step_coro_progressive_time2 {d subFuel pc listAddr : Nat}
    {start other : Int64} {tu1 tu2 tuRes : TimeBasedUnit} {pRes : DateTimePeriodModel}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap}
    (hList : Jvm.extractListArray? jh listAddr =
      some #[.ext (.timeUnit (.timeBased tu1)), .ext (.timeUnit (.timeBased tu2))])
    (hNz1 : tu1.nanoseconds ≠ 0) (hNz2 : tu2.nanoseconds ≠ 0)
    (hOk1 : coroTimePeriodNoAbsMin (periodUntilWithUnitTimeModel (hp.untilTime start other tu1) tu1) tu1 = true)
    (hOk2 : coroTimePeriodNoAbsMin (periodUntilWithUnitTimeModel (hp.untilTime start other tu2) tu2) tu2 = true)
    (hProg : periodUntilWithProgressiveUnitsTimeModel
      [(tu1, periodUntilWithUnitTimeModel (hp.untilTime start other tu1) tu1),
       (tu2, periodUntilWithUnitTimeModel (hp.untilTime start other tu2) tu2)] = some (tuRes, pRes)) :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
        "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;")
      { pc := pc
        stack := .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1
                   stack := .pair (.ext (.timeUnit (.timeBased tuRes))) (.ext (.period pRes)) :: rest
                   locals := locs, jvmHeap := jh, heap := hp }) := by
  have hEx : extractCoroTimeUnits? jh listAddr = some [tu1, tu2] := by
    simp [extractCoroTimeUnits?, hList]
  have hb1 : (tu1.nanoseconds != 0) = true := bne_iff_ne.mpr hNz1
  have hb2 : (tu2.nanoseconds != 0) = true := bne_iff_ne.mpr hNz2
  have hdef :
      Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
        (.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithProgressiveUnits"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;)Lkotlin/Pair;")
        { pc := pc
          stack := .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest
          locals := locs, jvmHeap := jh, heap := hp } =
        (match extractCoroTimeUnits? jh listAddr with
         | some units =>
           let pairs := units.map fun u => (u, periodUntilWithUnitTimeModel (hp.untilTime start other u) u)
           if !(units.length < 2 ^ 31) ||
               !pairs.all (fun (tu, p) => tu.nanoseconds != 0 && coroTimePeriodNoAbsMin p tu) then
             .inr none
           else
             match periodUntilWithProgressiveUnitsTimeModel pairs with
             | some (tu, p) =>
               .inl (some { pc := pc + 1,
                            stack := .pair (.ext (.timeUnit (.timeBased tu))) (.ext (.period p)) :: rest,
                            locals := locs, jvmHeap := jh, heap := hp })
             | none => .inr none
         | none => .inr none) := rfl
  rw [hdef, hEx]
  simp only [List.map, List.length, List.all_cons, List.all_nil, hb1, hb2, hOk1, hOk2,
    Bool.and_true, Bool.not_true, hProg]
  rfl

theorem step_coro_compareTo {d subFuel pc : Nat}
    {a b : Int64}
    {rest : List CoroVal} {locs : Nat → CoroVal} {jh : Jvm.JvmHeap TimeCoroExt} {hp : TimeCoroHeap} :
    Jvm.stepInstr (mkTimeCoroHooks (d + 1) subFuel)
      (.invokeinterface "java/lang/Comparable" "compareTo" "(Ljava/lang/Object;)I")
      { pc := pc, stack := .ext (.instant b) :: .ext (.instant a) :: rest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1
                   stack := .i32 (if a < b then 4294967295 else if a == b then 0 else 1) :: rest
                   locals := locs, jvmHeap := jh, heap := hp }) := rfl

/-! ### 1. `PeriodUntilKt$periodUntil$2$1` (5 methods) -/

theorem periodUntil_2_1_init_equiv (u : DateTimeUnit) (start : Int64) (tz : String) (clk : Nat) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" []] }
    ∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_periodUntil_2_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .ext (.timeUnit u)), (2, .ext (.instant start)),
          (3, .ext (.timeZone tz)), (4, .ext (.clock clk)), (5, .ext .continuation)] {} jh0) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$unit" = some (.ext (.timeUnit u)) ∧
      coroGetField? endSt.jvmHeap 0 "$this_periodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 0 "$timeZone" = some (.ext (.timeZone tz)) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk)) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 0) := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem periodUntil_2_1_create_equiv (u : DateTimeUnit) (start : Int64) (tz : String) (clk : Nat) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
      [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
       ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_periodUntil_2_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] {} jh0) =
        some (.heapRef 1, endSt) ∧
      coroGetField? endSt.jvmHeap 1 "L$0" = some (.ext .produceStateScope) ∧
      coroGetField? endSt.jvmHeap 1 "$unit" = some (.ext (.timeUnit u)) ∧
      coroGetField? endSt.jvmHeap 1 "$this_periodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 1 "$timeZone" = some (.ext (.timeZone tz)) ∧
      coroGetField? endSt.jvmHeap 1 "$clock" = some (.ext (.clock clk)) := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem periodUntil_2_1_created_to88
    (u : DateTimeUnit) (start : Int64) (tz : String) (clk : Nat)
    (pInit : DateTimePeriodModel) (cn : Nat → Int64)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64) :
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$clock", .ext (.clock clk)), ("$timeZone", .ext (.timeZone tz)),
         ("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit u))]] }
    let hp0 : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
      clockNow := cn, plusTz := plusTz
    }
    let locs88 :=
      Jvm.setLocal
        (Jvm.setLocal
          (Jvm.setLocal (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hp0 jhCreated).locals
            2 (.ext .produceStateScope))
          5 (.ext .coroutineSuspended))
        4 (.ext (.timeUnit u))
    ∃ f88,
      Jvm.runJvmResFast (mkTimeCoroHooks 3 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
        PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hp0 jhCreated) =
      Jvm.runJvmResFast (mkTimeCoroHooks 3 160) f88 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 88
        (PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog.drop 88)
        { pc := 88, stack := [.ext (.period (nextTargetPeriod pInit u))],
          locals := locs88, jvmHeap := jhCreated, heap := { hp0 with activeSteps := 0 } } ∧
      80 ≤ f88 := by
  dsimp only
  cases u with
  | timeBased tb =>
    refine ⟨120, ?_, by omega⟩
    conv => lhs; coro_chunk; rw [coro_tableswitch_step rfl]
    conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
    conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
    conv => lhs; coro_chunk; rw [coro_goto_step]
    dsimp only [nextTargetPeriod]
    rw [u64_add_toInt64]
    exact congrArg _ rfl
  | dateBased du =>
    cases du with
    | dayBased d =>
      refine ⟨117, ?_, by omega⟩
      conv => lhs; coro_chunk; rw [coro_tableswitch_step rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [coro_goto_step]
      dsimp only [nextTargetPeriod]
      rw [u32_add_toInt32]
      exact congrArg _ rfl
    | monthBased m =>
      refine ⟨114, ?_, by omega⟩
      conv => lhs; coro_chunk; rw [coro_tableswitch_step rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [coro_goto_step]
      dsimp only [nextTargetPeriod]
      rw [u32_add_toInt32]
      exact congrArg _ rfl

theorem periodUntil_2_1_invoke_and_bridge_equiv
    (u : DateTimeUnit) (start now0 : Int64) (tz : String) (clk : Nat)
    (pInit : DateTimePeriodModel) (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (hMinus : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u) tz) now0 = true) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
      [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
       ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    let hpAct : TimeCoroHeap := {
      stateVal := .ext (.period pInit)
      activeSteps := 1
      suspendOnDelay := true
      clockNow := fun _ => now0
      plusTz := plusTz
    }
    let expDelay :=
      (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 160) 40 PeriodUntilKt_periodUntil_2_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 160) 40 PeriodUntilKt_periodUntil_2_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 160) 40 PeriodUntilKt_periodUntil_2_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 160) 40 PeriodUntilKt_periodUntil_2_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) := by
  let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
    "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
    [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
     ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
  let hpAct : TimeCoroHeap := {
    stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
    clockNow := fun _ => now0, plusTz := plusTz
  }
  have hInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 160) fInv PeriodUntilKt_periodUntil_2_1_invoke_prog 0
          PeriodUntilKt_periodUntil_2_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$clock", .ext (.clock clk)), ("$timeZone", .ext (.timeZone tz)),
         ("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit u))]] }
    have hsub : ∃ subEnd,
        Jvm.runJvmResFast (mkTimeCoroHooks 3 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpAct jhCreated) =
          some (.ext .coroutineSuspended, subEnd) ∧
        subEnd.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue := by
      rcases periodUntil_2_1_created_to88 u start tz clk pInit (fun _ => now0) plusTz with ⟨f88, h88, hf88⟩
      obtain ⟨k88, rfl⟩ := Nat.exists_eq_add_of_le' hf88
      conv => arg 1; intro _; arg 1; lhs; rw [h88]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hMinus) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]
      exact ⟨_, rfl, by simp only [i64_toUInt64_toInt64]⟩
    rcases hsub with ⟨subEnd, hsub, hld⟩
    conv => arg 1; intro _; arg 1; lhs; rw [Jvm.runJvmResFast_stepBlockChunkWith _ isCoroStop 6]; arg 2; coro_whnf_blk
    rw [Jvm.afterResBlockChunk_cont]
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 160)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 1],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
            jvmHeap := jhCreated, heap := hpAct } =
          .inl (some { pc := 7, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 160)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 1],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
              jvmHeap := jhCreated, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 160) 160
                PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
                PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpAct jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]
    exact ⟨_, rfl, hld⟩
  have hIdleInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 160) fInv PeriodUntilKt_periodUntil_2_1_invoke_prog 0
          PeriodUntilKt_periodUntil_2_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] { activeSteps := 0 } jh0) =
          some (.ext .unit, endSt) := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$clock", .ext (.clock clk)), ("$timeZone", .ext (.timeZone tz)),
         ("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit u))]] }
    have hsub : ∃ subEnd,
        Jvm.runJvmResFast (mkTimeCoroHooks 3 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpIdle jhCreated) =
          some (.ext .unit, subEnd) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop
      exact ⟨_, rfl⟩
    rcases hsub with ⟨subEnd, hsub⟩
    conv => arg 1; intro _; lhs; coro_chunk
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 160)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 1],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
            jvmHeap := jhCreated, heap := hpIdle } =
          .inl (some { pc := 7, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 160)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 1],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
              jvmHeap := jhCreated, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 160) 160
                PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
                PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpIdle jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]
    exact ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hIdleInv 40 (by omega) with ⟨endSt, hr⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr⟩
  · rcases hIdleInv 160 (by omega) with ⟨subEnd, hsub⟩
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 160)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
            jvmHeap := jh0, heap := hpIdle } =
          .inl (some { pc := 6, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 160)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
              jvmHeap := jh0, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 160) 160
                PeriodUntilKt_periodUntil_2_1_invoke_prog 0
                PeriodUntilKt_periodUntil_2_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 160) 40 PeriodUntilKt_periodUntil_2_1_invoke_1_prog 0
          PeriodUntilKt_periodUntil_2_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jh0) =
          some (.ext .unit, endSt) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl⟩
    rcases h1 with ⟨endSt, h1⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1⟩
  · rcases hInv 40 (by omega) with ⟨endSt, hr, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld⟩
  · rcases hInv 160 (by omega) with ⟨subEnd, hsub, hld⟩
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 160)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
            jvmHeap := jh0, heap := hpAct } =
          .inl (some { pc := 6, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 160)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
              jvmHeap := jh0, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 160) 160
                PeriodUntilKt_periodUntil_2_1_invoke_prog 0
                PeriodUntilKt_periodUntil_2_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 160) 40 PeriodUntilKt_periodUntil_2_1_invoke_1_prog 0
          PeriodUntilKt_periodUntil_2_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jh0) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl, hld⟩
    rcases h1 with ⟨endSt, h1, hld'⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hld'⟩

private theorem periodUntil_2_1_from145
    (u : DateTimeUnit) (start now1 : Int64) (tz : String)
    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64)
    (huNz : coroUnitNonZero u = true)
    (hp : TimeCoroHeap) (jh : Jvm.JvmHeap TimeCoroExt) (locs : Nat → CoroVal)
    (hAct : hp.activeSteps = 0) (hUntil : hp.untilTz = untilTz)
    (hL2 : locs 2 = .ext .produceStateScope)
    (hUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (f : Nat) (hf : 10 ≤ f) (tail : List JvmInstr)
    (htail : tail =
      [.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit;Lkotlinx/datetime/TimeZone;)Lkotlinx/datetime/DateTimePeriod;",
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
      Jvm.runJvmResFast (mkTimeCoroHooks 2 160) f PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 145
        tail
        { pc := 145
          stack := [.ext (.timeZone tz), .ext (.timeUnit u), .ext (.instant now1),
                    .ext (.instant start), .ext .produceStateScope]
          locals := locs
          jvmHeap := jh
          heap := hp } = some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = hp.lastDelayDur ∧
      endSt.heap.stateVal = .ext (.period (periodUntilWithUnitModel (untilTz start now1 u tz) u)) := by
  subst htail
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  cases hp with
  | mk sv act sd ld cr cn pt ut utt =>
    dsimp only at hAct hUntil
    subst hAct; subst hUntil
    let pNew := periodUntilWithUnitModel (ut start now1 u tz) u
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_periodUntilWithUnit_tz huNz) rfl]
    conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_goto_step]; coro_drop
    have hl : Jvm.stepInstr (mkTimeCoroHooks 2 160) (.aload 2)
        ⟨11, [], locs, jh, ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨12, [.ext .produceStateScope], locs, jh,
          ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hL2]
    have hgs : Jvm.stepInstr (mkTimeCoroHooks 2 160) (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;")
        ⟨148, [], locs, jh, ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨149, [.ext .unit], locs, jh,
          ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hUnit]; rfl
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hl rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) hgs rfl]; coro_done
    exact ⟨_, rfl, rfl, rfl⟩

private theorem periodUntil_2_1_to88
    (u : DateTimeUnit) (start : Int64) (tz : String) (clk : Nat)
    (pInit : DateTimePeriodModel) (sd : Bool)
    (cn : Nat → Int64)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64) :
    let jh0 : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("L$2", .null),
         ("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    let hp0 : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := sd,
      clockNow := cn, plusTz := plusTz, untilTz := untilTz
    }
    let locs88 :=
      Jvm.setLocal
        (Jvm.setLocal
          (Jvm.setLocal (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hp0 jh0).locals
            2 (.ext .produceStateScope))
          5 (.ext .coroutineSuspended))
        4 (.ext (.timeUnit u))
    ∃ f88,
      Jvm.runJvmResFast (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
        PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hp0 jh0) =
      Jvm.runJvmResFast (mkTimeCoroHooks 2 160) f88 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 88
        (PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog.drop 88)
        { pc := 88, stack := [.ext (.period (nextTargetPeriod pInit u))],
          locals := locs88, jvmHeap := jh0, heap := { hp0 with activeSteps := 0 } } ∧
      80 ≤ f88 := by
  dsimp only
  cases u with
  | timeBased tb =>
    refine ⟨120, ?_, by omega⟩
    conv => lhs; coro_chunk; rw [coro_tableswitch_step rfl]
    conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
    conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
    conv => lhs; coro_chunk; rw [coro_goto_step]
    dsimp only [nextTargetPeriod]
    rw [u64_add_toInt64]
    exact congrArg _ rfl
  | dateBased du =>
    cases du with
    | dayBased d =>
      refine ⟨117, ?_, by omega⟩
      conv => lhs; coro_chunk; rw [coro_tableswitch_step rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [coro_goto_step]
      dsimp only [nextTargetPeriod]
      rw [u32_add_toInt32]
      exact congrArg _ rfl
    | monthBased m =>
      refine ⟨114, ?_, by omega⟩
      conv => lhs; coro_chunk; rw [coro_tableswitch_step rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]
      conv => lhs; coro_chunk; rw [coro_goto_step]
      dsimp only [nextTargetPeriod]
      rw [u32_add_toInt32]
      exact congrArg _ rfl

theorem periodUntil_2_1_invokeSuspend_schedule_resume_trap_equiv
    (u : DateTimeUnit) (start now0 now1 : Int64) (tz : String) (clk : Nat)
    (pInit : DateTimePeriodModel)
    (plusTz : Int64 → DateTimePeriodModel → String → Int64)
    (untilTz : Int64 → Int64 → DateTimeUnit → String → Int64)
    (huNz : coroUnitNonZero u = true)
    (hMinus : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u) tz) now0 = true) :
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("L$2", .null),
         ("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
         ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 lbl)]] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz
    }
    let hpNoSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := false,
      clockNow := fun i => if i == 0 then now0 else now1, plusTz := plusTz, untilTz := untilTz
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 0,
      clockNow := fun _ => now1, plusTz := plusTz, untilTz := untilTz
    }
    let expDelay :=
      (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue
    let expPeriod := periodUntilWithUnitModel (untilTz start now1 u tz) u
    -- 1. Suspends on delay (label 0 -> label 1, records delay duration)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    -- 2. Non-suspending delay loops back, sets stateVal, exits when !isActive
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpNoSusp (mkJh 0)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay ∧
      endSt.heap.stateVal = .ext (.period expPeriod)) ∧
    -- 3. Resumes at label = 1, updates stateVal, and returns Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal = .ext (.period expPeriod)) ∧
    -- 4. Result$Failure throwOnFailure traps at label = 0 and label = 1
    Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpSusp (mkJh 0)) = none ∧
    Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpRes (mkJh 1)) = none ∧
    -- 5. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
              clockNow := fun _ => now0, plusTz := plusTz, untilTz := untilTz }
            { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
              [("L$0", .ext .produceStateScope), ("L$1", .null), ("L$2", .null),
               ("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
               ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
          some (.ext .coroutineSuspended, endSt) ∧
        coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue := by
      rcases periodUntil_2_1_to88 u start tz clk pInit true (fun _ => now0) plusTz untilTz with ⟨f88, h88, hf88⟩
      obtain ⟨k88, rfl⟩ := Nat.exists_eq_add_of_le' hf88
      conv => arg 1; intro _; arg 1; lhs; rw [h88]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hMinus) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]
      exact ⟨_, rfl, rfl, by simp only [i64_toUInt64_toInt64]⟩
    rcases h with ⟨endSt, hr, hlbl, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hlbl, hld⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := false,
              clockNow := fun i => if i == 0 then now0 else now1, plusTz := plusTz, untilTz := untilTz }
            { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
              [("L$0", .ext .produceStateScope), ("L$1", .null), ("L$2", .null),
               ("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
               ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (plusTz start (nextTargetPeriod pInit u) tz - now0) .nanoseconds).rawValue ∧
        endSt.heap.stateVal = .ext (.period (periodUntilWithUnitModel (untilTz start now1 u tz) u)) := by
      rcases periodUntil_2_1_to88 u start tz clk pInit false
        (fun i => if i == 0 then now0 else now1) plusTz untilTz with ⟨f88, h88, hf88⟩
      obtain ⟨k88, rfl⟩ := Nat.exists_eq_add_of_le' hf88
      have h00 : ((0 : Nat) == 0) = true := rfl
      have h10 : ((1 : Nat) == 0) = false := rfl
      have hMinus0 : instantMinusNoOverflow (plusTz start (nextTargetPeriod pInit u) tz)
          (if ((0 : Nat) == 0) = true then now0 else now1) = true := hMinus
      conv => arg 1; intro _; arg 1; lhs; rw [h88]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hMinus0) rfl]; coro_chunk; rw [coro_if_acmpne_branch rfl]; coro_chunk
      simpa only [i64_toUInt64_toInt64, h00, h10, ↓reduceIte, Bool.false_eq_true] using
        periodUntil_2_1_from145 u start now1 tz untilTz huNz _ _ _ rfl rfl rfl rfl _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, hld, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld, hsv⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .ext (.period pInit), activeSteps := 0,
              clockNow := fun _ => now1, plusTz := plusTz, untilTz := untilTz }
            { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
              [("L$0", .ext .produceStateScope), ("L$1", .null), ("L$2", .null),
               ("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
               ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 1)]] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = none ∧
        endSt.heap.stateVal = .ext (.period (periodUntilWithUnitModel (untilTz start now1 u tz) u)) := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk
      exact periodUntil_2_1_from145 u start now1 tz untilTz huNz _ _ _ rfl rfl rfl rfl _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, _, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hsv⟩

/-! ### 2. `PeriodUntilKt$periodUntil$4$1` (5 methods) -/

private theorem periodUntil_4_1_from66
    (tu : TimeBasedUnit) (start now1 : Int64)
    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64)
    (htuNz : tu.nanoseconds ≠ 0)
    (hp : TimeCoroHeap) (jh : Jvm.JvmHeap TimeCoroExt) (locs : Nat → CoroVal)
    (hAct : hp.activeSteps = 0) (hUntil : hp.untilTime = untilTime)
    (hL2 : locs 2 = .ext .produceStateScope)
    (hUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (f : Nat) (hf : 10 ≤ f) (tail : List JvmInstr)
    (htail : tail =
      [.invokestatic "com/alexvanyo/composelife/timeutil/PeriodUntilKt" "periodUntilWithUnit"
          "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;)Lkotlinx/datetime/DateTimePeriod;",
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
      Jvm.runJvmResFast (mkTimeCoroHooks 2 120) f PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 66
        tail
        { pc := 66
          stack := [.ext (.timeUnit (.timeBased tu)), .ext (.instant now1),
                    .ext (.instant start), .ext .produceStateScope]
          locals := locs
          jvmHeap := jh
          heap := hp } = some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = hp.lastDelayDur ∧
      endSt.heap.stateVal = .ext (.period (periodUntilWithUnitTimeModel (untilTime start now1 tu) tu)) := by
  subst htail
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  cases hp with
  | mk sv act sd ld cr cn pt ut utt =>
    dsimp only at hAct hUntil
    subst hAct; subst hUntil
    let pNew := periodUntilWithUnitTimeModel (utt start now1 tu) tu
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_periodUntilWithUnit_time htuNz) rfl]
    conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_goto_step]; coro_drop
    have hl : Jvm.stepInstr (mkTimeCoroHooks 2 120) (.aload 2)
        ⟨11, [], locs, jh, ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨12, [.ext .produceStateScope], locs, jh,
          ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hL2]
    have hgs : Jvm.stepInstr (mkTimeCoroHooks 2 120) (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;")
        ⟨69, [], locs, jh, ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩ =
        .inl (some ⟨70, [.ext .unit], locs, jh,
          ⟨.ext (.period pNew), 0, sd, ld, cr, cn, pt, ut, utt⟩⟩) := by
      dsimp only [Jvm.stepInstr]; rw [hUnit]; rfl
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) hl rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop; rw [coro_step_nonbranch rfl (by simp) hgs rfl]; coro_done
    exact ⟨_, rfl, rfl, rfl⟩

private theorem periodUntil_4_1_susp_fast_0
    (tu : TimeBasedUnit) (start now0 : Int64) (clk : Nat) (pInit : DateTimePeriodModel)
    (dSum : Model.Duration)
    (hSum : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu.nanoseconds .nanoseconds) = some dSum)
    (hPlus : instantPlusValid start dSum = true)
    (hMinus : instantMinusNoOverflow (start + dSum.inWholeNanoseconds) now0 = true)
    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64) :
    let jh0 : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("$this_periodUntil", .ext (.instant start)),
         ("$unit", .ext (.timeUnit (.timeBased tu))), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, untilTime := untilTime
    }
    let expDelay := (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue
    ∃ endSt,
      Jvm.runJvmResFast (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
        PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay := by
  dsimp only
  conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
  conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus) rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hMinus) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]
  exact ⟨_, rfl, rfl, by simp only [i64_toUInt64_toInt64]⟩

theorem periodUntil_4_1_init_create_invoke_equiv
    (start now0 : Int64) (tu : TimeBasedUnit) (clk : Nat) (pInit : DateTimePeriodModel)
    (dSum : Model.Duration)
    (hSum : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu.nanoseconds .nanoseconds) = some dSum)
    (hPlus : instantPlusValid start dSum = true)
    (hMinus : instantMinusNoOverflow (start + dSum.inWholeNanoseconds) now0 = true) :
    let jhBlank : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" []] }
    let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
      [("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit (.timeBased tu))),
       ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    let hpAct : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0
    }
    let expDelay := (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_periodUntil_4_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .ext (.instant start)), (2, .ext (.timeUnit (.timeBased tu))),
          (3, .ext (.clock clk)), (4, .ext .continuation)] hpIdle jhBlank) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$this_periodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 0 "$unit" = some (.ext (.timeUnit (.timeBased tu))) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk))) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_periodUntil_4_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
        some (.heapRef 1, endSt) ∧
      coroGetField? endSt.jvmHeap 1 "L$0" = some (.ext .produceStateScope)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay) := by
  let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
    "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
    [("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit (.timeBased tu))),
     ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
  let hpAct : TimeCoroHeap := {
    stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
    clockNow := fun _ => now0
  }
  have hInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 120) fInv PeriodUntilKt_periodUntil_4_1_invoke_prog 0
          PeriodUntilKt_periodUntil_4_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit (.timeBased tu))),
         ("$clock", .ext (.clock clk)), ("label", .i32 0)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$clock", .ext (.clock clk)), ("$unit", .ext (.timeUnit (.timeBased tu))),
         ("$this_periodUntil", .ext (.instant start))]] }
    have hsub : ∃ subEnd,
        Jvm.runJvmResFast (mkTimeCoroHooks 3 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpAct jhCreated) =
          some (.ext .coroutineSuspended, subEnd) ∧
        subEnd.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
      conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus) rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hMinus) rfl]; coro_chunk; rw [coro_if_acmpne_fallthrough rfl]
      exact ⟨_, rfl, by simp only [i64_toUInt64_toInt64]⟩
    rcases hsub with ⟨subEnd, hsub, hld⟩
    conv => arg 1; intro _; arg 1; lhs; coro_chunk
    have hstep :
          Jvm.stepInstr (mkTimeCoroHooks 4 120)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 1],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
              jvmHeap := jhCreated, heap := hpAct } =
            .inl (some { pc := 7, stack := [.ext .coroutineSuspended],
                         locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                         jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
        have hdef :
            Jvm.stepInstr (mkTimeCoroHooks 4 120)
              (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invokeSuspend"
                "(Ljava/lang/Object;)Ljava/lang/Object;")
              { pc := 6, stack := [.ext .unit, .heapRef 1],
                locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                jvmHeap := jhCreated, heap := hpAct } =
              (match Jvm.runJvmResFast (mkTimeCoroHooks 3 120) 120
                  PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
                  PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
                  (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpAct jhCreated) with
               | some (res, endSt) =>
                 .inl (some { pc := 7, stack := [res],
                              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                              jvmHeap := endSt.jvmHeap, heap := endSt.heap })
               | none => .inr none) := rfl
        rw [hdef, hsub]
    conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (hstep) rfl]
    exact ⟨_, rfl, hld⟩
  have hIdleInv : ∀ (fInv : Nat), 10 ≤ fInv →
      ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 4 120) fInv PeriodUntilKt_periodUntil_4_1_invoke_prog 0
          PeriodUntilKt_periodUntil_4_1_invoke_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] { activeSteps := 0 } jhReady) =
          some (.ext .unit, endSt) := by
    intro fInv hfInv
    obtain ⟨kInv, rfl⟩ := Nat.exists_eq_add_of_le' hfInv
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    let jhCreated : Jvm.JvmHeap TimeCoroExt := { objects := #[
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit (.timeBased tu))),
         ("$clock", .ext (.clock clk)), ("label", .i32 0)],
      .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("label", .i32 0),
         ("$clock", .ext (.clock clk)), ("$unit", .ext (.timeUnit (.timeBased tu))),
         ("$this_periodUntil", .ext (.instant start))]] }
    have hsub : ∃ subEnd,
        Jvm.runJvmResFast (mkTimeCoroHooks 3 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpIdle jhCreated) =
          some (.ext .unit, subEnd) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_branch _ rfl]; coro_drop
      exact ⟨_, rfl⟩
    rcases hsub with ⟨subEnd, hsub⟩
    conv => arg 1; intro _; lhs; coro_chunk
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 4 120)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invokeSuspend"
            "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.ext .unit, .heapRef 1],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
            jvmHeap := jhCreated, heap := hpIdle } =
          .inl (some { pc := 7, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 4 120)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invokeSuspend"
              "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.ext .unit, .heapRef 1],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
              jvmHeap := jhCreated, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 3 120) 120
                PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
                PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
                (initCoroState [(0, .heapRef 1), (1, .ext .unit)] hpIdle jhCreated) with
             | some (res, endSt) =>
               .inl (some { pc := 7, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    conv => arg 1; intro _; lhs; rw [coro_step_nonbranch rfl (by simp) hstep rfl]
    exact ⟨_, rfl⟩
  refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rcases hIdleInv 40 (by omega) with ⟨endSt, hr⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr⟩
  · rcases hIdleInv 120 (by omega) with ⟨subEnd, hsub⟩
    let hpIdle : TimeCoroHeap := { activeSteps := 0 }
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 120)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
            jvmHeap := jhReady, heap := hpIdle } =
          .inl (some { pc := 6, stack := [.ext .unit],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 120)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
              jvmHeap := jhReady, heap := hpIdle } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 120) 120
                PeriodUntilKt_periodUntil_4_1_invoke_prog 0
                PeriodUntilKt_periodUntil_4_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_1_prog 0
          PeriodUntilKt_periodUntil_4_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpIdle jhReady) =
          some (.ext .unit, endSt) := by
      conv => arg 1; intro _; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl⟩
    rcases h1 with ⟨endSt, h1⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1⟩
  · rcases hInv 40 (by omega) with ⟨endSt, hr, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld⟩
  · rcases hInv 120 (by omega) with ⟨subEnd, hsub, hld⟩
    have hstep :
        Jvm.stepInstr (mkTimeCoroHooks 5 120)
          (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invoke"
            "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
            jvmHeap := jhReady, heap := hpAct } =
          .inl (some { pc := 6, stack := [.ext .coroutineSuspended],
                       locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                       jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
      have hdef :
          Jvm.stepInstr (mkTimeCoroHooks 5 120)
            (.invokevirtual "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" "invoke"
              "(Landroidx/compose/runtime/ProduceStateScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
            { pc := 5, stack := [.ext .continuation, .ext .produceStateScope, .heapRef 0],
              locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
              jvmHeap := jhReady, heap := hpAct } =
            (match Jvm.runJvmResFast (mkTimeCoroHooks 4 120) 120
                PeriodUntilKt_periodUntil_4_1_invoke_prog 0
                PeriodUntilKt_periodUntil_4_1_invoke_prog
                (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) with
             | some (res, endSt) =>
               .inl (some { pc := 6, stack := [res],
                            locals := (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady).locals,
                            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
             | none => .inr none) := rfl
      rw [hdef, hsub]
    have h1 : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_1_prog 0
          PeriodUntilKt_periodUntil_4_1_invoke_1_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hpAct jhReady) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.lastDelayDur = some
          (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_step_nonbranch rfl (by simp) hstep rfl]; coro_done
      exact ⟨_, rfl, hld⟩
    rcases h1 with ⟨endSt, h1, hld'⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hld'⟩

theorem periodUntil_4_1_invokeSuspend_schedule_resume_trap_equiv
    (tu : TimeBasedUnit) (start now0 now1 : Int64) (clk : Nat) (pInit : DateTimePeriodModel)
    (untilTime : Int64 → Int64 → TimeBasedUnit → Int64) (dSum : Model.Duration)
    (htuNz : tu.nanoseconds ≠ 0)
    (hSum : Model.Duration.plus? (timeComponentDurationModel pInit)
      (Model.Duration.ofLongUnit tu.nanoseconds .nanoseconds) = some dSum)
    (hPlus : instantPlusValid start dSum = true)
    (hMinus : instantMinusNoOverflow (start + dSum.inWholeNanoseconds) now0 = true) :
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("$this_periodUntil", .ext (.instant start)),
         ("$unit", .ext (.timeUnit (.timeBased tu))), ("$clock", .ext (.clock clk)), ("label", .i32 lbl)]] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := true,
      clockNow := fun _ => now0, untilTime := untilTime
    }
    let hpNoSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := false,
      clockNow := fun i => if i == 0 then now0 else now1, untilTime := untilTime
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .ext (.period pInit), activeSteps := 0,
      clockNow := fun _ => now1, untilTime := untilTime
    }
    let expDelay := (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue
    let expPeriod := periodUntilWithUnitTimeModel (untilTime start now1 tu) tu
    -- 1. Suspends on delay
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some expDelay) ∧
    -- 2. Non-suspending delay loops back, sets stateVal, exits when !isActive
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpNoSusp (mkJh 0)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.lastDelayDur = some expDelay ∧
      endSt.heap.stateVal = .ext (.period expPeriod)) ∧
    -- 3. Resumes at label = 1, updates stateVal, and returns Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal = .ext (.period expPeriod)) ∧
    -- 4. Result$Failure throwOnFailure traps at label = 0 and label = 1
    Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpSusp (mkJh 0)) = none ∧
    Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .resultFailure)] hpRes (mkJh 1)) = none ∧
    -- 5. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · rcases periodUntil_4_1_susp_fast_0 tu start now0 clk pInit dSum hSum hPlus hMinus untilTime with ⟨endSt, hr, hlbl, hld⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hlbl, hld⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .ext (.period pInit), activeSteps := 1, suspendOnDelay := false,
              clockNow := fun i => if i == 0 then now0 else now1, untilTime := untilTime }
            { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
              [("L$0", .ext .produceStateScope), ("L$1", .null), ("$this_periodUntil", .ext (.instant start)),
               ("$unit", .ext (.timeUnit (.timeBased tu))), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = some (Model.Duration.ofLongUnit (start + dSum.inWholeNanoseconds - now0) .nanoseconds).rawValue ∧
        endSt.heap.stateVal = .ext (.period (periodUntilWithUnitTimeModel (untilTime start now1 tu) tu)) := by
      have h00 : ((0 : Nat) == 0) = true := rfl
      have h10 : ((1 : Nat) == 0) = false := rfl
      have hMinus0 : instantMinusNoOverflow (start + dSum.inWholeNanoseconds)
          (if ((0 : Nat) == 0) = true then now0 else now1) = true := hMinus
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk; rw [Jvm.runJvmResFast_ifeq_fallthrough _ rfl]; coro_chunk
      conv => arg 1; intro _; arg 1; lhs; rw [coro_step_nonbranch rfl (by simp) (step_coro_duration_plus hSum) rfl]; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_plus hPlus) rfl]; coro_chunk; rw [coro_step_nonbranch rfl (by simp) (step_coro_instant_minus hMinus0) rfl]; coro_chunk; rw [coro_if_acmpne_branch rfl]; coro_chunk
      simpa only [i64_toUInt64_toInt64, h00, h10, ↓reduceIte, Bool.false_eq_true] using
        periodUntil_4_1_from66 tu start now1 untilTime htuNz _ _ _ rfl rfl rfl rfl _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, hld, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hld, hsv⟩
  · have h : ∃ endSt,
        Jvm.runJvmResFast (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog 0
          PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)]
            { stateVal := .ext (.period pInit), activeSteps := 0, clockNow := fun _ => now1, untilTime := untilTime }
            { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
              [("L$0", .ext .produceStateScope), ("L$1", .null), ("$this_periodUntil", .ext (.instant start)),
               ("$unit", .ext (.timeUnit (.timeBased tu))), ("$clock", .ext (.clock clk)), ("label", .i32 1)]] }) =
          some (.ext .unit, endSt) ∧
        endSt.heap.lastDelayDur = none ∧
        endSt.heap.stateVal = .ext (.period (periodUntilWithUnitTimeModel (untilTime start now1 tu) tu)) := by
      conv => arg 1; intro _; arg 1; lhs; coro_chunk; rw [coro_tableswitch_step rfl]; coro_chunk
      exact periodUntil_4_1_from66 tu start now1 untilTime htuNz _ _ _ rfl rfl rfl rfl _ (by omega) _ rfl
    rcases h with ⟨endSt, hr, _, hsv⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hsv⟩

end TimeUtil.KotlinJvmVerification
