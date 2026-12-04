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
  | unit
  deriving DecidableEq, Repr, Inhabited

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
  | .ext (.timeUnit (.timeBased _)) =>
      cls == "kotlinx/datetime/DateTimeUnit$TimeBased" || cls == "kotlinx/datetime/DateTimeUnit" ||
        cls == "java/lang/Object"
  | .ext (.timeUnit (.dateBased (.dayBased _))) =>
      cls == "kotlinx/datetime/DateTimeUnit$DayBased" || cls == "kotlinx/datetime/DateTimeUnit$DateBased" ||
        cls == "kotlinx/datetime/DateTimeUnit" || cls == "java/lang/Object"
  | .ext (.timeUnit (.dateBased (.monthBased _))) =>
      cls == "kotlinx/datetime/DateTimeUnit$MonthBased" || cls == "kotlinx/datetime/DateTimeUnit$DateBased" ||
        cls == "kotlinx/datetime/DateTimeUnit" || cls == "java/lang/Object"
  | .ext (.period _) => cls == "kotlinx/datetime/DateTimePeriod" || cls == "java/lang/Object"
  | .ext (.instant _) => cls == "kotlin/time/Instant" || cls == "java/lang/Comparable" || cls == "java/lang/Object"
  | .ext (.timeZone _) => cls == "kotlinx/datetime/TimeZone" || cls == "java/lang/Object"
  | .ext (.clock _) => cls == "kotlin/time/Clock" || cls == "java/lang/Object"
  | .ext .produceStateScope =>
      cls == "androidx/compose/runtime/ProduceStateScope" ||
        cls == "kotlinx/coroutines/CoroutineScope" || cls == "java/lang/Object"
  | .ext .continuation => cls == "kotlin/coroutines/Continuation" || cls == "java/lang/Object"
  | .ext .coroutineSuspended => cls == "java/lang/Object"
  | .ext .unit => cls == "kotlin/Unit" || cls == "java/lang/Object"
  | v => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def checkCoroCast (cls : String) (v : CoroVal) : Option CoroVal :=
  match v with
  | .null => some .null
  | .ext _ => if checkCoroInstanceOf cls v then some v else none
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def beqCoroExt : TimeCoroExt → TimeCoroExt → Bool :=
  fun a b => decide (a = b)

private def beqRefCoroExt : TimeCoroExt → TimeCoroExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .unit, .unit => some true
  | .produceStateScope, .produceStateScope => some true
  | .continuation, .continuation => some true
  | _, _ => none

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

private def findListIndex (target : CoroVal) : List CoroVal → Nat → Int32
  | [], _ => -1
  | x :: xs, idx =>
    if Jvm.JvmVal.beqVal beqCoroExt x target then Int32.ofNat idx
    else findListIndex target xs (idx + 1)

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

def mkTimeCoroHooks (depth fuel : Nat) : Jvm.JvmHooks TimeCoroExt TimeCoroHeap :=
  match depth with
  | 0 => {
      isSubtypeOf := isCoroSubtypeOf
      beqExt := beqCoroExt
      beqRefExt := beqRefCoroExt
      checkInstanceOf := checkCoroInstanceOf
      checkCast := checkCoroCast
      resolveStatic := coroResolveStatic
    }
  | d + 1 =>
    let subHooks := mkTimeCoroHooks d fuel
    {
      isSubtypeOf := isCoroSubtypeOf
      beqExt := beqCoroExt
      beqRefExt := beqRefCoroExt
      checkInstanceOf := checkCoroInstanceOf
      checkCast := checkCoroCast
      resolveStatic := coroResolveStatic
      stepNewClass := fun st cls =>
        match cls with
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" =>
          let (addr, jh') := st.jvmHeap.alloc (.instance cls [("label", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
        | _ => .inr none
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
            _cont :: .i32 arity :: .heapRef addr :: rest =>
          if arity == 2 then
            match coroSetField st.jvmHeap addr "label" (.i32 0) with
            | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
            | none => .inr none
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
          let dur := Model.Duration.ofLongUnit (a - b) .nanoseconds
          .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
        | "kotlin/time/Instant", "plus-LRDsOJo", "(J)Lkotlin/time/Instant;",
            .i64 durRaw :: .ext (.instant base) :: rest =>
          let ns := (Model.Duration.mk durRaw.toInt64).inWholeNanoseconds
          .inl (some { st with pc := st.pc + 1, stack := .ext (.instant (base + ns)) :: rest })
        | _, _, _, _ => .inr none
      stepInvokeStatic := fun st cls method desc =>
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
          let p := periodUntilWithUnitModel (st.heap.untilTz start other u tz) u
          .inl (some { st with pc := st.pc + 1, stack := .ext (.period p) :: rest })
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "periodUntilWithUnit",
            "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;)Lkotlinx/datetime/DateTimePeriod;",
            .ext (.timeUnit (.timeBased tu)) :: .ext (.instant other) :: .ext (.instant start) :: rest =>
          let p := periodUntilWithUnitTimeModel (st.heap.untilTime start other tu) tu
          .inl (some { st with pc := st.pc + 1, stack := .ext (.period p) :: rest })
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt", "periodUntilWithProgressiveUnits",
            "(Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/util/List;Lkotlinx/datetime/TimeZone;)Lkotlin/Pair;",
            .ext (.timeZone tz) :: .heapRef listAddr :: .ext (.instant other) :: .ext (.instant start) :: rest =>
          match extractCoroUnits? st.jvmHeap listAddr with
          | some units =>
            let pairs := units.map fun u => (u, periodUntilWithUnitModel (st.heap.untilTz start other u tz) u)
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
            match periodUntilWithProgressiveUnitsTimeModel pairs with
            | some (tu, p) =>
              .inl (some { st with
                pc := st.pc + 1
                stack := .pair (.ext (.timeUnit (.timeBased tu))) (.ext (.period p)) :: rest
              })
            | none => .inr none
          | none => .inr none
        | _, _, _, _ => .inr none
      stepInvokeInterface := fun st cls method desc =>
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
            let idx := findListIndex target elems.toList 0
            .inl (some { st with pc := st.pc + 1, stack := .i32 idx.toUInt32 :: rest })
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
    }

private def initCoroState (slots : List (Nat × CoroVal))
    (hp : TimeCoroHeap := {}) (jh : Jvm.JvmHeap TimeCoroExt := {}) : CoroState :=
  Jvm.initJvmState slots .null hp jh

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

theorem periodUntil_2_1_invoke_and_bridge_equiv (u : DateTimeUnit) (start : Int64) (tz : String) (clk : Nat) :
    let jh0 : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
      [("$unit", .ext (.timeUnit u)), ("$this_periodUntil", .ext (.instant start)),
       ("$timeZone", .ext (.timeZone tz)), ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    let hp : TimeCoroHeap := { activeSteps := 0 }
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40 PeriodUntilKt_periodUntil_2_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jh0) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_periodUntil_2_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jh0) =
        some (.ext .unit, endSt)) := by
  exact ⟨⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩⟩

theorem periodUntil_2_1_invokeSuspend_schedule_resume_trap_equiv :
    let uTime : DateTimeUnit := .timeBased ⟨1000⟩
    let uDay : DateTimeUnit := .dateBased (.dayBased 2)
    let uMonth : DateTimeUnit := .dateBased (.monthBased 1)
    let pInit : DateTimePeriodModel := { days := 3, months := 2, nanoseconds := 500 }
    let mkJh (u : DateTimeUnit) (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("L$2", .null), ("$unit", .ext (.timeUnit u)),
         ("$this_periodUntil", .ext (.instant 100)), ("$timeZone", .ext (.timeZone "UTC")),
         ("$clock", .ext (.clock 0)), ("label", .i32 lbl)]] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit)
      activeSteps := 1
      suspendOnDelay := true
      clockNow := fun _ => 200
    }
    -- 1. TimeBased: computes targetPeriod(ns = 500 + 1000), delays (1600 - 200) ns and suspends with label = 1
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh uTime 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some (Model.Duration.ofLongUnit 1400 .nanoseconds).rawValue) ∧
    -- 2. DayBased: computes targetPeriod(days = 3 + 2 = 5) and suspends
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh uDay 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    -- 3. MonthBased: computes targetPeriod(months = 2 + 1 = 3) and suspends
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh uMonth 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    -- 4. Resume at label = 1 updates stateVal via periodUntilWithUnit and exits when !isActive
    (let hpRes : TimeCoroHeap := {
        stateVal := .ext (.period pInit)
        activeSteps := 0
        clockNow := fun _ => 5100
      }
      ∃ endSt,
        Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
          (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh uTime 1)) =
          some (.ext .unit, endSt) ∧
        endSt.heap.stateVal = .ext (.period (periodUntilWithUnitModel 5 uTime))) ∧
    -- 5. Invalid label traps with IllegalStateException
    Jvm.runJvmRes (mkTimeCoroHooks 2 160) 160 PeriodUntilKt_periodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh uTime 2)) = none := by
  exact ⟨⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩,
    rfl⟩

/-! ### 2. `PeriodUntilKt$periodUntil$4$1` (5 methods) -/

theorem periodUntil_4_1_init_create_invoke_equiv (start : Int64) (tu : TimeBasedUnit) (clk : Nat) :
    let jhBlank : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" []] }
    let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
      [("$this_periodUntil", .ext (.instant start)), ("$unit", .ext (.timeUnit (.timeBased tu))),
       ("$clock", .ext (.clock clk)), ("label", .i32 0)]] }
    let hp : TimeCoroHeap := { activeSteps := 0 }
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_periodUntil_4_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .ext (.instant start)), (2, .ext (.timeUnit (.timeBased tu))),
          (3, .ext (.clock clk)), (4, .ext .continuation)] hp jhBlank) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$this_periodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 0 "$unit" = some (.ext (.timeUnit (.timeBased tu))) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk))) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_periodUntil_4_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.heapRef 1, endSt) ∧
      coroGetField? endSt.jvmHeap 1 "L$0" = some (.ext .produceStateScope)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_periodUntil_4_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.ext .unit, endSt)) := by
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩⟩

theorem periodUntil_4_1_invokeSuspend_schedule_resume_trap_equiv :
    let tu : TimeBasedUnit := ⟨1000⟩
    let pInit : DateTimePeriodModel := { nanoseconds := 500 }
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[.instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1"
        [("L$0", .ext .produceStateScope), ("L$1", .null), ("$this_periodUntil", .ext (.instant 100)),
         ("$unit", .ext (.timeUnit (.timeBased tu))), ("$clock", .ext (.clock 0)), ("label", .i32 lbl)]] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .ext (.period pInit)
      activeSteps := 1
      suspendOnDelay := true
      clockNow := fun _ => 200
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .ext (.period pInit)
      activeSteps := 0
      clockNow := fun _ => 5100
    }
    -- 1. Suspends on delay(100 + (500 + 1000) - 200 = 1400ns)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some (Model.Duration.ofLongUnit 1400 .nanoseconds).rawValue) ∧
    -- 2. Resumes at label = 1, updates stateVal via periodUntilWithUnitTimeModel, and returns Unit
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal = .ext (.period (periodUntilWithUnitTimeModel 5 tu))) ∧
    -- 3. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 120) 120 PeriodUntilKt_periodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  exact ⟨⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩,
    rfl⟩

/-! ### 3. `PeriodUntilKt$progressivePeriodUntil$2$1` (5 methods) -/

theorem progressivePeriodUntil_2_1_init_create_invoke_equiv
    (listAddr : Nat) (clk : Nat) (start : Int64) (tz : String) :
    let jhBlank : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" []] }
    let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
      [("$unitProgression", .heapRef listAddr), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)), ("$timeZone", .ext (.timeZone tz)),
       ("label", .i32 0)]] }
    let hp : TimeCoroHeap := { activeSteps := 0 }
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_progressivePeriodUntil_2_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .heapRef listAddr), (2, .ext (.clock clk)),
          (3, .ext (.instant start)), (4, .ext (.timeZone tz)), (5, .ext .continuation)] hp jhBlank) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$unitProgression" = some (.heapRef listAddr) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk)) ∧
      coroGetField? endSt.jvmHeap 0 "$this_progressivePeriodUntil" = some (.ext (.instant start)) ∧
      coroGetField? endSt.jvmHeap 0 "$timeZone" = some (.ext (.timeZone tz))) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_progressivePeriodUntil_2_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.heapRef 1, endSt) ∧
      coroGetField? endSt.jvmHeap 1 "L$0" = some (.ext .produceStateScope)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_progressivePeriodUntil_2_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.ext .unit, endSt)) := by
  exact ⟨⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩⟩

theorem progressivePeriodUntil_2_1_invokeSuspend_minOf_resume_trap_equiv :
    let uBig : DateTimeUnit := .timeBased ⟨10000⟩
    let uSmall : DateTimeUnit := .timeBased ⟨1000⟩
    let pInit : DateTimePeriodModel := { nanoseconds := 2000 }
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1"
            [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
             ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock 0)),
             ("$this_progressivePeriodUntil", .ext (.instant 100)),
             ("$timeZone", .ext (.timeZone "UTC")), ("label", .i32 lbl)],
          .objArray "kotlinx/datetime/DateTimeUnit" #[.ext (.timeUnit uBig), .ext (.timeUnit uSmall)],
          .instance "java/util/ArrayList" [("arr", .heapRef 1)]
        ] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit uSmall)) (.ext (.period pInit))
      activeSteps := 1
      suspendOnDelay := true
      clockNow := fun _ => 500
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit uSmall)) (.ext (.period pInit))
      activeSteps := 0
      clockNow := fun _ => 12100
    }
    -- 1. indexOf(uSmall) = 1, subList(0, 2) = [uBig, uSmall]; minOf picks uSmall (100 + 2000 + 1000 = 3100 < 12100),
    --    delay = 3100 - 500 = 2600 ns, and suspends with label = 1
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some (Model.Duration.ofLongUnit 2600 .nanoseconds).rawValue) ∧
    -- 2. Resumes at label = 1: clock.now() = 12100 -> 12000ns elapsed -> upgrades to (uBig, 1 * uBig)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal = .pair (.ext (.timeUnit uBig)) (.ext (.period (periodUntilWithUnitModel 1 uBig)))) ∧
    -- 3. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_2_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  exact ⟨⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩,
    rfl⟩

/-! ### 4. `PeriodUntilKt$progressivePeriodUntil$4$1` (5 methods) -/

theorem progressivePeriodUntil_4_1_init_create_invoke_equiv
    (listAddr : Nat) (clk : Nat) (start : Int64) :
    let jhBlank : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" []] }
    let jhReady : Jvm.JvmHeap TimeCoroExt := { objects := #[.instance
      "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
      [("$unitProgression", .heapRef listAddr), ("$clock", .ext (.clock clk)),
       ("$this_progressivePeriodUntil", .ext (.instant start)), ("label", .i32 0)]] }
    let hp : TimeCoroHeap := { activeSteps := 0 }
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 40) 40 PeriodUntilKt_progressivePeriodUntil_4_1_init_prog
        (initCoroState [(0, .heapRef 0), (1, .heapRef listAddr), (2, .ext (.clock clk)),
          (3, .ext (.instant start)), (4, .ext .continuation)] hp jhBlank) =
        some (.unit, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "$unitProgression" = some (.heapRef listAddr) ∧
      coroGetField? endSt.jvmHeap 0 "$clock" = some (.ext (.clock clk)) ∧
      coroGetField? endSt.jvmHeap 0 "$this_progressivePeriodUntil" = some (.ext (.instant start))) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 3 40) 40 PeriodUntilKt_progressivePeriodUntil_4_1_create_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.heapRef 1, endSt) ∧
      coroGetField? endSt.jvmHeap 1 "L$0" = some (.ext .produceStateScope)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 4 120) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.ext .unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 5 120) 40 PeriodUntilKt_progressivePeriodUntil_4_1_invoke_1_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .produceStateScope), (2, .ext .continuation)] hp jhReady) =
        some (.ext .unit, endSt)) := by
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩⟩

theorem progressivePeriodUntil_4_1_invokeSuspend_minOf_resume_trap_equiv :
    let tuBig : TimeBasedUnit := ⟨10000⟩
    let tuSmall : TimeBasedUnit := ⟨1000⟩
    let pInit : DateTimePeriodModel := { nanoseconds := 2000 }
    let mkJh (lbl : UInt32) : Jvm.JvmHeap TimeCoroExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1"
            [("L$0", .ext .produceStateScope), ("L$1", .null), ("I$0", .i32 0),
             ("$unitProgression", .heapRef 2), ("$clock", .ext (.clock 0)),
             ("$this_progressivePeriodUntil", .ext (.instant 100)),
             ("label", .i32 lbl)],
          .objArray "kotlinx/datetime/DateTimeUnit$TimeBased"
            #[.ext (.timeUnit (.timeBased tuBig)), .ext (.timeUnit (.timeBased tuSmall))],
          .instance "java/util/ArrayList" [("arr", .heapRef 1)]
        ] }
    let hpSusp : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tuSmall))) (.ext (.period pInit))
      activeSteps := 1
      suspendOnDelay := true
      clockNow := fun _ => 500
    }
    let hpRes : TimeCoroHeap := {
      stateVal := .pair (.ext (.timeUnit (.timeBased tuSmall))) (.ext (.period pInit))
      activeSteps := 0
      clockNow := fun _ => 12100
    }
    -- 1. indexOf(tuSmall) = 1, subList(0, 2) = [tuBig, tuSmall]; minOf picks tuSmall (delay 2600 ns)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      coroGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.lastDelayDur = some (Model.Duration.ofLongUnit 2600 .nanoseconds).rawValue) ∧
    -- 2. Resumes at label = 1 and upgrades to (tuBig, 1 * tuBig)
    (∃ endSt,
      Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
        (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpRes (mkJh 1)) =
        some (.ext .unit, endSt) ∧
      endSt.heap.stateVal =
        .pair (.ext (.timeUnit (.timeBased tuBig))) (.ext (.period (periodUntilWithUnitTimeModel 1 tuBig)))) ∧
    -- 3. Invalid label traps
    Jvm.runJvmRes (mkTimeCoroHooks 2 350) 350 PeriodUntilKt_progressivePeriodUntil_4_1_invokeSuspend_prog
      (initCoroState [(0, .heapRef 0), (1, .ext .unit)] hpSusp (mkJh 2)) = none := by
  exact ⟨⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩,
    ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩,
    rfl⟩

end TimeUtil.KotlinJvmVerification
