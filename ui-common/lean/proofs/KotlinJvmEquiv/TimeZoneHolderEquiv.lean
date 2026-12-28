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

import Jvm.Semantics
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 24000

/-!
# Direct JVM Bytecode Verification of `TimeZoneHolder` & `DesktopTimeZoneHolder` (11 Classes, 32 Methods)

Verifies all 32 lifted desktop JVM bytecode methods across the 11 `*TimeZoneHolder*` classes
in `:ui-common`:
1. `TimeZoneHolder` (interface)
2. `DesktopTimeZoneHolder` + `$update$1` (6 methods):
   - `getTimeZone()` delegates directly to `kotlinx.datetime.TimeZone.Companion.currentSystemDefault()`
   - `update()` allocates `$update$1`, sets `label = 1`, invokes `DelayKt.awaitCancellation`, and returns
     `COROUTINE_SUSPENDED`
   - Normal return / resumption past `awaitCancellation` throws `KotlinNothingValueException`; invalid
     coroutine labels throw `IllegalStateException`
3. `DesktopTimeZoneHolder$MetroFactory`, `$Companion`, `$MetroContribution...`, `$DefaultImpls`,
   and `metro/hints/...AppScopeKt` (15 methods):
   - `<clinit>` installs `Companion`
   - `create()`, `newInstance()`, `invoke()`, and synthetic bridge `invoke()Object` construct fresh
     `DesktopTimeZoneHolder` instances whose `getTimeZone()` returns `TimeZone.currentSystemDefault()`
   - Metro contribution binding methods and AppScope hint throw `IllegalStateException("Never called")`
     (and `$jd` / `DefaultImpls` bridges forward faithfully)
4. `TimeZoneHolderKt` + `$currentTimeZone$1$1` + `$currentTimeZone$1$1$1` (11 methods):
   - `currentTimeZone` applies the default `Lifecycle.State.STARTED` when `($default & 1) != 0`, consumes
     `LocalLifecycleOwner`, remembers/reuses `$currentTimeZone$1$1`, launches `LaunchedEffect`, returns
     `timeZoneHolder.getTimeZone()`, and balances source-information markers and Compose trace events
   - `$currentTimeZone$1$1` invokes `RepeatOnLifecycleKt.repeatOnLifecycle` with `$currentTimeZone$1$1$1`
   - `$currentTimeZone$1$1$1` delegates to `timeZoneHolder.update()`, suspending via `DesktopTimeZoneHolder.update`
     and throwing `KotlinNothingValueException` if resumed normally
-/

/-! ### Self-Contained Semantics, Domain Heap, and Multi-Tier Hooks -/

private abbrev tzClsTimeZoneHolder : String :=
  "com/alexvanyo/composelife/ui/util/TimeZoneHolder"
private abbrev tzClsTimeZoneHolderKt : String :=
  "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt"
private abbrev tzClsCurrentTz11 : String :=
  "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1"
private abbrev tzClsCurrentTz111 : String :=
  "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1"
private abbrev tzClsDesktopHolder : String :=
  "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder"
private abbrev tzClsUpdateCont : String :=
  "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$update$1"
private abbrev tzClsMetroFactory : String :=
  "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory"
private abbrev tzClsMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory$Companion"
private abbrev tzClsMetroContribution : String :=
  "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroContributionToDevzacsweersmetroappScopeocf15"

private inductive TzLifecycleState where
  | destroyed
  | initialized
  | created
  | started
  | resumed
  deriving DecidableEq, Inhabited

private def TzLifecycleState.ordinal : TzLifecycleState → UInt32
  | .destroyed => 0
  | .initialized => 1
  | .created => 2
  | .started => 3
  | .resumed => 4

private inductive TzExt where
  | unitObj
  | coroutineSuspended
  | timeZoneCompanion
  | timeZone (id : Nat)
  | lifecycleState (s : TzLifecycleState)
  | lifecycleOwner (id : Nat)
  | localLifecycleOwner
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | abstractHolder (id : Nat)
  | composer (id : Nat)
  | composerCompanion
  | composerEmpty
  deriving Inhabited

private abbrev TzVal := Jvm.JvmVal TzExt

private structure TzHeap where
  systemDefaultTimeZone : TzVal := .ext (.timeZone 0)
  abstractHolderTimeZone : TzVal := .ext (.timeZone 1)
  abstractUpdateSuspends : Bool := true
  awaitCancellationSuspends : Bool := true
  repeatOnLifecycleSuspends : Bool := false
  repeatOnLifecycleCalls : Nat := 0
  lastRepeatLifecycleOwner : Option TzVal := none
  lastRepeatLifecycleState : Option TzVal := none
  lastRepeatBlock : Option TzVal := none
  launchedEffectCalls : Nat := 0
  lastLaunchedEffectKey : Option TzVal := none
  lastLaunchedEffectBlock : Option TzVal := none
  consumedLifecycleOwner : TzVal := .ext (.lifecycleOwner 0)
  lifecycleOwnerChanged : Bool := false
  lifecycleStateChanged : Bool := false
  timeZoneHolderChanged : Bool := false
  rememberedSlot : TzVal := .ext .composerEmpty
  traceInProgress : Bool := false
  traceStartCount : Nat := 0
  traceEndCount : Nat := 0
  sourceMarkerDepth : Nat := 0
  deriving Inhabited

private abbrev TzState := Jvm.JvmState TzExt TzHeap

private def tzInitState (slots : List (Nat × TzVal))
    (hp : TzHeap := {}) (jh : Jvm.JvmHeap TzExt := {}) : TzState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def tzResState : Option (TzVal × TzState) → TzState
  | some (_, s) => s
  | none => tzInitState []

private def tzBeqExt : TzExt → TzExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .timeZoneCompanion, .timeZoneCompanion => true
  | .timeZone a, .timeZone b => a == b
  | .lifecycleState a, .lifecycleState b => a == b
  | .lifecycleOwner a, .lifecycleOwner b => a == b
  | .localLifecycleOwner, .localLifecycleOwner => true
  | .coroutineScope a, .coroutineScope b => a == b
  | .continuation a, .continuation b => a == b
  | .abstractHolder a, .abstractHolder b => a == b
  | .composer a, .composer b => a == b
  | .composerCompanion, .composerCompanion => true
  | .composerEmpty, .composerEmpty => true
  | _, _ => false

private def tzBeqRefExt : TzExt → TzExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | .lifecycleState a, .lifecycleState b => some (a == b)
  | .lifecycleState _, _ => some false
  | _, .lifecycleState _ => some false
  | _, _ => none

private def tzExtDisjointFromHeap : TzExt → Bool
  | .coroutineSuspended => true
  | .composerEmpty => true
  | .unitObj => true
  | .timeZoneCompanion => true
  | .lifecycleState _ => true
  | .localLifecycleOwner => true
  | .composerCompanion => true
  | _ => false

private def tzIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder",
      "com/alexvanyo/composelife/ui/util/TimeZoneHolder"
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder",
      "com/alexvanyo/composelife/updatable/Updatable"
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$update$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1",
      "kotlin/jvm/functions/Function2"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def tzCheckCast (cls : String) (v : TzVal) : Option TzVal :=
  match cls, v with
  | "androidx/compose/runtime/CompositionLocal", .ext .localLifecycleOwner => some v
  | "androidx/lifecycle/LifecycleOwner", .ext (.lifecycleOwner _) => some v
  | "java/lang/Enum", .ext (.lifecycleState _) => some v
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolder", .ext (.abstractHolder _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def tzCallVoid (hooks : Jvm.JvmHooks TzExt TzHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × TzVal))
    (st : TzState) (rest : List TzVal) :
    Option (Option TzState ⊕ Option TzVal) :=
  let subSt := tzInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def tzCallVal (hooks : Jvm.JvmHooks TzExt TzHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × TzVal))
    (st : TzState) (rest : List TzVal) :
    Option (Option TzState ⊕ Option TzVal) :=
  let subSt := tzInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def tzMkHooks
    (runInvokeSpecial : TzState → String → String → String →
      Option (Option TzState ⊕ Option TzVal) := fun _ _ _ _ => none)
    (runInvokeStatic : TzState → String → String → String →
      Option (Option TzState ⊕ Option TzVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : TzState → String → String → String →
      Option (Option TzState ⊕ Option TzVal) := fun _ _ _ _ => none)
    (runInvokeInterface : TzState → String → String → String →
      Option (Option TzState ⊕ Option TzVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks TzExt TzHeap where
  beqExt := tzBeqExt
  beqRefExt := tzBeqRefExt
  extDisjointFromHeap := tzExtDisjointFromHeap
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := tzIsSubtypeOf
  checkCast := tzCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "kotlinx/datetime/TimeZone", "Companion" => some (.ext .timeZoneCompanion)
    | "androidx/lifecycle/Lifecycle$State", "STARTED" => some (.ext (.lifecycleState .started))
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let initFields : List (String × TzVal) :=
      match cls with
      | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$update$1" =>
        [("label", .i32 0), ("result", .null), ("this$0", .null)]
      | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1" =>
        [("label", .i32 0), ("$lifecycleOwner", .null), ("$lifecycleState", .null),
         ("$timeZoneHolder", .null)]
      | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1" =>
        [("label", .i32 0), ("$timeZoneHolder", .null)]
      | _ => []
    let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "message" msg
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlin/KotlinNothingValueException" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "completion" comp
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match method, desc, st.stack with
        | "<init>", "(ILkotlin/coroutines/Continuation;)V", comp :: arity :: .heapRef addr :: rest =>
          let jh1 := st.jvmHeap.writeField addr "completion" comp
          let jh2 := jh1.writeField addr "arity" arity
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, desc, st.stack with
        | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: v :: rest =>
          if v.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
        match method, desc, st.stack with
        | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
        | _, _, _ => .inr none
      | "kotlin/ResultKt" =>
        match method, desc, st.stack with
        | "throwOnFailure", "(Ljava/lang/Object;)V", v :: rest =>
          match v with
          | .heapRef addr =>
            match st.jvmHeap.get? addr with
            | some (.instance "kotlin/Result$Failure" _) => .inr none
            | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/DelayKt" =>
        match method, desc, st.stack with
        | "awaitCancellation", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", _cont :: rest =>
          let ret : TzVal :=
            if st.heap.awaitCancellationSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | _, _, _ => .inr none
      | "androidx/lifecycle/RepeatOnLifecycleKt" =>
        match method, desc, st.stack with
        | "repeatOnLifecycle",
            "(Landroidx/lifecycle/LifecycleOwner;Landroidx/lifecycle/Lifecycle$State;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: block :: lstate :: owner :: rest =>
          let hp' := { st.heap with
            repeatOnLifecycleCalls := st.heap.repeatOnLifecycleCalls + 1,
            lastRepeatLifecycleOwner := some owner,
            lastRepeatLifecycleState := some lstate,
            lastRepeatBlock := some block }
          let ret : TzVal :=
            if st.heap.repeatOnLifecycleSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/lifecycle/compose/LocalLifecycleOwnerKt" =>
        match method, desc, st.stack with
        | "getLocalLifecycleOwner", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .localLifecycleOwner :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/ComposerKt" =>
        match method, desc, st.stack with
        | "sourceInformationMarkerStart", "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
            _ :: _ :: _ :: rest =>
          let hp' := { st.heap with sourceMarkerDepth := st.heap.sourceMarkerDepth + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "sourceInformationMarkerEnd", "(Landroidx/compose/runtime/Composer;)V", _ :: rest =>
          let hp' := { st.heap with sourceMarkerDepth := st.heap.sourceMarkerDepth - 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "isTraceInProgress", "()Z", rest =>
          let v : UInt32 := if st.heap.traceInProgress then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "traceEventStart", "(IIILjava/lang/String;)V", _ :: _ :: _ :: _ :: rest =>
          let hp' := { st.heap with traceStartCount := st.heap.traceStartCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "traceEventEnd", "()V", rest =>
          let hp' := { st.heap with traceEndCount := st.heap.traceEndCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/EffectsKt" =>
        match method, desc, st.stack with
        | "LaunchedEffect",
            "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
            _changed :: _comp :: block :: key :: rest =>
          let hp' := { st.heap with
            launchedEffectCalls := st.heap.launchedEffectCalls + 1,
            lastLaunchedEffectKey := some key,
            lastLaunchedEffectBlock := some block }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "toString", "()Ljava/lang/String;", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _, _, _ => .inr none
      | "kotlinx/datetime/TimeZone$Companion" =>
        match method, desc, st.stack with
        | "currentSystemDefault", "()Lkotlinx/datetime/TimeZone;", .ext .timeZoneCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.systemDefaultTimeZone :: rest })
        | _, _, _ => .inr none
      | "java/lang/Enum" =>
        match method, desc, st.stack with
        | "ordinal", "()I", .ext (.lifecycleState s) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 s.ordinal :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, desc, st.stack with
        | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/Composer" =>
        match method, desc, st.stack with
        | "consume", "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
            .ext .localLifecycleOwner :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.consumedLifecycleOwner :: rest })
        | "changedInstance", "(Ljava/lang/Object;)Z", _ :: .ext (.composer _) :: rest =>
          let v : UInt32 := if st.heap.lifecycleOwnerChanged then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "changed", "(I)Z", _ :: .ext (.composer _) :: rest =>
          let v : UInt32 := if st.heap.lifecycleStateChanged then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "changed", "(Ljava/lang/Object;)Z", _ :: .ext (.composer _) :: rest =>
          let v : UInt32 := if st.heap.timeZoneHolderChanged then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "rememberedValue", "()Ljava/lang/Object;", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.rememberedSlot :: rest })
        | "updateRememberedValue", "(Ljava/lang/Object;)V", v :: .ext (.composer _) :: rest =>
          let hp' := { st.heap with rememberedSlot := v }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/TimeZoneHolder" =>
        match method, desc, st.stack with
        | "getTimeZone", "()Lkotlinx/datetime/TimeZone;", .ext (.abstractHolder _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.abstractHolderTimeZone :: rest })
        | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: .ext (.abstractHolder _) :: rest =>
          let ret : TzVal :=
            if st.heap.abstractUpdateSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | _, _, _ => .inr none
      | _ => .inr none

/-- Tier 0 hooks: external/runtime calls only. -/
private def tzHooks0 : Jvm.JvmHooks TzExt TzHeap := tzMkHooks

/-- Tier 1 dispatch: leaf constructors and `DesktopTimeZoneHolder.getTimeZone()` via `TimeZoneHolder`. -/
private def tzDispatchTier1Special (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      tzCallVoid tzHooks0 10 DesktopTimeZoneHolder_init_prog [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$update$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: thisRef :: rest =>
      tzCallVoid tzHooks0 15 DesktopTimeZoneHolder_update_1_init_prog
        [(0, thisRef), (1, outer), (2, cont)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      tzCallVoid tzHooks0 10 DesktopTimeZoneHolder_MetroFactory_init_prog [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      tzCallVoid tzHooks0 10 DesktopTimeZoneHolder_MetroFactory_Companion_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Landroidx/lifecycle/LifecycleOwner;Landroidx/lifecycle/Lifecycle$State;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lkotlin/coroutines/Continuation;)V",
        cont :: holder :: lstate :: owner :: thisRef :: rest =>
      tzCallVoid tzHooks0 25 TimeZoneHolderKt_currentTimeZone_1_1_init_prog
        [(0, thisRef), (1, owner), (2, lstate), (3, holder), (4, cont)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lkotlin/coroutines/Continuation;)V",
        cont :: holder :: thisRef :: rest =>
      tzCallVoid tzHooks0 20 TimeZoneHolderKt_currentTimeZone_1_1_1_init_prog
        [(0, thisRef), (1, holder), (2, cont)] st rest
    | _, _, _ => none
  | _ => none

private def tzDispatchTier1Interface (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolder" =>
    match method, desc, st.stack with
    | "getTimeZone", "()Lkotlinx/datetime/TimeZone;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder" _) =>
        tzCallVal tzHooks0 10 DesktopTimeZoneHolder_getTimeZone_prog [(0, .heapRef addr)] st rest
      | _ => none
    | _, _, _ => none
  | _ => none

/-- Tier 1 hooks: leaf constructors and `DesktopTimeZoneHolder.getTimeZone()`. -/
private def tzHooks1 : Jvm.JvmHooks TzExt TzHeap :=
  tzMkHooks (runInvokeSpecial := tzDispatchTier1Special)
            (runInvokeInterface := tzDispatchTier1Interface)

/-- Tier 1b dispatch: synthetic `DefaultConstructorMarker` constructors, `DesktopTimeZoneHolder.update`,
and `TimeZoneHolderKt` coroutine `create` / outer `invokeSuspend`. -/
private def tzDispatchTier1bSpecial (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      tzCallVoid tzHooks1 10 DesktopTimeZoneHolder_MetroFactory_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => tzDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      tzCallVoid tzHooks1 10 DesktopTimeZoneHolder_MetroFactory_Companion_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => tzDispatchTier1Special st cls method desc
  | _ => tzDispatchTier1Special st cls method desc

private def tzDispatchTier1bVirtual (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder" =>
    match method, desc, st.stack with
    | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: thisRef :: rest =>
      tzCallVal tzHooks1 60 DesktopTimeZoneHolder_update_prog [(0, thisRef), (1, cont)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: thisRef :: rest =>
      tzCallVal tzHooks1 30 TimeZoneHolderKt_currentTimeZone_1_1_create_prog
        [(0, thisRef), (1, arg), (2, cont)] st rest
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: thisRef :: rest =>
      tzCallVal tzHooks1 50 TimeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_prog
        [(0, thisRef), (1, res)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: thisRef :: rest =>
      tzCallVal tzHooks1 25 TimeZoneHolderKt_currentTimeZone_1_1_1_create_prog
        [(0, thisRef), (1, arg), (2, cont)] st rest
    | _, _, _ => none
  | _ => none

private def tzDispatchTier1bInterface (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolder" =>
    match method, desc, st.stack with
    | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder" _) =>
        tzCallVal tzHooks1 60 DesktopTimeZoneHolder_update_prog
          [(0, .heapRef addr), (1, cont)] st rest
      | _ => none
    | _, _, _ => tzDispatchTier1Interface st cls method desc
  | _ => tzDispatchTier1Interface st cls method desc

private def tzHooks1b : Jvm.JvmHooks TzExt TzHeap :=
  tzMkHooks (runInvokeSpecial := tzDispatchTier1bSpecial)
            (runInvokeVirtual := tzDispatchTier1bVirtual)
            (runInvokeInterface := tzDispatchTier1bInterface)

/-- Tier 2 dispatch: `MetroFactory$Companion.{create,newInstance}`, outer `$1$1.invoke`, and
inner `$1$1$1.invokeSuspend` (executing concrete `DesktopTimeZoneHolder.update`). -/
private def tzDispatchTier2Virtual (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "()Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory;",
        compRef :: rest =>
      tzCallVal tzHooks1b 20 DesktopTimeZoneHolder_MetroFactory_Companion_create_prog
        [(0, compRef)] st rest
    | "newInstance", "()Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder;",
        compRef :: rest =>
      tzCallVal tzHooks1b 20 DesktopTimeZoneHolder_MetroFactory_Companion_newInstance_prog
        [(0, compRef)] st rest
    | _, _, _ => tzDispatchTier1bVirtual st cls method desc
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: thisRef :: rest =>
      tzCallVal tzHooks1b 25 TimeZoneHolderKt_currentTimeZone_1_1_invoke_prog
        [(0, thisRef), (1, scope), (2, cont)] st rest
    | _, _, _ => tzDispatchTier1bVirtual st cls method desc
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1" =>
    match method, desc, st.stack with
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: thisRef :: rest =>
      tzCallVal tzHooks1b 40 TimeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_prog
        [(0, thisRef), (1, res)] st rest
    | _, _, _ => tzDispatchTier1bVirtual st cls method desc
  | _ => tzDispatchTier1bVirtual st cls method desc

private def tzHooks2 : Jvm.JvmHooks TzExt TzHeap :=
  tzMkHooks (runInvokeSpecial := tzDispatchTier1bSpecial)
            (runInvokeVirtual := tzDispatchTier2Virtual)
            (runInvokeInterface := tzDispatchTier1bInterface)

/-- Tier 3 dispatch: synthetic `MetroFactory.invoke()Object` bridge and inner `$1$1$1.invoke`. -/
private def tzDispatchTier3Virtual (st : TzState) (cls method desc : String) :
    Option (Option TzState ⊕ Option TzVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder;", thisRef :: rest =>
      tzCallVal tzHooks2 25 DesktopTimeZoneHolder_MetroFactory_invoke_prog [(0, thisRef)] st rest
    | _, _, _ => tzDispatchTier2Virtual st cls method desc
  | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt$currentTimeZone$1$1$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: thisRef :: rest =>
      tzCallVal tzHooks2 25 TimeZoneHolderKt_currentTimeZone_1_1_1_invoke_prog
        [(0, thisRef), (1, scope), (2, cont)] st rest
    | _, _, _ => tzDispatchTier2Virtual st cls method desc
  | _ => tzDispatchTier2Virtual st cls method desc

private def tzHooks3 : Jvm.JvmHooks TzExt TzHeap :=
  tzMkHooks (runInvokeSpecial := tzDispatchTier1bSpecial)
            (runInvokeVirtual := tzDispatchTier3Virtual)
            (runInvokeInterface := tzDispatchTier1bInterface)

local instance : Jvm.HasDefaultIsZero tzHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tzHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tzHooks1b := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tzHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tzHooks3 := ⟨rfl⟩

/-- Forwarding bridge hooks for Metro `$jd` / `DefaultImpls` binding bridges. -/
private def tzBridgeHooks0 : Jvm.JvmHooks TzExt TzHeap :=
  { tzHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroContributionToDevzacsweersmetroappScopeocf15" =>
        match method, desc, st.stack with
        | "bindsAsTimeZoneHolder",
            "(Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder;)Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;",
            inst :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
        | _, _, _ => tzHooks0.stepInvokeSpecial st cls method desc
      | _ => tzHooks0.stepInvokeSpecial st cls method desc }

private def tzBridgeHooks : Jvm.JvmHooks TzExt TzHeap :=
  { tzBridgeHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroContributionToDevzacsweersmetroappScopeocf15" =>
        match method, desc, st.stack with
        | "access$bindsAsTimeZoneHolder$jd",
            "(Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroContributionToDevzacsweersmetroappScopeocf15;Lcom/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder;)Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;",
            inst :: recv :: rest =>
          (tzCallVal tzBridgeHooks0 10
            DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsTimeZoneHolder_jd_prog
            [(0, recv), (1, inst)] st rest).getD (.inr none)
        | _, _, _ => tzBridgeHooks0.stepInvokeStatic st cls method desc
      | _ => tzBridgeHooks0.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero tzBridgeHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tzBridgeHooks := ⟨rfl⟩

/-- Throw hook propagating exceptions thrown by `DesktopTimeZoneHolder.update` (e.g., `KotlinNothingValueException`
when `$update$1.invokeSuspend` resumes past `awaitCancellation`). -/
private def tzThrowOnDesktopUpdate : Jvm.JvmThrowHook TzExt TzHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokevirtual
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder"
        "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: recv :: _ =>
      match Jvm.runJvmResWithHandlers tzHooks1 [] (fun _ _ => none) 60
          DesktopTimeZoneHolder_update_prog
          (tzInitState [(0, recv), (1, cont)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-- Throw hooks executing the real lifted `MetroContribution.bindsAsTimeZoneHolder` /
`access$bindsAsTimeZoneHolder$jd` bytecode to propagate `IllegalStateException("Never called")`. -/
private def tzThrowOnBindsAsSpecial : Jvm.JvmThrowHook TzExt TzHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokespecial
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroContributionToDevzacsweersmetroappScopeocf15"
        "bindsAsTimeZoneHolder" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers tzHooks0 [] (fun _ _ => none) 20
          DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsTimeZoneHolder_prog
          (tzInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

private def tzThrowOnBindsAsAccessStatic : Jvm.JvmThrowHook TzExt TzHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokestatic
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroContributionToDevzacsweersmetroappScopeocf15"
        "access$bindsAsTimeZoneHolder$jd" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers tzHooks0 [] tzThrowOnBindsAsSpecial 20
          DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsTimeZoneHolder_jd_prog
          (tzInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-! ### Section 1: `DesktopTimeZoneHolder` & `$update$1` (6 methods) -/

theorem desktopTimeZoneHolder_clinit_equiv (hp : TzHeap) :
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 5 DesktopTimeZoneHolder_clinit_prog
        (tzInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_init_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 10 DesktopTimeZoneHolder_init_prog
        (tzInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

/-- `DesktopTimeZoneHolder.timeZone` delegates directly to `TimeZone.Companion.currentSystemDefault()`,
returning whatever `TimeZone` value the system default produces. -/
theorem desktopTimeZoneHolder_getTimeZone_delegates_currentSystemDefault
    (tz : TzVal) (hp : TzHeap) :
    let hp' : TzHeap := { hp with systemDefaultTimeZone := tz }
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 10 DesktopTimeZoneHolder_getTimeZone_prog
        (tzInitState [(0, .heapRef 0)] hp' jh0) = some (tz, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_update_1_init_equiv (hp : TzHeap) (cid : Nat) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsUpdateCont [], .instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 15 DesktopTimeZoneHolder_update_1_init_prog
        (tzInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation cid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation cid)) := by
  jvm_prove

/-- Initial call to `DesktopTimeZoneHolder.update(cont)` allocates `$update$1` with `this$0 = this`,
`completion = cont`, `label = 1`, calls `DelayKt.awaitCancellation`, and returns `COROUTINE_SUSPENDED`. -/
theorem desktopTimeZoneHolder_update_suspends_on_awaitCancellation (cid : Nat) :
    let hp : TzHeap := { awaitCancellationSuspends := true }
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 60 DesktopTimeZoneHolder_update_prog
        (tzInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation cid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) := by
  jvm_prove

/-- If `awaitCancellation` ever returned normally (not `COROUTINE_SUSPENDED`), `DesktopTimeZoneHolder.update`
throws `KotlinNothingValueException` because its Kotlin return type is `Nothing`. -/
theorem desktopTimeZoneHolder_update_normal_return_throws_nothing_exception (cid : Nat) :
    let hp : TzHeap := { awaitCancellationSuspends := false }
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsDesktopHolder []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks1 [] (fun _ _ => none) 60 DesktopTimeZoneHolder_update_prog
        (tzInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "kotlin/KotlinNothingValueException" []) := by
  refine ⟨2, ?_⟩
  jvm_prove

/-- Invalid coroutine `label = 2` in `DesktopTimeZoneHolder.update` throws `IllegalStateException`. -/
theorem desktopTimeZoneHolder_update_invalid_label_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsUpdateCont [("label", .i32 2147483650), ("result", .null), ("this$0", .heapRef 0)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks1 [] (fun _ _ => none) 60 DesktopTimeZoneHolder_update_prog
        (tzInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨2, ?_⟩
  jvm_prove

/-- Initial invocation of `$update$1.invokeSuspend(Unit)` at `label = 0` stores `result`,
sets high-bit `0x80000000` on `label`, re-enters `DesktopTimeZoneHolder.update`, clears the high
bit back to `label = 0`, invokes `DelayKt.awaitCancellation` (advancing `label` to `1`), and
returns `COROUTINE_SUSPENDED`. -/
theorem desktopTimeZoneHolder_update_1_invokeSuspend_initial_suspends :
    let hp : TzHeap := { awaitCancellationSuspends := true }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsUpdateCont [("label", .i32 0), ("result", .null), ("this$0", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1b 30 DesktopTimeZoneHolder_update_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "result" = some (.ext .unitObj) := by
  jvm_prove

/-- Resuming `$update$1.invokeSuspend(Unit)` stores `result`, sets high-bit `0x80000000` on `label`,
re-enters `DesktopTimeZoneHolder.update`, clears the high bit back to `label = 1`, and throws
`KotlinNothingValueException`. -/
theorem desktopTimeZoneHolder_update_1_invokeSuspend_resumed_normally_throws_nothing_exception
    (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsUpdateCont [("label", .i32 1), ("result", .null), ("this$0", .heapRef 0)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks1 [] tzThrowOnDesktopUpdate 30
        DesktopTimeZoneHolder_update_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "kotlin/KotlinNothingValueException" []) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "result" = some (.ext .unitObj) := by
  refine ⟨2, ?_⟩
  jvm_prove

/-! ### Section 2: `DesktopTimeZoneHolder` Metro DI Factory, Contribution & Hint (15 methods) -/

theorem desktopTimeZoneHolder_metroFactory_companion_init_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 10 DesktopTimeZoneHolder_MetroFactory_Companion_init_prog
        (tzInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_companion_init_1_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 10 DesktopTimeZoneHolder_MetroFactory_Companion_init_1_prog
        (tzInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_init_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsMetroFactory []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 10 DesktopTimeZoneHolder_MetroFactory_init_prog
        (tzInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_init_1_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsMetroFactory []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 10 DesktopTimeZoneHolder_MetroFactory_init_1_prog
        (tzInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_clinit_equiv (hp : TzHeap) :
    ∃ endSt,
      Jvm.runJvmRes tzHooks2 20 DesktopTimeZoneHolder_MetroFactory_clinit_prog
        (tzInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? tzClsMetroFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance tzClsMetroFactoryCompanion []) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_companion_create_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1b 20 DesktopTimeZoneHolder_MetroFactory_Companion_create_prog
        (tzInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance tzClsMetroFactory []) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_companion_newInstance_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1b 20 DesktopTimeZoneHolder_MetroFactory_Companion_newInstance_prog
        (tzInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance tzClsDesktopHolder []) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_create_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsMetroFactoryCompanion []]
        statics := [(tzClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks2 20 DesktopTimeZoneHolder_MetroFactory_create_prog
        (tzInitState [] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance tzClsMetroFactory []) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_newInstance_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsMetroFactoryCompanion []]
        statics := [(tzClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks2 20 DesktopTimeZoneHolder_MetroFactory_newInstance_prog
        (tzInitState [] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance tzClsDesktopHolder []) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_invoke_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsMetroFactoryCompanion [],
          .instance tzClsMetroFactory []
        ]
        statics := [(tzClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks2 25 DesktopTimeZoneHolder_MetroFactory_invoke_prog
        (tzInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance tzClsDesktopHolder []) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroFactory_invoke_1_equiv (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsMetroFactoryCompanion [],
          .instance tzClsMetroFactory []
        ]
        statics := [(tzClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks3 20 DesktopTimeZoneHolder_MetroFactory_invoke_1_prog
        (tzInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance tzClsDesktopHolder []) := by
  jvm_prove

/-- End-to-end Metro DI soundness for `DesktopTimeZoneHolder$MetroFactory`:
`<clinit>` → `create()` → `invoke()` constructs a `DesktopTimeZoneHolder` whose `getTimeZone()`
returns `TimeZone.currentSystemDefault()`. -/
theorem desktopTimeZoneHolder_metroFactory_end_to_end_timeZone (tz : TzVal) (hp : TzHeap) :
    let hp' : TzHeap := { hp with systemDefaultTimeZone := tz }
    ∃ s1 s2 s3 s4,
      Jvm.runJvmRes tzHooks2 20 DesktopTimeZoneHolder_MetroFactory_clinit_prog
        (tzInitState [] hp' {}) = some (.unit, s1) ∧
      Jvm.runJvmRes tzHooks2 20 DesktopTimeZoneHolder_MetroFactory_create_prog
        (tzInitState [] s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      Jvm.runJvmRes tzHooks3 20 DesktopTimeZoneHolder_MetroFactory_invoke_1_prog
        (tzInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.get? 2 = some (.instance tzClsDesktopHolder []) ∧
      Jvm.runJvmRes tzHooks0 10 DesktopTimeZoneHolder_getTimeZone_prog
        (tzInitState [(0, .heapRef 2)] s3.heap s3.jvmHeap) = some (tz, s4) := by
  let hp' : TzHeap := { hp with systemDefaultTimeZone := tz }
  obtain ⟨s1, h1, _, _⟩ := desktopTimeZoneHolder_metroFactory_clinit_equiv hp'
  have hs1 : s1 = tzResState (Jvm.runJvmRes tzHooks2 20
      DesktopTimeZoneHolder_MetroFactory_clinit_prog (tzInitState [] hp' {})) := by
    rw [h1]; rfl
  have h2ex : ∃ s2,
      Jvm.runJvmRes tzHooks2 20 DesktopTimeZoneHolder_MetroFactory_create_prog
        (tzInitState [] s1.heap s1.jvmHeap) = some (.heapRef 1, s2) := by
    rw [hs1]; jvm_prove
  obtain ⟨s2, h2⟩ := h2ex
  have hs2 : s2 = tzResState (Jvm.runJvmRes tzHooks2 20
      DesktopTimeZoneHolder_MetroFactory_create_prog
      (tzInitState [] s1.heap s1.jvmHeap)) := by
    rw [h2]; rfl
  have h3ex : ∃ s3,
      Jvm.runJvmRes tzHooks3 20 DesktopTimeZoneHolder_MetroFactory_invoke_1_prog
        (tzInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.get? 2 = some (.instance tzClsDesktopHolder []) := by
    rw [hs2, hs1]; jvm_prove
  obtain ⟨s3, h3, hinst⟩ := h3ex
  have hs3 : s3 = tzResState (Jvm.runJvmRes tzHooks3 20
      DesktopTimeZoneHolder_MetroFactory_invoke_1_prog
      (tzInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap)) := by
    rw [h3]; rfl
  have h4ex : ∃ s4,
      Jvm.runJvmRes tzHooks0 10 DesktopTimeZoneHolder_getTimeZone_prog
        (tzInitState [(0, .heapRef 2)] s3.heap s3.jvmHeap) = some (tz, s4) := by
    rw [hs3, hs2, hs1]; jvm_prove
  obtain ⟨s4, h4⟩ := h4ex
  exact ⟨s1, s2, s3, s4, h1, h2, h3, hinst, h4⟩

theorem desktopTimeZoneHolder_metroContribution_bindsAs_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsDesktopHolder [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks0 [] (fun _ _ => none) 20
        DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsTimeZoneHolder_prog
        (tzInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopTimeZoneHolder_metroContribution_access_bindsAs_jd_forwards (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsDesktopHolder [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes tzBridgeHooks 10
        DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsTimeZoneHolder_jd_prog
        (tzInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroContribution_access_bindsAs_jd_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsDesktopHolder [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks0 [] tzThrowOnBindsAsSpecial 15
        DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsTimeZoneHolder_jd_prog
        (tzInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopTimeZoneHolder_metroContribution_defaultImpls_bindsAs_forwards (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsDesktopHolder [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes tzBridgeHooks 15
        DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_DefaultImpls_bindsAsTimeZoneHolder_prog
        (tzInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopTimeZoneHolder_metroContribution_defaultImpls_bindsAs_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsDesktopHolder [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks0 [] tzThrowOnBindsAsAccessStatic 20
        DesktopTimeZoneHolder_MetroContributionToDevzacsweersmetroappScopeocf15_DefaultImpls_bindsAsTimeZoneHolder_prog
        (tzInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem metroHint_desktopTimeZoneHolder_appScope_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsDesktopHolder []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks0 [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUiUtilDesktopTimeZoneHolderDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (tzInitState [(0, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨1, ?_⟩
  jvm_prove

/-! ### Section 3: `TimeZoneHolderKt` & `$currentTimeZone$1$1` / `$1$1$1` (11 methods) -/

theorem timeZoneHolderKt_currentTimeZone_1_1_1_init_equiv (hp : TzHeap) (cid : Nat) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsCurrentTz111 [], .instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 15 TimeZoneHolderKt_currentTimeZone_1_1_1_init_prog
        (tzInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation cid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$timeZoneHolder" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation cid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_1_create_equiv (hp : TzHeap) (sid cid : Nat) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz111 [("label", .i32 0), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 25 TimeZoneHolderKt_currentTimeZone_1_1_1_create_prog
        (tzInitState [(0, .heapRef 1), (1, .ext (.coroutineScope sid)),
                      (2, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$timeZoneHolder" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "completion" = some (.ext (.continuation cid)) := by
  jvm_prove

/-- Executing `$currentTimeZone$1$1$1.invokeSuspend` with a concrete `DesktopTimeZoneHolder`
dispatches through `DesktopTimeZoneHolder.update`, sets `label = 1`, and returns `COROUTINE_SUSPENDED`. -/
theorem timeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_desktop_suspends :
    let hp : TzHeap := { awaitCancellationSuspends := true }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz111 [("label", .i32 0), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1b 40 TimeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) := by
  jvm_prove

/-- Resuming `$currentTimeZone$1$1$1.invokeSuspend` at `label = 1` throws `KotlinNothingValueException`
because `TimeZoneHolder.update()` has return type `Nothing`. -/
theorem timeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_resume_throws_nothing_exception
    (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz111 [("label", .i32 1), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks1b [] (fun _ _ => none) 40
        TimeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "kotlin/KotlinNothingValueException" []) := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_invalid_label_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz111 [("label", .i32 2), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks1b [] (fun _ _ => none) 40
        TimeZoneHolderKt_currentTimeZone_1_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_1_invoke_desktop_suspends (sid cid : Nat) :
    let hp : TzHeap := { awaitCancellationSuspends := true }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz111 [("label", .i32 0), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks2 25 TimeZoneHolderKt_currentTimeZone_1_1_1_invoke_prog
        (tzInitState [(0, .heapRef 1), (1, .ext (.coroutineScope sid)),
                      (2, .ext (.continuation cid))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_1_invoke_1_desktop_suspends (sid cid : Nat) :
    let hp : TzHeap := { awaitCancellationSuspends := true }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz111 [("label", .i32 0), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks3 25 TimeZoneHolderKt_currentTimeZone_1_1_1_invoke_1_prog
        (tzInitState [(0, .heapRef 1), (1, .ext (.coroutineScope sid)),
                      (2, .ext (.continuation cid))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_init_equiv
    (hp : TzHeap) (oid cid : Nat) (ls : TzLifecycleState) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[.instance tzClsCurrentTz11 [], .instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks0 25 TimeZoneHolderKt_currentTimeZone_1_1_init_prog
        (tzInitState [(0, .heapRef 0), (1, .ext (.lifecycleOwner oid)),
                      (2, .ext (.lifecycleState ls)), (3, .heapRef 1),
                      (4, .ext (.continuation cid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lifecycleOwner" = some (.ext (.lifecycleOwner oid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lifecycleState" = some (.ext (.lifecycleState ls)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$timeZoneHolder" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation cid)) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_create_equiv
    (hp : TzHeap) (oid sid cid : Nat) (ls : TzLifecycleState) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner oid)),
             ("$lifecycleState", .ext (.lifecycleState ls)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 30 TimeZoneHolderKt_currentTimeZone_1_1_create_prog
        (tzInitState [(0, .heapRef 1), (1, .ext (.coroutineScope sid)),
                      (2, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$lifecycleOwner" = some (.ext (.lifecycleOwner oid)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$lifecycleState" = some (.ext (.lifecycleState ls)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$timeZoneHolder" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "completion" = some (.ext (.continuation cid)) := by
  jvm_prove

/-- `$currentTimeZone$1$1.invokeSuspend` at `label = 0` allocates `$currentTimeZone$1$1$1($timeZoneHolder, null)`,
calls `RepeatOnLifecycleKt.repeatOnLifecycle(lifecycleOwner, lifecycleState, block, this)`, and returns
`Unit.INSTANCE` when `repeatOnLifecycle` completes immediately. -/
theorem timeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_completes
    (oid : Nat) (ls : TzLifecycleState) :
    let hp : TzHeap := { repeatOnLifecycleSuspends := false }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner oid)),
             ("$lifecycleState", .ext (.lifecycleState ls)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 50 TimeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = 1 ∧
      endSt.heap.lastRepeatLifecycleOwner = some (.ext (.lifecycleOwner oid)) ∧
      endSt.heap.lastRepeatLifecycleState = some (.ext (.lifecycleState ls)) ∧
      endSt.heap.lastRepeatBlock = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$timeZoneHolder" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_suspends
    (oid : Nat) (ls : TzLifecycleState) :
    let hp : TzHeap := { repeatOnLifecycleSuspends := true }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner oid)),
             ("$lifecycleState", .ext (.lifecycleState ls)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 50 TimeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = 1 ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_resumes (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 1), ("$lifecycleOwner", .ext (.lifecycleOwner 0)),
             ("$lifecycleState", .ext (.lifecycleState .started)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 50 TimeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.ext .unitObj, endSt) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_invalid_label_throws (hp : TzHeap) :
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 2), ("$lifecycleOwner", .ext (.lifecycleOwner 0)),
             ("$lifecycleState", .ext (.lifecycleState .started)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers tzHooks1 [] (fun _ _ => none) 50
        TimeZoneHolderKt_currentTimeZone_1_1_invokeSuspend_prog
        (tzInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_invoke_equiv
    (oid sid cid : Nat) (ls : TzLifecycleState) :
    let hp : TzHeap := { repeatOnLifecycleSuspends := false }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner oid)),
             ("$lifecycleState", .ext (.lifecycleState ls)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1b 25 TimeZoneHolderKt_currentTimeZone_1_1_invoke_prog
        (tzInitState [(0, .heapRef 1), (1, .ext (.coroutineScope sid)),
                      (2, .ext (.continuation cid))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = 1 ∧
      endSt.heap.lastRepeatLifecycleOwner = some (.ext (.lifecycleOwner oid)) ∧
      endSt.heap.lastRepeatLifecycleState = some (.ext (.lifecycleState ls)) := by
  jvm_prove

theorem timeZoneHolderKt_currentTimeZone_1_1_invoke_1_equiv
    (oid sid cid : Nat) (ls : TzLifecycleState) :
    let hp : TzHeap := { repeatOnLifecycleSuspends := false }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner oid)),
             ("$lifecycleState", .ext (.lifecycleState ls)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks2 25 TimeZoneHolderKt_currentTimeZone_1_1_invoke_1_prog
        (tzInitState [(0, .heapRef 1), (1, .ext (.coroutineScope sid)),
                      (2, .ext (.continuation cid))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.repeatOnLifecycleCalls = 1 := by
  jvm_prove

/-- Cold composition of `TimeZoneHolderKt.currentTimeZone` with default `lifecycleState` (`$default = 1`)
and a concrete `DesktopTimeZoneHolder`: defaults `lifecycleState` to `Lifecycle.State.STARTED`, consumes
`LocalLifecycleOwner`, allocates & remembers `$currentTimeZone$1$1`, launches `LaunchedEffect`, returns
`TimeZone.currentSystemDefault()`, and leaves source-information markers balanced. -/
theorem timeZoneHolderKt_currentTimeZone_desktop_cold_default_started
    (tz : TzVal) (oid : Nat) :
    let hp : TzHeap :=
      { systemDefaultTimeZone := tz,
        consumedLifecycleOwner := .ext (.lifecycleOwner oid),
        rememberedSlot := .ext .composerEmpty,
        traceInProgress := false }
    let jh0 : Jvm.JvmHeap TzExt := { objects := #[.instance tzClsDesktopHolder []] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 200 TimeZoneHolderKt_currentTimeZone_prog
        (tzInitState [(0, .heapRef 0), (1, .null), (2, .ext (.composer 0)),
                      (3, .i32 0), (4, .i32 1)] hp jh0) =
        some (tz, endSt) ∧
      endSt.heap.launchedEffectCalls = 1 ∧
      endSt.heap.lastLaunchedEffectKey = some (.ext (.lifecycleOwner oid)) ∧
      endSt.heap.lastLaunchedEffectBlock = some (.heapRef 1) ∧
      endSt.heap.rememberedSlot = .heapRef 1 ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$lifecycleOwner" = some (.ext (.lifecycleOwner oid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$lifecycleState" = some (.ext (.lifecycleState .started)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$timeZoneHolder" = some (.heapRef 0) ∧
      endSt.heap.sourceMarkerDepth = 0 ∧
      endSt.heap.traceStartCount = 0 ∧
      endSt.heap.traceEndCount = 0 := by
  jvm_prove

/-- Warm recomposition of `TimeZoneHolderKt.currentTimeZone` when inputs are unchanged reuses the
remembered `$currentTimeZone$1$1` block without allocating a new coroutine lambda, still returning
the current `TimeZone.currentSystemDefault()`. -/
theorem timeZoneHolderKt_currentTimeZone_desktop_warm_reuses_remembered_effect
    (tz : TzVal) (oid : Nat) (ls : TzLifecycleState) :
    let hp : TzHeap :=
      { systemDefaultTimeZone := tz,
        consumedLifecycleOwner := .ext (.lifecycleOwner oid),
        lifecycleOwnerChanged := false,
        lifecycleStateChanged := false,
        timeZoneHolderChanged := false,
        rememberedSlot := .heapRef 1,
        traceInProgress := false }
    let jh0 : Jvm.JvmHeap TzExt :=
      { objects := #[
          .instance tzClsDesktopHolder [],
          .instance tzClsCurrentTz11
            [("label", .i32 0), ("$lifecycleOwner", .ext (.lifecycleOwner oid)),
             ("$lifecycleState", .ext (.lifecycleState ls)), ("$timeZoneHolder", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 200 TimeZoneHolderKt_currentTimeZone_prog
        (tzInitState [(0, .heapRef 0), (1, .ext (.lifecycleState ls)), (2, .ext (.composer 0)),
                      (3, .i32 0), (4, .i32 0)] hp jh0) =
        some (tz, endSt) ∧
      endSt.heap.launchedEffectCalls = 1 ∧
      endSt.heap.lastLaunchedEffectBlock = some (.heapRef 1) ∧
      endSt.jvmHeap.objects.size = 2 ∧
      endSt.heap.sourceMarkerDepth = 0 := by
  cases ls <;> jvm_prove

/-- Explicit `lifecycleState` with Compose tracing enabled (`isTraceInProgress = true`) preserves
the explicit `Lifecycle.State` in `$currentTimeZone$1$1`, balances `traceEventStart`/`traceEventEnd`,
and returns `timeZoneHolder.timeZone`. -/
theorem timeZoneHolderKt_currentTimeZone_explicit_lifecycleState_tracing_balanced
    (tz : TzVal) (oid hid : Nat) (ls : TzLifecycleState) :
    let hp : TzHeap :=
      { abstractHolderTimeZone := tz,
        consumedLifecycleOwner := .ext (.lifecycleOwner oid),
        rememberedSlot := .ext .composerEmpty,
        traceInProgress := true }
    ∃ endSt,
      Jvm.runJvmRes tzHooks1 200 TimeZoneHolderKt_currentTimeZone_prog
        (tzInitState [(0, .ext (.abstractHolder hid)), (1, .ext (.lifecycleState ls)),
                      (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] hp {}) =
        some (tz, endSt) ∧
      endSt.heap.launchedEffectCalls = 1 ∧
      endSt.heap.lastLaunchedEffectKey = some (.ext (.lifecycleOwner oid)) ∧
      endSt.heap.lastLaunchedEffectBlock = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lifecycleState" = some (.ext (.lifecycleState ls)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$timeZoneHolder" = some (.ext (.abstractHolder hid)) ∧
      endSt.heap.traceStartCount = 1 ∧
      endSt.heap.traceEndCount = 1 ∧
      endSt.heap.sourceMarkerDepth = 0 := by
  cases ls <;> jvm_prove

end UiCommon.KotlinJvmVerification
