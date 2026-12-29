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
# Direct JVM Bytecode Verification of `rememberAnimatedContentState` Inner Classes (10 Classes, 46 Methods)

Verifies all 46 lifted desktop JVM bytecode methods across the 10 inner classes of
`AnimatedContentKt.rememberAnimatedContentState`:
1. `rememberAnimatedContentState$lambda$5$0$$inlined$onDispose$1` (2 methods): `init`, `dispose`.
2. `rememberAnimatedContentState$6$1` (6 methods): `AnimatedContentState` implementation forwarding all
   5 properties (`contentKey`, `targetState`, `seekableTransition`, `currentTargetsInTransition`,
   `targetKeysWithTransitions`).
3. `rememberAnimatedContentState$3$1` (6 methods): `LaunchedEffect` coroutine wiring
   `snapshotFlow -> distinctUntilChanged -> buffer(CONFLATED) -> onEach($3$1$2) -> collect`.
4. `rememberAnimatedContentState$3$1$2` (13 methods): predictive-back `SeekableTransitionState` driver:
   - `TargetState.InProgress(cur, prov, p)`: snaps to `cur` first if transition is out-of-sync, then seeks
     to `(p, prov)` (converging transition state cleanly).
   - `TargetState.Single(s)`: uses `animateTo(s, snap())` when already at `s`, or `animateTo$default(s)` to
     animate and converge to `s` when transitioning from another state (e.g. `InProgress(A, B, p) -> Single(B)`).
   - All 8 `Logger.d` formatting lambdas (`invokeSuspend$lambda$0..7`).
5. `rememberAnimatedContentState$5$1$1` + `$5$1$1$3` + `$inlined$filter$1{,$1,$2,$2$1}` (19 methods):
   exiting-target cleanup coroutine:
   - `invokeSuspend$lambda$0` returns `true` iff `transition.currentState == transition.targetState`.
   - `$inlined$filter$1$2.emit` drops `false` (preserving animating targets) and emits `true` downstream
     (allowing `$5$1$1$3` to remove the settled target from `previousTargetsInTransition`).
-/

/-! ### Self-Contained Semantics, Domain Heap, and Hooks -/

private abbrev acsClsOnDispose : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$lambda$5$0$$inlined$onDispose$1"
private abbrev acsClsStateImpl : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1"
private abbrev acsCls31 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1"
private abbrev acsCls312 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2"
private abbrev acsCls511 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1"
private abbrev acsCls5113 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3"
private abbrev acsClsFilter1 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1"
private abbrev acsClsFilter11 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$1"
private abbrev acsClsFilter12 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2"
private abbrev acsClsFilter121 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2$1"
private abbrev acsClsSingle : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$Single"
private abbrev acsClsInProgress : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$InProgress"

private inductive AcsExt where
  | unitObj
  | coroutineSuspended
  | loggerCompanion
  | snapSpec
  | stateObj (id : Nat)
  | transition (id : Nat)
  | seekableState (id : Nat)
  | snapshotStateMap (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | flowObj (tag : String)
  | flowCollector (id : Nat)
  | fn0 (bsm : String)
  | fn1 (id : Nat)
  | mapObj (id : Nat)
  deriving Inhabited

private abbrev AcsVal := Jvm.JvmVal AcsExt

private inductive SeekOp where
  | snapTo (target : String)
  | seekTo (progressBits : UInt32) (target : String)
  | animateToSnap (target : String)
  | animateToDefault (target : String)
  deriving DecidableEq, Inhabited

private structure AcsHeap where
  transitionCurrent : AcsVal := .str "A"
  transitionTarget : AcsVal := .str "A"
  snapToSuspends : Bool := false
  seekToSuspends : Bool := false
  animateToSuspends : Bool := false
  flowCollectSuspends : Bool := false
  upstreamCollectSuspends : Bool := false
  downstreamEmitSuspends : Bool := false
  seekOps : List SeekOp := []
  logCount : Nat := 0
  flowOps : List String := []
  removedKeys : List AcsVal := []
  emittedVals : List AcsVal := []
  stateContentKey : AcsVal := .ext (.fn1 1)
  stateTargetState : AcsVal := .null
  stateCurrentTargets : AcsVal := .ext (.mapObj 1)
  stateTargetKeysWithTrans : AcsVal := .ext (.mapObj 2)
  stateTargetKeyState : AcsVal := .null
  deriving Inhabited

private abbrev AcsState := Jvm.JvmState AcsExt AcsHeap

private def acsInitState (slots : List (Nat × AcsVal))
    (hp : AcsHeap := {}) (jh : Jvm.JvmHeap AcsExt := {}) : AcsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def acsBeqExt : AcsExt → AcsExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .loggerCompanion, .loggerCompanion => true
  | .snapSpec, .snapSpec => true
  | .stateObj a, .stateObj b => a == b
  | .transition a, .transition b => a == b
  | .seekableState a, .seekableState b => a == b
  | .snapshotStateMap a, .snapshotStateMap b => a == b
  | .coroutineScope a, .coroutineScope b => a == b
  | .continuation a, .continuation b => a == b
  | .flowObj a, .flowObj b => a == b
  | .flowCollector a, .flowCollector b => a == b
  | .fn0 a, .fn0 b => a == b
  | .fn1 a, .fn1 b => a == b
  | .mapObj a, .mapObj b => a == b
  | _, _ => false

private def acsBeqRefExt : AcsExt → AcsExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def acsExtDisjointFromHeap : AcsExt → Bool
  | .coroutineSuspended => true
  | .unitObj => true
  | .loggerCompanion => true
  | .snapSpec => true
  | _ => false

private def acsFormatConcatArg (_jh : Jvm.JvmHeap AcsExt) (_hp : AcsHeap) : AcsVal → Option String
  | .f32 f => some ("Float(" ++ Nat.repr f.toBits.toNat ++ ")")
  | _ => none

private def acsIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1",
      "kotlinx/coroutines/flow/Flow"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2",
      "kotlinx/coroutines/flow/FlowCollector"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/TargetState$Single",
      "com/alexvanyo/composelife/ui/util/TargetState"
  | "com/alexvanyo/composelife/ui/util/TargetState$InProgress",
      "com/alexvanyo/composelife/ui/util/TargetState"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def acsCheckCast (cls : String) (v : AcsVal) : Option AcsVal :=
  match cls, v with
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlinx/coroutines/flow/FlowCollector", .ext (.flowCollector _) => some v
  | "androidx/compose/animation/core/FiniteAnimationSpec", .ext .snapSpec => some v
  | "java/lang/Boolean", .boxedBool _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def acsCallVoid (hooks : Jvm.JvmHooks AcsExt AcsHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AcsVal))
    (st : AcsState) (rest : List AcsVal) :
    Option (Option AcsState ⊕ Option AcsVal) :=
  let subSt := acsInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def acsCallVal (hooks : Jvm.JvmHooks AcsExt AcsHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AcsVal))
    (st : AcsState) (rest : List AcsVal) :
    Option (Option AcsState ⊕ Option AcsVal) :=
  let subSt := acsInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def acsStrOf : AcsVal → String
  | .str s => s
  | _ => "?"

private def acsMkHooks
    (runInvokeSpecial : AcsState → String → String → String →
      Option (Option AcsState ⊕ Option AcsVal) := fun _ _ _ _ => none)
    (runInvokeStatic : AcsState → String → String → String →
      Option (Option AcsState ⊕ Option AcsVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : AcsState → String → String → String →
      Option (Option AcsState ⊕ Option AcsVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks AcsExt AcsHeap where
  beqExt := acsBeqExt
  beqRefExt := acsBeqRefExt
  extDisjointFromHeap := acsExtDisjointFromHeap
  formatConcatArgExt := acsFormatConcatArg
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := acsIsSubtypeOf
  checkCast := acsCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/logging/Logger", "Companion" => some (.ext .loggerCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let initFields : List (String × AcsVal) :=
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1" =>
        [("$currentContentKey$delegate", .null), ("$currentTargetState$delegate", .null),
         ("$seekableTransition", .null), ("$currentCurrentTargetsInTransition$delegate", .null),
         ("$currentTargetKeysWithTransitions$delegate", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1" =>
        [("label", .i32 0), ("$currentTargetKeyState$delegate", .null),
         ("$seekableTransition", .null), ("$seekableTransitionState", .null), ("$label", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2" =>
        [("label", .i32 0), ("L$0", .null), ("$seekableTransition", .null),
         ("$seekableTransitionState", .null), ("$label", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1" =>
        [("label", .i32 0), ("$transition", .null), ("$previousTargetsInTransition", .null),
         ("$targetKey", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3" =>
        [("label", .i32 0), ("$previousTargetsInTransition", .null), ("$targetKey", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1" =>
        [("$this_unsafeTransform$inlined", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$1" =>
        [("label", .i32 0), ("result", .null), ("this$0", .null), ("L$0", .null), ("L$1", .null), ("L$2", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2" =>
        [("$this_unsafeFlow", .null)]
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2$1" =>
        [("label", .i32 0), ("result", .null), ("this$0", .null),
         ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null)]
      | _ => []
    let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, desc with
    | "LambdaMetafactory", "(Ljava/lang/String;Lcom/alexvanyo/composelife/ui/util/TargetState;)Lkotlin/jvm/functions/Function0;" =>
      match st.stack with
      | _ts :: _lbl :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: rest })
      | _ => .inr none
    | "LambdaMetafactory", "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;"
    | "LambdaMetafactory", "(Landroidx/compose/animation/core/Transition;)Lkotlin/jvm/functions/Function0;" =>
      match st.stack with
      | _arg :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: rest })
      | _ => .inr none
    | _, _ => .inr none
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
        | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
          let eq : UInt32 := match a, b with
            | .str s1, .str s2 => if s1 == s2 then 1 else 0
            | .i32 x, .i32 y => if x == y then 1 else 0
            | .null, .null => 1
            | .ext x, .ext y => if acsBeqExt x y then 1 else 0
            | _, _ => 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 eq :: rest })
        | _, _, _ => .inr none
      | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
        match method, desc, st.stack with
        | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
        | _, _, _ => .inr none
      | "kotlin/ResultKt" =>
        match method, desc, st.stack with
        | "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SpillingKt" =>
        match method, desc, st.stack with
        | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | _, _, _ => .inr none
      | "java/lang/Boolean" =>
        match method, desc, st.stack with
        | "valueOf", "(Z)Ljava/lang/Boolean;", v :: rest =>
          match v.asI32? with
          | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (x != 0) :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/logging/LoggerKt" =>
        match method, desc, st.stack with
        | "d$default",
            "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            _marker :: _mask :: _msgFn :: _thr :: _tag :: _comp :: rest =>
          let hp' := { st.heap with logCount := st.heap.logCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/AnimationSpecKt" =>
        match method, desc, st.stack with
        | "snap$default", "(IILjava/lang/Object;)Landroidx/compose/animation/core/SnapSpec;",
            _marker :: _mask :: _delay :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .snapSpec :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/SeekableTransitionState" =>
        match method, desc, st.stack with
        | "animateTo$default",
            "(Landroidx/compose/animation/core/SeekableTransitionState;Ljava/lang/Object;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
            _marker :: _mask :: _cont :: _spec :: target :: _sts :: rest =>
          let tStr := acsStrOf target
          let hp' := { st.heap with
            seekOps := st.heap.seekOps ++ [.animateToDefault tStr],
            transitionCurrent := target, transitionTarget := target }
          let ret : AcsVal := if st.heap.animateToSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, desc, st.stack with
        | "snapshotFlow", "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;",
            .ext (.fn0 _bsm) :: rest =>
          let hp' := { st.heap with flowOps := st.heap.flowOps ++ ["snapshotFlow"] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "snapshot") :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/flow/FlowKt" =>
        match method, desc, st.stack with
        | "distinctUntilChanged", "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;",
            _fl :: rest =>
          let hp' := { st.heap with flowOps := st.heap.flowOps ++ ["distinctUntilChanged"] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "distinct") :: rest, heap := hp' })
        | "buffer$default",
            "(Lkotlinx/coroutines/flow/Flow;ILkotlinx/coroutines/channels/BufferOverflow;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;",
            _marker :: _mask :: _ov :: .i32 cap :: _fl :: rest =>
          let op := if cap == 4294967295 then "buffer(CONFLATED)" else "buffer(other)"
          let hp' := { st.heap with flowOps := st.heap.flowOps ++ [op] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "buffered") :: rest, heap := hp' })
        | "onEach",
            "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;",
            _action :: _fl :: rest =>
          let hp' := { st.heap with flowOps := st.heap.flowOps ++ ["onEach"] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "onEach") :: rest, heap := hp' })
        | "collect",
            "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: _fl :: rest =>
          let hp' := { st.heap with flowOps := st.heap.flowOps ++ ["collect"] }
          let ret : AcsVal := if st.heap.flowCollectSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
        match method, desc, st.stack with
        | "access$rememberAnimatedContentState$lambda$10", "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function1;",
            _s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.stateContentKey :: rest })
        | "access$rememberAnimatedContentState$lambda$1", "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            _s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.stateTargetState :: rest })
        | "access$rememberAnimatedContentState$lambda$2", "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            _s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.stateTargetKeyState :: rest })
        | "access$rememberAnimatedContentState$lambda$12", "(Landroidx/compose/runtime/State;)Ljava/util/Map;",
            _s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.stateCurrentTargets :: rest })
        | "access$rememberAnimatedContentState$lambda$11", "(Landroidx/compose/runtime/State;)Ljava/util/Map;",
            _s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.stateTargetKeysWithTrans :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Boolean" =>
        match method, desc, st.stack with
        | "booleanValue", "()Z", .boxedBool b :: rest =>
          let v : UInt32 := if b then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/Transition" =>
        match method, desc, st.stack with
        | "getCurrentState", "()Ljava/lang/Object;", _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.transitionCurrent :: rest })
        | "getTargetState", "()Ljava/lang/Object;", _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.transitionTarget :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/SeekableTransitionState" =>
        match method, desc, st.stack with
        | "snapTo", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: target :: _sts :: rest =>
          let tStr := acsStrOf target
          let hp' := { st.heap with
            seekOps := st.heap.seekOps ++ [.snapTo tStr],
            transitionCurrent := target, transitionTarget := target }
          let ret : AcsVal := if st.heap.snapToSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | "seekTo", "(FLjava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: target :: .f32 prog :: _sts :: rest =>
          let tStr := acsStrOf target
          let hp' := { st.heap with
            seekOps := st.heap.seekOps ++ [.seekTo prog.toBits tStr],
            transitionTarget := target }
          let ret : AcsVal := if st.heap.seekToSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | "animateTo",
            "(Ljava/lang/Object;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: .ext .snapSpec :: target :: _sts :: rest =>
          let tStr := acsStrOf target
          let hp' := { st.heap with
            seekOps := st.heap.seekOps ++ [.animateToSnap tStr],
            transitionCurrent := target, transitionTarget := target }
          let ret : AcsVal := if st.heap.animateToSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/snapshots/SnapshotStateMap" =>
        match method, desc, st.stack with
        | "remove", "(Ljava/lang/Object;)Ljava/lang/Object;", k :: _m :: rest =>
          let hp' := { st.heap with removedKeys := st.heap.removedKeys ++ [k] }
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "kotlinx/coroutines/flow/Flow" =>
      match method, desc, st.stack with
      | "collect", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _collector :: _fl :: rest =>
        let ret : AcsVal := if st.heap.upstreamCollectSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/flow/FlowCollector" =>
      match method, desc, st.stack with
      | "emit", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: v :: _col :: rest =>
        let hp' := { st.heap with emittedVals := st.heap.emittedVals ++ [v] }
        let ret : AcsVal := if st.heap.downstreamEmitSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _ => .inr none
    | _ => .inr none

private def acsHooks0 : Jvm.JvmHooks AcsExt AcsHeap := acsMkHooks

/-- Level 1 hooks: dispatch `TargetState$Single`/`InProgress` getters and inner `<init>` constructors. -/
private def acsHooks1 : Jvm.JvmHooks AcsExt AcsHeap :=
  acsMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/runtime/State;Landroidx/compose/animation/core/Transition;Landroidx/compose/animation/core/SeekableTransitionState;Ljava/lang/String;Lkotlin/coroutines/Continuation;)V",
            comp :: lbl :: sts :: tr :: del :: recv :: rest =>
          acsCallVoid acsHooks0 30 AnimatedContentKt_rememberAnimatedContentState_3_1_init_prog
            [(0, recv), (1, del), (2, tr), (3, sts), (4, lbl), (5, comp)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/animation/core/Transition;Landroidx/compose/animation/core/SeekableTransitionState;Ljava/lang/String;Lkotlin/coroutines/Continuation;)V",
            comp :: lbl :: sts :: tr :: recv :: rest =>
          acsCallVoid acsHooks0 30 AnimatedContentKt_rememberAnimatedContentState_3_1_2_init_prog
            [(0, recv), (1, tr), (2, sts), (3, lbl), (4, comp)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/animation/core/Transition;Landroidx/compose/runtime/snapshots/SnapshotStateMap;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)V",
            comp :: tk :: prev :: tr :: recv :: rest =>
          acsCallVoid acsHooks0 30 AnimatedContentKt_rememberAnimatedContentState_5_1_1_init_prog
            [(0, recv), (1, tr), (2, prev), (3, tk), (4, comp)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/runtime/snapshots/SnapshotStateMap;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)V",
            comp :: tk :: prev :: recv :: rest =>
          acsCallVoid acsHooks0 30 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_init_prog
            [(0, recv), (1, prev), (2, tk), (3, comp)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlinx/coroutines/flow/Flow;)V", fl :: recv :: rest =>
          acsCallVoid acsHooks0 15
            AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_init_prog
            [(0, recv), (1, fl)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1;Lkotlin/coroutines/Continuation;)V",
            comp :: outer :: recv :: rest =>
          acsCallVoid acsHooks0 15
            AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_1_init_prog
            [(0, recv), (1, outer), (2, comp)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlinx/coroutines/flow/FlowCollector;)V", col :: recv :: rest =>
          acsCallVoid acsHooks0 15
            AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_init_prog
            [(0, recv), (1, col)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2;Lkotlin/coroutines/Continuation;)V",
            comp :: outer :: recv :: rest =>
          acsCallVoid acsHooks0 15
            AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_1_init_prog
            [(0, recv), (1, outer), (2, comp)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", recv :: rest =>
          acsCallVal acsHooks0 15 TargetState_Single_getCurrent_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/TargetState$InProgress" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", recv :: rest =>
          acsCallVal acsHooks0 15 TargetState_InProgress_getCurrent_prog [(0, recv)] st rest
        | "getProvisional", "()Ljava/lang/Object;", recv :: rest =>
          acsCallVal acsHooks0 15 TargetState_InProgress_getProvisional_prog [(0, recv)] st rest
        | "getProgress", "()F", recv :: rest =>
          acsCallVal acsHooks0 15 TargetState_InProgress_getProgress_prog [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level 2 hooks: dispatch `create`, `invokeSuspend`, `collect`, and `emit` for coroutine wrappers. -/
private def acsHooks2 : Jvm.JvmHooks AcsExt AcsHeap :=
  { acsHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            comp :: arg :: recv :: rest =>
          match acsCallVal acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_3_1_create_prog
              [(0, recv), (1, arg), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: recv :: rest =>
          match acsCallVal acsHooks1 80 AnimatedContentKt_rememberAnimatedContentState_3_1_invokeSuspend_prog
              [(0, recv), (1, res)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            comp :: arg :: recv :: rest =>
          match acsCallVal acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_create_prog
              [(0, recv), (1, arg), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: recv :: rest =>
          match acsCallVal acsHooks1 300 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_prog
              [(0, recv), (1, res)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            comp :: arg :: recv :: rest =>
          match acsCallVal acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_create_prog
              [(0, recv), (1, arg), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: recv :: rest =>
          match acsCallVal acsHooks1 100 AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend_prog
              [(0, recv), (1, res)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            comp :: arg :: recv :: rest =>
          match acsCallVal acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_create_prog
              [(0, recv), (1, arg), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: recv :: rest =>
          match acsCallVal acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_invokeSuspend_prog
              [(0, recv), (1, res)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1" =>
        match method, desc, st.stack with
        | "collect", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            comp :: col :: recv :: rest =>
          match acsCallVal acsHooks1 150
              AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_collect_prog
              [(0, recv), (1, col), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$invokeSuspend$$inlined$filter$1$2" =>
        match method, desc, st.stack with
        | "emit", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            comp :: v :: recv :: rest =>
          match acsCallVal acsHooks1 150
              AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_emit_prog
              [(0, recv), (1, v), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks1.stepInvokeVirtual st cls method desc
      | _ => acsHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatch typed `invoke` from synthetic bridge `invoke_1`. -/
private def acsHooks3 : Jvm.JvmHooks AcsExt AcsHeap :=
  { acsHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1" =>
        match method, desc, st.stack with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            comp :: scope :: recv :: rest =>
          match acsCallVal acsHooks2 30 AnimatedContentKt_rememberAnimatedContentState_3_1_invoke_prog
              [(0, recv), (1, scope), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1$2" =>
        match method, desc, st.stack with
        | "invoke", "(Lcom/alexvanyo/composelife/ui/util/TargetState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            comp :: ts :: recv :: rest =>
          match acsCallVal acsHooks2 30 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invoke_prog
              [(0, recv), (1, ts), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1" =>
        match method, desc, st.stack with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            comp :: scope :: recv :: rest =>
          match acsCallVal acsHooks2 30 AnimatedContentKt_rememberAnimatedContentState_5_1_1_invoke_prog
              [(0, recv), (1, scope), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1$3" =>
        match method, desc, st.stack with
        | "invoke", "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            comp :: b :: recv :: rest =>
          match acsCallVal acsHooks2 30 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_invoke_prog
              [(0, recv), (1, b), (2, comp)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => acsHooks2.stepInvokeVirtual st cls method desc
      | _ => acsHooks2.stepInvokeVirtual st cls method desc }

/-! ### 1. `onDispose$1` & `$6$1` (`AnimatedContentState` Impl) (8 methods) -/

theorem rememberAnimatedContentState_onDispose_and_stateImpl_equiv (tid : Nat) (hp : AcsHeap) :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsOnDispose [],
          .instance acsClsStateImpl
            [("$currentContentKey$delegate", .null), ("$currentTargetState$delegate", .null),
             ("$seekableTransition", .null), ("$currentCurrentTargetsInTransition$delegate", .null),
             ("$currentTargetKeysWithTransitions$delegate", .null)]
        ] }
    (Jvm.runJvm acsHooks0 10
      AnimatedContentKt_rememberAnimatedContentState_lambda_5_0__inlined_onDispose_1_init_prog
      (acsInitState [(0, .heapRef 0)] hp jh0) = some .unit) ∧
    (Jvm.runJvm acsHooks0 10
      AnimatedContentKt_rememberAnimatedContentState_lambda_5_0__inlined_onDispose_1_dispose_prog
      (acsInitState [(0, .heapRef 0)] hp jh0) = some .unit) ∧
    (∃ st1,
      Jvm.runJvmRes acsHooks0 25 AnimatedContentKt_rememberAnimatedContentState_6_1_init_prog
        (acsInitState
          [(0, .heapRef 1), (1, .ext (.stateObj 1)), (2, .ext (.stateObj 2)),
           (3, .ext (.transition tid)), (4, .ext (.stateObj 3)), (5, .ext (.stateObj 4))] hp jh0) =
        some (.unit, st1) ∧
      Jvm.runJvm acsHooks0 10 AnimatedContentKt_rememberAnimatedContentState_6_1_getContentKey_prog
        (acsInitState [(0, .heapRef 1)] hp st1.jvmHeap) = some hp.stateContentKey ∧
      Jvm.runJvm acsHooks0 10 AnimatedContentKt_rememberAnimatedContentState_6_1_getTargetState_prog
        (acsInitState [(0, .heapRef 1)] hp st1.jvmHeap) = some hp.stateTargetState ∧
      Jvm.runJvm acsHooks0 10 AnimatedContentKt_rememberAnimatedContentState_6_1_getSeekableTransition_prog
        (acsInitState [(0, .heapRef 1)] hp st1.jvmHeap) = some (.ext (.transition tid)) ∧
      Jvm.runJvm acsHooks0 10
        AnimatedContentKt_rememberAnimatedContentState_6_1_getCurrentTargetsInTransition_prog
        (acsInitState [(0, .heapRef 1)] hp st1.jvmHeap) = some hp.stateCurrentTargets ∧
      Jvm.runJvm acsHooks0 10
        AnimatedContentKt_rememberAnimatedContentState_6_1_getTargetKeysWithTransitions_prog
        (acsInitState [(0, .heapRef 1)] hp st1.jvmHeap) = some hp.stateTargetKeysWithTrans) := by
  jvm_prove

/-! ### 2. `rememberAnimatedContentState$3$1` (6 methods) -/

theorem rememberAnimatedContentState_3_1_flow_pipeline_equiv (lbl : String) (susp : Bool) :
    let hp : AcsHeap := { flowCollectSuspends := susp, stateTargetKeyState := .str "K" }
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsCls31
            [("label", .i32 0), ("$currentTargetKeyState$delegate", .null),
             ("$seekableTransition", .null), ("$seekableTransitionState", .null), ("$label", .null)]
        ] }
    Jvm.runJvm acsHooks0 10 AnimatedContentKt_rememberAnimatedContentState_3_1_invokeSuspend_lambda_0_prog
      (acsInitState [(0, .ext (.stateObj 0))] hp jh0) = some (.str "K") ∧
    (∃ stInit,
      Jvm.runJvmRes acsHooks0 25 AnimatedContentKt_rememberAnimatedContentState_3_1_init_prog
        (acsInitState
          [(0, .heapRef 0), (1, .ext (.stateObj 0)), (2, .ext (.transition 0)),
           (3, .ext (.seekableState 0)), (4, .str lbl), (5, .ext (.continuation 0))] hp jh0) =
        some (.unit, stInit) ∧
      (Jvm.runJvmRes acsHooks3 30 AnimatedContentKt_rememberAnimatedContentState_3_1_invoke_1_prog
        (acsInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 1))]
          hp stInit.jvmHeap)).map (fun p => (p.1, p.2.heap.flowOps)) =
        some (if susp then .ext .coroutineSuspended else .ext .unitObj,
              ["snapshotFlow", "distinctUntilChanged", "buffer(CONFLATED)", "onEach", "collect"])) := by
  cases susp <;> jvm_prove

/-! ### 3. `rememberAnimatedContentState$3$1$2` — Predictive-Back Seek & Convergence (13 methods) -/

/-- Predictive-back `InProgress(A, B, p)` when `seekableTransition` is out of sync (at `"X"`):
snaps to `"A"` first, then seeks to `(p, "B")`, logging 4 debug events and driving `transitionTarget` to `"B"`. -/
theorem seekableDriver_inProgress_outOfSync_snaps_then_seeks :
    let prog : Float32 := Float32.ofBits 0x3f000000
    let hp : AcsHeap := { transitionCurrent := .str "X", transitionTarget := .str "X" }
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsCls312
            [("label", .i32 0), ("L$0", .null), ("$seekableTransition", .ext (.transition 0)),
             ("$seekableTransitionState", .ext (.seekableState 0)), ("$label", .str "AC")],
          .instance acsClsInProgress
            [("current", .str "A"), ("provisional", .str "B"), ("progress", .f32 prog)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes acsHooks3 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invoke_1_prog
        (acsInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.seekOps = [.snapTo "A", .seekTo prog.toBits "B"] ∧
      endSt.heap.transitionCurrent = .str "A" ∧
      endSt.heap.transitionTarget = .str "B" ∧
      endSt.heap.logCount = 4 := by
  jvm_prove

/-- Predictive-back `InProgress(A, B, p)` -> `Single(B)` convergence sequence:
1. When `seekableTransition` is already synced at `"A"`, `InProgress(A, B, p)` skips `snapTo` and directly
   seeks to `(p, "B")`.
2. When the gesture completes and transitions to `Single(B)` (while `currentState = "A" ≠ "B"`), it calls
   `animateTo$default("B")`, converging both `transitionCurrent` and `transitionTarget` to `"B"`.
3. A subsequent redundant `Single(B)` (now `currentState = "B"`) snaps cleanly via `animateTo("B", snap())`! -/
theorem seekableDriver_inProgress_then_converge_to_single_provisional :
    let prog : Float32 := Float32.ofBits 0x3f400000
    let hp0 : AcsHeap := { transitionCurrent := .str "A", transitionTarget := .str "A" }
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsCls312
            [("label", .i32 0), ("L$0", .null), ("$seekableTransition", .ext (.transition 0)),
             ("$seekableTransitionState", .ext (.seekableState 0)), ("$label", .str "AC")],
          .instance acsClsInProgress
            [("current", .str "A"), ("provisional", .str "B"), ("progress", .f32 prog)],
          .instance acsClsSingle [("current", .str "B")]
        ] }
    ∃ stSeek,
      Jvm.runJvmRes acsHooks3 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invoke_1_prog
        (acsInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] hp0 jh0) =
        some (.ext .unitObj, stSeek) ∧
      stSeek.heap.seekOps = [.seekTo prog.toBits "B"] ∧
      stSeek.heap.transitionCurrent = .str "A" ∧
      stSeek.heap.transitionTarget = .str "B" ∧
      (Jvm.runJvmRes acsHooks3 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invoke_1_prog
        (acsInitState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.continuation 1))]
          stSeek.heap stSeek.jvmHeap)).map
        (fun p => (p.1, p.2.heap.seekOps, p.2.heap.transitionCurrent, p.2.heap.transitionTarget,
          (Jvm.runJvmRes acsHooks3 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invoke_1_prog
            (acsInitState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.continuation 2))]
              p.2.heap p.2.jvmHeap)).map (fun q => (q.1, q.2.heap.seekOps)))) =
        some (.ext .unitObj,
              [.seekTo prog.toBits "B", .animateToDefault "B"],
              .str "B", .str "B",
              some (.ext .unitObj,
                    [.seekTo prog.toBits "B", .animateToDefault "B", .animateToSnap "B"])) := by
  jvm_prove

/-- All 8 debug log lambdas of `rememberAnimatedContentState$3$1$2` format exact diagnostic messages. -/
theorem seekableDriver_all_eight_log_lambdas_equiv :
    let prog : Float32 := Float32.ofBits 0x3f000000
    let jh : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsInProgress
            [("current", .str "A"), ("provisional", .str "B"), ("progress", .f32 prog)],
          .instance acsClsSingle [("current", .str "B")]
        ] }
    Jvm.runJvm acsHooks1 20 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_0_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 0)] {} jh) = some (.str "AC: snapping to A") ∧
    Jvm.runJvm acsHooks1 20 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_1_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 0)] {} jh) = some (.str "AC: snapped to A") ∧
    Jvm.runJvm acsHooks1 25 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_2_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 0)] {} jh) =
      some (.str ("AC: seeking to Float(" ++ Nat.repr prog.toBits.toNat ++ "), B")) ∧
    Jvm.runJvm acsHooks1 25 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_3_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 0)] {} jh) =
      some (.str ("AC: seeked to Float(" ++ Nat.repr prog.toBits.toNat ++ "), B")) ∧
    Jvm.runJvm acsHooks1 20 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_4_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 1)] {} jh) = some (.str "AC: snapping to B") ∧
    Jvm.runJvm acsHooks1 20 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_5_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 1)] {} jh) = some (.str "AC: snapped to B") ∧
    Jvm.runJvm acsHooks1 20 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_6_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 1)] {} jh) = some (.str "AC: animating to B") ∧
    Jvm.runJvm acsHooks1 20 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_lambda_7_prog
      (acsInitState [(0, .str "AC"), (1, .heapRef 1)] {} jh) = some (.str "AC: animated to B") := by
  jvm_prove

/-! ### 4. Exiting-Target Cleanup Pipeline: `$5$1$1`, `$5$1$1$3`, and `$inlined$filter$1*` (19 methods) -/

/-- `rememberAnimatedContentState$5$1$1` wires `snapshotFlow { currentState == targetState }` through
`$inlined$filter$1` and `onEach($5$1$1$3)` to `collect`, while `invokeSuspend_lambda_0` returns `1`
iff the transition has settled (`currentState == targetState`). -/
theorem cleanupPipeline_5_1_1_and_5_1_1_3_equiv (settled : Bool) :
    let hpPred : AcsHeap :=
      { transitionCurrent := .str "A",
        transitionTarget := if settled then .str "A" else .str "B" }
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsCls511
            [("label", .i32 0), ("$transition", .null), ("$previousTargetsInTransition", .null),
             ("$targetKey", .null)],
          .instance acsCls5113
            [("label", .i32 0), ("$previousTargetsInTransition", .null), ("$targetKey", .null)]
        ] }
    Jvm.runJvm acsHooks0 15 AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend_lambda_0_prog
      (acsInitState [(0, .ext (.transition 0))] hpPred jh0) =
      some (.bool settled) ∧
    (∃ st511,
      Jvm.runJvmRes acsHooks0 25 AnimatedContentKt_rememberAnimatedContentState_5_1_1_init_prog
        (acsInitState
          [(0, .heapRef 0), (1, .ext (.transition 0)), (2, .ext (.snapshotStateMap 0)),
           (3, .str "C"), (4, .ext (.continuation 0))] hpPred jh0) =
        some (.unit, st511) ∧
      (Jvm.runJvmRes acsHooks3 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_invoke_1_prog
        (acsInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 1))]
          hpPred st511.jvmHeap)).map (fun p => (p.1, p.2.heap.flowOps)) =
        some (.ext .unitObj, ["snapshotFlow", "onEach", "collect"])) ∧
    (∃ st5113,
      Jvm.runJvmRes acsHooks0 20 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_init_prog
        (acsInitState
          [(0, .heapRef 1), (1, .ext (.snapshotStateMap 0)), (2, .str "C"),
           (3, .ext (.continuation 0))] hpPred jh0) =
        some (.unit, st5113) ∧
      (Jvm.runJvmRes acsHooks3 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_invoke_1_prog
        (acsInitState [(0, .heapRef 1), (1, .boxedBool true), (2, .ext (.continuation 1))]
          hpPred st5113.jvmHeap)).map (fun p => (p.1, p.2.heap.removedKeys)) =
        some (.ext .unitObj, [.str "C"])) := by
  cases settled <;> jvm_prove

/-- `$inlined$filter$1` (`collect`, `$1.invokeSuspend`) and `$inlined$filter$1$2` (`emit`, `$2$1.invokeSuspend`):
- `emit(false)` drops the value (`emittedVals = []`), preventing premature removal of animating targets.
- `emit(true)` forwards `true` downstream (`emittedVals = [.boxedBool true]`), triggering cleanup.
- Both `ContinuationImpl` resumption wrappers (`$1.invokeSuspend` and `$2$1.invokeSuspend`) set the high bit
  `0x80000000` in `label` and resume `collect` / `emit` cleanly to `Unit`! -/
theorem cleanupPipeline_inlined_filter_all_classes_equiv :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsFilter1 [("$this_unsafeTransform$inlined", .ext (.flowObj "src"))],
          .instance acsClsFilter12 [("$this_unsafeFlow", .ext (.flowCollector 0))],
          .instance acsClsFilter11
            [("label", .i32 1), ("result", .null), ("this$0", .heapRef 0),
             ("L$0", .ext (.flowCollector 0)), ("L$1", .null), ("L$2", .ext (.flowCollector 0))],
          .instance acsClsFilter121
            [("label", .i32 1), ("result", .null), ("this$0", .heapRef 1),
             ("L$0", .boxedBool true), ("L$1", .null), ("L$2", .boxedBool true),
             ("L$3", .ext (.flowCollector 0))]
        ] }
    -- Fresh collect(col, cont) succeeds and allocates $1 & $2
    (Jvm.runJvm acsHooks1 150
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_collect_prog
      (acsInitState [(0, .heapRef 0), (1, .ext (.flowCollector 0)), (2, .ext (.continuation 0))] {} jh0) =
      some (.ext .unitObj)) ∧
    -- $1.invokeSuspend resumes collect at label = 1 to Unit
    (Jvm.runJvm acsHooks2 40
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_1_invokeSuspend_prog
      (acsInitState [(0, .heapRef 2), (1, .ext .unitObj)] {} jh0) =
      some (.ext .unitObj)) ∧
    -- emit(false) drops value (emittedVals = [])
    (∃ stFalse,
      Jvm.runJvmRes acsHooks1 150
        AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_emit_prog
        (acsInitState [(0, .heapRef 1), (1, .boxedBool false), (2, .ext (.continuation 0))] {} jh0) =
        some (.ext .unitObj, stFalse) ∧
      stFalse.heap.emittedVals = []) ∧
    -- emit(true) forwards downstream (emittedVals = [.boxedBool true])
    (∃ stTrue,
      Jvm.runJvmRes acsHooks1 150
        AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_emit_prog
        (acsInitState [(0, .heapRef 1), (1, .boxedBool true), (2, .ext (.continuation 0))] {} jh0) =
        some (.ext .unitObj, stTrue) ∧
      stTrue.heap.emittedVals = [.boxedBool true]) ∧
    -- $2$1.invokeSuspend resumes emit at label = 1 to Unit
    (Jvm.runJvm acsHooks2 40
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_1_invokeSuspend_prog
      (acsInitState [(0, .heapRef 3), (1, .ext .unitObj)] {} jh0) =
      some (.ext .unitObj)) := by
  jvm_prove

/-- Direct entry-point equivalence for all coroutine constructors, `create`, typed `invoke`,
`invokeSuspend`, and `$inlined$filter$1*` constructors in `AnimatedContentStateInnerEquiv`. -/
theorem rememberAnimatedContentState_coroutine_direct_entrypoints_equiv :
    let hp : AcsHeap := { transitionCurrent := .str "A", transitionTarget := .str "A" }
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsCls31
            [("label", .i32 0), ("$currentTargetKeyState$delegate", .ext (.stateObj 0)),
             ("$seekableTransition", .ext (.transition 0)),
             ("$seekableTransitionState", .ext (.seekableState 0)), ("$label", .str "AC")],
          .instance acsCls312
            [("label", .i32 0), ("L$0", .heapRef 2), ("$seekableTransition", .ext (.transition 0)),
             ("$seekableTransitionState", .ext (.seekableState 0)), ("$label", .str "AC")],
          .instance acsClsSingle [("current", .str "B")],
          .instance acsCls511
            [("label", .i32 0), ("$transition", .ext (.transition 0)),
             ("$previousTargetsInTransition", .ext (.snapshotStateMap 0)),
             ("$targetKey", .str "C")],
          .instance acsCls5113
            [("label", .i32 0), ("$previousTargetsInTransition", .ext (.snapshotStateMap 0)),
             ("$targetKey", .str "C")],
          .instance acsClsFilter1 [("$this_unsafeTransform$inlined", .null)],
          .instance acsClsFilter11 [("label", .i32 0), ("this$0", .null)],
          .instance acsClsFilter12 [("$this_unsafeFlow", .null)],
          .instance acsClsFilter121 [("label", .i32 0), ("this$0", .null)]
        ] }
    -- $3$1: create, invoke, invokeSuspend
    (Jvm.runJvm acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_3_1_create_prog
      (acsInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] hp jh0) =
      some (.heapRef 9)) ∧
    (Jvm.runJvm acsHooks2 40 AnimatedContentKt_rememberAnimatedContentState_3_1_invoke_prog
      (acsInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] hp jh0) =
      some (.ext .unitObj)) ∧
    (Jvm.runJvm acsHooks1 80 AnimatedContentKt_rememberAnimatedContentState_3_1_invokeSuspend_prog
      (acsInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh0) =
      some (.ext .unitObj)) ∧
    -- $3$1$2: init, create, invoke, invokeSuspend
    (Jvm.runJvm acsHooks0 30 AnimatedContentKt_rememberAnimatedContentState_3_1_2_init_prog
      (acsInitState [(0, .heapRef 1), (1, .ext (.transition 0)), (2, .ext (.seekableState 0)),
                     (3, .str "AC"), (4, .ext (.continuation 0))] hp jh0) =
      some .unit) ∧
    (Jvm.runJvm acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_create_prog
      (acsInitState [(0, .heapRef 1), (1, .heapRef 2), (2, .ext (.continuation 0))] hp jh0) =
      some (.heapRef 9)) ∧
    (Jvm.runJvm acsHooks2 40 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invoke_prog
      (acsInitState [(0, .heapRef 1), (1, .heapRef 2), (2, .ext (.continuation 0))] hp jh0) =
      some (.ext .unitObj)) ∧
    (Jvm.runJvm acsHooks1 300 AnimatedContentKt_rememberAnimatedContentState_3_1_2_invokeSuspend_prog
      (acsInitState [(0, .heapRef 1), (1, .ext .unitObj)] hp jh0) =
      some (.ext .unitObj)) ∧
    -- $5$1$1: create, invoke, invokeSuspend
    (Jvm.runJvm acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_create_prog
      (acsInitState [(0, .heapRef 3), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] hp jh0) =
      some (.heapRef 9)) ∧
    (Jvm.runJvm acsHooks2 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_invoke_prog
      (acsInitState [(0, .heapRef 3), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] hp jh0) =
      some (.ext .unitObj)) ∧
    (Jvm.runJvm acsHooks1 100 AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend_prog
      (acsInitState [(0, .heapRef 3), (1, .ext .unitObj)] hp jh0) =
      some (.ext .unitObj)) ∧
    -- $5$1$1$3: create, invoke, invokeSuspend
    (Jvm.runJvm acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_create_prog
      (acsInitState [(0, .heapRef 4), (1, .boxedBool true), (2, .ext (.continuation 0))] hp jh0) =
      some (.heapRef 9)) ∧
    (Jvm.runJvm acsHooks2 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_invoke_prog
      (acsInitState [(0, .heapRef 4), (1, .i32 1), (2, .ext (.continuation 0))] hp jh0) =
      some (.ext .unitObj)) ∧
    (Jvm.runJvm acsHooks1 40 AnimatedContentKt_rememberAnimatedContentState_5_1_1_3_invokeSuspend_prog
      (acsInitState [(0, .heapRef 4), (1, .ext .unitObj)] hp jh0) =
      some (.ext .unitObj)) ∧
    -- $inlined$filter$1{,$1,$2,$2$1} constructors
    (Jvm.runJvm acsHooks0 15
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_init_prog
      (acsInitState [(0, .heapRef 5), (1, .ext (.flowObj "src"))] hp jh0) =
      some .unit) ∧
    (Jvm.runJvm acsHooks0 15
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_1_init_prog
      (acsInitState [(0, .heapRef 6), (1, .heapRef 5), (2, .ext (.continuation 0))] hp jh0) =
      some .unit) ∧
    (Jvm.runJvm acsHooks0 15
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_init_prog
      (acsInitState [(0, .heapRef 7), (1, .ext (.flowCollector 0))] hp jh0) =
      some .unit) ∧
    (Jvm.runJvm acsHooks0 15
      AnimatedContentKt_rememberAnimatedContentState_5_1_1_invokeSuspend__inlined_filter_1_2_1_init_prog
      (acsInitState [(0, .heapRef 8), (1, .heapRef 7), (2, .ext (.continuation 0))] hp jh0) =
      some .unit) := by
  jvm_prove

end UiCommon.KotlinJvmVerification
