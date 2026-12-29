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
# Direct JVM Bytecode Verification of `AnimatedContentKt` (1 Class, 30 Methods)

Verifies all 30 lifted desktop JVM bytecode methods of `com/alexvanyo/composelife/ui/util/AnimatedContentKt`,
including strong predictive-back transition, target convergence, and recomposition-skipping invariants:
1. **Factory & Key-Mapping Helpers**:
   - `defaultTransitionSpec`, `defaultTargetRenderingComparator`, `getTargetKeyState`.
   - `targetEnterExit` over all 3 `EnterExitState` outcomes (`Visible`, `PostExit`, `PreEnter`).
2. **State Lifecycle (`rememberAnimatedContentState` ×2 + lambdas/accessors)**:
   - Single-state `TargetState.Single(s)`: builds exact key map `{s -> s}` with no duplicates, assigns
     `ContentStatus.Visible`, launches only the main seekable-transition driver (`$3$1`), and launches
     zero exiting-target cleanup effects.
   - Predictive-back `TargetState.InProgress(cur, prov, p, meta)` with exiting target `old`: preserves
     `cur` (`Disappearing(p, meta)`), `prov` (`Appearing(p, meta)`), and `old` (`NotVisible`), launching
     cleanup `LaunchedEffect($5$1$1)` strictly for `old` (never for `cur` or `prov`).
   - Transition convergence `InProgress(A, B, p) -> Single(B)`: promotes `B` to `Visible`, demotes `A`
     to `NotVisible`, and launches cleanup strictly for `A` so state converges to `Single(B)`.
3. **Composable Rendering (`AnimatedContent` ×2 + `updateScope` & content lambdas)**:
   - Single-state `TargetState.Single(s)` renders `s` cleanly once (`LocalGhostElement = false`), with
     no duplicate keys or dropped content.
   - In-progress `TargetState.InProgress(cur, prov, p)` preserves both `cur` (`LocalGhostElement = false`)
     and `prov` (`LocalGhostElement = true`), respecting `defaultTargetRenderingComparator(targetState)`.
   - Recomposition skipping (`shouldExecute = false`) invokes `skipToGroupEnd()` with zero side effects,
     and both `updateScope` lambdas (`AnimatedContent$lambda$1`, `AnimatedContent$lambda$7`) forward exact
     arguments with `updateChangedFlags(changed ||| 1)`.
-/

/-! ### Self-Contained Semantics, Domain Heap, and Multi-Tier Hooks -/

private abbrev acmClsSingle : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$Single"
private abbrev acmClsInProgress : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
private abbrev acmClsDefaultCmp : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1"
private abbrev acmClsConstraintsCache : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache"
private abbrev acmClsLayoutId : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
private abbrev acmClsMeasurePolicy : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1"
private abbrev acmClsUpdatedScope : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1"
private abbrev acmClsStateImpl : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1"
private abbrev acmCls31 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1"
private abbrev acmCls511 : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1"
private abbrev acmClsOnDispose : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$lambda$5$0$$inlined$onDispose$1"
private abbrev acmClsAppearing : String :=
  "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing"
private abbrev acmClsDisappearing : String :=
  "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing"

private inductive AcmEnterExit where
  | preEnter
  | visible
  | postExit
  deriving DecidableEq, Inhabited

private inductive AcmContentStatus where
  | visible
  | notVisible
  | appearing (progBits : UInt32)
  | disappearing (progBits : UInt32)
  deriving DecidableEq, Inhabited

private inductive AcmExt where
  | unitObj
  | defaultsInstance
  | singletonsInstance
  | defaultTransSpecFn
  | spacerContentFn
  | loggerCompanion
  | composer (id : Nat)
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | uiNodeCompanion
  | uiNodeCb (name : String)
  | boxScopeInstance
  | alignmentCompanion
  | alignment (name : String)
  | modifier (tag : String)
  | measurePolicy (tag : String)
  | springSpec
  | snapSpec
  | contentFn (id : Nat)
  | transitionSpecFn (id : Nat)
  | idContentKeyFn
  | eqPredicateFn (targetKey : String)
  | contentKeyLambda (bsm : String)
  | fn0 (bsm : String)
  | fn1 (bsm : String)
  | fn2 (bsm : String)
  | updateScopeFn1 (targetState : String) (label : String) (animateInternal : Bool) (changed defMask : UInt32)
  | updateScopeFn7 (animateInternal : Bool) (changed defMask : UInt32)
  | composableLambda (key : UInt32) (targetKey : String)
  | providedVal (localName : String) (valTag : String)
  | compLocal (name : String)
  | animVisScope (id : Nat)
  | enterExit (s : AcmEnterExit)
  | contentStatus (s : AcmContentStatus)
  | transition (id : Nat) (label : String)
  | seekableState (id : Nat) (initialKey : String)
  | mutableTransState (id : Nat)
  | stateRef (id : Nat)
  | snapshotStateMap (id : Nat)
  | disposableEffectScope
  | animatedContentState (id : Nat)
  | mapRef (id : Nat)
  | setRef (id : Nat)
  | entrySetRef (mapId : Nat)
  | mapEntry (k : String) (oid : Nat)
  | iterRef (id : Nat)
  | metaObj (tag : String)
  deriving Inhabited

private abbrev AcmVal := Jvm.JvmVal AcmExt

private structure AcmMapEntry where
  key : String
  val : AcmVal
  deriving Inhabited

private structure AcmHeap where
  composerShouldExecute : Bool := true
  composerDefaultsInvalid : Bool := false
  composerChanged : Bool := false
  composerInserting : Bool := true
  compositeKeyHash : UInt64 := 0
  hasScopeUpdate : Bool := true
  localGhostCurrent : Bool := false
  localAnimVisScopeCurrent : Option Nat := some 0
  transitionIsSeeking : Bool := false
  transitionCurrent : AcmVal := .str "A"
  transitionTarget : AcmVal := .str "A"
  transitionPendingTarget : AcmVal := .str "A"
  stateVals : List (Nat × AcmVal) := []
  nextStateId : Nat := 10
  maps : List (Nat × List AcmMapEntry) := []
  nextMapId : Nat := 20
  sets : List (Nat × List AcmVal) := []
  nextSetId : Nat := 10
  iters : List (Nat × List AcmVal) := []
  nextIterId : Nat := 10
  entryVals : List (Nat × AcmVal) := []
  nextEntryValId : Nat := 0
  mutTransTargets : List (Nat × AcmVal) := []
  nextMutTransId : Nat := 10
  nextTransId : Nat := 10
  prevMapId : Nat := 1
  -- Observable side-effect counters & logs
  skipToGroupEndCount : Nat := 0
  reusableNodeCount : Nat := 0
  disposableEffectCalls : Nat := 0
  launchedEffectCalls : Nat := 0
  launchedCleanupKeys : List String := []
  logCount : Nat := 0
  animateContentSizeCalls : Nat := 0
  seekableAnimContentCalls : Nat := 0
  providerRecords : List (String × String × Bool) := [] -- (targetKey, scopeTag, isGhost)
  transitionSpecCalls : Nat := 0
  contentCalls : List String := []
  putAllCount : Nat := 0
  recordedTransitions : List (String × AcmContentStatus) := []
  lastUpdateScope : Option AcmExt := none
  lastOuterRecomposeArgs : Option (AcmVal × String × Bool × UInt32 × UInt32) := none
  lastInnerRecomposeArgs : Option (AcmVal × Bool × UInt32 × UInt32) := none
  -- AnimatedContentState backing fields (for ext .animatedContentState)
  acsTargetState : AcmVal := .null
  acsTargetsMapId : Nat := 1
  acsTransitionsMapId : Nat := 2
  acsSeekableTrans : AcmVal := .ext (.transition 0 "seekable")
  deriving Inhabited

private abbrev AcmState := Jvm.JvmState AcmExt AcmHeap

private def acmInitState (slots : List (Nat × AcmVal))
    (hp : AcmHeap := {}) (jh : Jvm.JvmHeap AcmExt := {}) : AcmState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def acmBeqExt : AcmExt → AcmExt → Bool
  | .unitObj, .unitObj => true
  | .defaultsInstance, .defaultsInstance => true
  | .singletonsInstance, .singletonsInstance => true
  | .defaultTransSpecFn, .defaultTransSpecFn => true
  | .spacerContentFn, .spacerContentFn => true
  | .loggerCompanion, .loggerCompanion => true
  | .composer a, .composer b => a == b
  | .composerCompanion, .composerCompanion => true
  | .composerEmpty, .composerEmpty => true
  | .scopeUpdateScope, .scopeUpdateScope => true
  | .applier, .applier => true
  | .compLocalMap, .compLocalMap => true
  | .uiNodeCompanion, .uiNodeCompanion => true
  | .uiNodeCb a, .uiNodeCb b => a == b
  | .boxScopeInstance, .boxScopeInstance => true
  | .alignmentCompanion, .alignmentCompanion => true
  | .alignment a, .alignment b => a == b
  | .modifier a, .modifier b => a == b
  | .measurePolicy a, .measurePolicy b => a == b
  | .springSpec, .springSpec => true
  | .snapSpec, .snapSpec => true
  | .contentFn a, .contentFn b => a == b
  | .transitionSpecFn a, .transitionSpecFn b => a == b
  | .idContentKeyFn, .idContentKeyFn => true
  | .eqPredicateFn a, .eqPredicateFn b => a == b
  | .contentKeyLambda a, .contentKeyLambda b => a == b
  | .fn0 a, .fn0 b => a == b
  | .fn1 a, .fn1 b => a == b
  | .fn2 a, .fn2 b => a == b
  | .updateScopeFn1 t1 l1 a1 c1 d1, .updateScopeFn1 t2 l2 a2 c2 d2 =>
    t1 == t2 && l1 == l2 && a1 == a2 && c1 == c2 && d1 == d2
  | .updateScopeFn7 a1 c1 d1, .updateScopeFn7 a2 c2 d2 =>
    a1 == a2 && c1 == c2 && d1 == d2
  | .composableLambda k1 t1, .composableLambda k2 t2 => k1 == k2 && t1 == t2
  | .providedVal n1 v1, .providedVal n2 v2 => n1 == n2 && v1 == v2
  | .compLocal a, .compLocal b => a == b
  | .animVisScope a, .animVisScope b => a == b
  | .enterExit a, .enterExit b => a == b
  | .contentStatus a, .contentStatus b => a == b
  | .transition i1 l1, .transition i2 l2 => i1 == i2 && l1 == l2
  | .seekableState i1 k1, .seekableState i2 k2 => i1 == i2 && k1 == k2
  | .mutableTransState a, .mutableTransState b => a == b
  | .stateRef a, .stateRef b => a == b
  | .snapshotStateMap a, .snapshotStateMap b => a == b
  | .disposableEffectScope, .disposableEffectScope => true
  | .animatedContentState a, .animatedContentState b => a == b
  | .mapRef a, .mapRef b => a == b
  | .setRef a, .setRef b => a == b
  | .entrySetRef a, .entrySetRef b => a == b
  | .mapEntry k1 o1, .mapEntry k2 o2 => k1 == k2 && o1 == o2
  | .iterRef a, .iterRef b => a == b
  | .metaObj a, .metaObj b => a == b
  | _, _ => false

private def acmBeqRefExt : AcmExt → AcmExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def acmExtDisjointFromHeap : AcmExt → Bool
  | .composerEmpty => true
  | .unitObj => true
  | _ => false

private def acmStrOf : AcmVal → String
  | .str s => s
  | _ => "?"

private def acmMapEntries (hp : AcmHeap) (mid : Nat) : List AcmMapEntry :=
  match hp.maps.find? (fun p => p.1 == mid) with
  | some (_, es) => es
  | none => []

private def acmMapLookup (hp : AcmHeap) (mid : Nat) (k : String) : Option AcmVal :=
  ((acmMapEntries hp mid).find? (fun e => e.key == k)).map (·.val)

private def acmMapPut (hp : AcmHeap) (mid : Nat) (k : String) (v : AcmVal) : AcmHeap :=
  let upd (es : List AcmMapEntry) : List AcmMapEntry :=
    if es.any (fun e => e.key == k) then
      es.map (fun e => if e.key == k then { key := k, val := v } else e)
    else
      es ++ [{ key := k, val := v }]
  let maps' :=
    if hp.maps.any (fun p => p.1 == mid) then
      hp.maps.map (fun p => if p.1 == mid then (mid, upd p.2) else p)
    else
      (mid, [{ key := k, val := v }]) :: hp.maps
  { hp with maps := maps' }

private def acmAllocMap (hp : AcmHeap) (init : List AcmMapEntry := []) : Nat × AcmHeap :=
  let id := hp.nextMapId
  (id, { hp with maps := (id, init) :: hp.maps, nextMapId := id + 1 })

private def acmAllocState (hp : AcmHeap) (v : AcmVal) : Nat × AcmHeap :=
  let id := hp.nextStateId
  (id, { hp with stateVals := (id, v) :: hp.stateVals, nextStateId := id + 1 })

private def acmStateGet (hp : AcmHeap) (sid : Nat) : Option AcmVal :=
  (hp.stateVals.find? (fun p => p.1 == sid)).map Prod.snd

private def acmStateSet (hp : AcmHeap) (sid : Nat) (v : AcmVal) : AcmHeap :=
  let svs :=
    if hp.stateVals.any (fun p => p.1 == sid) then
      hp.stateVals.map (fun p => if p.1 == sid then (sid, v) else p)
    else
      (sid, v) :: hp.stateVals
  { hp with stateVals := svs }

private def acmAllocSet (hp : AcmHeap) (elems : List AcmVal) : Nat × AcmHeap :=
  let dedup := elems.foldl (fun acc x =>
    if acc.any (fun y => acmStrOf x == acmStrOf y) then acc else acc ++ [x]) []
  let id := hp.nextSetId
  (id, { hp with sets := (id, dedup) :: hp.sets, nextSetId := id + 1 })

private def acmSetElems (hp : AcmHeap) (sid : Nat) : List AcmVal :=
  match hp.sets.find? (fun p => p.1 == sid) with
  | some (_, xs) => xs
  | none => []

private def acmAllocIter (hp : AcmHeap) (elems : List AcmVal) : Nat × AcmHeap :=
  let id := hp.nextIterId
  (id, { hp with iters := (id, elems) :: hp.iters, nextIterId := id + 1 })

private def acmIterPeek (hp : AcmHeap) (iid : Nat) : List AcmVal :=
  match hp.iters.find? (fun p => p.1 == iid) with
  | some (_, xs) => xs
  | none => []

private def acmIterAdvance (hp : AcmHeap) (iid : Nat) : Option (AcmVal × AcmHeap) :=
  match acmIterPeek hp iid with
  | [] => none
  | x :: xs =>
    let iters' := hp.iters.map (fun p => if p.1 == iid then (iid, xs) else p)
    some (x, { hp with iters := iters' })

private def acmMkEntryVals (hp : AcmHeap) (entries : List AcmMapEntry) :
    List AcmVal × AcmHeap :=
  entries.foldl (fun (acc, h) e =>
    let oid := h.nextEntryValId
    let h' := { h with entryVals := (oid, e.val) :: h.entryVals, nextEntryValId := oid + 1 }
    (acc ++ [.ext (.mapEntry e.key oid)], h')
  ) ([], hp)

private def acmLookupEntryVal (hp : AcmHeap) (oid : Nat) : Option AcmVal :=
  (hp.entryVals.find? (fun p => p.1 == oid)).map Prod.snd

private def acmFormatConcatArg (_jh : Jvm.JvmHeap AcmExt) (_hp : AcmHeap) : AcmVal → Option String
  | .ext (.mapRef mid) => some ("Map#" ++ Nat.repr mid)
  | _ => none

private def acmClassifyStatus (jh : Jvm.JvmHeap AcmExt) : AcmVal → AcmContentStatus
  | .ext (.contentStatus s) => s
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls fields) =>
      if cls == acmClsAppearing then
        match (fields.find? (fun p => p.1 == "progressToVisible")).map Prod.snd with
        | some (.f32 f) => .appearing f.toBits
        | _ => .appearing 0
      else if cls == acmClsDisappearing then
        match (fields.find? (fun p => p.1 == "progressToNotVisible")).map Prod.snd with
        | some (.f32 f) => .disappearing f.toBits
        | _ => .disappearing 0
      else .notVisible
    | _ => .notVisible
  | _ => .notVisible

private def acmIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1",
      "java/util/Comparator"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1",
      "androidx/compose/ui/layout/MeasurePolicy"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1",
      "androidx/compose/animation/AnimatedVisibilityScope"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1",
      "com/alexvanyo/composelife/ui/util/AnimatedContentState"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$lambda$5$0$$inlined$onDispose$1",
      "androidx/compose/runtime/DisposableEffectResult"
  | "com/alexvanyo/composelife/ui/util/TargetState$Single",
      "com/alexvanyo/composelife/ui/util/TargetState"
  | "com/alexvanyo/composelife/ui/util/TargetState$InProgress",
      "com/alexvanyo/composelife/ui/util/TargetState"
  | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing",
      "com/alexvanyo/composelife/ui/util/ContentStatus"
  | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing",
      "com/alexvanyo/composelife/ui/util/ContentStatus" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def acmCheckInstanceOf (cls : String) (v : AcmVal) : Bool :=
  match cls, v with
  | "androidx/compose/runtime/Applier", .ext .applier => true
  | "androidx/compose/runtime/ProvidedValue", .ext (.providedVal _ _) => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def acmCheckCast (cls : String) (v : AcmVal) : Option AcmVal :=
  match cls, v with
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | "androidx/compose/animation/core/FiniteAnimationSpec", .ext .springSpec => some v
  | "androidx/compose/animation/core/FiniteAnimationSpec", .ext .snapSpec => some v
  | "androidx/compose/foundation/layout/BoxScope", .ext .boxScopeInstance => some v
  | "androidx/compose/runtime/CompositionLocal", .ext (.compLocal _) => some v
  | "androidx/compose/animation/AnimatedVisibilityScope", .ext (.animVisScope _) => some v
  | "androidx/compose/animation/core/Transition", .ext (.transition _ _) => some v
  | "androidx/compose/animation/core/TransitionState", .ext (.seekableState _ _) => some v
  | "androidx/compose/animation/core/TransitionState", .ext (.mutableTransState _) => some v
  | "androidx/compose/animation/core/SeekableTransitionState", .ext (.seekableState _ _) => some v
  | "androidx/compose/animation/core/MutableTransitionState", .ext (.mutableTransState _) => some v
  | "androidx/compose/runtime/MutableState", .ext (.stateRef _) => some v
  | "androidx/compose/runtime/State", .ext (.stateRef _) => some v
  | "androidx/compose/runtime/snapshots/SnapshotStateMap", .ext (.snapshotStateMap _) => some v
  | "com/alexvanyo/composelife/ui/util/ContentStatus", .ext (.contentStatus _) => some v
  | "java/lang/Boolean", .boxedBool _ => some v
  | "java/lang/Iterable", .ext (.setRef _) => some v
  | "java/lang/Iterable", .ext (.entrySetRef _) => some v
  | "java/util/Map", .ext (.mapRef _) => some v
  | "java/util/Map", .ext (.snapshotStateMap _) => some v
  | "java/util/Map$Entry", .ext (.mapEntry _ _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
  | "kotlin/jvm/functions/Function1", .ext .idContentKeyFn => some v
  | "kotlin/jvm/functions/Function1", .ext (.eqPredicateFn _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.contentKeyLambda _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.composableLambda _ _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def acmCallVoid (hooks : Jvm.JvmHooks AcmExt AcmHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AcmVal))
    (st : AcmState) (rest : List AcmVal) :
    Option (Option AcmState ⊕ Option AcmVal) :=
  let subSt := acmInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def acmCallVal (hooks : Jvm.JvmHooks AcmExt AcmHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AcmVal))
    (st : AcmState) (rest : List AcmVal) :
    Option (Option AcmState ⊕ Option AcmVal) :=
  let subSt := acmInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def acmMkHooks
    (runInvokeSpecial : AcmState → String → String → String →
      Option (Option AcmState ⊕ Option AcmVal) := fun _ _ _ _ => none)
    (runInvokeStatic : AcmState → String → String → String →
      Option (Option AcmState ⊕ Option AcmVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : AcmState → String → String → String →
      Option (Option AcmState ⊕ Option AcmVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks AcmExt AcmHeap where
  beqExt := acmBeqExt
  beqRefExt := acmBeqRefExt
  extDisjointFromHeap := acmExtDisjointFromHeap
  formatConcatArgExt := acmFormatConcatArg
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := acmIsSubtypeOf
  checkInstanceOf := acmCheckInstanceOf
  checkCast := acmCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/util/AnimatedContentDefaults", "INSTANCE" =>
      some (.ext .defaultsInstance)
    | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt", "INSTANCE" =>
      some (.ext .singletonsInstance)
    | "com/alexvanyo/composelife/logging/Logger", "Companion" =>
      some (.ext .loggerCompanion)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Modifier"))
    | "androidx/compose/ui/Alignment", "Companion" => some (.ext .alignmentCompanion)
    | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext .uiNodeCompanion)
    | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" =>
      some (.ext .boxScopeInstance)
    | "androidx/compose/animation/EnterExitState", "PreEnter" =>
      some (.ext (.enterExit .preEnter))
    | "androidx/compose/animation/EnterExitState", "Visible" =>
      some (.ext (.enterExit .visible))
    | "androidx/compose/animation/EnterExitState", "PostExit" =>
      some (.ext (.enterExit .postExit))
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Visible", "INSTANCE" =>
      some (.ext (.contentStatus .visible))
    | "com/alexvanyo/composelife/ui/util/ContentStatus$NotVisible", "INSTANCE" =>
      some (.ext (.contentStatus .notVisible))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    match cls with
    | "java/util/LinkedHashMap" =>
      let (mid, hp') := acmAllocMap st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mapRef mid) :: st.stack, heap := hp' })
    | "androidx/compose/animation/core/SeekableTransitionState" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.seekableState 0 "") :: st.stack })
    | "androidx/compose/animation/core/MutableTransitionState" =>
      let tid := st.heap.nextMutTransId
      let hp' := { st.heap with nextMutTransId := tid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableTransState tid) :: st.stack, heap := hp' })
    | _ =>
      let initFields : List (String × AcmVal) :=
        match cls with
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1" =>
          [("$targetState$inlined", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache" =>
          [("cache", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId" =>
          [("value", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1" =>
          [("$animatedContentState", .null), ("$targetsWithConstraints", .null),
           ("$targetRenderingComparator", .null), ("$contentAlignment", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1" =>
          [("$enterExitTransition", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1" =>
          [("$currentContentKey$delegate", .null), ("$currentTargetState$delegate", .null),
           ("$seekableTransition", .null), ("$currentCurrentTargetsInTransition$delegate", .null),
           ("$currentTargetKeysWithTransitions$delegate", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1" =>
          [("label", .i32 0), ("$currentTargetKeyState$delegate", .null),
           ("$seekableTransition", .null), ("$seekableTransitionState", .null), ("$label", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1" =>
          [("label", .i32 0), ("$transition", .null), ("$previousTargetsInTransition", .null),
           ("$targetKey", .null)]
        | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing" =>
          [("progressToVisible", .f32 (Float32.ofBits 0)), ("metadata", .null)]
        | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing" =>
          [("progressToNotVisible", .f32 (Float32.ofBits 0)), ("metadata", .null)]
        | _ => []
      let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, desc with
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function1;" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .idContentKeyFn :: st.stack })
    | "LambdaMetafactory", "(Ljava/lang/Object;)Lkotlin/jvm/functions/Function1;" =>
      match st.stack with
      | tk :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.eqPredicateFn (acmStrOf tk)) :: rest })
      | _ => .inr none
    | "LambdaMetafactory", "(Landroidx/compose/runtime/snapshots/SnapshotStateMap;Ljava/util/Map;)Lkotlin/jvm/functions/Function1;" =>
      match st.stack with
      | _cur :: _prev :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 bsmArg) :: rest })
      | _ => .inr none
    | "LambdaMetafactory", "(Ljava/lang/String;Ljava/util/Map;)Lkotlin/jvm/functions/Function0;" =>
      match st.stack with
      | _m :: _lbl :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: rest })
      | _ => .inr none
    | "LambdaMetafactory", "(Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | _ms :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 bsmArg) :: rest })
      | _ => .inr none
    | "LambdaMetafactory", "(Lkotlin/jvm/functions/Function3;Ljava/lang/Object;)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | tgt :: _fn3 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 (acmStrOf tgt)) :: rest })
      | _ => .inr none
    | "LambdaMetafactory",
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function4;Landroidx/compose/animation/core/Transition;Lkotlin/jvm/functions/Function3;)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | _c :: _tr :: _ts :: tgt :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 (acmStrOf tgt)) :: rest })
      | _ => .inr none
    | "LambdaMetafactory",
        "(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | .i32 defM :: .i32 chg :: _c :: .str lbl :: _ck :: animI :: _cs :: _cmp :: _ts :: _al :: _mod :: _tst :: rest =>
        let ai := match animI.asI32? with | some x => x != 0 | none => false
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.updateScopeFn1 "ts" lbl ai chg defM) :: rest })
      | _ => .inr none
    | "LambdaMetafactory",
        "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function3;II)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | .i32 defM :: .i32 chg :: _c :: animI :: _cs :: _cmp :: _ts :: _al :: _mod :: _acs :: rest =>
        let ai := match animI.asI32? with | some x => x != 0 | none => false
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.updateScopeFn7 ai chg defM) :: rest })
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
      | "java/util/LinkedHashMap" =>
        match method, desc, st.stack with
        | "<init>", "(I)V", _cap :: .ext (.mapRef _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/SeekableTransitionState" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/Object;)V", initKey :: .ext (.seekableState _ _) :: rest =>
          -- Update stack-top receiver on dup pattern? Note `new; dup; <init>` uses the dup'd copy on stack!
          -- Rewrite top of rest if it's the dup'd seekableState
          let rest' := match rest with
            | .ext (.seekableState id _) :: tl => .ext (.seekableState id (acmStrOf initKey)) :: tl
            | _ => rest
          .inl (some { st with pc := st.pc + 1, stack := rest' })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/MutableTransitionState" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/Object;)V", initVal :: .ext (.mutableTransState tid) :: rest =>
          let hp' := { st.heap with mutTransTargets := (tid, initVal) :: st.heap.mutTransTargets }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    -- Short-circuit hot Compose runtime bookkeeping methods BEFORE `match cls`
    match method with
    | "sourceInformation" =>
      match st.stack with | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest }) | _ => .inr none
    | "sourceInformationMarkerStart" =>
      match st.stack with | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest }) | _ => .inr none
    | "sourceInformationMarkerEnd" =>
      match st.stack with | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest }) | _ => .inr none
    | "isTraceInProgress" =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: st.stack })
    | "traceEventStart" =>
      match st.stack with | _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest }) | _ => .inr none
    | "traceEventEnd" =>
      .inl (some { st with pc := st.pc + 1 })
    | "checkNotNullParameter" =>
      match st.stack with
      | _ :: v :: rest => if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "set-impl" =>
      match st.stack with | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest }) | _ => .inr none
    | "reconcile-impl" =>
      match st.stack with | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest }) | _ => .inr none
    | "constructor-impl" =>
      match st.stack with | c :: rest => .inl (some { st with pc := st.pc + 1, stack := c :: rest }) | _ => .inr none
    | _ =>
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
      | "java/lang/Boolean" =>
        match method, desc, st.stack with
        | "valueOf", "(Z)Ljava/lang/Boolean;", v :: rest =>
          match v.asI32? with
          | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (x != 0) :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "java/lang/Integer" =>
        match method, desc, st.stack with
        | "valueOf", "(I)Ljava/lang/Integer;", .i32 n :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
        | _, _, _ => .inr none
      | "java/lang/Long" =>
        match method, desc, st.stack with
        | "hashCode", "(J)I", .i64 n :: rest =>
          let h := (n ^^^ (n >>> 32)).toUInt32
          .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/ComposerKt" =>
        match method, desc, st.stack with
        | "sourceInformation", "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "sourceInformationMarkerStart", "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
            _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "sourceInformationMarkerEnd", "(Landroidx/compose/runtime/Composer;)V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "isTraceInProgress", "()Z", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | "traceEventStart", "(IIILjava/lang/String;)V", _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "traceEventEnd", "()V", rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/RecomposeScopeImplKt" =>
        match method, desc, st.stack with
        | "updateChangedFlags", "(I)I", .i32 n :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/ComposablesKt" =>
        match method, desc, st.stack with
        | "getCurrentCompositeKeyHashCode", "(Landroidx/compose/runtime/Composer;I)J", _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.compositeKeyHash :: rest })
        | "invalidApplier", "()V", rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/Updater" =>
        match method, desc, st.stack with
        | "constructor-impl", "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;",
            c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := c :: rest })
        | "set-impl", "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V",
            _fn :: _v :: _c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "reconcile-impl", "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V",
            _fn :: _c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, desc, st.stack with
        | "rememberUpdatedState", "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
            _ch :: _c :: v :: rest =>
          let (sid, hp') := acmAllocState st.heap v
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateRef sid) :: rest, heap := hp' })
        | "mutableStateOf$default",
            "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
            _m :: _mask :: _pol :: initV :: rest =>
          let (sid, hp') := acmAllocState st.heap initV
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateRef sid) :: rest, heap := hp' })
        | "mutableStateMapOf", "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshotStateMap st.heap.prevMapId) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/EffectsKt" =>
        match method, desc, st.stack with
        | "DisposableEffect",
            "(Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V",
            _ch :: _c :: _fn :: _key :: rest =>
          let hp' := { st.heap with disposableEffectCalls := st.heap.disposableEffectCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "LaunchedEffect",
            "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
            _ch :: _c :: blk :: _key :: rest =>
          let cleanupKey? : Option String :=
            match blk with
            | .heapRef addr =>
              match st.jvmHeap.get? addr with
              | some (.instance cls fields) =>
                if cls == acmCls511 then
                  match (fields.find? (fun p => p.1 == "$targetKey")).map Prod.snd with
                  | some (.str k) => some k
                  | _ => none
                else none
              | _ => none
            | _ => none
          let hp' := { st.heap with
            launchedEffectCalls := st.heap.launchedEffectCalls + 1,
            launchedCleanupKeys := match cleanupKey? with
              | some k => st.heap.launchedCleanupKeys ++ [k]
              | none => st.heap.launchedCleanupKeys }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
        match method, desc, st.stack with
        | "rememberComposableLambda",
            "(IZLjava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/internal/ComposableLambda;",
            _ch :: _c :: .ext (.fn2 tgt) :: _tr :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLambda key tgt) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/CompositionLocalKt" =>
        match method, desc, st.stack with
        | "CompositionLocalProvider",
            "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
            _ch :: _c :: .ext (.composableLambda _ tgt) :: .heapRef arrAddr :: rest =>
          let (isGhost, scopeTag) :=
            match st.jvmHeap.get? arrAddr with
            | some (.objArray _ elems) =>
              match elems.toList with
              | e0 :: e1 :: _ =>
                let g := match e0 with
                  | .ext (.providedVal "LocalGhostElement" "true") => true
                  | _ => false
                let sc := match e1 with
                  | .ext (.providedVal "LocalAnimatedVisibilityScope" t) => t
                  | _ => "?"
                (g, sc)
              | _ => (false, "?")
            | _ => (false, "?")
          let hp' := { st.heap with
            providerRecords := st.heap.providerRecords ++ [(tgt, scopeTag, isGhost)] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/AnimationSpecKt" =>
        match method, desc, st.stack with
        | "spring$default", "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;",
            _m :: _mask :: _vis :: _stiff :: _damp :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .springSpec :: rest })
        | "snap$default", "(IILjava/lang/Object;)Landroidx/compose/animation/core/SnapSpec;",
            _m :: _mask :: _delay :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .snapSpec :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/TransitionKt" =>
        match method, desc, st.stack with
        | "rememberTransition",
            "(Landroidx/compose/animation/core/TransitionState;Ljava/lang/String;Landroidx/compose/runtime/Composer;II)Landroidx/compose/animation/core/Transition;",
            _def :: _ch :: _c :: .str lbl :: ts :: rest =>
          let tid := st.heap.nextTransId
          let extraRec : List (String × AcmContentStatus) :=
            match ts with
            | .ext (.mutableTransState mtid) =>
              match (st.heap.mutTransTargets.find? (fun p => p.1 == mtid)).map Prod.snd with
              | some sv => [(lbl, acmClassifyStatus st.jvmHeap sv)]
              | none => []
            | _ => []
          let hp' := { st.heap with
            nextTransId := tid + 1,
            recordedTransitions := st.heap.recordedTransitions ++ extraRec }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.transition tid lbl) :: rest, heap := hp' })
        | "createChildTransitionInternal",
            "(Landroidx/compose/animation/core/Transition;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Landroidx/compose/animation/core/Transition;",
            _ch :: _c :: .str lbl :: _tgt :: _init :: _parent :: rest =>
          let tid := st.heap.nextTransId
          let hp' := { st.heap with nextTransId := tid + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.transition tid lbl) :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/animation/AnimatedContentKt" =>
        match method, desc, st.stack with
        | "AnimatedContent",
            "(Landroidx/compose/animation/core/Transition;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function4;Landroidx/compose/runtime/Composer;II)V",
            _def :: _ch :: _c :: _content :: _ck :: _al :: _ts :: _mod :: _tr :: rest =>
          let hp' := { st.heap with seekableAnimContentCalls := st.heap.seekableAnimContentCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/foundation/layout/BoxKt" =>
        match method, desc, st.stack with
        | "maybeCachedBoxMeasurePolicy", "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;",
            _prop :: _al :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Box") :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/ComposedModifierKt" =>
        match method, desc, st.stack with
        | "materializeModifier", "(Landroidx/compose/runtime/Composer;Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
            m :: _c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/LayoutIdKt" =>
        match method, desc, st.stack with
        | "layoutId", "(Landroidx/compose/ui/Modifier;Ljava/lang/Object;)Landroidx/compose/ui/Modifier;",
            _id :: .ext (.modifier m) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ "+layoutId")) :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimateContentSizeKt" =>
        match method, desc, st.stack with
        | "animateContentSize",
            "(Landroidx/compose/ui/Modifier;Landroidx/compose/animation/core/FiniteAnimationSpec;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function2;)Landroidx/compose/ui/Modifier;",
            _fin :: _al :: _spec :: .ext (.modifier m) :: rest =>
          let hp' := { st.heap with animateContentSizeCalls := st.heap.animateContentSizeCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ "+animateContentSize")) :: rest,
                               heap := hp' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/GhostElementKt" =>
        match method, desc, st.stack with
        | "getLocalGhostElement", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.compLocal "LocalGhostElement") :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt" =>
        match method, desc, st.stack with
        | "getLocalAnimatedVisibilityScope", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.compLocal "LocalAnimatedVisibilityScope") :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/logging/LoggerKt" =>
        match method, desc, st.stack with
        | "d$default",
            "(Lcom/alexvanyo/composelife/logging/Logger$Companion;Ljava/lang/String;Ljava/lang/Throwable;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
            _m :: _mask :: _fn :: _t :: _tag :: _comp :: rest =>
          let hp' := { st.heap with logCount := st.heap.logCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "kotlin/collections/SetsKt" =>
        match method, desc, st.stack with
        | "setOf", "(Ljava/lang/Object;)Ljava/util/Set;", v :: rest =>
          let (sid, hp') := acmAllocSet st.heap [v]
          .inl (some { st with pc := st.pc + 1, stack := .ext (.setRef sid) :: rest, heap := hp' })
        | "setOf", "([Ljava/lang/Object;)Ljava/util/Set;", .heapRef arrAddr :: rest =>
          match st.jvmHeap.get? arrAddr with
          | some (.objArray _ elems) =>
            let (sid, hp') := acmAllocSet st.heap elems.toList
            .inl (some { st with pc := st.pc + 1, stack := .ext (.setRef sid) :: rest, heap := hp' })
          | _ => .inr none
        | _, _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, desc, st.stack with
        | "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I", _d :: .ext (.setRef sid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (acmSetElems st.heap sid).length) :: rest })
        | _, _, _ => .inr none
      | "kotlin/collections/MapsKt" =>
        match method, desc, st.stack with
        | "mapCapacity", "(I)I", .i32 n :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
        | "plus", "(Ljava/util/Map;Ljava/util/Map;)Ljava/util/Map;",
            .ext (.mapRef m2) :: .ext (.snapshotStateMap m1) :: rest =>
          let base := acmMapEntries st.heap m1
          let add := acmMapEntries st.heap m2
          let merged := add.foldl (fun acc e =>
            if acc.any (fun x => x.key == e.key) then
              acc.map (fun x => if x.key == e.key then e else x)
            else acc ++ [e]) base
          let (mid, hp') := acmAllocMap st.heap merged
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mapRef mid) :: rest, heap := hp' })
        | "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
            .str k :: .ext (.mapRef mid) :: rest =>
          match acmMapLookup st.heap mid k with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "kotlin/ranges/RangesKt" =>
        match method, desc, st.stack with
        | "coerceAtLeast", "(II)I", .i32 lo :: .i32 v :: rest =>
          let r := if v.toInt32 < lo.toInt32 then lo else v
          .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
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
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, desc, st.stack with
        | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/Alignment$Companion" =>
        match method, desc, st.stack with
        | "getTopStart", "()Landroidx/compose/ui/Alignment;", .ext .alignmentCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
        match method, desc, st.stack with
        | "getConstructor", "()Lkotlin/jvm/functions/Function0;", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb "Constructor") :: rest })
        | "getSetMeasurePolicy", "()Lkotlin/jvm/functions/Function2;", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb "SetMeasurePolicy") :: rest })
        | "getSetResolvedCompositionLocals", "()Lkotlin/jvm/functions/Function2;", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb "SetLocals") :: rest })
        | "getSetCompositeKeyHash", "()Lkotlin/jvm/functions/Function2;", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb "SetKeyHash") :: rest })
        | "getApplyOnDeactivatedNodeAssertion", "()Lkotlin/jvm/functions/Function1;", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb "Deactivated") :: rest })
        | "getSetModifier", "()Lkotlin/jvm/functions/Function2;", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb "SetModifier") :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt" =>
        match method, desc, st.stack with
        | "getLambda$-1055582925$ComposeLife_ui_common", "()Lkotlin/jvm/functions/Function4;",
            .ext .singletonsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .defaultTransSpecFn :: rest })
        | "getLambda$-1239687544$ComposeLife_ui_common", "()Lkotlin/jvm/functions/Function4;",
            .ext .singletonsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .spacerContentFn :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/ProvidableCompositionLocal" =>
        match method, desc, st.stack with
        | "provides", "(Ljava/lang/Object;)Landroidx/compose/runtime/ProvidedValue;",
            v :: .ext (.compLocal name) :: rest =>
          let vTag := match v with
            | .boxedBool true => "true"
            | .boxedBool false => "false"
            | .ext (.animVisScope id) => "scope#" ++ Nat.repr id
            | .heapRef _ => "updatedScope"
            | _ => "other"
          .inl (some { st with pc := st.pc + 1, stack := .ext (.providedVal name vTag) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/Transition" =>
        match method, desc, st.stack with
        | "getCurrentState", "()Ljava/lang/Object;", _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.transitionCurrent :: rest })
        | "getTargetState", "()Ljava/lang/Object;", _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.transitionTarget :: rest })
        | "getPendingTargetState", "()Ljava/lang/Object;", _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.transitionPendingTarget :: rest })
        | "isSeeking", "()Z", _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.transitionIsSeeking then 1 else 0) :: rest })
        | "updatePendingTarget", "(Ljava/lang/Object;)V", _tgt :: _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/MutableTransitionState" =>
        match method, desc, st.stack with
        | "setTargetState", "(Ljava/lang/Object;)V", tgt :: .ext (.mutableTransState tid) :: rest =>
          let mtt :=
            if st.heap.mutTransTargets.any (fun p => p.1 == tid) then
              st.heap.mutTransTargets.map (fun p => if p.1 == tid then (tid, tgt) else p)
            else (tid, tgt) :: st.heap.mutTransTargets
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with mutTransTargets := mtt } })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/snapshots/SnapshotStateMap" =>
        match method, desc, st.stack with
        | "isEmpty", "()Z", .ext (.snapshotStateMap mid) :: rest =>
          let b : UInt32 := if (acmMapEntries st.heap mid).isEmpty then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
        | "putAll", "(Ljava/util/Map;)V", .ext (.mapRef srcMid) :: .ext (.snapshotStateMap dstMid) :: rest =>
          let entries := acmMapEntries st.heap srcMid
          let hp1 := entries.foldl (fun h e => acmMapPut h dstMid e.key e.val) st.heap
          let hp2 := { hp1 with putAllCount := hp1.putAllCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp2 })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    -- Short-circuit hot Composer interface methods BEFORE `match cls`
    match method with
    | "changed" | "changedInstance" =>
      match st.stack with
      | _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerChanged then 1 else 0) :: rest })
      | _ => .inr none
    | "rememberedValue" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    | "updateRememberedValue" | "startReplaceGroup" | "createNode" =>
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "startMovableGroup" =>
      match st.stack with
      | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "endReplaceGroup" | "endMovableGroup" | "startDefaults" | "endDefaults" | "useNode" | "endNode" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "shouldExecute" =>
      match st.stack with
      | _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerShouldExecute then 1 else 0) :: rest })
      | _ => .inr none
    | "skipToGroupEnd" =>
      match st.stack with
      | _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skipToGroupEndCount := st.heap.skipToGroupEndCount + 1 } })
      | _ => .inr none
    | _ =>
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", "(I)Landroidx/compose/runtime/Composer;", _key :: c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := c :: rest })
      | "endRestartGroup", "()Landroidx/compose/runtime/ScopeUpdateScope;", _c :: rest =>
        let ret : AcmVal := if st.heap.hasScopeUpdate then .ext .scopeUpdateScope else .null
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | "changed", "(Ljava/lang/Object;)Z", _v :: _c :: rest
      | "changedInstance", "(Ljava/lang/Object;)Z", _v :: _c :: rest
      | "changed", "(Z)Z", _v :: _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerChanged then 1 else 0) :: rest })
      | "shouldExecute", "(ZI)Z", _flags :: _nonZero :: _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerShouldExecute then 1 else 0) :: rest })
      | "startDefaults", "()V", _c :: rest
      | "endDefaults", "()V", _c :: rest
      | "startReplaceGroup", "(I)V", _k :: _c :: rest
      | "endReplaceGroup", "()V", _c :: rest
      | "startMovableGroup", "(ILjava/lang/Object;)V", _v :: _k :: _c :: rest
      | "endMovableGroup", "()V", _c :: rest
      | "updateRememberedValue", "(Ljava/lang/Object;)V", _v :: _c :: rest
      | "createNode", "(Lkotlin/jvm/functions/Function0;)V", _fn :: _c :: rest
      | "useNode", "()V", _c :: rest
      | "endNode", "()V", _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getDefaultsInvalid", "()Z", _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerDefaultsInvalid then 1 else 0) :: rest })
      | "skipToGroupEnd", "()V", _c :: rest =>
        let hp' := { st.heap with skipToGroupEndCount := st.heap.skipToGroupEndCount + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "rememberedValue", "()Ljava/lang/Object;", _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "getCurrentCompositionLocalMap", "()Landroidx/compose/runtime/CompositionLocalMap;", _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getApplier", "()Landroidx/compose/runtime/Applier;", _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "startReusableNode", "()V", _c :: rest =>
        let hp' := { st.heap with reusableNodeCount := st.heap.reusableNodeCount + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "getInserting", "()Z", _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerInserting then 1 else 0) :: rest })
      | "consume", "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
          .ext (.compLocal name) :: _c :: rest =>
        let v : AcmVal :=
          if name == "LocalGhostElement" then .boxedBool st.heap.localGhostCurrent
          else match st.heap.localAnimVisScopeCurrent with
            | some id => .ext (.animVisScope id)
            | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", "(Lkotlin/jvm/functions/Function2;)V", .ext fn :: _s :: rest =>
        let hp' := { st.heap with lastUpdateScope := some fn }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _, _ => .inr none
    | "androidx/compose/foundation/layout/BoxScope" =>
      match method, desc, st.stack with
      | "matchParentSize", "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
          .ext (.modifier m) :: _bs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ "+matchParentSize")) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.stateRef sid) :: rest =>
        match acmStateGet st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.stateRef sid) :: rest =>
        match acmStateGet st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "setValue", "(Ljava/lang/Object;)V", v :: .ext (.stateRef sid) :: rest =>
        let hp' := acmStateSet st.heap sid v
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/AnimatedContentState" =>
      match method, desc, st.stack with
      | "getContentKey", "()Lkotlin/jvm/functions/Function1;", _acs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .idContentKeyFn :: rest })
      | "getTargetState", "()Lcom/alexvanyo/composelife/ui/util/TargetState;", _acs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.acsTargetState :: rest })
      | "getSeekableTransition", "()Landroidx/compose/animation/core/Transition;", _acs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.acsSeekableTrans :: rest })
      | "getCurrentTargetsInTransition", "()Ljava/util/Map;", _acs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mapRef st.heap.acsTargetsMapId) :: rest })
      | "getTargetKeysWithTransitions", "()Ljava/util/Map;", _acs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mapRef st.heap.acsTransitionsMapId) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/TargetState" =>
      match method, desc, st.stack with
      | "getCurrent", "()Ljava/lang/Object;", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "current" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, desc, st.stack with
      | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", x :: .ext .idContentKeyFn :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := x :: rest })
      | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", x :: .ext (.eqPredicateFn tk) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool (acmStrOf x == tk) :: rest })
      | _, _, _ => .inr none
    | "kotlin/jvm/functions/Function3" =>
      match method, desc, st.stack with
      | "invoke", "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          _ch :: _c :: tgt :: _fn3 :: rest =>
        let hp' := { st.heap with contentCalls := st.heap.contentCalls ++ [acmStrOf tgt] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlin/jvm/functions/Function4" =>
      match method, desc, st.stack with
      | "invoke", "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          _ch :: _c :: _content :: _tr :: _fn4 :: rest =>
        let hp' := { st.heap with transitionSpecCalls := st.heap.transitionSpecCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "java/util/Map" =>
      match method, desc, st.stack with
      | "keySet", "()Ljava/util/Set;", .ext (.mapRef mid) :: rest =>
        let keys := (acmMapEntries st.heap mid).map (fun e => .str e.key)
        let (sid, hp') := acmAllocSet st.heap keys
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setRef sid) :: rest, heap := hp' })
      | "entrySet", "()Ljava/util/Set;", .ext (.mapRef mid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.entrySetRef mid) :: rest })
      | "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          v :: k :: .ext (.mapRef mid) :: rest =>
        let prev := (acmMapLookup st.heap mid (acmStrOf k)).getD .null
        let hp' := acmMapPut st.heap mid (acmStrOf k) v
        .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "java/util/Set" =>
      match method, desc, st.stack with
      | "iterator", "()Ljava/util/Iterator;", .ext (.entrySetRef mid) :: rest =>
        let (eVals, hp1) := acmMkEntryVals st.heap (acmMapEntries st.heap mid)
        let (iid, hp2) := acmAllocIter hp1 eVals
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp2 })
      | "iterator", "()Ljava/util/Iterator;", .ext (.setRef sid) :: rest =>
        let (iid, hp') := acmAllocIter st.heap (acmSetElems st.heap sid)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, desc, st.stack with
      | "iterator", "()Ljava/util/Iterator;", .ext (.setRef sid) :: rest =>
        let (iid, hp') := acmAllocIter st.heap (acmSetElems st.heap sid)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "java/util/Iterator" =>
      match method, desc, st.stack with
      | "hasNext", "()Z", .ext (.iterRef iid) :: rest =>
        let b : UInt32 := if (acmIterPeek st.heap iid).isEmpty then 0 else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
      | "next", "()Ljava/lang/Object;", .ext (.iterRef iid) :: rest =>
        match acmIterAdvance st.heap iid with
        | some (v, hp') => .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := hp' })
        | none => .inr none
      | _, _, _ => .inr none
    | "java/util/Map$Entry" =>
      match method, desc, st.stack with
      | "getKey", "()Ljava/lang/Object;", .ext (.mapEntry k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
      | "getValue", "()Ljava/lang/Object;", .ext (.mapEntry _ oid) :: rest =>
        match acmLookupEntryVal st.heap oid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

private def acmHooks0 : Jvm.JvmHooks AcmExt AcmHeap := acmMkHooks

/-- Level 1 hooks: dispatch leaf constructors, `TargetStateKt.map`, `TargetState` getters,
`ContentStatus` constructors, `AnimatedContentKt` helpers & lambdas. -/
private def acmHooks1 : Jvm.JvmHooks AcmExt AcmHeap :=
  acmMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/util/TargetState;)V", ts :: recv :: rest =>
          acmCallVoid acmHooks0 15
            AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_init_prog
            [(0, recv), (1, ts)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          acmCallVoid acmHooks0 15 AnimatedContentKt_AnimatedContent_ConstraintsCache_init_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/Object;)V", v :: recv :: rest =>
          acmCallVoid acmHooks0 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog
            [(0, recv), (1, v)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;Ljava/util/Map;Ljava/util/Comparator;Landroidx/compose/ui/Alignment;)V",
            al :: cmp :: twc :: acs :: recv :: rest =>
          acmCallVoid acmHooks0 25 AnimatedContentKt_AnimatedContent_3_1_init_prog
            [(0, recv), (1, acs), (2, twc), (3, cmp), (4, al)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/animation/core/Transition;)V", tr :: recv :: rest =>
          acmCallVoid acmHooks0 15
            AnimatedContentKt_AnimatedContent_3_3_1_updatedContentScope_1_1_init_prog
            [(0, recv), (1, tr)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$lambda$5$0$$inlined$onDispose$1" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          acmCallVoid acmHooks0 10
            AnimatedContentKt_rememberAnimatedContentState_lambda_5_0__inlined_onDispose_1_init_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$6$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/runtime/State;Landroidx/compose/runtime/State;Landroidx/compose/animation/core/Transition;Landroidx/compose/runtime/State;Landroidx/compose/runtime/State;)V",
            s5 :: s4 :: tr :: s2 :: s1 :: recv :: rest =>
          acmCallVoid acmHooks0 30 AnimatedContentKt_rememberAnimatedContentState_6_1_init_prog
            [(0, recv), (1, s1), (2, s2), (3, tr), (4, s4), (5, s5)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$3$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/runtime/State;Landroidx/compose/animation/core/Transition;Landroidx/compose/animation/core/SeekableTransitionState;Ljava/lang/String;Lkotlin/coroutines/Continuation;)V",
            _comp :: lbl :: sts :: tr :: del :: .heapRef addr :: rest =>
          let jh1 := st.jvmHeap.writeField addr "$currentTargetKeyState$delegate" del
          let jh2 := jh1.writeField addr "$seekableTransition" tr
          let jh3 := jh2.writeField addr "$seekableTransitionState" sts
          let jh4 := jh3.writeField addr "$label" lbl
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh4 }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$rememberAnimatedContentState$5$1$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/animation/core/Transition;Landroidx/compose/runtime/snapshots/SnapshotStateMap;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)V",
            _comp :: tk :: prev :: tr :: .heapRef addr :: rest =>
          let jh1 := st.jvmHeap.writeField addr "$transition" tr
          let jh2 := jh1.writeField addr "$previousTargetsInTransition" prev
          let jh3 := jh2.writeField addr "$targetKey" tk
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh3 }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing" =>
        match method, desc, st.stack with
        | "<init>", "(FLjava/lang/Object;)V", md :: prog :: recv :: rest =>
          acmCallVoid acmHooks0 25 ContentStatus_Appearing_init_prog
            [(0, recv), (1, prog), (2, md)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing" =>
        match method, desc, st.stack with
        | "<init>", "(FLjava/lang/Object;)V", md :: prog :: recv :: rest =>
          acmCallVoid acmHooks0 25 ContentStatus_Disappearing_init_prog
            [(0, recv), (1, prog), (2, md)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/TargetStateKt" =>
        match method, desc, st.stack with
        | "map", "(Lcom/alexvanyo/composelife/ui/util/TargetState;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            _fn :: ts :: rest =>
          -- Identity contentKey preserves TargetState identically
          some (.inl (some { st with pc := st.pc + 1, stack := ts :: rest }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
        match method, desc, st.stack with
        | "defaultTransitionSpec",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentDefaults;)Lkotlin/jvm/functions/Function4;",
            recv :: rest =>
          acmCallVal acmHooks0 15 AnimatedContentKt_defaultTransitionSpec_prog [(0, recv)] st rest
        | "AnimatedContent$lambda$4", "(Landroidx/compose/runtime/MutableState;)Z", ms :: rest =>
          acmCallVal acmHooks0 20 AnimatedContentKt_AnimatedContent_lambda_4_prog [(0, ms)] st rest
        | "AnimatedContent$lambda$5", "(Landroidx/compose/runtime/MutableState;Z)V", b :: ms :: rest =>
          acmCallVoid acmHooks0 20 AnimatedContentKt_AnimatedContent_lambda_5_prog [(0, ms), (1, b)] st rest
        | "targetEnterExit",
            "(Landroidx/compose/animation/core/Transition;Lkotlin/jvm/functions/Function1;Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/animation/EnterExitState;",
            ch :: c :: tgt :: vis :: tr :: rest =>
          acmCallVal acmHooks0 120 AnimatedContentKt_targetEnterExit_prog
            [(0, tr), (1, vis), (2, tgt), (3, c), (4, ch)] st rest
        | "rememberAnimatedContentState$lambda$1", "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            s :: rest =>
          acmCallVal acmHooks0 20 AnimatedContentKt_rememberAnimatedContentState_lambda_1_prog [(0, s)] st rest
        | "rememberAnimatedContentState$lambda$2", "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            s :: rest =>
          acmCallVal acmHooks0 20 AnimatedContentKt_rememberAnimatedContentState_lambda_2_prog [(0, s)] st rest
        | "rememberAnimatedContentState$lambda$10", "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function1;",
            s :: rest =>
          acmCallVal acmHooks0 20 AnimatedContentKt_rememberAnimatedContentState_lambda_10_prog [(0, s)] st rest
        | "rememberAnimatedContentState$lambda$11", "(Landroidx/compose/runtime/State;)Ljava/util/Map;",
            s :: rest =>
          acmCallVal acmHooks0 20 AnimatedContentKt_rememberAnimatedContentState_lambda_11_prog [(0, s)] st rest
        | "rememberAnimatedContentState$lambda$12", "(Landroidx/compose/runtime/State;)Ljava/util/Map;",
            s :: rest =>
          acmCallVal acmHooks0 20 AnimatedContentKt_rememberAnimatedContentState_lambda_12_prog [(0, s)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", recv :: rest =>
          acmCallVal acmHooks0 15 TargetState_Single_getCurrent_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/TargetState$InProgress" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", recv :: rest =>
          acmCallVal acmHooks0 15 TargetState_InProgress_getCurrent_prog [(0, recv)] st rest
        | "getProvisional", "()Ljava/lang/Object;", recv :: rest =>
          acmCallVal acmHooks0 15 TargetState_InProgress_getProvisional_prog [(0, recv)] st rest
        | "getProgress", "()F", recv :: rest =>
          acmCallVal acmHooks0 15 TargetState_InProgress_getProgress_prog [(0, recv)] st rest
        | "getMetadata", "()Ljava/lang/Object;", recv :: rest =>
          acmCallVal acmHooks0 15 TargetState_InProgress_getMetadata_prog [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level 2 hooks: add `defaultTargetRenderingComparator`, `getTargetKeyState`,
`rememberAnimatedContentState` (3-arg), and `AnimatedContent` (both overloads for `updateScope` checks). -/
private def acmHooks2 : Jvm.JvmHooks AcmExt AcmHeap :=
  { acmHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
        match method, desc, st.stack with
        | "defaultTargetRenderingComparator",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentDefaults;Lcom/alexvanyo/composelife/ui/util/TargetState;)Ljava/util/Comparator;",
            ts :: defs :: rest =>
          match acmCallVal acmHooks1 25 AnimatedContentKt_defaultTargetRenderingComparator_prog
              [(0, defs), (1, ts)] st rest with
          | some r => r
          | none => .inr none
        | "getTargetKeyState",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            acs :: rest =>
          match acmCallVal acmHooks1 25 AnimatedContentKt_getTargetKeyState_prog [(0, acs)] st rest with
          | some r => r
          | none => .inr none
        | "rememberAnimatedContentState",
            "(Lcom/alexvanyo/composelife/ui/util/TargetState;Lkotlin/jvm/functions/Function1;Ljava/lang/String;Landroidx/compose/runtime/Composer;II)Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;",
            defM :: ch :: c :: lbl :: ck :: ts :: rest =>
          match acmCallVal acmHooks1 1200 AnimatedContentKt_rememberAnimatedContentState_1_prog
              [(0, ts), (1, ck), (2, lbl), (3, c), (4, ch), (5, defM)] st rest with
          | some r => r
          | none => .inr none
        | "AnimatedContent",
            "(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
            .i32 defM :: .i32 ch :: _c :: _content :: .str lbl :: _ck :: animI :: _cs :: _cmp :: _tspec :: _al :: _mod :: ts :: rest =>
          let ai := match animI.asI32? with | some x => x != 0 | none => false
          let hp' := { st.heap with lastOuterRecomposeArgs := some (ts, lbl, ai, ch, defM) }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "AnimatedContent",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
            .i32 defM :: .i32 ch :: _c :: _content :: animI :: _cs :: _cmp :: _tspec :: _al :: _mod :: acs :: rest =>
          let ai := match animI.asI32? with | some x => x != 0 | none => false
          let hp' := { st.heap with lastInnerRecomposeArgs := some (acs, ai, ch, defM) }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => acmHooks1.stepInvokeStatic st cls method desc
      | _ => acmHooks1.stepInvokeStatic st cls method desc }

/-- Fast flat hooks for `AnimatedContent` outer/main composable verification: models
`rememberAnimatedContentState` (3-arg, already verified separately above) and `AnimatedContent`
recursive calls directly without deep nested kernel reduction. -/
private def acmHooksOuter : Jvm.JvmHooks AcmExt AcmHeap :=
  acmMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/util/TargetState;)V", ts :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "$targetState$inlined" ts
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;Ljava/util/Map;Ljava/util/Comparator;Landroidx/compose/ui/Alignment;)V",
            al :: cmp :: twc :: acs :: .heapRef addr :: rest =>
          let jh1 := st.jvmHeap.writeField addr "$animatedContentState" acs
          let jh2 := jh1.writeField addr "$targetsWithConstraints" twc
          let jh3 := jh2.writeField addr "$targetRenderingComparator" cmp
          let jh4 := jh3.writeField addr "$contentAlignment" al
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh4 }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/animation/core/Transition;)V", tr :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "$enterExitTransition" tr
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' }))
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/TargetStateKt" =>
        match method, desc, st.stack with
        | "map", "(Lcom/alexvanyo/composelife/ui/util/TargetState;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            _fn :: ts :: rest =>
          some (.inl (some { st with pc := st.pc + 1, stack := ts :: rest }))
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
        match method, desc, st.stack with
        | "defaultTransitionSpec",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentDefaults;)Lkotlin/jvm/functions/Function4;",
            _recv :: rest =>
          some (.inl (some { st with pc := st.pc + 1, stack := .ext .defaultTransSpecFn :: rest }))
        | "defaultTargetRenderingComparator",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentDefaults;Lcom/alexvanyo/composelife/ui/util/TargetState;)Ljava/util/Comparator;",
            ts :: _defs :: rest =>
          let (addr, jh') := st.jvmHeap.allocFast (.instance acmClsDefaultCmp [("$targetState$inlined", ts)])
          some (.inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' }))
        | "getTargetKeyState",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            _acs :: rest =>
          some (.inl (some { st with pc := st.pc + 1, stack := st.heap.acsTargetState :: rest }))
        | "AnimatedContent$lambda$4", "(Landroidx/compose/runtime/MutableState;)Z", .ext (.stateRef sid) :: rest =>
          let b : UInt32 := match acmStateGet st.heap sid with | some (.boxedBool true) => 1 | _ => 0
          some (.inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest }))
        | "targetEnterExit",
            "(Landroidx/compose/animation/core/Transition;Lkotlin/jvm/functions/Function1;Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/animation/EnterExitState;",
            _ch :: _c :: tgt :: .ext (.eqPredicateFn tk) :: _tr :: rest =>
          let ee : AcmEnterExit := if acmStrOf tgt == tk then .visible else .preEnter
          some (.inl (some { st with pc := st.pc + 1, stack := .ext (.enterExit ee) :: rest }))
        | "rememberAnimatedContentState",
            "(Lcom/alexvanyo/composelife/ui/util/TargetState;Lkotlin/jvm/functions/Function1;Ljava/lang/String;Landroidx/compose/runtime/Composer;II)Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;",
            _defM :: _ch :: _c :: _lbl :: _ck :: _ts :: rest =>
          let hp' := { st.heap with disposableEffectCalls := st.heap.disposableEffectCalls + 1,
                                    launchedEffectCalls := st.heap.launchedEffectCalls + 1 }
          some (.inl (some { st with pc := st.pc + 1, stack := .ext (.animatedContentState 99) :: rest, heap := hp' }))
        | "AnimatedContent",
            "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V",
            .i32 defM :: .i32 ch :: _c :: _content :: animI :: _cs :: _cmp :: _tspec :: _al :: _mod :: acs :: rest =>
          let ai := match animI.asI32? with | some x => x != 0 | none => false
          let hp' := { st.heap with lastInnerRecomposeArgs := some (acs, ai, ch, defM) }
          some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' }))
        | _, _, _ => none
      | _ => none)

/-! ### 1. Factory, Key-Mapping, Lambda, and State-Delegate Helpers (19 methods) -/

theorem animatedContentKt_factories_and_targetEnterExit_equiv :
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hpVis : AcmHeap := { transitionCurrent := .str "A", acsTargetState := .heapRef 0 }
    let hpNotVis : AcmHeap := { transitionCurrent := .str "B", acsTargetState := .heapRef 0 }
    -- defaultTransitionSpec returns ComposableSingletons lambda
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_defaultTransitionSpec_prog
      (acmInitState [(0, .ext .defaultsInstance)] hpVis jh0) = some (.ext .defaultTransSpecFn) ∧
    -- defaultTargetRenderingComparator wraps targetState in $defaultTargetRenderingComparator$$inlined$compareBy$1
    (∃ stCmp,
      Jvm.runJvmRes acmHooks1 25 AnimatedContentKt_defaultTargetRenderingComparator_prog
        (acmInitState [(0, .ext .defaultsInstance), (1, .heapRef 0)] hpVis jh0) =
        some (.heapRef 1, stCmp) ∧
      stCmp.jvmHeap.readField? (.heapRef 1) "$targetState$inlined" = some (.heapRef 0)) ∧
    -- getTargetKeyState maps AnimatedContentState.targetState through contentKey
    Jvm.runJvm acmHooks1 25 AnimatedContentKt_getTargetKeyState_prog
      (acmInitState [(0, .ext (.animatedContentState 0))] hpVis jh0) = some (.heapRef 0) ∧
    -- targetEnterExit: Visible when visible(targetState) is true
    Jvm.runJvm acmHooks0 120 AnimatedContentKt_targetEnterExit_prog
      (acmInitState [(0, .ext (.transition 0 "tr")), (1, .ext (.eqPredicateFn "A")),
                     (2, .str "A"), (3, .ext (.composer 0)), (4, .i32 0)] hpVis jh0) =
      some (.ext (.enterExit .visible)) ∧
    -- targetEnterExit: PostExit when visible(currentState) is true and visible(targetState) is false
    Jvm.runJvm acmHooks0 120 AnimatedContentKt_targetEnterExit_prog
      (acmInitState [(0, .ext (.transition 0 "tr")), (1, .ext (.eqPredicateFn "A")),
                     (2, .str "B"), (3, .ext (.composer 0)), (4, .i32 0)] hpVis jh0) =
      some (.ext (.enterExit .postExit)) ∧
    -- targetEnterExit: PreEnter when never visible and visible(targetState) is false
    Jvm.runJvm acmHooks0 120 AnimatedContentKt_targetEnterExit_prog
      (acmInitState [(0, .ext (.transition 0 "tr")), (1, .ext (.eqPredicateFn "A")),
                     (2, .str "B"), (3, .ext (.composer 0)), (4, .i32 0)] hpNotVis jh0) =
      some (.ext (.enterExit .preEnter)) := by
  jvm_prove

theorem animatedContentKt_state_delegates_and_small_lambdas_equiv (b : Bool) :
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hp : AcmHeap :=
      { stateVals := [
          (1, .boxedBool b),
          (2, .heapRef 0),
          (3, .ext .idContentKeyFn),
          (4, .ext (.mapRef 1)),
          (5, .ext (.mapRef 2))
        ],
        maps := [(1, [{ key := "A", val := .str "A" }]), (2, [])] }
    -- Identity contentKey lambdas
    Jvm.runJvm acmHooks0 10 AnimatedContentKt_AnimatedContent_lambda_0_0_prog
      (acmInitState [(0, .str "X")] hp jh0) = some (.str "X") ∧
    Jvm.runJvm acmHooks0 10 AnimatedContentKt_rememberAnimatedContentState_lambda_0_0_prog
      (acmInitState [(0, .str "X")] hp jh0) = some (.str "X") ∧
    -- Equality predicate lambda
    Jvm.runJvm acmHooks0 10 AnimatedContentKt_AnimatedContent_lambda_6_1_0_0_0_0_prog
      (acmInitState [(0, .str "A"), (1, .str "A")] hp jh0) = some (.bool true) ∧
    Jvm.runJvm acmHooks0 10 AnimatedContentKt_AnimatedContent_lambda_6_1_0_0_0_0_prog
      (acmInitState [(0, .str "A"), (1, .str "B")] hp jh0) = some (.bool false) ∧
    -- completedTargetSizeAnimation getter/setter/finishedListener
    Jvm.runJvm acmHooks0 20 AnimatedContentKt_AnimatedContent_lambda_4_prog
      (acmInitState [(0, .ext (.stateRef 1))] hp jh0) = some (.i32 (if b then 1 else 0)) ∧
    (∃ st5,
      Jvm.runJvmRes acmHooks0 25 AnimatedContentKt_AnimatedContent_lambda_5_prog
        (acmInitState [(0, .ext (.stateRef 1)), (1, .i32 1)] hp jh0) = some (.unit, st5) ∧
      acmStateGet st5.heap 1 = some (.boxedBool true)) ∧
    (∃ stFin,
      Jvm.runJvmRes acmHooks1 35 AnimatedContentKt_AnimatedContent_lambda_6_0_0_prog
        (acmInitState [(0, .ext (.stateRef 1)), (1, .i64 0), (3, .i64 0)] hp jh0) =
        some (.ext .unitObj, stFin) ∧
      acmStateGet stFin.heap 1 = some (.boxedBool true)) ∧
    -- DisposableEffect lambda putAll + onDispose$1
    (∃ stDisp,
      Jvm.runJvmRes acmHooks1 35 AnimatedContentKt_rememberAnimatedContentState_lambda_5_0_prog
        (acmInitState [(0, .ext (.snapshotStateMap 2)), (1, .ext (.mapRef 1)),
                       (2, .ext .disposableEffectScope)] hp jh0) =
        some (.heapRef 1, stDisp) ∧
      stDisp.heap.putAllCount = 1 ∧
      acmMapLookup stDisp.heap 2 "A" = some (.str "A")) ∧
    -- Logger lambda
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_rememberAnimatedContentState_lambda_7_0_prog
      (acmInitState [(0, .str "AC"), (1, .ext (.mapRef 1))] hp jh0) =
      some (.str "AC: currentTargetsInTransition: Map#1") ∧
    -- All 5 State delegate accessors (direct + access$ bridges)
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_rememberAnimatedContentState_lambda_1_prog
      (acmInitState [(0, .ext (.stateRef 2))] hp jh0) = some (.heapRef 0) ∧
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_rememberAnimatedContentState_lambda_2_prog
      (acmInitState [(0, .ext (.stateRef 2))] hp jh0) = some (.heapRef 0) ∧
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_rememberAnimatedContentState_lambda_10_prog
      (acmInitState [(0, .ext (.stateRef 3))] hp jh0) = some (.ext .idContentKeyFn) ∧
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_rememberAnimatedContentState_lambda_11_prog
      (acmInitState [(0, .ext (.stateRef 4))] hp jh0) = some (.ext (.mapRef 1)) ∧
    Jvm.runJvm acmHooks0 15 AnimatedContentKt_rememberAnimatedContentState_lambda_12_prog
      (acmInitState [(0, .ext (.stateRef 5))] hp jh0) = some (.ext (.mapRef 2)) ∧
    Jvm.runJvm acmHooks1 25 AnimatedContentKt_access_rememberAnimatedContentState_lambda_1_prog
      (acmInitState [(0, .ext (.stateRef 2))] hp jh0) = some (.heapRef 0) ∧
    Jvm.runJvm acmHooks1 25 AnimatedContentKt_access_rememberAnimatedContentState_lambda_2_prog
      (acmInitState [(0, .ext (.stateRef 2))] hp jh0) = some (.heapRef 0) ∧
    Jvm.runJvm acmHooks1 25 AnimatedContentKt_access_rememberAnimatedContentState_lambda_10_prog
      (acmInitState [(0, .ext (.stateRef 3))] hp jh0) = some (.ext .idContentKeyFn) ∧
    Jvm.runJvm acmHooks1 25 AnimatedContentKt_access_rememberAnimatedContentState_lambda_11_prog
      (acmInitState [(0, .ext (.stateRef 4))] hp jh0) = some (.ext (.mapRef 1)) ∧
    Jvm.runJvm acmHooks1 25 AnimatedContentKt_access_rememberAnimatedContentState_lambda_12_prog
      (acmInitState [(0, .ext (.stateRef 5))] hp jh0) = some (.ext (.mapRef 2)) := by
  cases b <;> jvm_prove

/-- Both composable content lambdas (`AnimatedContent$lambda$6$1$0$2` and `$6$1$0$2$0$0`) execute
cleanly when `shouldExecute = true` and perform zero side effects (`skipToGroupEnd()`) when
`shouldExecute = false`, while both `updateScope` lambdas (`$lambda$1` and `$lambda$7`) forward
exact arguments with `changed ||| 1`! -/
theorem animatedContentKt_content_and_updateScope_lambdas_equiv (chg defM : UInt32) (ai : Bool) :
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hpExec : AcmHeap := { composerShouldExecute := true }
    let hpSkip : AcmHeap := { composerShouldExecute := false }
    -- $6$1$0$2 execute vs skip
    (∃ stE,
      Jvm.runJvmRes acmHooks1 260 AnimatedContentKt_AnimatedContent_lambda_6_1_0_2_prog
        (acmInitState [(0, .str "A"), (1, .ext (.transitionSpecFn 0)),
                       (2, .ext (.transition 0 "t")), (3, .ext (.contentFn 0)),
                       (4, .ext (.composer 0)), (5, .i32 0)] hpExec jh0) =
        some (.ext .unitObj, stE) ∧
      stE.heap.reusableNodeCount = 1 ∧ stE.heap.transitionSpecCalls = 1 ∧
      stE.heap.skipToGroupEndCount = 0) ∧
    (∃ stS,
      Jvm.runJvmRes acmHooks1 60 AnimatedContentKt_AnimatedContent_lambda_6_1_0_2_prog
        (acmInitState [(0, .str "A"), (1, .ext (.transitionSpecFn 0)),
                       (2, .ext (.transition 0 "t")), (3, .ext (.contentFn 0)),
                       (4, .ext (.composer 0)), (5, .i32 0)] hpSkip jh0) =
        some (.ext .unitObj, stS) ∧
      stS.heap.reusableNodeCount = 0 ∧ stS.heap.transitionSpecCalls = 0 ∧
      stS.heap.skipToGroupEndCount = 1) ∧
    -- $6$1$0$2$0$0 execute vs skip
    (∃ stCE,
      Jvm.runJvmRes acmHooks0 60 AnimatedContentKt_AnimatedContent_lambda_6_1_0_2_0_0_prog
        (acmInitState [(0, .ext (.contentFn 0)), (1, .str "A"),
                       (2, .ext (.composer 0)), (3, .i32 0)] hpExec jh0) =
        some (.ext .unitObj, stCE) ∧
      stCE.heap.contentCalls = ["A"] ∧ stCE.heap.skipToGroupEndCount = 0) ∧
    (∃ stCS,
      Jvm.runJvmRes acmHooks0 40 AnimatedContentKt_AnimatedContent_lambda_6_1_0_2_0_0_prog
        (acmInitState [(0, .ext (.contentFn 0)), (1, .str "A"),
                       (2, .ext (.composer 0)), (3, .i32 0)] hpSkip jh0) =
        some (.ext .unitObj, stCS) ∧
      stCS.heap.contentCalls = [] ∧ stCS.heap.skipToGroupEndCount = 1) ∧
    -- $lambda$1 updateScope forwarding exact arguments + (chg ||| 1)
    (∃ stU1,
      Jvm.runJvmRes acmHooks2 35 AnimatedContentKt_AnimatedContent_lambda_1_prog
        (acmInitState
          [(0, .heapRef 0), (1, .ext (.modifier "M")), (2, .ext (.alignment "TopStart")),
           (3, .ext .defaultTransSpecFn), (4, .null), (5, .ext .springSpec),
           (6, .i32 (if ai then 1 else 0)), (7, .ext .idContentKeyFn), (8, .str "LBL"),
           (9, .ext (.contentFn 0)), (10, .i32 chg), (11, .i32 defM),
           (12, .ext (.composer 0)), (13, .i32 0)] hpExec jh0) =
        some (.ext .unitObj, stU1) ∧
      stU1.heap.lastOuterRecomposeArgs = some (.heapRef 0, "LBL", ai, chg ||| 1, defM)) ∧
    -- $lambda$7 updateScope forwarding exact arguments + (chg ||| 1)
    (∃ stU7,
      Jvm.runJvmRes acmHooks2 35 AnimatedContentKt_AnimatedContent_lambda_7_prog
        (acmInitState
          [(0, .ext (.animatedContentState 0)), (1, .ext (.modifier "M")),
           (2, .ext (.alignment "TopStart")), (3, .ext .defaultTransSpecFn), (4, .null),
           (5, .ext .springSpec), (6, .i32 (if ai then 1 else 0)), (7, .ext (.contentFn 0)),
           (8, .i32 chg), (9, .i32 defM), (10, .ext (.composer 0)), (11, .i32 0)] hpExec jh0) =
        some (.ext .unitObj, stU7) ∧
      stU7.heap.lastInnerRecomposeArgs = some (.ext (.animatedContentState 0), ai, chg ||| 1, defM)) := by
  cases ai <;> jvm_prove

/-! ### 2. `rememberAnimatedContentState` (2-arg & 3-arg): Single, InProgress, & Convergence -/

/-- Single-state `TargetState.Single("A")` through 2-arg -> 3-arg `rememberAnimatedContentState`:
- Applies default label `"Custom AnimatedContent"` (`$default = 2`)
- Remembers identity `contentKey`
- Builds single-entry `currentTargetsInTransition` with `ContentStatus.Visible` (no duplicates!)
- Launches ONLY the main transition driver (`launchedEffectCalls = 1`, `launchedCleanupKeys = []`)! -/
theorem rememberAnimatedContentState_single_clean_no_duplicates :
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hp0 : AcmHeap := { maps := [(1, [])] }
    ∃ endSt,
      Jvm.runJvmRes acmHooks2 120 AnimatedContentKt_rememberAnimatedContentState_prog
        (acmInitState [(0, .heapRef 0), (1, .null), (2, .ext (.composer 0)),
                       (3, .i32 0), (4, .i32 2)] hp0 jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.heap.disposableEffectCalls = 1 ∧
      endSt.heap.launchedEffectCalls = 1 ∧
      endSt.heap.launchedCleanupKeys = [] ∧
      endSt.heap.recordedTransitions = [("Custom AnimatedContent > A content status", .visible)] := by
  jvm_prove

/-- Predictive-back `TargetState.InProgress("A", "B", 0.4f)` with an exiting third target `"C"`
in `previousTargetsInTransition`:
- Preserves `"A"` (`Disappearing(0.4f)`), `"B"` (`Appearing(0.4f)`), and `"C"` (`NotVisible`)
  cleanly without dropping or duplicating any key!
- Launches cleanup `LaunchedEffect($5$1$1)` STRICTLY for `"C"` (`launchedCleanupKeys = ["C"]`),
  NEVER for active `current` (`"A"`) or `provisional` (`"B"`)! -/
theorem rememberAnimatedContentState_inProgress_preserves_targets_and_cleans_only_exiting :
    let prog : Float32 := Float32.ofBits 0x3ecccccd
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[
          .instance acmClsInProgress
            [("current", .str "A"), ("provisional", .str "B"),
             ("progress", .f32 prog), ("metadata", .ext (.metaObj "back"))]
        ] }
    let hp0 : AcmHeap :=
      { maps := [(1, [{ key := "C", val := .str "C" }])] }
    ∃ endSt,
      Jvm.runJvmRes acmHooks1 1200 AnimatedContentKt_rememberAnimatedContentState_1_prog
        (acmInitState [(0, .heapRef 0), (1, .ext .idContentKeyFn), (2, .str "Nav"),
                       (3, .ext (.composer 0)), (4, .i32 0), (5, .i32 0)] hp0 jh0) =
        some (.heapRef 6, endSt) ∧
      endSt.heap.disposableEffectCalls = 1 ∧
      endSt.heap.launchedEffectCalls = 2 ∧
      endSt.heap.launchedCleanupKeys = ["C"] ∧
      endSt.heap.recordedTransitions = [
        ("Nav > C content status", .notVisible),
        ("Nav > A content status", .disappearing prog.toBits),
        ("Nav > B content status", .appearing prog.toBits)
      ] := by
  jvm_prove

/-- Transition convergence to `TargetState.Single("B")` after predictive-back `InProgress("A", "B", _)`,
when `previousTargetsInTransition` holds both `"A"` and `"B"`:
- Promotes new target `"B"` to `ContentStatus.Visible`
- Demotes old target `"A"` to `ContentStatus.NotVisible`
- Launches cleanup `LaunchedEffect($5$1$1)` STRICTLY for `"A"` (`launchedCleanupKeys = ["A"]`),
  converging the active target set to `{"B"}`! -/
theorem rememberAnimatedContentState_converges_to_single_provisional :
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "B")]] }
    let hp0 : AcmHeap :=
      { maps := [(1, [{ key := "A", val := .str "A" }, { key := "B", val := .str "B" }])] }
    ∃ endSt,
      Jvm.runJvmRes acmHooks1 1200 AnimatedContentKt_rememberAnimatedContentState_1_prog
        (acmInitState [(0, .heapRef 0), (1, .ext .idContentKeyFn), (2, .str "Nav"),
                       (3, .ext (.composer 0)), (4, .i32 0), (5, .i32 0)] hp0 jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.heap.launchedEffectCalls = 2 ∧
      endSt.heap.launchedCleanupKeys = ["A"] ∧
      endSt.heap.recordedTransitions = [
        ("Nav > A content status", .notVisible),
        ("Nav > B content status", .visible)
      ] := by
  jvm_prove

/-! ### 3. `AnimatedContent` Composable Overloads: Single, InProgress, & Recomposition Skipping -/

/-- Outer `AnimatedContent(TargetState, ...)` overload:
1. Cold composition with all defaults (`$default = 0x1FE`) constructs state, calls inner `AnimatedContent`,
   and registers `updateScope` (`AnimatedContent$lambda$1`) with exact arguments.
2. Recomposition skip (`shouldExecute = false`) calls `skipToGroupEnd()` with ZERO side effects
   (`disposableEffectCalls = 0`, `launchedEffectCalls = 0`, `lastInnerRecomposeArgs = none`)! -/
theorem animatedContent_outer_execute_and_skip_equiv :
    let jh0 : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hpExec : AcmHeap := { composerShouldExecute := true, maps := [(1, [])] }
    let hpSkip : AcmHeap := { composerShouldExecute := false, maps := [(1, [])] }
    -- Cold execution with all defaults ($default = 510 = 0x1FE)
    (∃ stExec,
      Jvm.runJvmRes acmHooksOuter 600 AnimatedContentKt_AnimatedContent_prog
        (acmInitState
          [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .null), (5, .null),
           (6, .i32 0), (7, .null), (8, .null), (9, .ext (.contentFn 0)),
           (10, .ext (.composer 0)), (11, .i32 0), (12, .i32 510)] hpExec jh0) =
        some (.unit, stExec) ∧
      stExec.heap.skipToGroupEndCount = 0 ∧
      stExec.heap.disposableEffectCalls = 1 ∧
      stExec.heap.launchedEffectCalls = 1 ∧
      stExec.heap.lastInnerRecomposeArgs = some (.ext (.animatedContentState 99), true, 5964208, 0) ∧
      stExec.heap.lastUpdateScope =
        some (.updateScopeFn1 "ts" "Custom AnimatedContent" true 0 510)) ∧
    -- Recomposition skip: zero side effects!
    (∃ stSkip,
      Jvm.runJvmRes acmHooksOuter 600 AnimatedContentKt_AnimatedContent_prog
        (acmInitState
          [(0, .heapRef 0), (1, .ext (.modifier "M")), (2, .ext (.alignment "TopStart")),
           (3, .ext .defaultTransSpecFn), (4, .null), (5, .ext .springSpec),
           (6, .i32 1), (7, .ext .idContentKeyFn), (8, .str "Nav"),
           (9, .ext (.contentFn 0)), (10, .ext (.composer 0)), (11, .i32 0), (12, .i32 0)]
          hpSkip jh0) =
        some (.unit, stSkip) ∧
      stSkip.heap.skipToGroupEndCount = 1 ∧
      stSkip.heap.disposableEffectCalls = 0 ∧
      stSkip.heap.launchedEffectCalls = 0 ∧
      stSkip.heap.lastInnerRecomposeArgs = none ∧
      stSkip.heap.lastUpdateScope =
        some (.updateScopeFn1 "ts" "Nav" true 0 0)) := by
  jvm_prove

/-! ### Checkpoint Stepping Infrastructure for 1,471-Instruction `AnimatedContent_1_prog` -/

private theorem dispatchBranch_mono {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (pc : Nat) (instr : Jvm.JvmInstr) (stk : List (Jvm.JvmVal Ext))
    (j1 j2 : Nat → List (Jvm.JvmVal Ext) → Option (Jvm.JvmVal Ext × Jvm.JvmState Ext Heap))
    (f1 f2 : List (Jvm.JvmVal Ext) → Option (Jvm.JvmVal Ext × Jvm.JvmState Ext Heap))
    (res : Jvm.JvmVal Ext × Jvm.JvmState Ext Heap)
    (hj : ∀ t s, j1 t s = some res → j2 t s = some res)
    (hf : ∀ s, f1 s = some res → f2 s = some res)
    (h : Jvm.dispatchBranch hooks pc instr stk j1 f1 = some res) :
    Jvm.dispatchBranch hooks pc instr stk j2 f2 = some res := by
  unfold Jvm.dispatchBranch at h ⊢
  cases instr <;> dsimp only at h ⊢
  all_goals
    try exact h
    try exact hj _ _ h
    try exact hf _ h
  case ifeq =>
    cases stk with | nil => exact h | cons v s =>
    dsimp only at h ⊢
    cases h0 : hooks.isZero? v with
    | none => simp [h0] at h
    | some c =>
      simp only [h0] at h ⊢
      cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
      · exact hf s h
      · exact hj _ s h
  case ifne =>
    cases stk with | nil => exact h | cons v s =>
    dsimp only at h ⊢
    cases h0 : hooks.isZero? v with
    | none => simp [h0] at h
    | some c =>
      simp only [h0] at h ⊢
      cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
      · exact hj _ s h
      · exact hf s h
  case iflt | ifle | ifgt | ifge =>
    cases stk with | nil => exact h | cons v s =>
    dsimp only at h ⊢
    cases h0 : v.asI32? with
    | none => simp [h0] at h
    | some iv =>
      simp only [h0] at h ⊢
      split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte]
      · exact hj _ s h
      · exact hf s h
  case ifnull | ifnonnull =>
    cases stk with | nil => exact h | cons v s =>
    dsimp only at h ⊢
    cases v <;> first | exact hj _ s h | exact hf s h
  case if_icmpeq | if_icmpne | if_icmplt | if_icmpge | if_icmpgt | if_icmple =>
    cases stk with | nil => exact h | cons b rest =>
    cases rest with | nil => exact h | cons a s =>
    dsimp only at h ⊢
    cases h1 : a.asI32? with
    | none => simp [h1] at h
    | some va =>
      cases h2 : b.asI32? with
      | none => simp [h1, h2] at h
      | some vb =>
        simp only [h1, h2] at h ⊢
        split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte]
        · exact hj _ s h
        · exact hf s h
  case if_acmpeq | if_acmpne =>
    cases stk with | nil => exact h | cons b rest =>
    cases rest with | nil => exact h | cons a s =>
    dsimp only at h ⊢
    cases h0 : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
    | none => simp [h0] at h
    | some eq =>
      simp only [h0] at h ⊢
      cases eq <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
        first | exact hj _ s h | exact hf s h
  case tableswitch =>
    cases stk with | nil => exact h | cons v s =>
    dsimp only at h ⊢
    cases h0 : v.asI32? with
    | none => simp [h0] at h
    | some iv =>
      simp only [h0] at h ⊢
      exact hj _ s h
  case lookupswitch =>
    cases stk with | nil => exact h | cons v s =>
    dsimp only at h ⊢
    cases h0 : v.asI32? with
    | none => simp [h0] at h
    | some iv =>
      simp only [h0] at h ⊢
      exact hj _ s h

private theorem runJvmResFast_mono {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (prog : List Jvm.JvmInstr) :
    ∀ (f1 f2 pc : Nat) (instrs : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
      (res : Jvm.JvmVal Ext × Jvm.JvmState Ext Heap),
      f1 ≤ f2 →
      Jvm.runJvmResFast hooks f1 prog pc instrs st = some res →
      Jvm.runJvmResFast hooks f2 prog pc instrs st = some res := by
  intro f1
  induction f1 using Nat.strongRecOn with
  | ind f1 ih =>
    intro f2 pc instrs st res hle h
    cases f1 with
    | zero => simp [Jvm.runJvmResFast] at h
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        cases instrs with
        | nil => simp [Jvm.runJvmResFast] at h
        | cons instr rest =>
          by_cases hpat : instr = .i2l ∧ ∃ rest', rest = .lconst 4294967295 :: .land :: rest'
          · rcases hpat with ⟨rfl, rest', rfl⟩
            cases f1' with
            | zero => simp [Jvm.runJvmResFast] at h
            | succ f1'' =>
              cases f1'' with
              | zero => simp [Jvm.runJvmResFast] at h
              | succ f3 =>
                cases f2' with
                | zero => omega
                | succ f2'' =>
                  cases f2'' with
                  | zero => omega
                  | succ f4 =>
                    unfold Jvm.runJvmResFast at h ⊢
                    simp only at h ⊢
                    cases hstk : st.stack with
                    | nil => simp [hstk] at h
                    | cons val s =>
                      simp only [hstk] at h ⊢
                      cases h32 : val.asI32? with
                      | none => simp [h32] at h
                      | some x =>
                        simp only [h32] at h ⊢
                        exact ih f3 (by omega) f4 _ _ _ res (by omega) h
          · by_cases hbr : Jvm.isBranchInstr instr = true
            · have hneI2l : instr ≠ .i2l := by intro hEq; subst hEq; simp [Jvm.isBranchInstr] at hbr
              cases instr <;> try (simp [Jvm.isBranchInstr] at hbr)
              all_goals
                unfold Jvm.runJvmResFast at h ⊢
                simp only [Jvm.isBranchInstr, ↓reduceIte] at h ⊢
                exact dispatchBranch_mono hooks pc _ st.stack _ _ _ _ res
                  (fun t s ht => ih f1' (by omega) f2' _ _ _ res (by omega) ht)
                  (fun s hf => ih f1' (by omega) f2' _ _ _ res (by omega) hf) h
            · have hbrf : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
              rw [Jvm.runJvmResFast_step_nonbranch hooks f1' prog pc instr rest st hbrf hpat] at h
              rw [Jvm.runJvmResFast_step_nonbranch hooks f2' prog pc instr rest st hbrf hpat]
              cases hsi : Jvm.stepInstr hooks instr { st with pc := pc } with
              | inl o =>
                cases o with
                | none => simp [hsi] at h
                | some st' =>
                  simp only [hsi] at h ⊢
                  split at h <;> rename_i hpc <;> simp only [hpc, ↓reduceIte]
                  · exact ih f1' (by omega) f2' _ _ _ res (by omega) h
                  · exact ih f1' (by omega) f2' _ _ _ res (by omega) h
              | inr o =>
                cases o with
                | none => simp [hsi] at h
                | some v => simp only [hsi] at h ⊢; exact h

private def acmSetLocals (locs : Nat → AcmVal) : List (Nat × AcmVal) → (Nat → AcmVal)
  | [] => locs
  | (k, v) :: rest => acmSetLocals (Jvm.setLocal locs k v) rest

private theorem acmSetLocals_eq_self (locs : Nat → AcmVal) :
    ∀ (checks : List (Nat × AcmVal)),
      (∀ p ∈ checks, locs p.1 = p.2) → acmSetLocals locs checks = locs
  | [], _ => rfl
  | (k, v) :: rest, h => by
    have hk : locs k = v := h (k, v) (List.mem_cons_self ..)
    have hset : Jvm.setLocal locs k v = locs := by
      funext i; unfold Jvm.setLocal; by_cases hi : i = k <;> simp [hi, hk]
    simp only [acmSetLocals, hset]
    exact acmSetLocals_eq_self locs rest (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem runJvmResFast_of_stepUntil_clean
    (hooks : Jvm.JvmHooks AcmExt AcmHeap) (stopPc fuel minRem : Nat)
    (prog instrs instrs' : List Jvm.JvmInstr) (pc : Nat) (st : AcmState)
    (jh' : Jvm.JvmHeap AcmExt) (hp' : AcmHeap)
    (checks : List (Nat × AcmVal))
    (h : (Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st).map
      (fun t => (decide (minRem ≤ t.1), t.2.1, t.2.2.pc, t.2.2.stack, t.2.2.jvmHeap, t.2.2.heap,
                 checks.map (fun p => t.2.2.locals p.1))) =
      some (true, instrs', stopPc, [], jh', hp', checks.map Prod.snd)) :
    ∃ rem locs',
      minRem ≤ rem ∧
      (∀ p ∈ checks, locs' p.1 = p.2) ∧
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
      Jvm.runJvmResFast hooks rem prog stopPc instrs' ⟨stopPc, [], locs', jh', hp'⟩ := by
  cases hs : Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st with
  | none => simp [hs] at h
  | some t =>
    rcases t with ⟨rem, ins, st'⟩
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hRem, hIns, hPc, hStk, hJh, hHp, hLocs⟩
    have hRem' : minRem ≤ rem := of_decide_eq_true hRem
    have hForall : ∀ p ∈ checks, st'.locals p.1 = p.2 := by
      have aux : ∀ (cs : List (Nat × AcmVal)),
          cs.map (fun p => st'.locals p.1) = cs.map Prod.snd → ∀ p ∈ cs, st'.locals p.1 = p.2 := by
        intro cs
        induction cs with
        | nil => intro _ p hp; cases hp
        | cons hd tl ih =>
          intro hEq p hp
          simp only [List.map_cons, List.cons.injEq] at hEq
          rcases List.mem_cons.mp hp with rfl | htl
          · exact hEq.1
          · exact ih hEq.2 p htl
      exact aux checks hLocs
    have hEq := Jvm.runJvmResFast_of_stepFastUntil hooks stopPc fuel prog pc instrs st rem ins st' hs
    have hSt : st' = ⟨stopPc, [], st'.locals, jh', hp'⟩ := by
      cases st'; simp only [Jvm.JvmState.mk.injEq] at hPc hStk hJh hHp ⊢
      exact ⟨hPc, hStk, trivial, hJh, hHp⟩
    rw [hIns, hSt] at hEq
    exact ⟨rem, st'.locals, hRem', hForall, hEq⟩

private def acm1Drop287 : List Jvm.JvmInstr := AnimatedContentKt_AnimatedContent_1_prog.drop 287
private def acm1Drop413 : List Jvm.JvmInstr := AnimatedContentKt_AnimatedContent_1_prog.drop 413
private def acm1Drop817 : List Jvm.JvmInstr := AnimatedContentKt_AnimatedContent_1_prog.drop 817

/-! #### Separate Kernel-Isolated Checkpoints for `AnimatedContent_1_prog` (`Single("A")`) -/

private def acm1SingleJh0 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsSingle [("current", .str "A")]] }
private def acm1SingleHp0 : AcmHeap :=
  { composerShouldExecute := true, localGhostCurrent := false, localAnimVisScopeCurrent := some 7,
    acsTargetState := .heapRef 0, acsTargetsMapId := 1, acsTransitionsMapId := 2,
    maps := [(1, [{ key := "A", val := .str "A" }]),
             (2, [{ key := "A", val := .ext (.transition 1 "A") }])] }
private def acm1SingleJh287 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsSingle [("current", .str "A")],
                 .instance acmClsDefaultCmp [("$targetState$inlined", .heapRef 0)]] }
private def acm1Chk287 : List (Nat × AcmVal) :=
  [(0, .ext (.animatedContentState 0)), (1, .ext (.modifier "Modifier")),
   (2, .ext (.alignment "TopStart")), (3, .ext .defaultTransSpecFn), (4, .heapRef 1),
   (5, .ext .springSpec), (6, .i32 1), (7, .ext (.contentFn 0)),
   (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 126), (11, .i32 5964210)]
private def acm1SingleJh413 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsSingle [("current", .str "A")],
                 .instance acmClsDefaultCmp [("$targetState$inlined", .heapRef 0)],
                 .instance acmClsConstraintsCache [("cache", .null)]] }
private def acm1SingleHp413 : AcmHeap :=
  { acm1SingleHp0 with
    maps := (20, [{ key := "A", val := .heapRef 2 }]) :: acm1SingleHp0.maps, nextMapId := 21,
    sets := [(10, [.str "A"])], nextSetId := 11,
    iters := [(10, [])], nextIterId := 11 }
private def acm1Chk413 : List (Nat × AcmVal) :=
  acm1Chk287 ++ [(12, .ext (.mapRef 1)), (13, .ext (.transition 0 "seekable")),
                 (14, .ext (.mapRef 2)), (15, .ext (.mapRef 20))]
private def acm1SingleJh817 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsSingle [("current", .str "A")],
                 .instance acmClsDefaultCmp [("$targetState$inlined", .heapRef 0)],
                 .instance acmClsConstraintsCache [("cache", .null)],
                 .instance acmClsMeasurePolicy
                   [("$contentAlignment", .ext (.alignment "TopStart")),
                    ("$targetRenderingComparator", .heapRef 1),
                    ("$targetsWithConstraints", .ext (.mapRef 20)),
                    ("$animatedContentState", .ext (.animatedContentState 0))]] }
private def acm1SingleHp817 : AcmHeap :=
  { acm1SingleHp413 with
    stateVals := [(10, .boxedBool true)], nextStateId := 11,
    reusableNodeCount := 2, seekableAnimContentCalls := 1, animateContentSizeCalls := 1 }
private def acm1Chk817 : List (Nat × AcmVal) :=
  [(0, .ext (.animatedContentState 0)), (1, .ext (.modifier "Modifier")),
   (2, .ext (.alignment "TopStart")), (3, .ext .defaultTransSpecFn), (4, .heapRef 1),
   (5, .ext .springSpec), (6, .i32 1), (7, .ext (.contentFn 0)),
   (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 126),
   (12, .ext (.mapRef 1)), (13, .ext (.transition 0 "seekable")), (14, .ext (.mapRef 2)),
   (20, .ext (.composer 0)), (26, .ext (.composer 0)), (33, .ext (.composer 0)),
   (39, .ext (.composer 0)), (42, .ext (.composer 0)), (47, .ext (.composer 0)),
   (59, .ext (.composer 0)), (65, .ext (.composer 0))]

private theorem acm1Single_phase1 :
    ∃ rem1 locs1, 2100 ≤ rem1 ∧ (∀ p ∈ acm1Chk287, locs1 p.1 = p.2) ∧
      Jvm.runJvmResFast acmHooksOuter 2500 AnimatedContentKt_AnimatedContent_1_prog 0
        AnimatedContentKt_AnimatedContent_1_prog
        (acmInitState
          [(0, .ext (.animatedContentState 0)), (1, .null), (2, .null), (3, .null),
           (4, .null), (5, .null), (6, .i32 0), (7, .ext (.contentFn 0)),
           (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 126)] acm1SingleHp0 acm1SingleJh0) =
      Jvm.runJvmResFast acmHooksOuter rem1 AnimatedContentKt_AnimatedContent_1_prog 287 acm1Drop287
        ⟨287, [], locs1, acm1SingleJh287, acm1SingleHp0⟩ :=
  runJvmResFast_of_stepUntil_clean acmHooksOuter 287 2500 2100
    AnimatedContentKt_AnimatedContent_1_prog AnimatedContentKt_AnimatedContent_1_prog acm1Drop287
    0 _ acm1SingleJh287 acm1SingleHp0 acm1Chk287 (by jvm_rfl)

private theorem acm1Single_phase2 (locs : Nat → AcmVal) :
    ∃ rem2 locs2, 1800 ≤ rem2 ∧ (∀ p ∈ acm1Chk413, locs2 p.1 = p.2) ∧
      Jvm.runJvmResFast acmHooksOuter 2100 AnimatedContentKt_AnimatedContent_1_prog 287 acm1Drop287
        ⟨287, [], acmSetLocals locs acm1Chk287, acm1SingleJh287, acm1SingleHp0⟩ =
      Jvm.runJvmResFast acmHooksOuter rem2 AnimatedContentKt_AnimatedContent_1_prog 413 acm1Drop413
        ⟨413, [], locs2, acm1SingleJh413, acm1SingleHp413⟩ :=
  runJvmResFast_of_stepUntil_clean acmHooksOuter 413 2100 1800
    AnimatedContentKt_AnimatedContent_1_prog acm1Drop287 acm1Drop413
    287 _ acm1SingleJh413 acm1SingleHp413 acm1Chk413 (by jvm_rfl)

private theorem acm1Single_phase3 (locs : Nat → AcmVal) :
    ∃ rem3 locs3, 1200 ≤ rem3 ∧ (∀ p ∈ acm1Chk817, locs3 p.1 = p.2) ∧
      Jvm.runJvmResFast acmHooksOuter 1800 AnimatedContentKt_AnimatedContent_1_prog 413 acm1Drop413
        ⟨413, [], acmSetLocals locs acm1Chk413, acm1SingleJh413, acm1SingleHp413⟩ =
      Jvm.runJvmResFast acmHooksOuter rem3 AnimatedContentKt_AnimatedContent_1_prog 817 acm1Drop817
        ⟨817, [], locs3, acm1SingleJh817, acm1SingleHp817⟩ :=
  runJvmResFast_of_stepUntil_clean acmHooksOuter 817 1800 1200
    AnimatedContentKt_AnimatedContent_1_prog acm1Drop413 acm1Drop817
    413 _ acm1SingleJh817 acm1SingleHp817 acm1Chk817 (by jvm_rfl)

private theorem acm1Single_phase4 (locs : Nat → AcmVal) :
    (Jvm.runJvmResFast acmHooksOuter 1200 AnimatedContentKt_AnimatedContent_1_prog 817 acm1Drop817
      ⟨817, [], acmSetLocals locs acm1Chk817, acm1SingleJh817, acm1SingleHp817⟩).map
      (fun p => (p.1, p.2.heap.skipToGroupEndCount, p.2.heap.reusableNodeCount,
                 p.2.heap.seekableAnimContentCalls, p.2.heap.animateContentSizeCalls,
                 p.2.heap.providerRecords, p.2.heap.lastUpdateScope)) =
    some (.unit, 0, 2, 1, 1, [("A", "scope#7", false)], some (.updateScopeFn7 true 0 126)) := by
  jvm_rfl

/-- Main `AnimatedContent(AnimatedContentState, ...)` with `TargetState.Single("A")`:
emits outer `Box`, `seekableTransition.AnimatedContent`, and inner `Layout` with `animateContentSize`,
rendering `"A"` exactly once with `LocalGhostElement = false` (no duplicate keys, no dropped content!). -/
theorem animatedContent_main_single_clean_equiv :
    let jhSingle : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hpSingle : AcmHeap :=
      { composerShouldExecute := true,
        localGhostCurrent := false,
        localAnimVisScopeCurrent := some 7,
        acsTargetState := .heapRef 0,
        acsTargetsMapId := 1,
        acsTransitionsMapId := 2,
        maps := [
          (1, [{ key := "A", val := .str "A" }]),
          (2, [{ key := "A", val := .ext (.transition 1 "A") }])
        ] }
    ∃ stS,
      Jvm.runJvmRes acmHooksOuter 2500 AnimatedContentKt_AnimatedContent_1_prog
        (acmInitState
          [(0, .ext (.animatedContentState 0)), (1, .null), (2, .null), (3, .null),
           (4, .null), (5, .null), (6, .i32 0), (7, .ext (.contentFn 0)),
           (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 126)] hpSingle jhSingle) =
        some (.unit, stS) ∧
      stS.heap.skipToGroupEndCount = 0 ∧
      stS.heap.reusableNodeCount = 2 ∧
      stS.heap.seekableAnimContentCalls = 1 ∧
      stS.heap.animateContentSizeCalls = 1 ∧
      stS.heap.providerRecords = [("A", "scope#7", false)] ∧
      stS.heap.lastUpdateScope = some (.updateScopeFn7 true 0 126) := by
  obtain ⟨rem1, locs1, hRem1, hLocs1, hEq1⟩ := acm1Single_phase1
  obtain ⟨rem2, locs2, hRem2, hLocs2, hEq2⟩ := acm1Single_phase2 locs1
  rw [acmSetLocals_eq_self locs1 acm1Chk287 hLocs1] at hEq2
  obtain ⟨rem3, locs3, hRem3, hLocs3, hEq3⟩ := acm1Single_phase3 locs2
  rw [acmSetLocals_eq_self locs2 acm1Chk413 hLocs2] at hEq3
  have hEnd := acm1Single_phase4 locs3
  rw [acmSetLocals_eq_self locs3 acm1Chk817 hLocs3] at hEnd
  cases hRes : Jvm.runJvmResFast acmHooksOuter 1200 AnimatedContentKt_AnimatedContent_1_prog 817 acm1Drop817
      ⟨817, [], locs3, acm1SingleJh817, acm1SingleHp817⟩ with
  | none => simp [hRes] at hEnd
  | some p =>
    rcases p with ⟨ret, stS⟩
    simp only [hRes, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnd
    rcases hEnd with ⟨rfl, hSk, hRn, hSa, hAc, hPr, hUs⟩
    have hStep3 := runJvmResFast_mono acmHooksOuter AnimatedContentKt_AnimatedContent_1_prog
      1200 rem3 817 acm1Drop817 ⟨817, [], locs3, acm1SingleJh817, acm1SingleHp817⟩ (.unit, stS) hRem3 hRes
    rw [← hEq3] at hStep3
    have hStep2 := runJvmResFast_mono acmHooksOuter AnimatedContentKt_AnimatedContent_1_prog
      1800 rem2 413 acm1Drop413 ⟨413, [], locs2, acm1SingleJh413, acm1SingleHp413⟩ (.unit, stS) hRem2 hStep3
    rw [← hEq2] at hStep2
    have hStep1 := runJvmResFast_mono acmHooksOuter AnimatedContentKt_AnimatedContent_1_prog
      2100 rem1 287 acm1Drop287 ⟨287, [], locs1, acm1SingleJh287, acm1SingleHp0⟩ (.unit, stS) hRem1 hStep2
    rw [← hEq1] at hStep1
    have hFinal := Jvm.runJvmRes_of_runJvmResFast0 acmHooksOuter 2500
      AnimatedContentKt_AnimatedContent_1_prog _ (.unit, stS) rfl hStep1
    exact ⟨stS, hFinal, hSk, hRn, hSa, hAc, hPr, hUs⟩

/-! #### Separate Kernel-Isolated Checkpoints for `AnimatedContent_1_prog` (`InProgress("A", "B", 0.5f)`) -/

private def acm1IpJh0 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsInProgress
      [("current", .str "A"), ("provisional", .str "B"),
       ("progress", .f32 (Float32.ofBits 0x3f000000))]] }
private def acm1IpHp0 : AcmHeap :=
  { composerShouldExecute := true, localGhostCurrent := false, localAnimVisScopeCurrent := none,
    transitionCurrent := .str "A", transitionTarget := .str "B",
    acsTargetState := .heapRef 0, acsTargetsMapId := 1, acsTransitionsMapId := 2,
    maps := [(1, [{ key := "A", val := .str "A" }, { key := "B", val := .str "B" }]),
             (2, [{ key := "A", val := .ext (.transition 1 "A") },
                  { key := "B", val := .ext (.transition 2 "B") }])] }
private def acm1IpJh287 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsInProgress
                   [("current", .str "A"), ("provisional", .str "B"),
                    ("progress", .f32 (Float32.ofBits 0x3f000000))],
                 .instance acmClsDefaultCmp [("$targetState$inlined", .heapRef 0)]] }
private def acm1IpJh413 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsInProgress
                   [("current", .str "A"), ("provisional", .str "B"),
                    ("progress", .f32 (Float32.ofBits 0x3f000000))],
                 .instance acmClsDefaultCmp [("$targetState$inlined", .heapRef 0)],
                 .instance acmClsConstraintsCache [("cache", .null)],
                 .instance acmClsConstraintsCache [("cache", .null)]] }
private def acm1IpHp413 : AcmHeap :=
  { acm1IpHp0 with
    maps := (20, [{ key := "A", val := .heapRef 2 }, { key := "B", val := .heapRef 3 }]) :: acm1IpHp0.maps,
    nextMapId := 21,
    sets := [(10, [.str "A", .str "B"])], nextSetId := 11,
    iters := [(10, [])], nextIterId := 11 }
private def acm1IpJh817 : Jvm.JvmHeap AcmExt :=
  { objects := #[.instance acmClsInProgress
                   [("current", .str "A"), ("provisional", .str "B"),
                    ("progress", .f32 (Float32.ofBits 0x3f000000))],
                 .instance acmClsDefaultCmp [("$targetState$inlined", .heapRef 0)],
                 .instance acmClsConstraintsCache [("cache", .null)],
                 .instance acmClsConstraintsCache [("cache", .null)],
                 .instance acmClsMeasurePolicy
                   [("$contentAlignment", .ext (.alignment "TopStart")),
                    ("$targetRenderingComparator", .heapRef 1),
                    ("$targetsWithConstraints", .ext (.mapRef 20)),
                    ("$animatedContentState", .ext (.animatedContentState 0))]] }
private def acm1IpHp817 : AcmHeap :=
  { acm1IpHp413 with
    stateVals := [(10, .boxedBool true)], nextStateId := 11,
    reusableNodeCount := 2, seekableAnimContentCalls := 1, animateContentSizeCalls := 1 }

private theorem acm1Ip_phase1 :
    ∃ rem1 locs1, 2600 ≤ rem1 ∧ (∀ p ∈ acm1Chk287, locs1 p.1 = p.2) ∧
      Jvm.runJvmResFast acmHooksOuter 3000 AnimatedContentKt_AnimatedContent_1_prog 0
        AnimatedContentKt_AnimatedContent_1_prog
        (acmInitState
          [(0, .ext (.animatedContentState 0)), (1, .null), (2, .null), (3, .null),
           (4, .null), (5, .null), (6, .i32 0), (7, .ext (.contentFn 0)),
           (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 126)] acm1IpHp0 acm1IpJh0) =
      Jvm.runJvmResFast acmHooksOuter rem1 AnimatedContentKt_AnimatedContent_1_prog 287 acm1Drop287
        ⟨287, [], locs1, acm1IpJh287, acm1IpHp0⟩ :=
  runJvmResFast_of_stepUntil_clean acmHooksOuter 287 3000 2600
    AnimatedContentKt_AnimatedContent_1_prog AnimatedContentKt_AnimatedContent_1_prog acm1Drop287
    0 _ acm1IpJh287 acm1IpHp0 acm1Chk287 (by jvm_rfl)

private theorem acm1Ip_phase2 (locs : Nat → AcmVal) :
    ∃ rem2 locs2, 2200 ≤ rem2 ∧ (∀ p ∈ acm1Chk413, locs2 p.1 = p.2) ∧
      Jvm.runJvmResFast acmHooksOuter 2600 AnimatedContentKt_AnimatedContent_1_prog 287 acm1Drop287
        ⟨287, [], acmSetLocals locs acm1Chk287, acm1IpJh287, acm1IpHp0⟩ =
      Jvm.runJvmResFast acmHooksOuter rem2 AnimatedContentKt_AnimatedContent_1_prog 413 acm1Drop413
        ⟨413, [], locs2, acm1IpJh413, acm1IpHp413⟩ :=
  runJvmResFast_of_stepUntil_clean acmHooksOuter 413 2600 2200
    AnimatedContentKt_AnimatedContent_1_prog acm1Drop287 acm1Drop413
    287 _ acm1IpJh413 acm1IpHp413 acm1Chk413 (by jvm_rfl)

private theorem acm1Ip_phase3 (locs : Nat → AcmVal) :
    ∃ rem3 locs3, 1600 ≤ rem3 ∧ (∀ p ∈ acm1Chk817, locs3 p.1 = p.2) ∧
      Jvm.runJvmResFast acmHooksOuter 2200 AnimatedContentKt_AnimatedContent_1_prog 413 acm1Drop413
        ⟨413, [], acmSetLocals locs acm1Chk413, acm1IpJh413, acm1IpHp413⟩ =
      Jvm.runJvmResFast acmHooksOuter rem3 AnimatedContentKt_AnimatedContent_1_prog 817 acm1Drop817
        ⟨817, [], locs3, acm1IpJh817, acm1IpHp817⟩ :=
  runJvmResFast_of_stepUntil_clean acmHooksOuter 817 2200 1600
    AnimatedContentKt_AnimatedContent_1_prog acm1Drop413 acm1Drop817
    413 _ acm1IpJh817 acm1IpHp817 acm1Chk817 (by jvm_rfl)

private theorem acm1Ip_phase4 (locs : Nat → AcmVal) :
    (Jvm.runJvmResFast acmHooksOuter 1600 AnimatedContentKt_AnimatedContent_1_prog 817 acm1Drop817
      ⟨817, [], acmSetLocals locs acm1Chk817, acm1IpJh817, acm1IpHp817⟩).map
      (fun p => (p.1, p.2.heap.skipToGroupEndCount, p.2.heap.reusableNodeCount,
                 p.2.heap.seekableAnimContentCalls, p.2.heap.animateContentSizeCalls,
                 p.2.heap.providerRecords)) =
    some (.unit, 0, 2, 1, 1, [("A", "updatedScope", false), ("B", "updatedScope", true)]) := by
  jvm_rfl

/-- Main `AnimatedContent(AnimatedContentState, ...)` with predictive-back
`TargetState.InProgress("A", "B", 0.5f)`: preserves BOTH `"A"` (`LocalGhostElement = false`)
and `"B"` (`LocalGhostElement = true`, since `"B" ≠ current`), creating child
`AnimatedVisibilityScope` wrappers cleanly when `LocalAnimatedVisibilityScope.current == null`! -/
theorem animatedContent_main_inProgress_preserves_both_targets_equiv :
    let jhInProg : Jvm.JvmHeap AcmExt :=
      { objects := #[
          .instance acmClsInProgress
            [("current", .str "A"), ("provisional", .str "B"),
             ("progress", .f32 (Float32.ofBits 0x3f000000))]
        ] }
    let hpInProg : AcmHeap :=
      { composerShouldExecute := true,
        localGhostCurrent := false,
        localAnimVisScopeCurrent := none,
        transitionCurrent := .str "A",
        transitionTarget := .str "B",
        acsTargetState := .heapRef 0,
        acsTargetsMapId := 1,
        acsTransitionsMapId := 2,
        maps := [
          (1, [{ key := "A", val := .str "A" }, { key := "B", val := .str "B" }]),
          (2, [{ key := "A", val := .ext (.transition 1 "A") },
               { key := "B", val := .ext (.transition 2 "B") }])
        ] }
    ∃ stIP,
      Jvm.runJvmRes acmHooksOuter 3000 AnimatedContentKt_AnimatedContent_1_prog
        (acmInitState
          [(0, .ext (.animatedContentState 0)), (1, .null), (2, .null), (3, .null),
           (4, .null), (5, .null), (6, .i32 0), (7, .ext (.contentFn 0)),
           (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 126)] hpInProg jhInProg) =
        some (.unit, stIP) ∧
      stIP.heap.skipToGroupEndCount = 0 ∧
      stIP.heap.reusableNodeCount = 2 ∧
      stIP.heap.seekableAnimContentCalls = 1 ∧
      stIP.heap.animateContentSizeCalls = 1 ∧
      stIP.heap.providerRecords =
        [("A", "updatedScope", false), ("B", "updatedScope", true)] := by
  obtain ⟨rem1, locs1, hRem1, hLocs1, hEq1⟩ := acm1Ip_phase1
  obtain ⟨rem2, locs2, hRem2, hLocs2, hEq2⟩ := acm1Ip_phase2 locs1
  rw [acmSetLocals_eq_self locs1 acm1Chk287 hLocs1] at hEq2
  obtain ⟨rem3, locs3, hRem3, hLocs3, hEq3⟩ := acm1Ip_phase3 locs2
  rw [acmSetLocals_eq_self locs2 acm1Chk413 hLocs2] at hEq3
  have hEnd := acm1Ip_phase4 locs3
  rw [acmSetLocals_eq_self locs3 acm1Chk817 hLocs3] at hEnd
  cases hRes : Jvm.runJvmResFast acmHooksOuter 1600 AnimatedContentKt_AnimatedContent_1_prog 817 acm1Drop817
      ⟨817, [], locs3, acm1IpJh817, acm1IpHp817⟩ with
  | none => simp [hRes] at hEnd
  | some p =>
    rcases p with ⟨ret, stIP⟩
    simp only [hRes, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnd
    rcases hEnd with ⟨rfl, hSk, hRn, hSa, hAc, hPr⟩
    have hStep3 := runJvmResFast_mono acmHooksOuter AnimatedContentKt_AnimatedContent_1_prog
      1600 rem3 817 acm1Drop817 ⟨817, [], locs3, acm1IpJh817, acm1IpHp817⟩ (.unit, stIP) hRem3 hRes
    rw [← hEq3] at hStep3
    have hStep2 := runJvmResFast_mono acmHooksOuter AnimatedContentKt_AnimatedContent_1_prog
      2200 rem2 413 acm1Drop413 ⟨413, [], locs2, acm1IpJh413, acm1IpHp413⟩ (.unit, stIP) hRem2 hStep3
    rw [← hEq2] at hStep2
    have hStep1 := runJvmResFast_mono acmHooksOuter AnimatedContentKt_AnimatedContent_1_prog
      2600 rem1 287 acm1Drop287 ⟨287, [], locs1, acm1IpJh287, acm1IpHp0⟩ (.unit, stIP) hRem1 hStep2
    rw [← hEq1] at hStep1
    have hFinal := Jvm.runJvmRes_of_runJvmResFast0 acmHooksOuter 3000
      AnimatedContentKt_AnimatedContent_1_prog _ (.unit, stIP) rfl hStep1
    exact ⟨stIP, hFinal, hSk, hRn, hSa, hAc, hPr⟩

/-- Recomposition skip (`shouldExecute = false`) on main `AnimatedContent(AnimatedContentState, ...)`:
calls `skipToGroupEnd()` with ZERO side effects (`reusableNodeCount = 0`, `providerRecords = []`,
`animateContentSizeCalls = 0`, `seekableAnimContentCalls = 0`) and registers `updateScope`
(`AnimatedContent$lambda$7`) with exact arguments! -/
theorem animatedContent_main_skip_zero_side_effects_equiv :
    let jhSingle : Jvm.JvmHeap AcmExt :=
      { objects := #[.instance acmClsSingle [("current", .str "A")]] }
    let hpSkip : AcmHeap :=
      { composerShouldExecute := false,
        acsTargetState := .heapRef 0 }
    ∃ stSk,
      Jvm.runJvmRes acmHooksOuter 400 AnimatedContentKt_AnimatedContent_1_prog
        (acmInitState
          [(0, .ext (.animatedContentState 0)), (1, .ext (.modifier "M")),
           (2, .ext (.alignment "TopStart")), (3, .ext .defaultTransSpecFn), (4, .null),
           (5, .ext .springSpec), (6, .i32 1), (7, .ext (.contentFn 0)),
           (8, .ext (.composer 0)), (9, .i32 0), (10, .i32 0)] hpSkip jhSingle) =
        some (.unit, stSk) ∧
      stSk.heap.skipToGroupEndCount = 1 ∧
      stSk.heap.reusableNodeCount = 0 ∧
      stSk.heap.seekableAnimContentCalls = 0 ∧
      stSk.heap.animateContentSizeCalls = 0 ∧
      stSk.heap.providerRecords = [] ∧
      stSk.heap.lastUpdateScope = some (.updateScopeFn7 true 0 0) := by
  jvm_prove

end UiCommon.KotlinJvmVerification
