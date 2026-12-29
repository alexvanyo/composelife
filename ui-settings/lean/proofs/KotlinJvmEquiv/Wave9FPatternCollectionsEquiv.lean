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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Wave 9F Part 6: `PatternCollectionsUiKt` & `ComposableSingletons$PatternCollectionsUiKt` (82 lifted methods)
    Covers `PatternCollectionsUi` (both overloads), `PatternCollection`, `AddPatternCollection`,
    all coroutine/SuspendLambda/ContinuationImpl/method-reference inner classes, `snapshotFlow` +
    `$$inlined$map$1` Flow transformation, `onDispose`, and `ComposableSingletons$PatternCollectionsUiKt`. -/

/-- Domain extension values for Wave 9F Part 6 (`PatternCollectionsUi`). -/
inductive W9fPcExt where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | unitObj
  | modifier (tags : List String)
  | alignment (name : String)
  | arrangement (name : String)
  | uiNodeCompanion
  | uiNodeProp (name : String)
  | measurePolicy (name : String)
  | boxScope
  | colScope
  | rowScope
  | animVisScope
  | tooltipScope
  | tooltipDefaults
  | tooltipAnchorCompanion
  | tooltipPosProvider
  | tooltipState
  | materialTheme
  | colorScheme
  | typography
  | textStyle (name : String)
  | iconsInstance
  | iconsFilled
  | imageVector (name : String)
  | imeActionCompanion
  | keyboardTypeCompanion
  | textFieldLineLimitsSingle
  | textFieldStateSaver
  | textFieldState
  | localLifecycleOwner
  | lifecycleOwner
  | lifecycleStateStarted
  | stringsSingleton
  | paramStr (key : String)
  | repo
  | clock
  | tzHolder
  | timeZone
  | instant (tag : String)
  | dtUnitCompanion
  | dtUnit (name : String)
  | dtPeriod
  | pairUnitPeriod (unitName : String)
  | pcId (id : UInt64)
  | patternCollection (id : UInt64)
  | resLoading
  | resFailure
  | resSuccess (ids : List UInt64)
  | pcList (ids : List UInt64)
  | idSet (ids : List UInt64)
  | entrySet (mapId : Nat)
  | valuesCol (mapId : Nat)
  | mapObj (mapId : Nat)
  | mapEntry (keyId : UInt64) (valTag : Nat) (isIdle : Bool) (target : Bool)
  | mapEntryPc (keyId : UInt64) (pcId : UInt64)
  | iterId (id : Nat)
  | mutStatePrevMap
  | mutStatePc
  | flowObj (tag : String)
  | collectorObj
  | urlObj
  | listObj
  | emptyCoroutineContext
  | coroutineScope
  | coroutineSuspended
  | continuation
  | jobObj
  | dispEffectScope
  | onDeleteFn
  | addFn
  | delFn
  | boxedBoolVal (b : Bool)
  | csSingleton
  | lam (tag : String)
  | composableLam (key : UInt32)
  deriving Repr, Inhabited

abbrev W9fPcVal := Jvm.JvmVal W9fPcExt

/-- Verification heap for Wave 9F Part 6. -/
structure W9fPcHeap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  repoStateIsSuccess : Bool := true
  pcHasLastSuccess : Bool := true
  pcHasLastUnsuccess : Bool := true
  pcHasFailureMsg : Bool := true
  pcIsSynchronizing : Bool := true
  periodUnit : String := "DAY"
  textFieldText : String := "https://example.com/patterns.json"
  parseUrlValid : Bool := true
  maps : List (Nat × List (UInt64 × W9fPcVal)) := []
  nextMapId : Nat := 0
  iters : List (Nat × List W9fPcVal) := []
  nextIterId : Nat := 0
  prevMapId : Nat := 0
  storedPcId : UInt64 := 1
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  emittedTexts : List String := []
  emittedDividers : Nat := 0
  emittedCards : Nat := 0
  emittedIcons : Nat := 0
  emittedIconButtons : Nat := 0
  emittedButtons : Nat := 0
  emittedButtonEnabled : Option Bool := none
  emittedTextFields : Nat := 0
  emittedTextFieldError : Option Bool := none
  emittedSpacers : Nat := 0
  emittedProgress : Nat := 0
  emittedTooltipBoxes : Nat := 0
  emittedPlainTooltips : Nat := 0
  emittedAnimContent : Nat := 0
  emittedAnimVis : Nat := 0
  emittedPatternCollection : Nat := 0
  emittedPatternCollectionsUiInner : Nat := 0
  emittedAddPatternCollection : Nat := 0
  launchedEffects : Nat := 0
  disposableEffects : Nat := 0
  launchedJobs : Nat := 0
  clearTextCalls : Nat := 0
  addPatternCalls : List String := []
  deletePatternCalls : List UInt64 := []
  observeCalls : Nat := 0
  repeatOnLifecycleCalls : Nat := 0
  targetUpdates : List Bool := []
  flowCollectCalls : Nat := 0
  collectorEmitCount : Nat := 0
  recomposedCalls : Nat := 0
  deriving Inhabited

abbrev W9fPcState := Jvm.JvmState W9fPcExt W9fPcHeap

private def w9fPcBeqRefExt : W9fPcExt → W9fPcExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .resLoading, .resLoading => some true
  | .resLoading, _ => some false
  | _, .resLoading => some false
  | .dtUnit a, .dtUnit b => some (a == b)
  | .pcId a, .pcId b => some (a == b)
  | _, _ => none

private def w9fPcInitState (slots : List (Nat × W9fPcVal))
    (hp : W9fPcHeap := {}) (jh : Jvm.JvmHeap W9fPcExt := {}) : W9fPcState :=
  Jvm.initJvmState slots .null hp jh

private def w9fPcBuildSlots : Nat → List W9fPcVal → List (Nat × W9fPcVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: w9fPcBuildSlots (idx + 1) vs

private def w9fPcPopArgs : Nat → List W9fPcVal → List W9fPcVal → Option (List W9fPcVal × List W9fPcVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => w9fPcPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def w9fPcInvoke (hooks : Jvm.JvmHooks W9fPcExt W9fPcHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (args : List W9fPcVal)
    (st : W9fPcState) (rest : List W9fPcVal) (pushRet : Bool := true) :
    Option W9fPcState ⊕ Option W9fPcVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fPcInitState (w9fPcBuildSlots 0 args) st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    let stk' := if pushRet then ret :: rest else rest
    .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9fPcAllocIter (hp : W9fPcHeap) (items : List W9fPcVal) : Nat × W9fPcHeap :=
  let id := hp.nextIterId
  (id, { hp with iters := (id, items) :: hp.iters, nextIterId := id + 1 })

private def w9fPcLookupIter? (hp : W9fPcHeap) (id : Nat) : Option (List W9fPcVal) :=
  (hp.iters.find? (fun p => p.1 == id)).map Prod.snd

private def w9fPcUpdateIter (hp : W9fPcHeap) (id : Nat) (rest : List W9fPcVal) : W9fPcHeap :=
  { hp with iters := hp.iters.map fun p => if p.1 == id then (id, rest) else p }

private def w9fPcAllocMap (hp : W9fPcHeap) (entries : List (UInt64 × W9fPcVal)) : Nat × W9fPcHeap :=
  let id := hp.nextMapId
  (id, { hp with maps := (id, entries) :: hp.maps, nextMapId := id + 1 })

private def w9fPcLookupMap (hp : W9fPcHeap) (id : Nat) : List (UInt64 × W9fPcVal) :=
  match hp.maps.find? (fun p => p.1 == id) with
  | some (_, es) => es
  | none => []

private def w9fPcUpdateMap (hp : W9fPcHeap) (id : Nat) (k : UInt64) (v : W9fPcVal) : W9fPcHeap :=
  { hp with maps := hp.maps.map fun p =>
      if p.1 == id then (id, (p.2.filter fun kv => kv.1 != k) ++ [(k, v)]) else p }

private def w9fPcResolveMapId (jh : Jvm.JvmHeap W9fPcExt) (v : W9fPcVal) : Option Nat :=
  match v with
  | .ext (.mapObj mid) => some mid
  | .heapRef _ =>
    match jh.readField? v "__mapId" with
    | some (.i32 n) => some n.toNat
    | _ => none
  | _ => none

private def w9fPcKeyToU64 : W9fPcVal → Option UInt64
  | .ext (.pcId k) => some k
  | .i64 k => some k
  | _ => none

private def w9fPcPopN (n : Nat) (stk : List W9fPcVal) : Option (List W9fPcVal) :=
  (w9fPcPopArgs n [] stk).map Prod.snd

/-- Level 0 hooks for `PatternCollectionsUiKt` and all inner classes. -/
def w9fPcHooks0 : Jvm.JvmHooks W9fPcExt W9fPcHeap where
  beqRefExt := w9fPcBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    (b == "java/util/Map" && a == "java/util/LinkedHashMap") ||
    (b == "com/alexvanyo/composelife/ui/util/TargetState" && a == "com/alexvanyo/composelife/ui/util/TargetState$Single") ||
    (b == "androidx/compose/runtime/DisposableEffectResult" &&
      a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$lambda$4$5$0$$inlined$onDispose$1") ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/reflect/KFunction") &&
      (a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$3$1")) ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/coroutines/Continuation") &&
      (a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$AddPatternCollection$1$add$1$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$2$1$3$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$3")) ||
    (b == "kotlinx/coroutines/flow/Flow" &&
      a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1") ||
    (b == "kotlinx/coroutines/flow/FlowCollector" &&
      a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2") ||
    (b == "kotlin/coroutines/Continuation" &&
      (a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1$invoke$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2$1"))
  stepNewClass := fun st cls =>
    if cls == "java/util/LinkedHashMap" then
      let (mid, hp') := w9fPcAllocMap st.heap []
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [("__mapId", .i32 mid.toUInt32)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh', heap := hp' })
    else
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/Applier", .applier => true
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure", .resFailure => true
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", .resSuccess _ => true
    | "kotlinx/datetime/DateTimeUnit", .dtUnit _ => true
    | "kotlinx/datetime/DateTimeUnit$DateBased", .dtUnit "DAY" => true
    | "kotlinx/datetime/DateTimeUnit$TimeBased", .dtUnit "HOUR" => true
    | "kotlinx/datetime/DateTimeUnit$TimeBased", .dtUnit "MINUTE" => true
    | "kotlinx/datetime/DateTimeUnit$TimeBased", .dtUnit "SECOND" => true
    | _, _ => false
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "androidx/compose/foundation/layout/BoxScope", .boxScope => some (.ext e)
    | "androidx/compose/foundation/layout/ColumnScope", .colScope => some (.ext e)
    | "androidx/compose/foundation/layout/RowScope", .rowScope => some (.ext e)
    | "androidx/compose/foundation/text/input/KeyboardActionHandler", .lam _ => some (.ext e)
    | "androidx/compose/foundation/text/input/TextFieldLineLimits", .textFieldLineLimitsSingle => some (.ext e)
    | "androidx/compose/foundation/text/input/TextFieldState", .textFieldState => some (.ext e)
    | "androidx/compose/runtime/CompositionLocal", .localLifecycleOwner => some (.ext e)
    | "androidx/compose/runtime/MutableState", .mutStatePrevMap => some (.ext e)
    | "androidx/compose/runtime/MutableState", .mutStatePc => some (.ext e)
    | "androidx/compose/runtime/State", .mutStatePrevMap => some (.ext e)
    | "androidx/compose/runtime/State", .mutStatePc => some (.ext e)
    | "androidx/compose/runtime/saveable/Saver", .textFieldStateSaver => some (.ext e)
    | "androidx/lifecycle/LifecycleOwner", .lifecycleOwner => some (.ext e)
    | "com/alexvanyo/composelife/data/PatternCollectionRepository", .repo => some (.ext e)
    | "com/alexvanyo/composelife/data/model/PatternCollection", .patternCollection _ => some (.ext e)
    | "com/alexvanyo/composelife/database/PatternCollectionId", .pcId _ => some (.ext e)
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", .resSuccess _ => some (.ext e)
    | "java/lang/Boolean", .boxedBoolVal _ => some (.ext e)
    | "java/lang/Iterable", .pcList _ => some (.ext e)
    | "java/lang/Iterable", .idSet _ => some (.ext e)
    | "java/lang/Iterable", .valuesCol _ => some (.ext e)
    | "java/util/Map", .mapObj _ => some (.ext e)
    | "java/util/Map$Entry", .mapEntry _ _ _ _ => some (.ext e)
    | "java/util/Map$Entry", .mapEntryPc _ _ => some (.ext e)
    | "kotlin/Unit", .unitObj => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => some (.ext e)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope => some (.ext e)
    | "kotlinx/coroutines/flow/Flow", .flowObj _ => some (.ext e)
    | "kotlinx/coroutines/flow/FlowCollector", .collectorObj => some (.ext e)
    | "kotlinx/datetime/DateTimePeriod", .dtPeriod => some (.ext e)
    | "kotlinx/datetime/DateTimeUnit", .dtUnit _ => some (.ext e)
    | "kotlinx/datetime/DateTimeUnit$DateBased", .dtUnit "DAY" => some (.ext e)
    | "kotlinx/datetime/DateTimeUnit$TimeBased", .dtUnit "HOUR" => some (.ext e)
    | "kotlinx/datetime/DateTimeUnit$TimeBased", .dtUnit "MINUTE" => some (.ext e)
    | "kotlinx/datetime/DateTimeUnit$TimeBased", .dtUnit "SECOND" => some (.ext e)
    | "kotlin/jvm/functions/Function0", .onDeleteFn => some (.ext e)
    | "kotlin/jvm/functions/Function0", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function1", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .addFn => some (.ext e)
    | "kotlin/jvm/functions/Function2", .delFn => some (.ext e)
    | "kotlin/jvm/functions/Function2", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .composableLam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .composableLam _ => some (.ext e)
    | "kotlin/reflect/KFunction", .lam _ => some (.ext e)
    | _, _ => none
  resolveStatic := fun st cls field _desc =>
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls with
      | "androidx/compose/ui/Modifier" => if field == "Companion" then some (.ext (.modifier [])) else none
      | "androidx/compose/ui/Alignment" => if field == "Companion" then some (.ext (.alignment "Companion")) else none
      | "androidx/compose/foundation/layout/Arrangement" => if field == "INSTANCE" then some (.ext (.arrangement "INSTANCE")) else none
      | "androidx/compose/foundation/layout/BoxScopeInstance" => if field == "INSTANCE" then some (.ext .boxScope) else none
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => if field == "INSTANCE" then some (.ext .colScope) else none
      | "androidx/compose/foundation/layout/RowScopeInstance" => if field == "INSTANCE" then some (.ext .rowScope) else none
      | "androidx/compose/ui/node/ComposeUiNode" => if field == "Companion" then some (.ext .uiNodeCompanion) else none
      | "androidx/compose/runtime/Composer" => if field == "Companion" then some (.ext .composerCompanion) else none
      | "androidx/compose/material3/MaterialTheme" => if field == "INSTANCE" then some (.ext .materialTheme) else none
      | "androidx/compose/material3/TooltipDefaults" => if field == "INSTANCE" then some (.ext .tooltipDefaults) else none
      | "androidx/compose/material3/TooltipAnchorPosition" => if field == "Companion" then some (.ext .tooltipAnchorCompanion) else none
      | "androidx/compose/material/icons/Icons" => if field == "INSTANCE" then some (.ext .iconsInstance) else none
      | "androidx/compose/ui/text/input/ImeAction" => if field == "Companion" then some (.ext .imeActionCompanion) else none
      | "androidx/compose/ui/text/input/KeyboardType" => if field == "Companion" then some (.ext .keyboardTypeCompanion) else none
      | "androidx/compose/foundation/text/input/TextFieldLineLimits$SingleLine" =>
        if field == "INSTANCE" then some (.ext .textFieldLineLimitsSingle) else none
      | "androidx/compose/foundation/text/input/TextFieldState$Saver" =>
        if field == "INSTANCE" then some (.ext .textFieldStateSaver) else none
      | "androidx/lifecycle/Lifecycle$State" =>
        if field == "STARTED" then some (.ext .lifecycleStateStarted) else none
      | "kotlinx/datetime/DateTimeUnit" =>
        if field == "Companion" then some (.ext .dtUnitCompanion) else none
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" =>
        if field == "INSTANCE" then some (.ext .resLoading) else none
      | "androidx/compose/animation/core/MutableTransitionState"
      | "com/alexvanyo/composelife/data/model/PatternCollection"
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString" =>
        if field == "$stable" then some (.i32 0) else none
      | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
      | "kotlin/coroutines/EmptyCoroutineContext" => if field == "INSTANCE" then some (.ext .emptyCoroutineContext) else none
      | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
        if field == "INSTANCE" then some (.ext .stringsSingleton) else none
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" =>
        if field == "INSTANCE" then some (.ext .csSingleton)
        else if field == "lambda$673269071" || field == "lambda$-551170435" ||
                field == "lambda$1258598531" || field == "lambda$239586676" ||
                field == "lambda$1025506369" then some .null
        else none
      | _ => none
  stepInvokeSpecial := fun st cls method _desc =>
    if method == "<init>" then
      match cls with
      | "java/lang/Object" | "kotlin/KotlinNothingValueException" =>
        match st.stack with
        | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "java/lang/IllegalStateException" =>
        match st.stack with
        | .str msg :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "message" (.str msg) })
        | _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match st.stack with
        | _ :: .i32 _ :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "label" (.i32 0) })
        | _ => .inr none
      | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
        match st.stack with
        | _ :: .heapRef addr :: rest =>
          let jh' := (st.jvmHeap.writeField addr "label" (.i32 0)).writeField addr "result" .null
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "kotlin/jvm/internal/AdaptedFunctionReference"
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match w9fPcPopArgs 7 [] st.stack with
        | some ([.heapRef addr, _, receiver, _, _, _, _], rest) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "receiver" receiver })
        | _ => .inr none
      | "androidx/compose/animation/core/MutableTransitionState" =>
        match st.stack with
        | .boxedBool initState :: .heapRef addr :: rest =>
          let jh' := (st.jvmHeap.writeField addr "isIdle" (.i32 1)).writeField addr "targetState" (.boxedBool initState)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
        match st.stack with
        | v :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "current" v })
        | _ => .inr none
      | "androidx/compose/foundation/text/KeyboardOptions" =>
        match w9fPcPopN 10 st.stack with
        | some rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | none => .inr none
      | "androidx/compose/foundation/text/input/TextFieldState" =>
        match w9fPcPopN 5 st.stack with
        | some rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | none => .inr none
      | "java/util/LinkedHashMap" =>
        match st.stack with
        | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | .i32 _ :: .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | _ => .inr none
    else .inr none
  stepInvokeInterface := fun st cls method _desc =>
    if method == "startRestartGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | _ => .inr none
    else if method == "changed" || method == "changedInstance" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.allChanged then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "shouldExecute" then
      match st.stack with
      | .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "skipToGroupEnd" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with updatedScopes := st.heap.updatedScopes + 1 } })
      | _ => .inr none
    else if method == "startReplaceGroup" || method == "updateRememberedValue" || method == "createNode" then
      match st.stack with
      | _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "startMovableGroup" then
      match st.stack with
      | _ :: .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "endReplaceGroup" || method == "endMovableGroup" || method == "startReusableNode" ||
            method == "useNode" || method == "endNode" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "rememberedValue" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    else if method == "getCurrentCompositionLocalMap" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | _ => .inr none
    else if method == "getApplier" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | _ => .inr none
    else if method == "getInserting" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "consume" then
      match st.stack with
      | .ext .localLifecycleOwner :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .lifecycleOwner :: rest })
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/foundation/layout/BoxScope" =>
        if method == "align" then
          match st.stack with
          | .ext (.alignment a) :: .ext (.modifier m) :: .ext .boxScope :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ["align:" ++ a])) :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/MutableState" | "androidx/compose/runtime/State" =>
        match method, st.stack with
        | "getValue", .ext .mutStatePrevMap :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mapObj st.heap.prevMapId) :: rest })
        | "getValue", .ext .mutStatePc :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.patternCollection st.heap.storedPcId) :: rest })
        | "setValue", mv :: .ext .mutStatePrevMap :: rest =>
          match w9fPcResolveMapId st.jvmHeap mv with
          | some mid =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with prevMapId := mid } })
          | none => .inr none
        | "setValue", .ext (.patternCollection pid) :: .ext .mutStatePc :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with storedPcId := pid } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/data/PatternCollectionRepository" =>
        match method, st.stack with
        | "getCollections", .ext .repo :: rest =>
          let r := if st.heap.repoStateIsSuccess then .ext (.resSuccess [1]) else .ext .resLoading
          .inl (some { st with pc := st.pc + 1, stack := r :: rest })
        | "observePatternCollections", _ :: .ext .repo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest,
                               heap := { st.heap with observeCalls := st.heap.observeCalls + 1 } })
        | "addPatternCollection-u-ZYzqg", _ :: .str url :: .ext .repo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                               heap := { st.heap with addPatternCalls := st.heap.addPatternCalls ++ [url] } })
        | "addPatternCollection-u-ZYzqg", _ :: .null :: .ext .repo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
        | "deletePatternCollection-C90Xh4g", _ :: .i64 pid :: .ext .repo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                               heap := { st.heap with deletePatternCalls := st.heap.deletePatternCalls ++ [pid] } })
        | _, _ => .inr none
      | "java/lang/CharSequence" =>
        if method == "length" then
          match st.stack with
          | .str s :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 s.length.toUInt32 :: rest })
          | _ => .inr none
        else .inr none
      | "java/util/Map" =>
        match method, st.stack with
        | "put", v :: k :: m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m, w9fPcKeyToU64 k with
          | some mid, some kid =>
            .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := w9fPcUpdateMap st.heap mid kid v })
          | _, _ => .inr none
        | "get", k :: m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m, w9fPcKeyToU64 k with
          | some mid, some kid =>
            let res := match (w9fPcLookupMap st.heap mid).find? (fun p => p.1 == kid) with
              | some (_, v) => v
              | none => .null
            .inl (some { st with pc := st.pc + 1, stack := res :: rest })
          | _, _ => .inr none
        | "containsKey", k :: m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m, w9fPcKeyToU64 k with
          | some mid, some kid =>
            let has := (w9fPcLookupMap st.heap mid).any (fun p => p.1 == kid)
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
          | _, _ => .inr none
        | "keySet", m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m with
          | some mid =>
            let keys := (w9fPcLookupMap st.heap mid).map Prod.fst
            .inl (some { st with pc := st.pc + 1, stack := .ext (.idSet keys) :: rest })
          | none => .inr none
        | "entrySet", m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m with
          | some mid =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.entrySet mid) :: rest })
          | none => .inr none
        | "values", m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m with
          | some mid =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valuesCol mid) :: rest })
          | none => .inr none
        | _, _ => .inr none
      | "java/util/Set" | "java/lang/Iterable" =>
        if method == "iterator" then
          match st.stack with
          | .ext (.pcList ids) :: rest =>
            let (id, hp') := w9fPcAllocIter st.heap (ids.map fun i => .ext (.patternCollection i))
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | .ext (.idSet ids) :: rest =>
            let (id, hp') := w9fPcAllocIter st.heap (ids.map fun i => .ext (.pcId i))
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | .ext (.valuesCol mid) :: rest =>
            let vals := (w9fPcLookupMap st.heap mid).map Prod.snd
            let (id, hp') := w9fPcAllocIter st.heap vals
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | .ext (.entrySet mid) :: rest =>
            let es := (w9fPcLookupMap st.heap mid).map fun (k, v) =>
              match v with
              | .heapRef addr =>
                let isIdle := match st.jvmHeap.readField? (.heapRef addr) "isIdle" with
                  | some (.i32 n) => n != 0
                  | _ => true
                let tgt := match st.jvmHeap.readField? (.heapRef addr) "targetState" with
                  | some (.boxedBool b) => b
                  | _ => true
                .ext (.mapEntry k addr isIdle tgt)
              | .ext (.patternCollection pid) => .ext (.mapEntryPc k pid)
              | _ => .ext (.mapEntry k 0 true true)
            let (id, hp') := w9fPcAllocIter st.heap es
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | _ => .inr none
        else .inr none
      | "java/util/Iterator" =>
        match method, st.stack with
        | "hasNext", .ext (.iterId id) :: rest =>
          match w9fPcLookupIter? st.heap id with
          | some rem => .inl (some { st with pc := st.pc + 1, stack := .i32 (if rem.isEmpty then 0 else 1) :: rest })
          | none => .inr none
        | "next", .ext (.iterId id) :: rest =>
          match w9fPcLookupIter? st.heap id with
          | some (x :: rem) => .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := w9fPcUpdateIter st.heap id rem })
          | _ => .inr none
        | _, _ => .inr none
      | "java/util/Map$Entry" =>
        match method, st.stack with
        | "getKey", .ext (.mapEntry k _ _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pcId k) :: rest })
        | "getKey", .ext (.mapEntryPc k _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pcId k) :: rest })
        | "getValue", .ext (.mapEntry _ addr _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
        | "getValue", .ext (.mapEntryPc _ pid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.patternCollection pid) :: rest })
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function0" =>
        if method == "invoke" then
          match st.stack with
          | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
          | _ => .inr none
        else .inr none
      | "kotlin/jvm/functions/Function2" =>
        if method == "invoke" then
          match st.stack with
          | _ :: .str url :: .ext .addFn :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                 heap := { st.heap with addPatternCalls := st.heap.addPatternCalls ++ [url] } })
          | _ :: .ext (.pcId pid) :: .ext .delFn :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                 heap := { st.heap with deletePatternCalls := st.heap.deletePatternCalls ++ [pid] } })
          | _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
          | _ => .inr none
        else .inr none
      | "kotlinx/coroutines/flow/Flow" =>
        if method == "collect" then
          match st.stack with
          | _ :: _ :: .ext (.flowObj _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                 heap := { st.heap with flowCollectCalls := st.heap.flowCollectCalls + 1 } })
          | _ => .inr none
        else .inr none
      | "kotlinx/coroutines/flow/FlowCollector" =>
        if method == "emit" then
          match st.stack with
          | _ :: _ :: .ext .collectorObj :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                 heap := { st.heap with collectorEmitCount := st.heap.collectorEmitCount + 1 } })
          | _ => .inr none
        else .inr none
      | _ => .inr none
  stepInvokeVirtual := fun st cls method _desc =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      if method == "getEmpty" then
        match st.stack with
        | .ext .composerCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      match st.stack with
      | .ext .uiNodeCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp method) :: rest })
      | _ => .inr none
    | "androidx/compose/ui/Alignment$Companion" =>
      match st.stack with
      | .ext (.alignment "Companion") :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment method) :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/Arrangement" =>
      match method, st.stack with
      | "getTop", .ext (.arrangement "INSTANCE") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement "Top") :: rest })
      | "getStart", .ext (.arrangement "INSTANCE") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement "Start") :: rest })
      | _, _ => .inr none
    | "androidx/compose/animation/core/MutableTransitionState" =>
      match method, st.stack with
      | "isIdle", .heapRef addr :: rest =>
        let b := match st.jvmHeap.readField? (.heapRef addr) "isIdle" with | some (.i32 n) => n | _ => 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
      | "getTargetState", .heapRef addr :: rest =>
        let v := match st.jvmHeap.readField? (.heapRef addr) "targetState" with | some t => t | _ => .boxedBool true
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | "setTargetState", (.boxedBool b) :: .heapRef addr :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             jvmHeap := st.jvmHeap.writeField addr "targetState" (.boxedBool b),
                             heap := { st.heap with targetUpdates := st.heap.targetUpdates ++ [b] } })
      | _, _ => .inr none
    | "androidx/compose/foundation/text/input/TextFieldState" =>
      if method == "getText" then
        match st.stack with
        | .ext .textFieldState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str st.heap.textFieldText :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material/icons/Icons" =>
      if method == "getDefault" then
        match st.stack with
        | .ext .iconsInstance :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .iconsFilled :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/MaterialTheme" =>
      match method, st.stack with
      | "getColorScheme", .i32 _ :: .ext .composer :: .ext .materialTheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .colorScheme :: rest })
      | "getTypography", .i32 _ :: .ext .composer :: .ext .materialTheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .typography :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/ColorScheme" =>
      if method == "getOutline-0d7_KjU" then
        match st.stack with
        | .ext .colorScheme :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 0xFF79747E00000000 :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/Typography" =>
      if method == "getHeadlineSmall" then
        match st.stack with
        | .ext .typography :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.textStyle "headlineSmall") :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/TooltipAnchorPosition$Companion" =>
      if method == "getAbove-lOKsHw4" then
        match st.stack with
        | .ext .tooltipAnchorCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/TooltipDefaults" =>
      if method == "rememberTooltipPositionProvider-Hu5FAss" then
        match w9fPcPopN 6 st.stack with
        | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipPosProvider :: rest })
        | none => .inr none
      else .inr none
    | "androidx/compose/ui/text/input/ImeAction$Companion" =>
      if method == "getGo-eUduSuo" then
        match st.stack with
        | .ext .imeActionCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 2 :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/text/input/KeyboardType$Companion" =>
      if method == "getUri-PjHm6EE" then
        match st.stack with
        | .ext .keyboardTypeCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 4 :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/data/model/PatternCollection" =>
      match method, st.stack with
      | "getId-gb_2E9o", .ext (.patternCollection pid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 pid :: rest })
      | "getSourceUrl", .ext (.patternCollection _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str "https://example.com/a.json" :: rest })
      | "getLastSuccessfulSynchronizationTimestamp", .ext (.patternCollection _) :: rest =>
        let r := if st.heap.pcHasLastSuccess then .ext (.instant "lastSuccess") else .null
        .inl (some { st with pc := st.pc + 1, stack := r :: rest })
      | "getLastUnsuccessfulSynchronizationTimestamp", .ext (.patternCollection _) :: rest =>
        let r := if st.heap.pcHasLastUnsuccess then .ext (.instant "lastUnsuccess") else .null
        .inl (some { st with pc := st.pc + 1, stack := r :: rest })
      | "getSynchronizationFailureMessage", .ext (.patternCollection _) :: rest =>
        let r := if st.heap.pcHasFailureMsg then .str "Network error" else .null
        .inl (some { st with pc := st.pc + 1, stack := r :: rest })
      | "isSynchronizing", .ext (.patternCollection _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.pcIsSynchronizing then 1 else 0) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionId" =>
      if method == "unbox-impl" then
        match st.stack with
        | .ext (.pcId pid) :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 pid :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
      if method == "getValue" then
        match st.stack with
        | .ext (.resSuccess ids) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.pcList ids) :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" =>
      match st.stack with
      | .ext .csSingleton :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 1) :: rest })
      | _ => .inr none
    | "java/lang/Boolean" =>
      if method == "booleanValue" then
        match st.stack with
        | .ext (.boxedBoolVal b) :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
        | _ => .inr none
      else .inr none
    | "java/lang/Object" =>
      if method == "toString" then
        match st.stack with
        | .str s :: rest => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .str "obj" :: rest })
        | _ => .inr none
      else .inr none
    | "java/util/LinkedHashMap" =>
      if method == "put" then
        match st.stack with
        | v :: k :: m :: rest =>
          match w9fPcResolveMapId st.jvmHeap m, w9fPcKeyToU64 k with
          | some mid, some kid =>
            .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := w9fPcUpdateMap st.heap mid kid v })
          | _, _ => .inr none
        | _ => .inr none
      else .inr none
    | "kotlin/Pair" =>
      match method, st.stack with
      | "component1", .ext (.pairUnitPeriod u) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.dtUnit u) :: rest })
      | "component2", .ext (.pairUnitPeriod _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .dtPeriod :: rest })
      | _, _ => .inr none
    | "kotlinx/datetime/DateTimeUnit$Companion" =>
      match method, st.stack with
      | "getDAY", .ext .dtUnitCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.dtUnit "DAY") :: rest })
      | "getHOUR", .ext .dtUnitCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.dtUnit "HOUR") :: rest })
      | "getMINUTE", .ext .dtUnitCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.dtUnit "MINUTE") :: rest })
      | "getSECOND", .ext .dtUnitCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.dtUnit "SECOND") :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
      | some r => r
      | none =>
        match cls with
        | "kotlin/jvm/internal/Intrinsics" =>
          match method, st.stack with
          | "checkNotNullParameter", .str _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | "areEqual", b :: a :: rest =>
            let eq := match a, b with
              | .ext (.dtUnit x), .ext (.dtUnit y) => x == y
              | .ext (.pcId x), .ext (.pcId y) => x == y
              | .ext .resLoading, .ext .resLoading => true
              | .ext .resLoading, _ => false
              | _, .ext .resLoading => false
              | _, _ => false
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
          | _, _ => .inr none
        | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
          if method == "wrapContinuation" then
            match w9fPcPopArgs 6 [] st.stack with
            | some ([_, _, _, _, _, cont], rest) =>
              .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
            | _ => .inr none
          else .inr none
        | "java/lang/Long" =>
          match method, st.stack with
          | "hashCode", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
          | "valueOf", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
          match method, st.stack with
          | "composableLambdaInstance", _ :: .i32 _ :: .i32 key :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
          | "rememberComposableLambda", .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/EffectsKt" =>
          match method with
          | "createCompositionCoroutineScope" =>
            match st.stack with
            | .ext .composer :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest })
            | _ => .inr none
          | "LaunchedEffect" =>
            let n := if desc == "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" then 4 else 5
            match w9fPcPopN n st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with launchedEffects := st.heap.launchedEffects + 1 } })
            | none => .inr none
          | "DisposableEffect" =>
            match w9fPcPopN 5 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with disposableEffects := st.heap.disposableEffects + 1 } })
            | none => .inr none
          | _ => .inr none
        | "androidx/compose/runtime/SnapshotStateKt" =>
          match method with
          | "mutableStateOf$default" =>
            match w9fPcPopArgs 4 [] st.stack with
            | some ([initVal, _, _, _], rest) =>
              match initVal with
              | .ext (.patternCollection pid) =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .mutStatePc :: rest,
                                     heap := { st.heap with storedPcId := pid } })
              | mv =>
                match w9fPcResolveMapId st.jvmHeap mv with
                | some mid =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .mutStatePrevMap :: rest,
                                       heap := { st.heap with prevMapId := mid } })
                | none =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .mutStatePrevMap :: rest })
            | _ => .inr none
          | "snapshotFlow" =>
            match st.stack with
            | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "snapshot") :: rest })
            | _ => .inr none
          | _ => .inr none
        | "androidx/compose/runtime/saveable/RememberSaveableKt" =>
          if method == "rememberSaveable" then
            match w9fPcPopN 5 st.stack with
            | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext .textFieldState :: rest })
            | none => .inr none
          else .inr none
        | "androidx/compose/ui/ComposedModifierKt" =>
          if method == "materializeModifier" then
            match st.stack with
            | m :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/ui/graphics/Color" =>
          if method == "copy-wmQWz5c$default" then
            match w9fPcPopArgs 7 [] st.stack with
            | some ([.i64 c, _, _, _, _, _, _], rest) =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/foundation/layout/BoxKt" =>
          if method == "maybeCachedBoxMeasurePolicy" then
            match st.stack with
            | .i32 _ :: .ext (.alignment _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "box") :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/foundation/layout/ColumnKt" =>
          if method == "columnMeasurePolicy" then
            match st.stack with
            | .i32 _ :: .ext .composer :: .ext (.alignment _) :: .ext (.arrangement _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "col") :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/foundation/layout/RowKt" =>
          if method == "rowMeasurePolicy" then
            match st.stack with
            | .i32 _ :: .ext .composer :: .ext (.alignment _) :: .ext (.arrangement _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "row") :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/foundation/layout/PaddingKt" =>
          match method with
          | "padding-3ABfNKs" =>
            match st.stack with
            | .f32 _ :: .ext (.modifier m) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ["pad"])) :: rest })
            | _ => .inr none
          | "padding-VpY3zN4$default" =>
            match w9fPcPopArgs 5 [] st.stack with
            | some ([.ext (.modifier m), _, _, _, _], rest) =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ["padHV"])) :: rest })
            | _ => .inr none
          | "padding-qDBjuR0$default" =>
            match w9fPcPopArgs 7 [] st.stack with
            | some ([.ext (.modifier m), _, _, _, _, _, _], rest) =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ["padLTRB"])) :: rest })
            | _ => .inr none
          | _ => .inr none
        | "androidx/compose/foundation/layout/RowScope" =>
          if method == "weight$default" then
            match w9fPcPopArgs 6 [] st.stack with
            | some ([.ext .rowScope, .ext (.modifier m), _, _, _, _], rest) =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ["weight"])) :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/foundation/layout/SizeKt" =>
          if method == "fillMaxWidth$default" then
            match w9fPcPopArgs 4 [] st.stack with
            | some ([.ext (.modifier m), _, _, _], rest) =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ["fillMaxW"])) :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/foundation/layout/SpacerKt" =>
          if method == "Spacer" then
            match w9fPcPopN 3 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedSpacers := st.heap.emittedSpacers + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/foundation/text/input/TextFieldStateKt" =>
          if method == "clearText" then
            match st.stack with
            | .ext .textFieldState :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with clearTextCalls := st.heap.clearTextCalls + 1 } })
            | _ => .inr none
          else .inr none
        | "androidx/compose/material/icons/filled/DeleteKt" =>
          if method == "getDelete" then
            match st.stack with
            | .ext .iconsFilled :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Delete") :: rest })
            | _ => .inr none
          else .inr none
        | "androidx/compose/animation/AnimatedVisibilityKt" =>
          if method == "AnimatedVisibility" then
            match w9fPcPopN 10 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedAnimVis := st.heap.emittedAnimVis + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/ButtonKt" =>
          if method == "Button" then
            match w9fPcPopArgs 13 [] st.stack with
            | some ((args : List W9fPcVal), rest) =>
              let en := match (args[2]? : Option W9fPcVal) with | some (.i32 n) => n != 0 | _ => false
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedButtons := st.heap.emittedButtons + 1,
                                                          emittedButtonEnabled := some en } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/CardKt" =>
          if method == "Card" then
            match w9fPcPopN 9 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedCards := st.heap.emittedCards + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/DividerKt" =>
          if method == "HorizontalDivider-9IZ8Weo" then
            match w9fPcPopN 6 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedDividers := st.heap.emittedDividers + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/IconButtonKt" =>
          if method == "IconButton" then
            match w9fPcPopN 10 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedIconButtons := st.heap.emittedIconButtons + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/IconKt" =>
          if method == "Icon-ww6aTOc" then
            match w9fPcPopN 7 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedIcons := st.heap.emittedIcons + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/ProgressIndicatorKt" =>
          if method == "LinearProgressIndicator-rIrjwxo" then
            match w9fPcPopN 8 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedProgress := st.heap.emittedProgress + 1 } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/TextFieldKt" =>
          if method == "TextField" then
            match w9fPcPopArgs 30 [] st.stack with
            | some ((args : List W9fPcVal), rest) =>
              let err := match (args[13]? : Option W9fPcVal) with | some (.i32 n) => n != 0 | _ => false
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedTextFields := st.heap.emittedTextFields + 1,
                                                          emittedTextFieldError := some err } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/TextKt" =>
          if method == "Text-Nvy7gAk" then
            match w9fPcPopArgs 22 [] st.stack with
            | some ((args : List W9fPcVal), rest) =>
              let label := match (args[0]? : Option W9fPcVal) with | some (.str s) => s | _ => "?"
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedTexts := st.heap.emittedTexts ++ [label] } })
            | none => .inr none
          else .inr none
        | "androidx/compose/material3/TooltipKt" =>
          match method with
          | "PlainTooltip-gv3ox5I" =>
            match w9fPcPopN 13 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedPlainTooltips := st.heap.emittedPlainTooltips + 1 } })
            | none => .inr none
          | "TooltipBox" =>
            match w9fPcPopN 12 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedTooltipBoxes := st.heap.emittedTooltipBoxes + 1 } })
            | none => .inr none
          | "rememberTooltipState" =>
            match w9fPcPopN 6 st.stack with
            | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest })
            | none => .inr none
          | _ => .inr none
        | "androidx/lifecycle/compose/LocalLifecycleOwnerKt" =>
          if method == "getLocalLifecycleOwner" then
            .inl (some { st with pc := st.pc + 1, stack := .ext .localLifecycleOwner :: st.stack })
          else .inr none
        | "androidx/lifecycle/RepeatOnLifecycleKt" =>
          if method == "repeatOnLifecycle" then
            match w9fPcPopN 4 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                   heap := { st.heap with repeatOnLifecycleCalls := st.heap.repeatOnLifecycleCalls + 1 } })
            | none => .inr none
          else .inr none
        | "com/alexvanyo/composelife/database/PatternCollectionId" =>
          if method == "box-impl" then
            match st.stack with
            | .i64 pid :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.pcId pid) :: rest })
            | _ => .inr none
          else .inr none
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
          if method == "parameterizedStringResource" then
            match st.stack with
            | .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
            | _ => .inr none
          else .inr none
        | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" =>
          match method, st.stack with
          | "DaysAgo", .i32 n :: .ext .stringsSingleton :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr s!"DaysAgo:{n}") :: rest })
          | "HoursAgo", .i32 n :: .ext .stringsSingleton :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr s!"HoursAgo:{n}") :: rest })
          | "MinutesAgo", .i32 n :: .ext .stringsSingleton :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr s!"MinutesAgo:{n}") :: rest })
          | "SecondsAgo", .i32 n :: .ext .stringsSingleton :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr s!"SecondsAgo:{n}") :: rest })
          | _, .ext .stringsSingleton :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/timeutil/PeriodUntilKt" =>
          match method with
          | "progressivePeriodUntil" =>
            match w9fPcPopN 6 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.pairUnitPeriod st.heap.periodUnit) :: rest })
            | none => .inr none
          | "dateComponentInWholeUnits" =>
            match st.stack with
            | .ext (.dtUnit _) :: .ext .dtPeriod :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
            | _ => .inr none
          | "timeComponentInWholeUnits" =>
            match st.stack with
            | .ext (.dtUnit _) :: .ext .dtPeriod :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 5 :: rest })
            | _ => .inr none
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
          if method == "AnimatedContent" then
            match w9fPcPopN 13 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedAnimContent := st.heap.emittedAnimContent + 1 } })
            | none => .inr none
          else .inr none
        | "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt" =>
          if method == "currentTimeZone" then
            match w9fPcPopN 5 st.stack with
            | some rest => .inl (some { st with pc := st.pc + 1, stack := .ext .timeZone :: rest })
            | none => .inr none
          else .inr none
        | "io/ktor/http/URLUtilsKt" =>
          if method == "parseUrl" then
            match st.stack with
            | .str _ :: rest =>
              let r : W9fPcVal := if st.heap.parseUrlValid then .ext .urlObj else .null
              .inl (some { st with pc := st.pc + 1, stack := r :: rest })
            | _ => .inr none
          else .inr none
        | "kotlin/collections/CollectionsKt" =>
          match method, st.stack with
          | "collectionSizeOrDefault", .i32 _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
          | "listOf", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .listObj :: rest })
          | _, _ => .inr none
        | "kotlin/collections/MapsKt" =>
          match method, st.stack with
          | "mapCapacity", .i32 _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 16 :: rest })
          | "getValue", k :: m :: rest =>
            match w9fPcResolveMapId st.jvmHeap m, w9fPcKeyToU64 k with
            | some mid, some kid =>
              let res := match (w9fPcLookupMap st.heap mid).find? (fun p => p.1 == kid) with
                | some (_, v) => v
                | none => .ext (.patternCollection kid)
              .inl (some { st with pc := st.pc + 1, stack := res :: rest })
            | _, _ => .inr none
          | "plus", m2 :: m1 :: rest =>
            match w9fPcResolveMapId st.jvmHeap m1, w9fPcResolveMapId st.jvmHeap m2 with
            | some mid1, some mid2 =>
              let es1 := w9fPcLookupMap st.heap mid1
              let es2 := w9fPcLookupMap st.heap mid2
              let merged := (es1.filter fun p => !(es2.any fun q => q.1 == p.1)) ++ es2
              let (newId, hp') := w9fPcAllocMap st.heap merged
              .inl (some { st with pc := st.pc + 1, stack := .ext (.mapObj newId) :: rest, heap := hp' })
            | _, _ => .inr none
          | _, _ => .inr none
        | "kotlin/ranges/RangesKt" =>
          if method == "coerceAtLeast" then
            match st.stack with
            | .i32 lo :: .i32 v :: rest =>
              let r := if v.toBitVec.slt lo.toBitVec then lo else v
              .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
            | _ => .inr none
          else .inr none
        | "kotlinx/coroutines/BuildersKt" =>
          if method == "launch$default" then
            match w9fPcPopN 6 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .jobObj :: rest,
                                   heap := { st.heap with launchedJobs := st.heap.launchedJobs + 1 } })
            | none => .inr none
          else .inr none
        | "kotlinx/coroutines/flow/FlowKt" =>
          match method, st.stack with
          | "onEach", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "onEach") :: rest })
          | "collect", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                 heap := { st.heap with flowCollectCalls := st.heap.flowCollectCalls + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" =>
          match method with
          | "PatternCollectionsUi" =>
            if desc == "(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lcom/alexvanyo/composelife/resourcestate/ResourceState;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
              match w9fPcPopN 9 st.stack with
              | some rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedPatternCollectionsUiInner := st.heap.emittedPatternCollectionsUiInner + 1 } })
              | none => .inr none
            else
              match w9fPcPopN 7 st.stack with
              | some rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls + 1 } })
              | none => .inr none
          | "PatternCollection" =>
            match w9fPcPopN 8 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedPatternCollection := st.heap.emittedPatternCollection + 1 } })
            | none => .inr none
          | "AddPatternCollection" =>
            match w9fPcPopN 5 st.stack with
            | some rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with emittedAddPatternCollection := st.heap.emittedAddPatternCollection + 1 } })
            | none => .inr none
          | _ => .inr none
        | _ => .inr none
  stepInvokeDynamic := fun st _bsm _name desc =>
    if desc.startsWith "()" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity0") :: st.stack })
    else
      match st.stack with
      -- arity 8: PatternCollectionsUi$lambda$5
      | .i32 _ :: .i32 _ :: .ext (.modifier _) :: _ :: _ :: _ :: .ext .tzHolder :: .ext .clock :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity8") :: rest })
      -- arity 7: PatternCollection$lambda$1
      | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext .onDeleteFn :: .ext (.patternCollection _) :: .ext .tzHolder :: .ext .clock :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity7") :: rest })
      -- arity 6a: PatternCollectionsUi$lambda$3
      | .i32 _ :: .i32 _ :: .ext (.modifier _) :: .ext .tzHolder :: .ext .clock :: .ext .repo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity6a") :: rest })
      -- arity 6b: PatternCollectionsUi$lambda$4$6$0
      | _ :: .i64 _ :: .ext .delFn :: .ext .coroutineScope :: .ext .tzHolder :: .ext .clock :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity6b") :: rest })
      -- arity 4a: AddPatternCollection$lambda$1
      | .i32 _ :: .i32 _ :: .ext .addFn :: .ext (.modifier _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity4a") :: rest })
      -- arity 4b: PatternCollection$lambda$0
      | .ext .onDeleteFn :: .ext .tzHolder :: .ext .clock :: .ext (.patternCollection _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity4b") :: rest })
      -- arity 3a: AddPatternCollection$lambda$0$1$0
      | .ext .addFn :: .ext .coroutineScope :: .ext .textFieldState :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity3a") :: rest })
      -- arity 3b: PatternCollection$lambda$0$0$0$0$0
      | .ext (.patternCollection _) :: .ext .tzHolder :: .ext .clock :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity3b") :: rest })
      -- arity 3c: PatternCollectionsUi$lambda$4$6$0$2$0
      | .i64 _ :: .ext .delFn :: .ext .coroutineScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity3c") :: rest })
      -- arity 2: PatternCollectionsUi$lambda$4$5$0 (two maps)
      | m2 :: m1 :: rest =>
        match w9fPcResolveMapId st.jvmHeap m1, w9fPcResolveMapId st.jvmHeap m2 with
        | some _, some _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity2") :: rest })
        | _, _ =>
          -- fallback arity 1: Function0 or Map
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity1") :: m1 :: rest })
      -- arity 1 with single stack element
      | _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "arity1") :: rest })
      | _ => .inr none

/-- Level 1 hooks: dispatches leaf `<init>`, delegate accessors, and `ComposableSingletons` getters. -/
def w9fPcHooks1 : Jvm.JvmHooks W9fPcExt W9fPcHeap :=
  { w9fPcHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls with
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fPcInvoke w9fPcHooks0 20 ComposableSingletons_PatternCollectionsUiKt_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$AddPatternCollection$1$add$1$1$1" =>
          match w9fPcPopArgs 4 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 30 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1" =>
          match w9fPcPopArgs 4 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollectionsUi_1_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1$1" =>
          match w9fPcPopArgs 3 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1" =>
          match w9fPcPopArgs 2 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_2_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1$invoke$1" =>
          match w9fPcPopArgs 3 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_2_1_invoke_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$3$1" =>
          match w9fPcPopArgs 2 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_3_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$2$1$3$1$1" =>
          match w9fPcPopArgs 4 [] st.stack with
          | some ([r, fn, idVal, cont], rest) =>
            match Jvm.runJvmResFast w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_init_prog 0
                    PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_init_prog
                    (w9fPcInitState [(0, r), (1, fn), (2, idVal), (4, cont)] st.heap st.jvmHeap) with
            | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1" =>
          match w9fPcPopArgs 4 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$3" =>
          match w9fPcPopArgs 4 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1" =>
          match w9fPcPopArgs 2 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 20 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$1" =>
          match w9fPcPopArgs 3 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2" =>
          match w9fPcPopArgs 2 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 20 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2$1" =>
          match w9fPcPopArgs 3 [] st.stack with
          | some (args, rest) => w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_1_init_prog args st rest false
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$lambda$4$5$0$$inlined$onDispose$1" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fPcInvoke w9fPcHooks0 15 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_5_0__inlined_onDispose_1_init_prog [r] st rest false
          | _ => .inr none
        | _ => w9fPcHooks0.stepInvokeSpecial st cls method desc
      else w9fPcHooks0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" then
        match method, st.stack with
        | "PatternCollectionsUi$lambda$4$2", ms :: rest =>
          w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_2_prog [ms] st rest true
        | "PatternCollectionsUi$lambda$4$3", mv :: ms :: rest =>
          w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_3_prog [ms, mv] st rest false
        | "access$PatternCollectionsUi$lambda$4$3", mv :: ms :: rest =>
          w9fPcInvoke w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_3_prog [ms, mv] st rest false
        | _, _ => w9fPcHooks0.stepInvokeStatic st cls method desc
      else w9fPcHooks0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt" then
        match method, st.stack with
        | "getLambda$673269071$ComposeLife_ui_settings", _ :: rest =>
          w9fPcInvoke w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_673269071_ComposeLife_ui_settings_prog [] st rest true
        | "getLambda$-551170435$ComposeLife_ui_settings", _ :: rest =>
          w9fPcInvoke w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda__551170435_ComposeLife_ui_settings_prog [] st rest true
        | "getLambda$1258598531$ComposeLife_ui_settings", _ :: rest =>
          w9fPcInvoke w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_1258598531_ComposeLife_ui_settings_prog [] st rest true
        | "getLambda$239586676$ComposeLife_ui_settings", _ :: rest =>
          w9fPcInvoke w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_239586676_ComposeLife_ui_settings_prog [] st rest true
        | "getLambda$1025506369$ComposeLife_ui_settings", _ :: rest =>
          w9fPcInvoke w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_1025506369_ComposeLife_ui_settings_prog [] st rest true
        | _, _ => w9fPcHooks0.stepInvokeVirtual st cls method desc
      else w9fPcHooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatches `create`, `invokeSuspend`, `collect`, `emit`, and `invoke` on inner coroutine classes. -/
def w9fPcHooks2 : Jvm.JvmHooks W9fPcExt W9fPcHeap :=
  { w9fPcHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$AddPatternCollection$1$add$1$1$1", "create" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 40 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_create_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$AddPatternCollection$1$add$1$1$1", "invokeSuspend" =>
        match w9fPcPopArgs 2 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 60 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_invokeSuspend_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1", "create" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 40 PatternCollectionsUiKt_PatternCollectionsUi_1_1_create_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1", "invokeSuspend" =>
        match w9fPcPopArgs 2 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 70 PatternCollectionsUiKt_PatternCollectionsUi_1_1_invokeSuspend_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1$1", "create" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 40 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_create_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1$1", "invokeSuspend" =>
        match w9fPcPopArgs 2 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 60 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_invokeSuspend_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 120 PatternCollectionsUiKt_PatternCollectionsUi_2_1_invoke_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$3$1", "invoke-C90Xh4g" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some ([r, pid, cont], rest) =>
          match Jvm.runJvmResFast w9fPcHooks1 80 PatternCollectionsUiKt_PatternCollectionsUi_3_1_invoke_prog 0
                  PatternCollectionsUiKt_PatternCollectionsUi_3_1_invoke_prog
                  (w9fPcInitState [(0, r), (1, pid), (3, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$2$1$3$1$1", "create" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 45 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_create_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$2$1$3$1$1", "invokeSuspend" =>
        match w9fPcPopArgs 2 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 60 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_invokeSuspend_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1", "create" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 45 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_create_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1", "invokeSuspend" =>
        match w9fPcPopArgs 2 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 120 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$3", "create" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 45 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_create_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$3", "invokeSuspend" =>
        match w9fPcPopArgs 2 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 150 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_invokeSuspend_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1", "collect" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 160 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_collect_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2", "emit" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks1 180 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_emit_prog args st rest true
        | none => .inr none
      | _, _ => w9fPcHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatches `invoke` (calling `create` + `invokeSuspend`) for bridge `invoke_1` methods. -/
def w9fPcHooks3 : Jvm.JvmHooks W9fPcExt W9fPcHeap :=
  { w9fPcHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$AddPatternCollection$1$add$1$1$1", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks2 120 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_invoke_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks2 130 PatternCollectionsUiKt_PatternCollectionsUi_1_1_invoke_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1$1", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks2 120 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_invoke_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$2$1$3$1$1", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks2 130 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_invoke_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks2 180 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invoke_prog args st rest true
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$3", "invoke" =>
        match w9fPcPopArgs 3 [] st.stack with
        | some (args, rest) => w9fPcInvoke w9fPcHooks2 210 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_invoke_prog args st rest true
        | none => .inr none
      | _, _ => w9fPcHooks2.stepInvokeVirtual st cls method desc }

/-! #### Section 1: `ComposableSingletons$PatternCollectionsUiKt` (12 methods) -/

theorem pc_composable_singletons_equiv :
    let csCls := "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsUiKt"
    (∃ st, Jvm.runJvmRes w9fPcHooks0 15 ComposableSingletons_PatternCollectionsUiKt_init_prog (w9fPcInitState [(0, .heapRef 0)] {} { objects := #[.instance csCls []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 25 ComposableSingletons_PatternCollectionsUiKt_clinit_prog (w9fPcInitState []) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_673269071_ComposeLife_ui_settings_prog (w9fPcInitState []) = some (.ext (.composableLam 673269071), st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda__551170435_ComposeLife_ui_settings_prog (w9fPcInitState []) = some (.ext (.composableLam 3743796861), st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_1258598531_ComposeLife_ui_settings_prog (w9fPcInitState []) = some (.ext (.composableLam 1258598531), st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_239586676_ComposeLife_ui_settings_prog (w9fPcInitState []) = some (.ext (.composableLam 239586676), st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 ComposableSingletons_PatternCollectionsUiKt_getLambda_1025506369_ComposeLife_ui_settings_prog (w9fPcInitState []) = some (.ext (.composableLam 1025506369), st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 90 ComposableSingletons_PatternCollectionsUiKt__get_lambda_673269071__lambda_0_prog (w9fPcInitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getDelete"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 120 ComposableSingletons_PatternCollectionsUiKt__get_lambda__551170435__lambda_0_prog (w9fPcInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedPlainTooltips = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 90 ComposableSingletons_PatternCollectionsUiKt__get_lambda_1258598531__lambda_0_prog (w9fPcInitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedIcons = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 90 ComposableSingletons_PatternCollectionsUiKt__get_lambda_239586676__lambda_0_prog (w9fPcInitState [(0, .ext .colScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getSourceUrlLabel"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 90 ComposableSingletons_PatternCollectionsUiKt__get_lambda_1025506369__lambda_0_prog (w9fPcInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getAddPatternCollection"]) := by
  jvm_prove

/-! #### Section 2: `PatternCollectionsUi` (outer & inner), `PatternCollection`, `AddPatternCollection` (4 main composables) -/

theorem pc_outer_ui_equiv :
    (∃ st, Jvm.runJvmRes w9fPcHooks1 500 PatternCollectionsUiKt_PatternCollectionsUi_prog
        (w9fPcInitState [(0, .ext .repo), (1, .ext .clock), (2, .ext .tzHolder),
                         (3, .null), (4, .ext .composer), (5, .i32 0), (6, .i32 1)]) =
      some (.unit, st) ∧ st.heap.launchedEffects = 1 ∧ st.heap.emittedPatternCollectionsUiInner = 1 ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 250 PatternCollectionsUiKt_PatternCollectionsUi_prog
        (w9fPcInitState [(0, .ext .repo), (1, .ext .clock), (2, .ext .tzHolder),
                         (3, .ext (.modifier [])), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] { allChanged := false }) =
      some (.unit, st) ∧ st.heap.skippedGroups = 1) := by
  jvm_prove

theorem pc_inner_ui_loading_and_failure_equiv :
    (∃ st, Jvm.runJvmRes w9fPcHooks1 600 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext .resLoading),
                         (3, .ext .addFn), (4, .ext .delFn), (5, .null),
                         (6, .ext .composer), (7, .i32 0), (8, .i32 8)]) =
      some (.unit, st) ∧ st.heap.emittedDividers = 1 ∧ st.heap.emittedTexts = ["getSources"] ∧
      st.heap.emittedAddPatternCollection = 1 ∧ st.heap.emittedAnimVis = 0) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 600 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext .resFailure),
                         (3, .ext .addFn), (4, .ext .delFn), (5, .ext (.modifier [])),
                         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
      some (.unit, st) ∧ st.heap.emittedDividers = 1 ∧ st.heap.emittedAddPatternCollection = 1) := by
  jvm_prove

theorem pc_inner_ui_success_equiv :
    ∃ st, Jvm.runJvmRes w9fPcHooks1 1600 PatternCollectionsUiKt_PatternCollectionsUi_1_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.resSuccess [1])),
                         (3, .ext .addFn), (4, .ext .delFn), (5, .ext (.modifier [])),
                         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
      some (.unit, st) ∧ st.heap.emittedDividers = 1 ∧ st.heap.disposableEffects = 1 ∧
      st.heap.emittedAnimVis = 1 ∧ st.heap.launchedEffects = 1 ∧ st.heap.emittedAddPatternCollection = 1 := by
  jvm_prove

theorem pc_card_and_add_equiv :
    (∃ st, Jvm.runJvmRes w9fPcHooks1 300 PatternCollectionsUiKt_PatternCollection_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.patternCollection 1)),
                         (3, .ext .onDeleteFn), (4, .null), (5, .ext .composer), (6, .i32 0), (7, .i32 4)]) =
      some (.unit, st) ∧ st.heap.emittedCards = 1 ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 800 PatternCollectionsUiKt_AddPatternCollection_prog
        (w9fPcInitState [(0, .null), (1, .ext .addFn), (2, .ext .composer), (3, .i32 0), (4, .i32 1)]) =
      some (.unit, st) ∧ st.heap.emittedTextFields = 1 ∧ st.heap.emittedTextFieldError = some false ∧
      st.heap.emittedButtons = 1 ∧ st.heap.emittedButtonEnabled = some true) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 800 PatternCollectionsUiKt_AddPatternCollection_prog
        (w9fPcInitState [(0, .ext (.modifier [])), (1, .ext .addFn), (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { textFieldText := "not-a-url", parseUrlValid := false }) =
      some (.unit, st) ∧ st.heap.emittedTextFieldError = some true ∧ st.heap.emittedButtonEnabled = some false) := by
  jvm_prove

/-! #### Section 3: `PatternCollection` card content & `AnimatedContent` lambdas (4 methods) -/

theorem pc_card_lambda0_never_and_day_equiv :
    (∃ st, Jvm.runJvmRes w9fPcHooks1 900 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (w9fPcInitState [(0, .ext (.patternCollection 1)), (1, .ext .clock), (2, .ext .tzHolder),
                         (3, .ext .onDeleteFn), (4, .ext .colScope), (5, .ext .composer), (6, .i32 0)]
          { pcHasLastSuccess := false, pcIsSynchronizing := false }) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["https://example.com/a.json", "getLastSuccessfulSync", "getNever"] ∧
      st.heap.emittedAnimContent = 1 ∧ st.heap.emittedTooltipBoxes = 1 ∧ st.heap.emittedProgress = 0) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 1100 PatternCollectionsUiKt_PatternCollection_lambda_0_prog
        (w9fPcInitState [(0, .ext (.patternCollection 1)), (1, .ext .clock), (2, .ext .tzHolder),
                         (3, .ext .onDeleteFn), (4, .ext .colScope), (5, .ext .composer), (6, .i32 0)]
          { pcHasLastSuccess := true, pcIsSynchronizing := true, periodUnit := "DAY" }) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["https://example.com/a.json", "getLastSuccessfulSync", "DaysAgo:3"] ∧
      st.heap.emittedProgress = 1) := by
  jvm_prove

theorem pc_card_lambda0_unsuccessful_branches_equiv :
    (∃ st, Jvm.runJvmRes w9fPcHooks1 600 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.patternCollection 1)),
                         (3, .null), (4, .ext .composer), (5, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedSpacers = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.patternCollection 1)),
                         (3, .ext (.instant "u")), (4, .ext .composer), (5, .i32 0)]
          { periodUnit := "HOUR", pcHasFailureMsg := true }) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getLastUnsuccessfulSync", "HoursAgo:5", "Network error"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.patternCollection 1)),
                         (3, .ext (.instant "u")), (4, .ext .composer), (5, .i32 0)]
          { periodUnit := "MINUTE", pcHasFailureMsg := false }) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getLastUnsuccessfulSync", "MinutesAgo:5"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 700 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_0_0_prog
        (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.patternCollection 1)),
                         (3, .ext (.instant "u")), (4, .ext .composer), (5, .i32 0)]
          { periodUnit := "SECOND", pcHasFailureMsg := false }) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getLastUnsuccessfulSync", "SecondsAgo:5"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 100 PatternCollectionsUiKt_PatternCollection_lambda_0_0_0_1_prog
        (w9fPcInitState [(0, .ext .onDeleteFn), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedIconButtons = 1) := by
  jvm_prove

/-! #### Section 4: Helper lambdas, `DisposableEffect` / `onDispose`, delegates, recomposition wrappers (15 methods) -/

theorem pc_lambdas_and_helpers_equiv :
    let hpMaps : W9fPcHeap := { maps := [(0, [(1, .heapRef 0)]), (1, [(1, .ext (.patternCollection 1))])], nextMapId := 2 }
    let jhMts : Jvm.JvmHeap W9fPcExt := { objects := #[.instance "androidx/compose/animation/core/MutableTransitionState" [("isIdle", .i32 1), ("targetState", .boxedBool false)]] }
    let odCls := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$lambda$4$5$0$$inlined$onDispose$1"
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_2_prog (w9fPcInitState [(0, .ext .mutStatePrevMap)] hpMaps) = some (.ext (.mapObj 0), st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_3_prog (w9fPcInitState [(0, .ext .mutStatePrevMap), (1, .ext (.mapObj 1))] hpMaps) = some (.unit, st) ∧ st.heap.prevMapId = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 30 PatternCollectionsUiKt_access_PatternCollectionsUi_lambda_4_3_prog (w9fPcInitState [(0, .ext .mutStatePrevMap), (1, .ext (.mapObj 1))] hpMaps) = some (.unit, st) ∧ st.heap.prevMapId = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollectionsUi_lambda_3_prog (w9fPcInitState [(0, .ext .repo), (1, .ext .clock), (2, .ext .tzHolder), (3, .ext (.modifier [])), (4, .i32 0), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollectionsUi_lambda_5_prog (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext .resLoading), (3, .ext .addFn), (4, .ext .delFn), (5, .ext (.modifier [])), (6, .i32 0), (7, .i32 0), (8, .ext .composer), (9, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedPatternCollectionsUiInner = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 PatternCollectionsUiKt_PatternCollection_lambda_1_prog (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext (.patternCollection 1)), (3, .ext .onDeleteFn), (4, .ext (.modifier [])), (5, .i32 0), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedPatternCollection = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 30 PatternCollectionsUiKt_AddPatternCollection_lambda_1_prog (w9fPcInitState [(0, .ext (.modifier [])), (1, .ext .addFn), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedAddPatternCollection = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 15 PatternCollectionsUiKt_AddPatternCollection_lambda_0_0_0_prog (w9fPcInitState []) = some (.heapRef 0, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 45 PatternCollectionsUiKt_AddPatternCollection_lambda_0_1_0_prog (w9fPcInitState [(0, .ext .textFieldState), (1, .ext .coroutineScope), (2, .ext .addFn)]) = some (.ext .unitObj, st) ∧ st.heap.clearTextCalls = 1 ∧ st.heap.launchedJobs = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 20 PatternCollectionsUiKt_AddPatternCollection_lambda_0_2_0_prog (w9fPcInitState [(0, .ext (.lam "add")), (1, .ext (.lam "default"))]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 15 PatternCollectionsUiKt_AddPatternCollection_lambda_0_3_0_prog (w9fPcInitState [(0, .ext (.lam "add"))]) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 40 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_6_0_2_0_prog (w9fPcInitState [(0, .ext .coroutineScope), (1, .ext .delFn), (2, .i64 7)]) = some (.ext .unitObj, st) ∧ st.heap.launchedJobs = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 260 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_6_0_prog (w9fPcInitState [(0, .ext .clock), (1, .ext .tzHolder), (2, .ext .coroutineScope), (3, .ext .delFn), (4, .i64 1), (6, .ext (.mapObj 1)), (7, .ext .animVisScope), (8, .ext .composer), (9, .i32 0)] hpMaps) = some (.ext .unitObj, st) ∧ st.heap.emittedPatternCollection = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 120 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_5_0_prog (w9fPcInitState [(0, .ext (.mapObj 0)), (1, .ext (.mapObj 1)), (2, .ext .dispEffectScope)] hpMaps jhMts) = some (.heapRef 1, st) ∧ st.heap.targetUpdates = [true]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 15 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_5_0__inlined_onDispose_1_init_prog (w9fPcInitState [(0, .heapRef 0)] {} { objects := #[.instance odCls []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 15 PatternCollectionsUiKt_PatternCollectionsUi_lambda_4_5_0__inlined_onDispose_1_dispose_prog (w9fPcInitState [(0, .heapRef 0)] {} { objects := #[.instance odCls []] }) = some (.unit, st)) := by
  jvm_prove

/-! #### Section 5: Method references (`$2$1`, `$3$1`) and leaf `SuspendLambda` coroutines (28 methods) -/

theorem pc_method_refs_and_basic_coroutines_equiv :
    let cAdd := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$AddPatternCollection$1$add$1$1$1"
    let c11 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1"
    let c111 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$1$1$1"
    let c21 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1"
    let c21c := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$2$1$invoke$1"
    let c31 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$3$1"
    let cDel := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$2$1$3$1$1"
    let jhAdd : Jvm.JvmHeap W9fPcExt := { objects := #[.instance cAdd [("$addPatternCollection", .ext .addFn), ("$text", .str "https://a"), ("label", .i32 0)]] }
    let jh11 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c11 [("$lifecycleOwner", .ext .lifecycleOwner), ("$patternCollectionRepository", .ext .repo), ("label", .i32 0)]] }
    let jh111 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c111 [("$patternCollectionRepository", .ext .repo), ("label", .i32 0)]] }
    let jh21 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c21 [("receiver", .ext .repo)]] }
    let jh21c : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c21 [("receiver", .ext .repo)], .instance c21c [("this$0", .heapRef 0), ("label", .i32 0), ("result", .null)]] }
    let jh31 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c31 [("receiver", .ext .repo)]] }
    let jhDel : Jvm.JvmHeap W9fPcExt := { objects := #[.instance cDel [("$deletePatternCollection", .ext .delFn), ("$patternCollectionId", .i64 42), ("label", .i32 0)]] }
    -- AddPatternCollection$1$add$1$1$1 (5)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .addFn), (2, .str "u"), (3, .null)] {} { objects := #[.instance cAdd []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 50 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhAdd) = some (.ext .unitObj, st) ∧ st.heap.addPatternCalls = ["https://a"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 35 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_create_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhAdd) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 100 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhAdd) = some (.ext .unitObj, st) ∧ st.heap.addPatternCalls = ["https://a"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks3 130 PatternCollectionsUiKt_AddPatternCollection_1_add_1_1_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhAdd) = some (.ext .unitObj, st) ∧ st.heap.addPatternCalls = ["https://a"]) ∧
    -- PatternCollectionsUi$1$1$1 (5)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .repo), (2, .null)] {} { objects := #[.instance c111 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 50 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh111) = some (.ext .coroutineSuspended, st) ∧ st.heap.observeCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 35 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_create_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh111) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 100 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh111) = some (.ext .coroutineSuspended, st) ∧ st.heap.observeCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks3 130 PatternCollectionsUiKt_PatternCollectionsUi_1_1_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh111) = some (.ext .coroutineSuspended, st) ∧ st.heap.observeCalls = 1) ∧
    -- PatternCollectionsUi$1$1 (5)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_1_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .lifecycleOwner), (2, .ext .repo), (3, .null)] {} { objects := #[.instance c11 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 60 PatternCollectionsUiKt_PatternCollectionsUi_1_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh11) = some (.ext .unitObj, st) ∧ st.heap.repeatOnLifecycleCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 35 PatternCollectionsUiKt_PatternCollectionsUi_1_1_create_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh11) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 110 PatternCollectionsUiKt_PatternCollectionsUi_1_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh11) = some (.ext .unitObj, st) ∧ st.heap.repeatOnLifecycleCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks3 140 PatternCollectionsUiKt_PatternCollectionsUi_1_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh11) = some (.ext .unitObj, st) ∧ st.heap.repeatOnLifecycleCalls = 1) ∧
    -- PatternCollectionsUi$2$1 & $invoke$1 (5)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_2_1_invoke_1_init_prog (w9fPcInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext .continuation)] {} jh21c) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 140 PatternCollectionsUiKt_PatternCollectionsUi_2_1_invoke_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 1), (1, .ext .unitObj)] {} jh21c) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_2_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .repo)] {} { objects := #[.instance c21 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 100 PatternCollectionsUiKt_PatternCollectionsUi_2_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .str "https://b"), (2, .ext .continuation)] {} jh21) = some (.ext .unitObj, st) ∧ st.heap.addPatternCalls = ["https://b"]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 130 PatternCollectionsUiKt_PatternCollectionsUi_2_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .str "https://b"), (2, .ext .continuation)] {} jh21) = some (.ext .unitObj, st) ∧ st.heap.addPatternCalls = ["https://b"]) ∧
    -- PatternCollectionsUi$3$1 (3)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_3_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .repo)] {} { objects := #[.instance c31 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 70 PatternCollectionsUiKt_PatternCollectionsUi_3_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .i64 9), (3, .ext .continuation)] {} jh31) = some (.ext .unitObj, st) ∧ st.heap.deletePatternCalls = [9]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 100 PatternCollectionsUiKt_PatternCollectionsUi_3_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext (.pcId 9)), (2, .ext .continuation)] {} jh31) = some (.ext .unitObj, st) ∧ st.heap.deletePatternCalls = [9]) ∧
    -- PatternCollectionsUi$5$2$1$3$1$1 (5)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .delFn), (2, .i64 42), (4, .null)] {} { objects := #[.instance cDel []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 50 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhDel) = some (.ext .unitObj, st) ∧ st.heap.deletePatternCalls = [42]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 40 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_create_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhDel) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 110 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhDel) = some (.ext .unitObj, st) ∧ st.heap.deletePatternCalls = [42]) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks3 140 PatternCollectionsUiKt_PatternCollectionsUi_5_2_1_3_1_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhDel) = some (.ext .unitObj, st) ∧ st.heap.deletePatternCalls = [42]) := by
  jvm_prove

/-! #### Section 6: `snapshotFlow` + `$$inlined$map$1` Flow transformation & `LaunchedEffect` `$5$3$1` (19 methods) -/

theorem pc_snapshot_flow_and_map_coroutines_equiv :
    let c531 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1"
    let c5313 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$3"
    let cMap := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1"
    let cMap1 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$1"
    let cMap2 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2"
    let cMap21 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt$PatternCollectionsUi$5$3$1$invokeSuspend$$inlined$map$1$2$1"
    let hpMaps : W9fPcHeap := { maps := [(0, [(1, .heapRef 1)])], nextMapId := 1 }
    let mtsIdleFalse : Jvm.HeapObj W9fPcExt := .instance "androidx/compose/animation/core/MutableTransitionState" [("isIdle", .i32 1), ("targetState", .boxedBool false)]
    let jh531 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c531 [("$animatablePatternCollections", .ext (.mapObj 0)), ("$previouslyAnimatablePatternCollections$delegate", .ext .mutStatePrevMap), ("label", .i32 0)], mtsIdleFalse] }
    let jh5313 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance c5313 [("$animatablePatternCollections", .ext (.mapObj 0)), ("$previouslyAnimatablePatternCollections$delegate", .ext .mutStatePrevMap), ("label", .i32 0)], mtsIdleFalse] }
    let jhMap : Jvm.JvmHeap W9fPcExt := { objects := #[.instance cMap [("$this_unsafeTransform$inlined", .ext (.flowObj "src"))]] }
    let jhMap1 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance cMap [("$this_unsafeTransform$inlined", .ext (.flowObj "src"))], .instance cMap1 [("this$0", .heapRef 0), ("label", .i32 0), ("result", .null)]] }
    let jhMap2 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance cMap2 [("$this_unsafeFlow", .ext .collectorObj)]] }
    let jhMap21 : Jvm.JvmHeap W9fPcExt := { objects := #[.instance cMap2 [("$this_unsafeFlow", .ext .collectorObj)], .instance cMap21 [("this$0", .heapRef 0), ("label", .i32 0), ("result", .null)]] }
    -- $5$3$1$3 (5)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext (.mapObj 0)), (2, .ext .mutStatePrevMap), (3, .null)] hpMaps { objects := #[.instance c5313 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 120 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpMaps jh5313) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 35 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_create_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj), (2, .ext .continuation)] hpMaps jh5313) = some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 180 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj), (2, .ext .continuation)] hpMaps jh5313) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks3 210 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_3_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj), (2, .ext .continuation)] hpMaps jh5313) = some (.ext .unitObj, st)) ∧
    -- $$inlined$map$1 and inner classes (8)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 20 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_1_init_prog (w9fPcInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext .continuation)] {} jhMap1) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 180 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhMap1) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 20 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_1_init_prog (w9fPcInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext .continuation)] {} jhMap21) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 200 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhMap21) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 20 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .collectorObj)] {} { objects := #[.instance cMap2 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 160 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_2_emit_prog (w9fPcInitState [(0, .heapRef 0), (1, .null), (2, .ext .continuation)] {} jhMap2) = some (.ext .unitObj, st) ∧ st.heap.collectorEmitCount = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 20 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext (.flowObj "src"))] {} { objects := #[.instance cMap []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 150 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend__inlined_map_1_collect_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .collectorObj), (2, .ext .continuation)] {} jhMap) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    -- $5$3$1 (6)
    (∃ st, Jvm.runJvmRes w9fPcHooks0 25 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_init_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext (.mapObj 0)), (2, .ext .mutStatePrevMap), (3, .null)] hpMaps { objects := #[.instance c531 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 100 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpMaps jh531) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks1 35 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_create_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] hpMaps jh531) = some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks2 150 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invoke_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] hpMaps jh531) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks3 190 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invoke_1_prog (w9fPcInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] hpMaps jh531) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fPcHooks0 80 PatternCollectionsUiKt_PatternCollectionsUi_5_3_1_invokeSuspend_lambda_0_prog (w9fPcInitState [(0, .ext (.mapObj 0))] hpMaps jh531) = some (.heapRef 1, st)) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
