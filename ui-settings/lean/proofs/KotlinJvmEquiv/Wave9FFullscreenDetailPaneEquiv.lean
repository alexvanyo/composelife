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

/-! ### Wave 9F Part 5: `FullscreenSettingsDetailPaneKt` & `ComposableSingletons$FullscreenSettingsDetailPaneKt`
    (65 lifted methods)
    Covers `FullscreenSettingsDetailPane`, `SettingsCategoryDetail`, `StandardSettingsCategoryDetail`,
    `PatternCollectionsDetail`, all 6 `ComposableSingletons` lambdas, `onFinishedScrollingToSetting`
    method reference, `PullToRefresh` + scroll-to-setting `LaunchedEffect` coroutines, and all
    Compose delegate accessors and recomposition lambdas. -/

/-- The 4 `SettingsCategory` variants routed by `SettingsCategoryDetail`. -/
inductive W9fDetailCat where
  | algorithm
  | visual
  | featureFlags
  | patternCollections
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for Wave 9F Part 5 (`FullscreenSettingsDetailPane`). -/
inductive W9fFdpExt where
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
  | tooltipScope
  | tooltipDefaults
  | tooltipAnchorCompanion
  | tooltipPosProvider
  | tooltipState
  | materialTheme
  | colorScheme
  | typography
  | textStyle (name : String)
  | localBgColor
  | boxedColor (argb : UInt64)
  | boxedDp (bits : UInt32)
  | boxedBoolVal (b : Bool)
  | windowInsetsCompanion
  | windowInsets (name : String)
  | windowInsetsSidesCompanion
  | iconsAutoMirrored
  | iconsAutoMirroredFilled
  | imageVector (name : String)
  | resizeModeCompanion
  | resizeModeRemeasure
  | stringsSingleton
  | paramStr (key : String)
  | settingUiCtx
  | repo
  | detailPaneState
  | scrollState
  | onBackFn
  | onFinishedFn
  | cat (c : W9fDetailCat)
  | settingVal (id : Nat)
  | settingList (ids : List Nat)
  | iterId (id : Nat)
  | layoutCoords (topBits : UInt32)
  | rect (topBits : UInt32)
  | dpState (bits : UInt32)
  | boolState
  | coordsState
  | updatedFnState
  | emptyCoroutineContext
  | coroutineScope
  | coroutineSuspended
  | continuation
  | jobObj
  | csSingleton
  | lam (tag : String)
  | composableLam (key : UInt32)
  deriving Repr, Inhabited

abbrev W9fFdpVal := Jvm.JvmVal W9fFdpExt

/-- Verification heap for Wave 9F Part 5. -/
structure W9fFdpHeap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  isListVisible : Bool := false
  isDetailVisible : Bool := true
  paneCategory : W9fDetailCat := .algorithm
  settingToScrollTo : Option Nat := some 1
  canScrollBackward : Bool := true
  isRefreshing : Bool := false
  storedCoords : Option UInt32 := some 1120403456 -- 100.0f
  iters : List (Nat × List W9fFdpVal) := []
  nextIterId : Nat := 0
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  emittedSurfaces : Nat := 0
  emittedTexts : List String := []
  emittedIcons : List String := []
  emittedIconButtons : Nat := 0
  emittedTooltips : Nat := 0
  emittedPullToRefresh : Nat := 0
  emittedSettingUi : List Nat := []
  launchedEffects : Nat := 0
  launchedCoroutines : Nat := 0
  syncCalls : Nat := 0
  scrollCalls : List UInt32 := []
  finishedScrollCalls : Nat := 0
  paneStateFinishedCalls : Nat := 0
  dispatchedDetail : Option String := none
  recomposedCalls : List String := []
  deriving Inhabited

abbrev W9fFdpState := Jvm.JvmState W9fFdpExt W9fFdpHeap

private def w9fFdpBeqRefExt : W9fFdpExt → W9fFdpExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .cat a, .cat b => some (a == b)
  | .settingVal a, .settingVal b => some (a == b)
  | _, _ => none

private def w9fFdpInitState (slots : List (Nat × W9fFdpVal))
    (hp : W9fFdpHeap := {}) (jh : Jvm.JvmHeap W9fFdpExt := {}) : W9fFdpState :=
  Jvm.initJvmState slots .null hp jh

private def w9fFdpBuildSlots : Nat → List W9fFdpVal → List (Nat × W9fFdpVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: w9fFdpBuildSlots (idx + 1) vs

private def w9fFdpPopArgs : Nat → List W9fFdpVal → List W9fFdpVal → Option (List W9fFdpVal × List W9fFdpVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => w9fFdpPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def w9fFdpInvoke (hooks : Jvm.JvmHooks W9fFdpExt W9fFdpHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (args : List W9fFdpVal)
    (st : W9fFdpState) (rest : List W9fFdpVal) (pushRet : Bool := true) :
    Option W9fFdpState ⊕ Option W9fFdpVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fFdpInitState (w9fFdpBuildSlots 0 args) st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    let stk' := if pushRet then ret :: rest else rest
    .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9fFdpAllocIter (hp : W9fFdpHeap) (items : List W9fFdpVal) : Nat × W9fFdpHeap :=
  let id := hp.nextIterId
  (id, { hp with iters := (id, items) :: hp.iters, nextIterId := id + 1 })

private def w9fFdpLookupIter? (hp : W9fFdpHeap) (id : Nat) : Option (List W9fFdpVal) :=
  (hp.iters.find? (fun p => p.1 == id)).map Prod.snd

private def w9fFdpUpdateIter (hp : W9fFdpHeap) (id : Nat) (rest : List W9fFdpVal) : W9fFdpHeap :=
  { hp with iters := hp.iters.map fun p => if p.1 == id then (id, rest) else p }

/-- Level 0 hooks for `FullscreenSettingsDetailPaneKt` & `ComposableSingletons`. -/
def w9fFdpHooks0 : Jvm.JvmHooks W9fFdpExt W9fFdpHeap where
  beqRefExt := w9fFdpBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function0") &&
      a == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$FullscreenSettingsDetailPane$1$1") ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/coroutines/Continuation") &&
      (a == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$2$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$3$1$1$2$1" ||
       a == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1"))
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/Applier", .applier => true
    | _, _ => false
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "androidx/compose/foundation/layout/Arrangement$Vertical", .arrangement _ => some (.ext e)
    | "androidx/compose/foundation/layout/BoxScope", .boxScope => some (.ext e)
    | "androidx/compose/foundation/layout/ColumnScope", .colScope => some (.ext e)
    | "androidx/compose/runtime/CompositionLocal", .localBgColor => some (.ext e)
    | "androidx/compose/runtime/MutableState", .boolState => some (.ext e)
    | "androidx/compose/runtime/MutableState", .coordsState => some (.ext e)
    | "androidx/compose/runtime/State", .dpState _ => some (.ext e)
    | "androidx/compose/runtime/State", .boolState => some (.ext e)
    | "androidx/compose/runtime/State", .coordsState => some (.ext e)
    | "androidx/compose/runtime/State", .updatedFnState => some (.ext e)
    | "androidx/compose/ui/graphics/Color", .boxedColor _ => some (.ext e)
    | "androidx/compose/ui/unit/Dp", .boxedDp _ => some (.ext e)
    | "androidx/compose/ui/layout/LayoutCoordinates", .layoutCoords _ => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState", .detailPaneState => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/Setting", .settingVal _ => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory", .cat _ => some (.ext e)
    | "java/lang/Boolean", .boxedBoolVal _ => some (.ext e)
    | "java/lang/Iterable", .settingList _ => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => some (.ext e)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope => some (.ext e)
    | "kotlin/jvm/functions/Function0", .onBackFn => some (.ext e)
    | "kotlin/jvm/functions/Function0", .onFinishedFn => some (.ext e)
    | "kotlin/jvm/functions/Function0", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function1", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .composableLam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .composableLam _ => some (.ext e)
    | "kotlin/reflect/KFunction", .lam _ => some (.ext e)
    | _, _ => none
  formatConcatArgExt := fun _ _ v =>
    match v with
    | .ext (.settingVal id) => some s!"S{id}"
    | _ => none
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
      | "androidx/compose/ui/node/ComposeUiNode" => if field == "Companion" then some (.ext .uiNodeCompanion) else none
      | "androidx/compose/runtime/Composer" => if field == "Companion" then some (.ext .composerCompanion) else none
      | "androidx/compose/material3/MaterialTheme" => if field == "INSTANCE" then some (.ext .materialTheme) else none
      | "androidx/compose/material3/TooltipDefaults" => if field == "INSTANCE" then some (.ext .tooltipDefaults) else none
      | "androidx/compose/material3/TooltipAnchorPosition" => if field == "Companion" then some (.ext .tooltipAnchorCompanion) else none
      | "androidx/compose/material/icons/Icons$AutoMirrored" => if field == "INSTANCE" then some (.ext .iconsAutoMirrored) else none
      | "androidx/compose/foundation/layout/WindowInsets" => if field == "Companion" then some (.ext .windowInsetsCompanion) else none
      | "androidx/compose/foundation/layout/WindowInsetsSides" => if field == "Companion" then some (.ext .windowInsetsSidesCompanion) else none
      | "androidx/compose/animation/SharedTransitionScope$ResizeMode" => if field == "Companion" then some (.ext .resizeModeCompanion) else none
      | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
      | "kotlin/coroutines/EmptyCoroutineContext" => if field == "INSTANCE" then some (.ext .emptyCoroutineContext) else none
      | "com/alexvanyo/composelife/ui/settings/resources/Strings" => if field == "INSTANCE" then some (.ext .stringsSingleton) else none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
      | "com/alexvanyo/composelife/ui/settings/SettingUi" => if field == "$stable" then some (.i32 0) else none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm" => some (.ext (.cat .algorithm))
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual" => some (.ext (.cat .visual))
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags" => some (.ext (.cat .featureFlags))
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections" => some (.ext (.cat .patternCollections))
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" =>
        if field == "INSTANCE" then some (.ext .csSingleton) else some .null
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
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match st.stack with
        | .i32 _ :: .str _ :: .str _ :: _ :: recv :: .i32 _ :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "receiver" recv })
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
    else if method == "startReplaceGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "endReplaceGroup" || method == "startReusableNode" || method == "useNode" || method == "endNode" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "createNode" || method == "updateRememberedValue" then
      match st.stack with
      | _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "rememberedValue" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    else if method == "getInserting" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "getApplier" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | _ => .inr none
    else if method == "getCurrentCompositionLocalMap" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | _ => .inr none
    else if method == "consume" then
      match st.stack with
      | .ext .localBgColor :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/foundation/layout/BoxScope" =>
        if method == "align" then
          match st.stack with
          | .ext (.alignment a) :: .ext (.modifier ts) :: .ext .boxScope :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ [s!"align({a})"])) :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/ui/Modifier" =>
        if method == "then" then
          match st.stack with
          | .ext (.modifier b) :: .ext (.modifier a) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (a ++ b)) :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/State" =>
        if method == "getValue" then
          match st.stack with
          | .ext (.dpState bits) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDp bits) :: rest })
          | .ext .boolState :: rest => .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.isRefreshing :: rest })
          | .ext .coordsState :: rest =>
            let ret := match st.heap.storedCoords with | some b => .ext (.layoutCoords b) | none => .null
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
          | .ext .updatedFnState :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .onFinishedFn :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/MutableState" =>
        if method == "setValue" then
          match st.stack with
          | .boxedBool b :: .ext .boolState :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with isRefreshing := b } })
          | .ext (.layoutCoords b) :: .ext .coordsState :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with storedCoords := some b } })
          | .null :: .ext .coordsState :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with storedCoords := none } })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState" =>
        match method, st.stack with
        | "getSettingsCategory", .ext .detailPaneState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cat st.heap.paneCategory) :: rest })
        | "isDetailVisible", .ext .detailPaneState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isDetailVisible then 1 else 0) :: rest })
        | "isListVisible", .ext .detailPaneState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isListVisible then 1 else 0) :: rest })
        | "getSettingToScrollTo", .ext .detailPaneState :: rest =>
          let ret := match st.heap.settingToScrollTo with | some id => .ext (.settingVal id) | none => .null
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | "onFinishedScrollingToSetting", .ext .detailPaneState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with paneStateFinishedCalls := st.heap.paneStateFinishedCalls + 1 } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/data/PatternCollectionRepository" =>
        if method == "synchronizePatternCollections" then
          match st.stack with
          | _ :: .ext .repo :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedBoolVal true) :: rest,
                                 heap := { st.heap with syncCalls := st.heap.syncCalls + 1 } })
          | _ => .inr none
        else .inr none
      | "java/lang/Iterable" =>
        if method == "iterator" then
          match st.stack with
          | .ext (.settingList ids) :: rest =>
            let (id, hp') := w9fFdpAllocIter st.heap (ids.map fun i => .ext (.settingVal i))
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | _ => .inr none
        else .inr none
      | "java/util/Iterator" =>
        match method, st.stack with
        | "hasNext", .ext (.iterId id) :: rest =>
          match w9fFdpLookupIter? st.heap id with
          | some rem => .inl (some { st with pc := st.pc + 1, stack := .i32 (if rem.isEmpty then 0 else 1) :: rest })
          | none => .inr none
        | "next", .ext (.iterId id) :: rest =>
          match w9fFdpLookupIter? st.heap id with
          | some (x :: rem) => .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := w9fFdpUpdateIter st.heap id rem })
          | _ => .inr none
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function0" =>
        if method == "invoke" then
          match st.stack with
          | .ext .onFinishedFn :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                 heap := { st.heap with finishedScrollCalls := st.heap.finishedScrollCalls + 1 } })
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
    | "java/lang/Boolean" =>
      if method == "booleanValue" then
        match st.stack with
        | .ext (.boxedBoolVal b) :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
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
      | "spacedBy-0680j_4", .f32 _ :: .ext (.arrangement "INSTANCE") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement "SpacedBy") :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/Modifier$Companion" =>
      if method == "then" then
        match st.stack with
        | .ext (.modifier b) :: .ext (.modifier a) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (a ++ b)) :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/foundation/ScrollState" =>
      if method == "getCanScrollBackward" then
        match st.stack with
        | .ext .scrollState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.canScrollBackward then 1 else 0) :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/foundation/layout/WindowInsetsSides$Companion" =>
      match method, st.stack with
      | "getHorizontal-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 15 :: rest })
      | "getTop-JoeWqyM", .ext .windowInsetsSidesCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 16 :: rest })
      | _, _ => .inr none
    | "androidx/compose/material/icons/Icons$AutoMirrored" =>
      if method == "getDefault" then
        match st.stack with
        | .ext .iconsAutoMirrored :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .iconsAutoMirroredFilled :: rest })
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
      if method == "getSurface-0d7_KjU" then
        match st.stack with
        | .ext .colorScheme :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 0xFFFEF7FF00000000 :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/Typography" =>
      if method == "getTitleLarge" then
        match st.stack with
        | .ext .typography :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.textStyle "titleLarge") :: rest })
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
        match st.stack with
        | .i32 _ :: .i32 _ :: .ext .composer :: .f32 _ :: .i32 _ :: .ext .tooltipDefaults :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipPosProvider :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/animation/SharedTransitionScope$ResizeMode$Companion" =>
      if method == "getRemeasureToBounds" then
        match st.stack with
        | .ext .resizeModeCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .resizeModeRemeasure :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/geometry/Rect" =>
      if method == "getTop" then
        match st.stack with
        | .ext (.rect b) :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits b) :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/graphics/Color" =>
      if method == "unbox-impl" then
        match st.stack with
        | .ext (.boxedColor c) :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/unit/Dp" =>
      if method == "unbox-impl" then
        match st.stack with
        | .ext (.boxedDp b) :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits b) :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 0) :: rest })
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest => if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "areEqual" then
      match st.stack with
      | b :: a :: rest =>
        let eq :=
          match a, b with
          | .ext (.cat x), .ext (.cat y) => x == y
          | .ext (.settingVal x), .ext (.settingVal y) => x == y
          | .null, .null => true
          | _, _ => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "java/lang/Long" =>
            if method == "hashCode" then
              match st.stack with | .i64 _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/ui/unit/Dp" =>
            if method == "constructor-impl" then
              match st.stack with | .f32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/animation/core/AnimateAsStateKt" =>
            if method == "animateDpAsState-AjpBEmI" then
              match st.stack with
              | .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: _ :: .f32 dp :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.dpState dp.toBits) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/ScrollKt" =>
            match method, st.stack with
            | "rememberScrollState", .i32 _ :: .i32 _ :: .ext .composer :: .i32 _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .scrollState :: rest })
            | "verticalScroll$default", _ :: .i32 _ :: .i32 _ :: _ :: .i32 _ :: .ext .scrollState :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["verticalScroll"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/foundation/ScrollState" =>
            if method == "animateScrollTo$default" then
              match st.stack with
              | _ :: .i32 _ :: _ :: _ :: .i32 px :: .ext .scrollState :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                     heap := { st.heap with scrollCalls := st.heap.scrollCalls ++ [px] } })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/BoxKt" =>
            if method == "maybeCachedBoxMeasurePolicy" then
              match st.stack with | .i32 _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Box") :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/ColumnKt" =>
            if method == "columnMeasurePolicy" then
              match st.stack with | .i32 _ :: .ext .composer :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Column") :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/SizeKt" =>
            match method, st.stack with
            | "fillMaxSize$default", _ :: .i32 _ :: .f32 _ :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["fillMaxSize"])) :: rest })
            | "fillMaxWidth$default", _ :: .i32 _ :: .f32 _ :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["fillMaxWidth"])) :: rest })
            | "height-3ABfNKs", .f32 _ :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["height"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/foundation/layout/PaddingKt" =>
            if method == "padding-VpY3zN4$default" then
              match st.stack with
              | _ :: .i32 _ :: .f32 _ :: .f32 _ :: .ext (.modifier ts) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["padding"])) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/WindowInsets_notMobileKt" =>
            if method == "getSafeDrawing" then
              match st.stack with
              | .i32 _ :: .ext .composer :: .ext .windowInsetsCompanion :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets "safeDrawing") :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/WindowInsetsSides" =>
            if method == "plus-gK_yJZ4" then
              match st.stack with | .i32 b :: .i32 a :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (a ||| b) :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/WindowInsetsKt" =>
            if method == "only-bOOhFvg" then
              match st.stack with | .i32 _ :: .ext (.windowInsets w) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets w) :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/WindowInsetsPaddingKt" =>
            match method, st.stack with
            | "windowInsetsPadding", .ext (.windowInsets _) :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["insets"])) :: rest })
            | "consumeWindowInsets", .ext (.windowInsets _) :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["consumeInsets"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/foundation/layout/WindowInsetsPadding_skikoKt" =>
            match method, st.stack with
            | "imePadding", .ext (.modifier ts) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["ime"])) :: rest })
            | "safeDrawingPadding", .ext (.modifier ts) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["safeDrawing"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/material/icons/automirrored/filled/ArrowBackKt" =>
            if method == "getArrowBack" then
              match st.stack with | .ext .iconsAutoMirroredFilled :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "ArrowBack") :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/material3/IconKt" =>
            if method == "Icon-ww6aTOc" then
              match w9fFdpPopArgs 7 [] st.stack with
              | some ((args : List W9fFdpVal), rest) =>
                let nm := match args[0]? with | some (Jvm.JvmVal.ext (W9fFdpExt.imageVector s)) => s | _ => ""
                .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedIcons := st.heap.emittedIcons ++ [nm] } })
              | none => .inr none
            else .inr none
          | "androidx/compose/material3/IconButtonKt" =>
            if method == "IconButton" then
              match w9fFdpPopArgs 10 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedIconButtons := st.heap.emittedIconButtons + 1 } })
              | none => .inr none
            else .inr none
          | "androidx/compose/material3/SurfaceKt" =>
            if method == "Surface-T9BRK9s" then
              match w9fFdpPopArgs 11 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedSurfaces := st.heap.emittedSurfaces + 1 } })
              | none => .inr none
            else .inr none
          | "androidx/compose/material3/TextKt" =>
            if method == "Text-Nvy7gAk" then
              match w9fFdpPopArgs 22 [] st.stack with
              | some ((args : List W9fFdpVal), rest) =>
                let txt := match args[0]? with | some (Jvm.JvmVal.str s) => s | _ => ""
                .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedTexts := st.heap.emittedTexts ++ [txt] } })
              | none => .inr none
            else .inr none
          | "androidx/compose/material3/TooltipKt" =>
            match method with
            | "rememberTooltipState" =>
              match w9fFdpPopArgs 6 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest })
              | none => .inr none
            | "PlainTooltip-gv3ox5I" =>
              match w9fFdpPopArgs 13 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedTooltips := st.heap.emittedTooltips + 1 } })
              | none => .inr none
            | "TooltipBox" =>
              match w9fFdpPopArgs 12 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedTooltips := st.heap.emittedTooltips + 1 } })
              | none => .inr none
            | _ => .inr none
          | "androidx/compose/material3/pulltorefresh/PullToRefreshKt" =>
            if method == "PullToRefreshBox-gMrHQkA" then
              match w9fFdpPopArgs 12 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedPullToRefresh := st.heap.emittedPullToRefresh + 1 } })
              | none => .inr none
            else .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            match method, st.stack with
            | "createCompositionCoroutineScope", .ext .composer :: .ext .emptyCoroutineContext :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest })
            | "LaunchedEffect", .i32 _ :: .ext .composer :: _ :: _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with launchedEffects := st.heap.launchedEffects + 1 } })
            | _, _ => .inr none
          | "androidx/compose/runtime/SnapshotStateKt" =>
            match method, st.stack with
            | "mutableStateOf$default", _ :: .i32 _ :: _ :: .boxedBool b :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .boolState :: rest, heap := { st.heap with isRefreshing := b } })
            | "mutableStateOf$default", _ :: .i32 _ :: _ :: .null :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .coordsState :: rest, heap := { st.heap with storedCoords := none } })
            | "rememberUpdatedState", .i32 _ :: .ext .composer :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .updatedFnState :: rest })
            | _, _ => .inr none
          | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
            match method, st.stack with
            | "composableLambdaInstance", _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
            | "rememberComposableLambda", .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
            | _, _ => .inr none
          | "androidx/compose/ui/layout/LayoutCoordinatesKt" =>
            if method == "boundsInParent" then
              match st.stack with | .ext (.layoutCoords b) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.rect b) :: rest }) | _ => .inr none
            else .inr none
          | "androidx/compose/ui/layout/OnPlacedModifierKt" =>
            if method == "onPlaced" then
              match st.stack with | _ :: .ext (.modifier ts) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["onPlaced"])) :: rest }) | _ => .inr none
            else .inr none
          | "kotlin/math/MathKt" =>
            if method == "roundToInt" then
              match st.stack with | .f32 _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 100 :: rest }) | _ => .inr none
            else .inr none
          | "kotlinx/coroutines/BuildersKt" =>
            if method == "launch$default" then
              match st.stack with
              | _ :: .i32 _ :: _ :: _ :: _ :: .ext .coroutineScope :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .jobObj :: rest,
                                     heap := { st.heap with launchedCoroutines := st.heap.launchedCoroutines + 1 } })
              | _ => .inr none
            else .inr none
          | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
            if method == "throwNoWhenBranchMatchedException" then
              match st.stack with | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest }) | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt" =>
            if method == "getLocalBackgroundColor" then .inl (some { st with pc := st.pc + 1, stack := .ext .localBgColor :: st.stack }) else .inr none
          | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
            if method == "parameterizedStringResource" then
              match st.stack with | .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest => .inl (some { st with pc := st.pc + 1, stack := .str k :: rest }) | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" =>
            match st.stack with | .ext .stringsSingleton :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest }) | _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/SettingsCategoryKt" =>
            if method == "getSettings" then
              match st.stack with | .ext (.cat _) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.settingList [1]) :: rest }) | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt" =>
            if method == "getTitle" then
              match st.stack with | .i32 _ :: .ext .composer :: .ext (.cat _) :: rest => .inl (some { st with pc := st.pc + 1, stack := .str "CategoryTitle" :: rest }) | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" =>
            if method == "SettingUi" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: .ext (.settingVal id) :: .ext .settingUiCtx :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedSettingUi := st.heap.emittedSettingUi ++ [id] } })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt" =>
            if method == "trySharedBounds" then
              match w9fFdpPopArgs 13 [] st.stack with
              | some ((args : List W9fFdpVal), rest) =>
                let m := match args[0]? with | some v => v | none => .ext (.modifier [])
                .inl (some { st with pc := st.pc + 1, stack := m :: rest })
              | none => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" =>
            match method with
            | "FullscreenSettingsDetailPane" =>
              match w9fFdpPopArgs 8 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["DetailPane"] } })
              | none => .inr none
            | "SettingsCategoryDetail" =>
              match w9fFdpPopArgs 12 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedDetail := some "SettingsCategoryDetail", recomposedCalls := st.heap.recomposedCalls ++ ["CategoryDetail"] } })
              | none => .inr none
            | "StandardSettingsCategoryDetail" =>
              match w9fFdpPopArgs 11 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedDetail := some "Standard", recomposedCalls := st.heap.recomposedCalls ++ ["Standard"] } })
              | none => .inr none
            | "PatternCollectionsDetail" =>
              match w9fFdpPopArgs 11 [] st.stack with
              | some (_, rest) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with dispatchedDetail := some "PatternCollections", recomposedCalls := st.heap.recomposedCalls ++ ["PatternCollections"] } })
              | none => .inr none
            | _ => .inr none
          | _ => .inr none
  stepInvokeDynamic := fun st method _bsmArg desc =>
    if method == "makeConcatWithConstants" then
      match st.stack with
      | .ext (.settingVal id) :: rest => .inl (some { st with pc := st.pc + 1, stack := .str s!"SettingUi-S{id}" :: rest })
      | _ => .inr none
    else if method == "LambdaMetafactory" then
      if desc.startsWith "()" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "lam0") :: st.stack })
      else
        match st.stack with
        | .i32 _ :: .i32 _ :: _ :: .ext .onFinishedFn :: _ :: .ext .onBackFn :: .i32 _ :: .ext .scrollState :: .ext (.cat _) :: .ext .repo :: .ext .settingUiCtx :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "recompCatDetail") :: rest })
        | .i32 _ :: .i32 _ :: _ :: .ext .onFinishedFn :: _ :: .ext .onBackFn :: .i32 _ :: .ext .scrollState :: _ :: .ext .settingUiCtx :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "recompDetail") :: rest })
        | .i32 _ :: .i32 _ :: _ :: .ext .onBackFn :: .ext .detailPaneState :: .ext .repo :: .ext .settingUiCtx :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "recompPane") :: rest })
        | _ :: .ext .onFinishedFn :: .ext .settingUiCtx :: .ext .onBackFn :: _ :: .ext .scrollState :: .i32 _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "surfaceContent") :: rest })
        | _ :: .ext .onFinishedFn :: .ext .settingUiCtx :: .ext .scrollState :: .i32 _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "ptrContent") :: rest })
        | .ext .boolState :: .ext .repo :: .ext .coroutineScope :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "onRefresh") :: rest })
        | .ext .onBackFn :: .ext (.cat _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "stdTopBar") :: rest })
        | .ext .onBackFn :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "backLam") :: rest })
        | .ext .coordsState :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "onPlaced") :: rest })
        | _ => .inr none
    else .inr none

/-- Level 1 hooks: dispatches leaf `<init>`, delegate `lambda$*`, and `$1$1.invoke` onto level 0. -/
def w9fFdpHooks1 : Jvm.JvmHooks W9fFdpExt W9fFdpHeap :=
  { w9fFdpHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls with
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt" =>
          match st.stack with | r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks0 10 ComposableSingletons_FullscreenSettingsDetailPaneKt_init_prog [r] st rest false | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$FullscreenSettingsDetailPane$1$1" =>
          match st.stack with | recv :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks0 20 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_1_1_init_prog [r, recv] st rest false | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$2$1$1" =>
          match st.stack with | cont :: ms :: rp :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_init_prog [r, rp, ms, cont] st rest false | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$3$1$1$2$1" =>
          match w9fFdpPopArgs 7 [] st.stack with | some (args, rest) => w9fFdpInvoke w9fFdpHooks0 35 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_init_prog args st rest false | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1" =>
          match w9fFdpPopArgs 7 [] st.stack with | some (args, rest) => w9fFdpInvoke w9fFdpHooks0 35 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_init_prog args st rest false | none => .inr none
        | _ => w9fFdpHooks0.stepInvokeSpecial st cls method desc
      else w9fFdpHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$FullscreenSettingsDetailPane$1$1", "invoke" =>
        match st.stack with | r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks0 20 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_1_1_invoke_prog [r] st rest false | _ => .inr none
      | _, _ => w9fFdpHooks0.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" then
        match method, st.stack with
        | "StandardSettingsCategoryDetail$lambda$0$0$0", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_0_prog [s] st rest
        | "StandardSettingsCategoryDetail$lambda$0$0$2$0$1", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_1_prog [s] st rest
        | "StandardSettingsCategoryDetail$lambda$0$0$2$0$2", v :: s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_2_prog [s, v] st rest false
        | "StandardSettingsCategoryDetail$lambda$0$0$2$0$4", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_4_prog [s] st rest
        | "PatternCollectionsDetail$lambda$0$0$0", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_0_prog [s] st rest
        | "PatternCollectionsDetail$lambda$0$0$3", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_3_prog [s] st rest
        | "PatternCollectionsDetail$lambda$0$0$4", v :: s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_4_prog [s, v] st rest false
        | "PatternCollectionsDetail$lambda$0$0$6$0$0$1", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_1_prog [s] st rest
        | "PatternCollectionsDetail$lambda$0$0$6$0$0$2", v :: s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_2_prog [s, v] st rest false
        | "PatternCollectionsDetail$lambda$0$0$6$0$0$4", s :: rest =>
          w9fFdpInvoke w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_4_prog [s] st rest
        | _, _ => w9fFdpHooks0.stepInvokeStatic st cls method desc
      else w9fFdpHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: dispatches `access$*`, coroutine `create` onto level 1. -/
def w9fFdpHooks2 : Jvm.JvmHooks W9fFdpExt W9fFdpHeap :=
  { w9fFdpHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" then
        match method, st.stack with
        | "access$StandardSettingsCategoryDetail$lambda$0$0$2$0$1", s :: rest =>
          w9fFdpInvoke w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_StandardSettingsCategoryDetail_lambda_0_0_2_0_1_prog [s] st rest
        | "access$StandardSettingsCategoryDetail$lambda$0$0$2$0$4", s :: rest =>
          w9fFdpInvoke w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_StandardSettingsCategoryDetail_lambda_0_0_2_0_4_prog [s] st rest
        | "access$PatternCollectionsDetail$lambda$0$0$4", v :: s :: rest =>
          w9fFdpInvoke w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_PatternCollectionsDetail_lambda_0_0_4_prog [s, v] st rest false
        | "access$PatternCollectionsDetail$lambda$0$0$6$0$0$1", s :: rest =>
          w9fFdpInvoke w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_PatternCollectionsDetail_lambda_0_0_6_0_0_1_prog [s] st rest
        | "access$PatternCollectionsDetail$lambda$0$0$6$0$0$4", s :: rest =>
          w9fFdpInvoke w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_PatternCollectionsDetail_lambda_0_0_6_0_0_4_prog [s] st rest
        | _, _ => w9fFdpHooks1.stepInvokeStatic st cls method desc
      else w9fFdpHooks1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$2$1$1", "create" =>
        match st.stack with | cont :: o :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks1 35 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_create_prog [r, o, cont] st rest | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$3$1$1$2$1", "create" =>
        match st.stack with | cont :: o :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks1 45 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_create_prog [r, o, cont] st rest | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1", "create" =>
        match st.stack with | cont :: o :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks1 45 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_create_prog [r, o, cont] st rest | _ => .inr none
      | _, _ => w9fFdpHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatches coroutine `invokeSuspend` onto level 2. -/
def w9fFdpHooks3 : Jvm.JvmHooks W9fFdpExt W9fFdpHeap :=
  { w9fFdpHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$2$1$1", "invokeSuspend" =>
        match st.stack with | a :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks2 90 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_invokeSuspend_prog [r, a] st rest | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$3$1$1$2$1", "invokeSuspend" =>
        match st.stack with | a :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks2 100 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_invokeSuspend_prog [r, a] st rest | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1", "invokeSuspend" =>
        match st.stack with | a :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks2 100 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_invokeSuspend_prog [r, a] st rest | _ => .inr none
      | _, _ => w9fFdpHooks2.stepInvokeVirtual st cls method desc }

/-- Level 4 hooks: dispatches coroutine `invoke` onto level 3. -/
def w9fFdpHooks4 : Jvm.JvmHooks W9fFdpExt W9fFdpHeap :=
  { w9fFdpHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$2$1$1", "invoke" =>
        match st.stack with | cont :: sc :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks3 130 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_invoke_prog [r, sc, cont] st rest | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$3$1$1$2$1", "invoke" =>
        match st.stack with | cont :: sc :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks3 140 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_invoke_prog [r, sc, cont] st rest | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1", "invoke" =>
        match st.stack with | cont :: sc :: r@(.heapRef _) :: rest => w9fFdpInvoke w9fFdpHooks3 140 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_invoke_prog [r, sc, cont] st rest | _ => .inr none
      | _, _ => w9fFdpHooks3.stepInvokeVirtual st cls method desc }

/-! #### Section 1: `ComposableSingletons$FullscreenSettingsDetailPaneKt` (14 methods) -/

theorem fdp_singletons_equiv :
    let cls := "com/alexvanyo/composelife/ui/settings/ComposableSingletons$FullscreenSettingsDetailPaneKt"
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 15 ComposableSingletons_FullscreenSettingsDetailPaneKt_init_prog
        (w9fFdpInitState [(0, .heapRef 0)] {} { objects := #[.instance cls []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 20 ComposableSingletons_FullscreenSettingsDetailPaneKt_clinit_prog
        (w9fFdpInitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? cls "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 ComposableSingletons_FullscreenSettingsDetailPaneKt_getLambda__1501021855_ComposeLife_ui_settings_prog (w9fFdpInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 2793945441), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 ComposableSingletons_FullscreenSettingsDetailPaneKt_getLambda_1234791155_ComposeLife_ui_settings_prog (w9fFdpInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 1234791155), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 ComposableSingletons_FullscreenSettingsDetailPaneKt_getLambda_502719149_ComposeLife_ui_settings_prog (w9fFdpInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 502719149), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 ComposableSingletons_FullscreenSettingsDetailPaneKt_getLambda_390503213_ComposeLife_ui_settings_prog (w9fFdpInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 390503213), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 ComposableSingletons_FullscreenSettingsDetailPaneKt_getLambda_1299158235_ComposeLife_ui_settings_prog (w9fFdpInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 1299158235), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 ComposableSingletons_FullscreenSettingsDetailPaneKt_getLambda__112598687_ComposeLife_ui_settings_prog (w9fFdpInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 4182368609), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 90 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda__1501021855__lambda_0_prog (w9fFdpInitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getBack"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 110 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_1234791155__lambda_0_prog (w9fFdpInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTooltips = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 70 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_502719149__lambda_0_prog (w9fFdpInitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedIcons = ["ArrowBack"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 90 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_390503213__lambda_0_prog (w9fFdpInitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getBack"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 110 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda_1299158235__lambda_0_prog (w9fFdpInitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedTooltips = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 70 ComposableSingletons_FullscreenSettingsDetailPaneKt__get_lambda__112598687__lambda_0_prog (w9fFdpInitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, st) ∧ st.heap.emittedIcons = ["ArrowBack"]) := by
  jvm_prove

/-! #### Section 2: Top-level routing composables & recomposition lambdas (8 methods) -/

theorem fdp_routing_composables_equiv (c : W9fDetailCat) :
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 380 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext .repo), (2, .ext .detailPaneState), (3, .ext .onBackFn),
                          (4, .null), (5, .ext .composer), (6, .i32 0), (7, .i32 4)] { paneCategory := c }) =
      some (.unit, st) ∧ st.heap.dispatchedDetail = some "SettingsCategoryDetail" ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 480 FullscreenSettingsDetailPaneKt_SettingsCategoryDetail_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext .repo), (2, .ext (.cat c)), (3, .ext .scrollState),
                          (4, .i32 1), (5, .ext .onBackFn), (6, .null), (7, .ext .onFinishedFn), (8, .null),
                          (9, .ext .composer), (10, .i32 0), (11, .i32 64)]) =
      some (.unit, st) ∧
      st.heap.dispatchedDetail = some (if c == .patternCollections then "PatternCollections" else "Standard")) := by
  cases c <;> jvm_prove

theorem fdp_surface_wrappers_and_recompose_equiv :
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 380 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)), (2, .ext .scrollState), (3, .i32 1),
                          (4, .ext .onBackFn), (5, .null), (6, .ext .onFinishedFn), (7, .null),
                          (8, .ext .composer), (9, .i32 0), (10, .i32 64)]) =
      some (.unit, st) ∧ st.heap.emittedSurfaces = 1 ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 380 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext .repo), (2, .ext .scrollState), (3, .i32 1),
                          (4, .ext .onBackFn), (5, .null), (6, .ext .onFinishedFn), (7, .null),
                          (8, .ext .composer), (9, .i32 0), (10, .i32 64)]) =
      some (.unit, st) ∧ st.heap.emittedSurfaces = 1 ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 35 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_lambda_1_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext .repo), (2, .ext .detailPaneState), (3, .ext .onBackFn),
                          (4, .ext (.modifier [])), (5, .i32 0), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["DetailPane"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 40 FullscreenSettingsDetailPaneKt_SettingsCategoryDetail_lambda_0_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext .repo), (2, .ext (.cat .algorithm)), (3, .ext .scrollState),
                          (4, .i32 1), (5, .ext .onBackFn), (6, .null), (7, .ext .onFinishedFn), (8, .ext (.modifier [])),
                          (9, .i32 0), (10, .i32 0), (11, .ext .composer), (12, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["CategoryDetail"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 40 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_1_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext (.cat .algorithm)), (2, .ext .scrollState), (3, .i32 1),
                          (4, .ext .onBackFn), (5, .null), (6, .ext .onFinishedFn), (7, .ext (.modifier [])),
                          (8, .i32 0), (9, .i32 0), (10, .ext .composer), (11, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["Standard"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 40 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_1_prog
        (w9fFdpInitState [(0, .ext .settingUiCtx), (1, .ext .repo), (2, .ext .scrollState), (3, .i32 1),
                          (4, .ext .onBackFn), (5, .null), (6, .ext .onFinishedFn), (7, .ext (.modifier [])),
                          (8, .i32 0), (9, .i32 0), (10, .ext .composer), (11, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["PatternCollections"]) := by
  jvm_prove

/-! #### Section 3: Composable body lambdas (9 methods) -/

theorem fdp_standard_body_lambdas_equiv :
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 70 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_0_0_0_prog
        (w9fFdpInitState [(0, .ext .onBackFn), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedIconButtons = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 550 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_1_prog
        (w9fFdpInitState [(0, .ext (.cat .algorithm)), (1, .ext .onBackFn), (2, .ext .composer), (3, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTooltips = 1 ∧ st.heap.emittedTexts = ["CategoryTitle"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_3_0_prog
        (w9fFdpInitState [(0, .ext .coordsState), (1, .ext (.layoutCoords 1120403456))]) =
      some (.ext .unitObj, st) ∧ st.heap.storedCoords = some 1120403456) := by
  jvm_prove

theorem fdp_standard_lambda0_equiv :
    ∃ st, Jvm.runJvmRes w9fFdpHooks1 900 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_prog
        (w9fFdpInitState [(0, .i32 1), (1, .ext .scrollState), (2, .ext (.cat .algorithm)), (3, .ext .onBackFn),
                          (4, .ext .settingUiCtx), (5, .ext .onFinishedFn), (6, .ext (.settingVal 1)),
                          (7, .ext .composer), (8, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedSurfaces = 1 ∧ st.heap.emittedSettingUi = [1] ∧ st.heap.launchedEffects = 1 := by
  jvm_prove

theorem fdp_pattern_body_lambdas_equiv :
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 70 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_1_0_0_0_prog
        (w9fFdpInitState [(0, .ext .onBackFn), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedIconButtons = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 550 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_1_prog
        (w9fFdpInitState [(0, .ext .onBackFn), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTooltips = 1 ∧ st.heap.emittedTexts = ["CategoryTitle"]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 45 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_5_0_prog
        (w9fFdpInitState [(0, .ext .coroutineScope), (1, .ext .repo), (2, .ext .boolState)]) =
      some (.ext .unitObj, st) ∧ st.heap.launchedCoroutines = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_3_0_prog
        (w9fFdpInitState [(0, .ext .coordsState), (1, .ext (.layoutCoords 1120403456))]) =
      some (.ext .unitObj, st) ∧ st.heap.storedCoords = some 1120403456) := by
  jvm_prove

theorem fdp_pattern_lambda0_and_ptr_equiv :
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 600 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_prog
        (w9fFdpInitState [(0, .i32 1), (1, .ext .scrollState), (2, .ext .repo), (3, .ext .onBackFn),
                          (4, .ext .settingUiCtx), (5, .ext .onFinishedFn), (6, .ext (.settingVal 1)),
                          (7, .ext .composer), (8, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedSurfaces = 1 ∧ st.heap.emittedPullToRefresh = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 650 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_prog
        (w9fFdpInitState [(0, .i32 1), (1, .ext .scrollState), (2, .ext .settingUiCtx), (3, .ext .onFinishedFn),
                          (4, .ext (.settingVal 1)), (5, .ext .boxScope), (6, .ext .composer), (7, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedSettingUi = [1] ∧ st.heap.launchedEffects = 1) := by
  jvm_prove

/-! #### Section 4: Delegate accessors, method ref, and 3 coroutine classes (34 methods) -/

theorem fdp_delegates_and_accessors_equiv :
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_0_prog (w9fFdpInitState [(0, .ext (.dpState 1077936128))]) = some (.f32 (Float32.ofBits 1077936128), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_1_prog (w9fFdpInitState [(0, .ext .coordsState)]) = some (.ext (.layoutCoords 1120403456), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_2_prog (w9fFdpInitState [(0, .ext .coordsState), (1, .null)]) = some (.unit, st) ∧ st.heap.storedCoords = none) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_lambda_0_0_2_0_4_prog (w9fFdpInitState [(0, .ext .updatedFnState)]) = some (.ext .onFinishedFn, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_0_prog (w9fFdpInitState [(0, .ext (.dpState 1077936128))]) = some (.f32 (Float32.ofBits 1077936128), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_3_prog (w9fFdpInitState [(0, .ext .boolState)]) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_4_prog (w9fFdpInitState [(0, .ext .boolState), (1, .i32 1)]) = some (.unit, st) ∧ st.heap.isRefreshing = true) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_1_prog (w9fFdpInitState [(0, .ext .coordsState)]) = some (.ext (.layoutCoords 1120403456), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_2_prog (w9fFdpInitState [(0, .ext .coordsState), (1, .null)]) = some (.unit, st) ∧ st.heap.storedCoords = none) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_lambda_0_0_6_0_0_4_prog (w9fFdpInitState [(0, .ext .updatedFnState)]) = some (.ext .onFinishedFn, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_StandardSettingsCategoryDetail_lambda_0_0_2_0_1_prog (w9fFdpInitState [(0, .ext .coordsState)]) = some (.ext (.layoutCoords 1120403456), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_StandardSettingsCategoryDetail_lambda_0_0_2_0_4_prog (w9fFdpInitState [(0, .ext .updatedFnState)]) = some (.ext .onFinishedFn, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_PatternCollectionsDetail_lambda_0_0_4_prog (w9fFdpInitState [(0, .ext .boolState), (1, .i32 1)]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_PatternCollectionsDetail_lambda_0_0_6_0_0_1_prog (w9fFdpInitState [(0, .ext .coordsState)]) = some (.ext (.layoutCoords 1120403456), st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_access_PatternCollectionsDetail_lambda_0_0_6_0_0_4_prog (w9fFdpInitState [(0, .ext .updatedFnState)]) = some (.ext .onFinishedFn, st)) := by
  jvm_prove

theorem fdp_method_ref_and_coroutines_equiv :
    let c11 := "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$FullscreenSettingsDetailPane$1$1"
    let cRef := "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$2$1$1"
    let cScrP := "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$PatternCollectionsDetail$1$1$3$1$1$2$1"
    let cScrS := "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt$StandardSettingsCategoryDetail$1$1$2$1$2$1"
    let jh11 : Jvm.JvmHeap W9fFdpExt := { objects := #[.instance c11 [("receiver", .ext .detailPaneState)]] }
    let jhRef : Jvm.JvmHeap W9fFdpExt := { objects := #[.instance cRef [("$patternCollectionRepository", .ext .repo), ("$isRefreshing$delegate", .ext .boolState), ("label", .i32 0)]] }
    let scrFields : List (String × W9fFdpVal) :=
      [("$settingToScrollTo", .ext (.settingVal 1)), ("$setting", .ext (.settingVal 1)),
       ("$detailScrollState", .ext .scrollState), ("$layoutCoordinates$delegate", .ext .coordsState),
       ("$currentOnFinishedScrollingToSetting$delegate", .ext .updatedFnState), ("label", .i32 0)]
    let jhScrP : Jvm.JvmHeap W9fFdpExt := { objects := #[.instance cScrP scrFields] }
    let jhScrS : Jvm.JvmHeap W9fFdpExt := { objects := #[.instance cScrS scrFields] }
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 20 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_1_1_init_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .detailPaneState)] {} { objects := #[.instance c11 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 20 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_1_1_invoke_prog (w9fFdpInitState [(0, .heapRef 0)] {} jh11) = some (.unit, st) ∧ st.heap.paneStateFinishedCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 30 FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_1_1_invoke_1_prog (w9fFdpInitState [(0, .heapRef 0)] {} jh11) = some (.ext .unitObj, st) ∧ st.heap.paneStateFinishedCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 25 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_init_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .repo), (2, .ext .boolState), (3, .null)] {} { objects := #[.instance cRef []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmResWithHandlers w9fFdpHooks2 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_invokeSuspend_handlers (fun _ _ => none) 90 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_invokeSuspend_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhRef) = some (.returned (.ext .unitObj), st) ∧ st.heap.syncCalls = 1 ∧ st.heap.isRefreshing = false) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 35 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_create_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhRef) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks3 130 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_invoke_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhRef) = some (.ext .unitObj, st) ∧ st.heap.syncCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks4 150 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_2_1_1_invoke_1_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhRef) = some (.ext .unitObj, st) ∧ st.heap.syncCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 35 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_init_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext (.settingVal 1)), (2, .ext (.settingVal 1)), (3, .ext .scrollState), (4, .ext .coordsState), (5, .ext .updatedFnState), (6, .null)] {} { objects := #[.instance cScrP []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks2 100 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_invokeSuspend_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhScrP) = some (.ext .unitObj, st) ∧ st.heap.scrollCalls = [100] ∧ st.heap.finishedScrollCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 45 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_create_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhScrP) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks3 140 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_invoke_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhScrP) = some (.ext .unitObj, st) ∧ st.heap.scrollCalls = [100]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks4 160 FullscreenSettingsDetailPaneKt_PatternCollectionsDetail_1_1_3_1_1_2_1_invoke_1_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhScrP) = some (.ext .unitObj, st) ∧ st.heap.scrollCalls = [100]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks0 35 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_init_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext (.settingVal 1)), (2, .ext (.settingVal 1)), (3, .ext .scrollState), (4, .ext .coordsState), (5, .ext .updatedFnState), (6, .null)] {} { objects := #[.instance cScrS []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks2 100 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_invokeSuspend_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhScrS) = some (.ext .unitObj, st) ∧ st.heap.scrollCalls = [100] ∧ st.heap.finishedScrollCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks1 45 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_create_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhScrS) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks3 140 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_invoke_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhScrS) = some (.ext .unitObj, st) ∧ st.heap.scrollCalls = [100]) ∧
    (∃ st, Jvm.runJvmRes w9fFdpHooks4 160 FullscreenSettingsDetailPaneKt_StandardSettingsCategoryDetail_1_1_2_1_2_1_invoke_1_prog (w9fFdpInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhScrS) = some (.ext .unitObj, st) ∧ st.heap.scrollCalls = [100]) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
