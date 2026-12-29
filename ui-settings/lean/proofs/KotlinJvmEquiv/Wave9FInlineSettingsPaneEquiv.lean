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

/-! ### Wave 9F Part 4: `InlineSettingsPaneKt` & `ComposableSingletons$InlineSettingsPaneKt` (35 lifted methods)
    Covers `InlineSettingsPane`, its `AnimatedContent` / `AnimatedVisibility` / `DisposableEffect` /
    `LaunchedEffect` lambdas, the `sortedBy` comparator, `onDispose`, `snapshotFlow` + `map` Flow
    transformation + `FlowCollector` continuations, and `ComposableSingletons$InlineSettingsPaneKt`. -/

/-- Domain extension values for Wave 9F Part 4 (`InlineSettingsPane`). -/
inductive W9fIspExt where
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
  | colScope
  | rowScope
  | animContentScope
  | animVisScope
  | textAlignCompanion
  | textAlign (v : UInt32)
  | resizeModeCompanion
  | resizeModeRemeasure
  | stringsSingleton
  | paramStr (key : String)
  | prefsHolder
  | prefsObj
  | settingUiCtx
  | scrollState
  | onSeeMoreFn
  | onOpenFn
  | qa (ord : UInt32)
  | settingObj (ord : UInt32)
  | qaSet (items : List UInt32)
  | mapObj (entries : List (UInt32 × Bool × Bool))
  | entrySetObj (entries : List (UInt32 × Bool × Bool))
  | keySetObj (keys : List UInt32)
  | valuesObj (vals : List (Bool × Bool))
  | listObj (items : List UInt32)
  | mapEntry (k : UInt32) (isIdle : Bool) (target : Bool)
  | iterId (id : Nat)
  | mutState
  | flowObj (tag : String)
  | collectorObj
  | boxedBool (b : Bool)
  | boxedInt (v : UInt32)
  | coroutineScope
  | coroutineSuspended
  | continuation
  | dispEffectScope
  | csSingleton
  | lam (tag : String)
  | composableLam (key : UInt32)
  deriving Repr, Inhabited

abbrev W9fIspVal := Jvm.JvmVal W9fIspExt

/-- Verification heap for Wave 9F Part 4. -/
structure W9fIspHeap where
  allChanged : Bool := true
  inserting : Bool := false
  defaultsInvalid : Bool := false
  returnNullScope : Bool := false
  quickAccessItems : List UInt32 := [1, 3]
  prevMap : List (UInt32 × Bool × Bool) := [(1, true, true)]
  iters : List (Nat × List W9fIspVal) := []
  nextIterId : Nat := 0
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  emittedTexts : List String := []
  emittedAnimContent : Option Bool := none
  emittedAnimVisCount : Nat := 0
  emittedSettingUi : List UInt32 := []
  emittedTextButton : Bool := false
  disposableEffectCount : Nat := 0
  launchedEffectCount : Nat := 0
  targetUpdates : List Bool := []
  flowCollectCalls : Nat := 0
  collectorEmitCount : Nat := 0
  recomposedCalls : Nat := 0
  deriving Inhabited

abbrev W9fIspState := Jvm.JvmState W9fIspExt W9fIspHeap

private def w9fIspBeqRefExt : W9fIspExt → W9fIspExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .qa a, .qa b => some (a == b)
  | _, _ => none

private def w9fIspInitState (slots : List (Nat × W9fIspVal))
    (hp : W9fIspHeap := {}) (jh : Jvm.JvmHeap W9fIspExt := {}) : W9fIspState :=
  Jvm.initJvmState slots .null hp jh

private def w9fIspBuildSlots : Nat → List W9fIspVal → List (Nat × W9fIspVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: w9fIspBuildSlots (idx + 1) vs

private def w9fIspPopArgs : Nat → List W9fIspVal → List W9fIspVal → Option (List W9fIspVal × List W9fIspVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => w9fIspPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def w9fIspInvoke (hooks : Jvm.JvmHooks W9fIspExt W9fIspHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (args : List W9fIspVal)
    (st : W9fIspState) (rest : List W9fIspVal) (pushRet : Bool := true) :
    Option W9fIspState ⊕ Option W9fIspVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fIspInitState (w9fIspBuildSlots 0 args) st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    let stk' := if pushRet then ret :: rest else rest
    .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9fIspAllocIter (hp : W9fIspHeap) (items : List W9fIspVal) : Nat × W9fIspHeap :=
  let id := hp.nextIterId
  (id, { hp with iters := (id, items) :: hp.iters, nextIterId := id + 1 })

private def w9fIspLookupIter? (hp : W9fIspHeap) (id : Nat) : Option (List W9fIspVal) :=
  (hp.iters.find? (fun p => p.1 == id)).map Prod.snd

private def w9fIspUpdateIter (hp : W9fIspHeap) (id : Nat) (rest : List W9fIspVal) : W9fIspHeap :=
  { hp with iters := hp.iters.map fun p => if p.1 == id then (id, rest) else p }

private def w9fIspReadMapEntries (jh : Jvm.JvmHeap W9fIspExt) (v : W9fIspVal) :
    List (UInt32 × Bool × Bool) :=
  match v with
  | .ext (.mapObj es) => es
  | .heapRef _ =>
    match jh.readField? v "__entries" with
    | some (.ext (.mapObj es)) => es
    | _ => []
  | _ => []

/-- Level 0 hooks for `InlineSettingsPaneKt` and all inner classes. -/
def w9fIspHooks0 : Jvm.JvmHooks W9fIspExt W9fIspHeap where
  beqRefExt := w9fIspBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    (b == "java/util/Map" && a == "java/util/LinkedHashMap") ||
    (b == "java/util/Comparator" && a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$$inlined$sortedBy$1") ||
    (b == "androidx/compose/runtime/DisposableEffectResult" && a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$4$0$$inlined$onDispose$1") ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/coroutines/Continuation") &&
      (a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1" ||
       a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$3")) ||
    (b == "kotlinx/coroutines/flow/Flow" && a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1") ||
    (b == "kotlinx/coroutines/flow/FlowCollector" && a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2") ||
    (b == "kotlin/coroutines/Continuation" &&
      (a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2$1"))
  stepNewClass := fun st cls =>
    let initFields : List (String × W9fIspVal) :=
      if cls == "java/util/LinkedHashMap" then [("__entries", .ext (.mapObj []))] else []
    let (addr, h') := st.jvmHeap.alloc (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/Applier", .applier => true
    | _, _ => false
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "androidx/compose/foundation/layout/ColumnScope", .colScope => some (.ext e)
    | "androidx/compose/runtime/MutableState", .mutState => some (.ext e)
    | "androidx/compose/runtime/State", .mutState => some (.ext e)
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting", .qa _ => some (.ext e)
    | "java/lang/Boolean", .boxedBool _ => some (.ext e)
    | "java/lang/Comparable", .boxedInt _ => some (.ext e)
    | "java/lang/Iterable", .keySetObj _ => some (.ext e)
    | "java/lang/Iterable", .valuesObj _ => some (.ext e)
    | "java/lang/Iterable", .listObj _ => some (.ext e)
    | "java/lang/Iterable", .qaSet _ => some (.ext e)
    | "java/util/Map", .mapObj _ => some (.ext e)
    | "java/util/Map$Entry", .mapEntry _ _ _ => some (.ext e)
    | "kotlin/Unit", .unitObj => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope => some (.ext e)
    | "kotlinx/coroutines/flow/Flow", .flowObj _ => some (.ext e)
    | "kotlinx/coroutines/flow/FlowCollector", .collectorObj => some (.ext e)
    | "kotlin/jvm/functions/Function1", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .composableLam _ => some (.ext e)
    | "kotlin/jvm/functions/Function4", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function4", .composableLam _ => some (.ext e)
    | _, _ => none
  formatConcatArgExt := fun _ _ v =>
    match v with
    | .ext (.settingObj o) => some s!"S{o}"
    | _ => none
  resolveStatic := fun st cls field _desc =>
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls with
      | "androidx/compose/ui/Modifier" => if field == "Companion" then some (.ext (.modifier [])) else none
      | "androidx/compose/ui/Alignment" => if field == "Companion" then some (.ext (.alignment "Companion")) else none
      | "androidx/compose/foundation/layout/Arrangement" => if field == "INSTANCE" then some (.ext (.arrangement "INSTANCE")) else none
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => if field == "INSTANCE" then some (.ext .colScope) else none
      | "androidx/compose/ui/node/ComposeUiNode" => if field == "Companion" then some (.ext .uiNodeCompanion) else none
      | "androidx/compose/runtime/Composer" => if field == "Companion" then some (.ext .composerCompanion) else none
      | "androidx/compose/ui/text/style/TextAlign" => if field == "Companion" then some (.ext .textAlignCompanion) else none
      | "androidx/compose/animation/SharedTransitionScope$ResizeMode" =>
        if field == "Companion" then some (.ext .resizeModeCompanion) else none
      | "androidx/compose/animation/core/MutableTransitionState"
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
      | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
        if field == "$stable" then some (.i32 0) else none
      | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
      | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
        if field == "INSTANCE" then some (.ext .stringsSingleton) else none
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$InlineSettingsPaneKt" =>
        if field == "INSTANCE" then some (.ext .csSingleton)
        else if field == "lambda$1333071037" then some .null
        else none
      | _ => none
  stepInvokeSpecial := fun st cls method _desc =>
    if method == "<init>" then
      match cls with
      | "java/lang/Object" =>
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
      | "androidx/compose/animation/core/MutableTransitionState" =>
        match st.stack with
        | .boxedBool initState :: .heapRef addr :: rest =>
          let jh' := (st.jvmHeap.writeField addr "isIdle" (.i32 1)).writeField addr "targetState" (.boxedBool initState)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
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
    else if method == "startReplaceGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "startMovableGroup" then
      match st.stack with
      | _ :: .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "endReplaceGroup" || method == "endMovableGroup" || method == "startReusableNode" ||
            method == "useNode" || method == "endNode" || method == "startDefaults" || method == "endDefaults" then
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
    else if method == "getDefaultsInvalid" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.defaultsInvalid then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "getApplier" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | _ => .inr none
    else if method == "getCurrentCompositionLocalMap" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/runtime/State" =>
        if method == "getValue" then
          match st.stack with
          | .ext .mutState :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mapObj st.heap.prevMap) :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/MutableState" =>
        if method == "setValue" then
          match st.stack with
          | mVal :: .ext .mutState :: rest =>
            let es := w9fIspReadMapEntries st.jvmHeap mVal
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with prevMap := es } })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
        if method == "getPreferences" then
          match st.stack with
          | .ext .prefsHolder :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .prefsObj :: rest })
          | _ => .inr none
        else .inr none
      | "java/util/Set" =>
        match method, st.stack with
        | "isEmpty", .ext (.qaSet xs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 1 else 0) :: rest })
        | "contains", .ext (.qa o) :: .ext (.qaSet xs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.contains o then 1 else 0) :: rest })
        | "iterator", .ext (.entrySetObj es) :: rest =>
          let (id, hp') := w9fIspAllocIter st.heap (es.map fun (k, i, t) => .ext (.mapEntry k i t))
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
        | _, _ => .inr none
      | "java/lang/Iterable" =>
        if method == "iterator" then
          match st.stack with
          | .ext (.qaSet xs) :: rest =>
            let (id, hp') := w9fIspAllocIter st.heap (xs.map fun o => .ext (.qa o))
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | .ext (.listObj xs) :: rest =>
            let (id, hp') := w9fIspAllocIter st.heap (xs.map fun o => .ext (.qa o))
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, heap := hp' })
          | .ext (.valuesObj vs) :: rest =>
            let (jh', refs) := vs.foldl (fun (acc : Jvm.JvmHeap W9fIspExt × List W9fIspVal) (i, t) =>
              let (a, h1) := acc.1.alloc (.instance "androidx/compose/animation/core/MutableTransitionState"
                [("isIdle", .i32 (if i then 1 else 0)), ("targetState", .boxedBool t)])
              (h1, acc.2 ++ [.heapRef a])) (st.jvmHeap, [])
            let (id, hp') := w9fIspAllocIter st.heap refs
            .inl (some { st with pc := st.pc + 1, stack := .ext (.iterId id) :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        else .inr none
      | "java/util/Iterator" =>
        match method, st.stack with
        | "hasNext", .ext (.iterId id) :: rest =>
          match w9fIspLookupIter? st.heap id with
          | some rem => .inl (some { st with pc := st.pc + 1, stack := .i32 (if rem.isEmpty then 0 else 1) :: rest })
          | none => .inr none
        | "next", .ext (.iterId id) :: rest =>
          match w9fIspLookupIter? st.heap id with
          | some (x :: rem) =>
            .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := w9fIspUpdateIter st.heap id rem })
          | _ => .inr none
        | _, _ => .inr none
      | "java/util/Map" =>
        match method, st.stack with
        | "entrySet", mVal :: rest =>
          let es := w9fIspReadMapEntries st.jvmHeap mVal
          .inl (some { st with pc := st.pc + 1, stack := .ext (.entrySetObj es) :: rest })
        | "keySet", mVal :: rest =>
          let es := w9fIspReadMapEntries st.jvmHeap mVal
          .inl (some { st with pc := st.pc + 1, stack := .ext (.keySetObj (es.map Prod.fst)) :: rest })
        | "values", mVal :: rest =>
          let es := w9fIspReadMapEntries st.jvmHeap mVal
          .inl (some { st with pc := st.pc + 1, stack := .ext (.valuesObj (es.map Prod.snd)) :: rest })
        | "put", valObj :: .ext (.qa k) :: .heapRef addr :: rest =>
          let es := w9fIspReadMapEntries st.jvmHeap (.heapRef addr)
          let (isI, tgt) :=
            match st.jvmHeap.readField? valObj "isIdle", st.jvmHeap.readField? valObj "targetState" with
            | some (.i32 i), some (.boxedBool t) => (i != 0, t)
            | _, _ => (true, true)
          let jh' := st.jvmHeap.writeField addr "__entries" (.ext (.mapObj (es ++ [(k, isI, tgt)])))
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := jh' })
        | _, _ => .inr none
      | "java/util/Map$Entry" =>
        match method, st.stack with
        | "getKey", .ext (.mapEntry k _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.qa k) :: rest })
        | "getValue", .ext (.mapEntry _ i t) :: rest =>
          let (a, jh') := st.jvmHeap.alloc (.instance "androidx/compose/animation/core/MutableTransitionState"
            [("isIdle", .i32 (if i then 1 else 0)), ("targetState", .boxedBool t)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
        | _, _ => .inr none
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
      match st.stack with
      | .ext (.arrangement "INSTANCE") :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement method) :: rest })
      | _ => .inr none
    | "androidx/compose/ui/text/style/TextAlign$Companion" =>
      if method == "getCenter-e0LSkKk" then
        match st.stack with
        | .ext .textAlignCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/animation/SharedTransitionScope$ResizeMode$Companion" =>
      if method == "getRemeasureToBounds" then
        match st.stack with
        | .ext .resizeModeCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .resizeModeRemeasure :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/animation/core/MutableTransitionState" =>
      match method, st.stack with
      | "isIdle", (r@(.heapRef _)) :: rest =>
        let b := match st.jvmHeap.readField? r "isIdle" with | some (.i32 i) => i | _ => 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
      | "getTargetState", (r@(.heapRef _)) :: rest =>
        let t := match st.jvmHeap.readField? r "targetState" with | some v => v | none => .boxedBool true
        .inl (some { st with pc := st.pc + 1, stack := t :: rest })
      | "setTargetState", .boxedBool t :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "targetState" (.boxedBool t)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh',
                             heap := { st.heap with targetUpdates := st.heap.targetUpdates ++ [t] } })
      | _, _ => .inr none
    | "java/util/LinkedHashMap" =>
      if method == "put" then
        match st.stack with
        | valObj :: .ext (.qa k) :: .heapRef addr :: rest =>
          let es := w9fIspReadMapEntries st.jvmHeap (.heapRef addr)
          let (isI, tgt) :=
            match st.jvmHeap.readField? valObj "isIdle", st.jvmHeap.readField? valObj "targetState" with
            | some (.i32 i), some (.boxedBool t) => (i != 0, t)
            | _, _ => (true, true)
          let jh' := st.jvmHeap.writeField addr "__entries" (.ext (.mapObj (es ++ [(k, isI, tgt)])))
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := jh' })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      if method == "getQuickAccessSettings" then
        match st.stack with
        | .ext .prefsObj :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet st.heap.quickAccessItems) :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$InlineSettingsPaneKt" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 1333071037) :: rest })
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := rest })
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
              match st.stack with
              | .i64 _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Integer" =>
            if method == "valueOf" then
              match st.stack with
              | .i32 i :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt i) :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Boolean" =>
            if method == "valueOf" then
              match st.stack with
              | .i32 b :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedBool (b != 0)) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/ui/unit/Dp" =>
            if method == "constructor-impl" then
              match st.stack with
              | .f32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/ui/text/style/TextAlign" =>
            if method == "box-impl" then
              match st.stack with
              | .i32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.textAlign v) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/ScrollKt" =>
            match method, st.stack with
            | "rememberScrollState", .i32 _ :: .i32 _ :: .ext .composer :: .i32 _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .scrollState :: rest })
            | "verticalScroll$default", _ :: .i32 _ :: .i32 _ :: _ :: .i32 _ :: .ext .scrollState :: .ext (.modifier ts) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["verticalScroll"])) :: rest })
            | _, _ => .inr none
          | "androidx/compose/foundation/layout/SizeKt" =>
            if method == "fillMaxWidth$default" then
              match st.stack with
              | _ :: .i32 _ :: .f32 _ :: .ext (.modifier ts) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["fillMaxWidth"])) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/PaddingKt" =>
            if method == "padding-VpY3zN4$default" then
              match st.stack with
              | _ :: .i32 _ :: .f32 _ :: .f32 _ :: .ext (.modifier ts) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["padding"])) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/ColumnKt" =>
            if method == "columnMeasurePolicy" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Column") :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/runtime/SnapshotStateKt" =>
            match method, st.stack with
            | "mutableStateOf$default", _ :: .i32 _ :: _ :: mVal :: rest =>
              let es := w9fIspReadMapEntries st.jvmHeap mVal
              .inl (some { st with pc := st.pc + 1, stack := .ext .mutState :: rest, heap := { st.heap with prevMap := es } })
            | "snapshotFlow", _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "snapshot") :: rest })
            | _, _ => .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            match method, st.stack with
            | "DisposableEffect", .i32 _ :: .ext .composer :: _ :: _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with disposableEffectCount := st.heap.disposableEffectCount + 1 } })
            | "LaunchedEffect", .i32 _ :: .ext .composer :: _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := { st.heap with launchedEffectCount := st.heap.launchedEffectCount + 1 } })
            | _, _ => .inr none
          | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
            match method, st.stack with
            | "composableLambdaInstance", _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
            | "rememberComposableLambda", .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
            | _, _ => .inr none
          | "androidx/compose/animation/AnimatedContentKt" =>
            if method == "AnimatedContent" then
              match w9fIspPopArgs 10 [] st.stack with
              | some ((args : List W9fIspVal), rest) =>
                let tgt := match args[0]? with | some (Jvm.JvmVal.boxedBool b) => b | _ => false
                .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedAnimContent := some tgt } })
              | none => .inr none
            else .inr none
          | "androidx/compose/animation/AnimatedVisibilityKt" =>
            if method == "AnimatedVisibility" then
              match w9fIspPopArgs 10 [] st.stack with
              | some (_, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedAnimVisCount := st.heap.emittedAnimVisCount + 1 } })
              | none => .inr none
            else .inr none
          | "androidx/compose/material3/ButtonKt" =>
            if method == "TextButton" then
              match w9fIspPopArgs 13 [] st.stack with
              | some (_, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with emittedTextButton := true } })
              | none => .inr none
            else .inr none
          | "androidx/compose/material3/TextKt" =>
            if method == "Text-Nvy7gAk" then
              match w9fIspPopArgs 22 [] st.stack with
              | some ((args : List W9fIspVal), rest) =>
                let txt := match args[0]? with | some (Jvm.JvmVal.str s) => s | _ => ""
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedTexts := st.heap.emittedTexts ++ [txt] } })
              | none => .inr none
            else .inr none
          | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
            if method == "parameterizedStringResource" then
              match st.stack with
              | .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" =>
            match st.stack with
            | .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
            | _ => .inr none
          | "com/alexvanyo/composelife/preferences/QuickAccessSetting_desktopKt" =>
            if method == "get_ordinal" then
              match st.stack with
              | .ext (.qa o) :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 o :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/SettingUiKt" =>
            if method == "getSetting" then
              match st.stack with
              | .ext (.qa o) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.settingObj o) :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt" =>
            if method == "SettingUi" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: _ :: .ext (.settingObj o) :: .ext .settingUiCtx :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedSettingUi := st.heap.emittedSettingUi ++ [o] } })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt" =>
            if method == "trySharedBounds" then
              match w9fIspPopArgs 13 [] st.stack with
              | some ((args : List W9fIspVal), rest) =>
                let m := match args[0]? with | some v => v | none => .ext (.modifier [])
                .inl (some { st with pc := st.pc + 1, stack := m :: rest })
              | none => .inr none
            else .inr none
          | "kotlin/collections/CollectionsKt" =>
            match method, st.stack with
            | "collectionSizeOrDefault", .i32 d :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i32 d :: rest })
            | "sortedWith", _ :: .ext (.keySetObj ks) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.listObj ks) :: rest })
            | _, _ => .inr none
          | "kotlin/collections/MapsKt" =>
            match method, st.stack with
            | "mapCapacity", .i32 n :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
            | "plus", m2 :: m1 :: rest =>
              let e1 := w9fIspReadMapEntries st.jvmHeap m1
              let e2 := w9fIspReadMapEntries st.jvmHeap m2
              .inl (some { st with pc := st.pc + 1, stack := .ext (.mapObj (e1 ++ e2)) :: rest })
            | "getValue", .ext (.qa k) :: mVal :: rest =>
              let es := w9fIspReadMapEntries st.jvmHeap mVal
              let (isI, tgt) := match es.find? (fun p => p.1 == k) with | some (_, i, t) => (i, t) | none => (true, true)
              let (a, jh') := st.jvmHeap.alloc (.instance "androidx/compose/animation/core/MutableTransitionState"
                [("isIdle", .i32 (if isI then 1 else 0)), ("targetState", .boxedBool tgt)])
              .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
            | _, _ => .inr none
          | "kotlin/ranges/RangesKt" =>
            if method == "coerceAtLeast" then
              match st.stack with
              | .i32 lo :: .i32 x :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (if x < lo then lo else x) :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/comparisons/ComparisonsKt" =>
            if method == "compareValues" then
              match st.stack with
              | .boxedInt b :: .boxedInt a :: rest =>
                let c : UInt32 := if a == b then 0 else if a < b then 4294967295 else 1
                .inl (some { st with pc := st.pc + 1, stack := .i32 c :: rest })
              | _ => .inr none
            else .inr none
          | "kotlinx/coroutines/flow/FlowKt" =>
            match method, st.stack with
            | "onEach", _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "onEach") :: rest })
            | "collect", _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                                   heap := { st.heap with flowCollectCalls := st.heap.flowCollectCalls + 1 } })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt" =>
            if method == "InlineSettingsPane" then
              match w9fIspPopArgs 9 [] st.stack with
              | some (_, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls + 1 } })
              | none => .inr none
            else .inr none
          | _ => .inr none
  stepInvokeDynamic := fun st method _bsmArg desc =>
    if method == "makeConcatWithConstants" then
      match st.stack with
      | .ext (.settingObj o) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str s!"SettingUi-S{o}" :: rest })
      | _ => .inr none
    else if method == "LambdaMetafactory" then
      if desc.startsWith "()" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "lam0") :: st.stack })
      else
        match st.stack with
        | .i32 _ :: .i32 _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "recompose") :: rest })
        | .ext .onOpenFn :: .ext .settingUiCtx :: .ext (.mapObj _) :: .ext (.listObj _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "animContent") :: rest })
        | .ext .onOpenFn :: .ext .settingUiCtx :: .ext (.qa _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "animVis") :: rest })
        | .ext (.qaSet _) :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "dispEffect") :: rest })
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "snapFlow") :: rest })
        | [] => .inr none
    else .inr none

/-- Level 1 hooks: dispatches leaf `<init>`, `lambda$0$1`, `lambda$0$2`, and leaf `invokeSuspend` / `collect` / `emit` onto level 0. -/
def w9fIspHooks1 : Jvm.JvmHooks W9fIspExt W9fIspHeap :=
  { w9fIspHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls with
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$InlineSettingsPaneKt" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fIspInvoke w9fIspHooks0 10 ComposableSingletons_InlineSettingsPaneKt_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$$inlined$sortedBy$1" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fIspInvoke w9fIspHooks0 10 InlineSettingsPaneKt_InlineSettingsPane_lambda_0__inlined_sortedBy_1_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$4$0$$inlined$onDispose$1" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fIspInvoke w9fIspHooks0 10 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_4_0__inlined_onDispose_1_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1" =>
          match st.stack with
          | cont :: ms :: m :: r@(.heapRef _) :: rest =>
            w9fIspInvoke w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_init_prog [r, m, ms, cont] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$3" =>
          match st.stack with
          | cont :: ms :: m :: r@(.heapRef _) :: rest =>
            w9fIspInvoke w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_init_prog [r, m, ms, cont] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1" =>
          match st.stack with
          | fl :: r@(.heapRef _) :: rest =>
            w9fIspInvoke w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_init_prog [r, fl] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$1" =>
          match st.stack with
          | cont :: t0 :: r@(.heapRef _) :: rest =>
            w9fIspInvoke w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_1_init_prog [r, t0, cont] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2" =>
          match st.stack with
          | col :: r@(.heapRef _) :: rest =>
            w9fIspInvoke w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_init_prog [r, col] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2$1" =>
          match st.stack with
          | cont :: t0 :: r@(.heapRef _) :: rest =>
            w9fIspInvoke w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_1_init_prog [r, t0, cont] st rest false
          | _ => .inr none
        | _ => w9fIspHooks0.stepInvokeSpecial st cls method desc
      else w9fIspHooks0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt" then
        match method, st.stack with
        | "InlineSettingsPane$lambda$0$1", ms :: rest =>
          w9fIspInvoke w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_1_prog [ms] st rest
        | "InlineSettingsPane$lambda$0$2", m :: ms :: rest =>
          w9fIspInvoke w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_2_prog [ms, m] st rest false
        | _, _ => w9fIspHooks0.stepInvokeStatic st cls method desc
      else w9fIspHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: dispatches `access$InlineSettingsPane$lambda$0$2`, `collect`, `emit`, `create`, `invokeSuspend` onto level 1. -/
def w9fIspHooks2 : Jvm.JvmHooks W9fIspExt W9fIspHeap :=
  { w9fIspHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt", "access$InlineSettingsPane$lambda$0$2", m :: ms :: rest =>
        w9fIspInvoke w9fIspHooks1 30 InlineSettingsPaneKt_access_InlineSettingsPane_lambda_0_2_prog [ms, m] st rest false
      | _, _, _ => w9fIspHooks1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1", "collect" =>
        match st.stack with
        | cont :: col :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks1 130 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_collect_prog [r, col, cont] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2", "emit" =>
        match st.stack with
        | cont :: v :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks1 140 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_emit_prog [r, v, cont] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1", "create" =>
        match st.stack with
        | cont :: o :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks1 35 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_create_prog [r, o, cont] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1", "invokeSuspend" =>
        match st.stack with
        | a :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks1 100 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend_prog [r, a] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$3", "create" =>
        match st.stack with
        | cont :: o :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks1 35 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_create_prog [r, o, cont] st rest
        | _ => .inr none
      | _, _ => w9fIspHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatches `$1$3$1$3.invokeSuspend`, `$1$3$1.invoke`, and `$1$3$1$3.invoke` onto level 2. -/
def w9fIspHooks3 : Jvm.JvmHooks W9fIspExt W9fIspHeap :=
  { w9fIspHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$3", "invokeSuspend" =>
        match st.stack with
        | a :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks2 150 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_invokeSuspend_prog [r, a] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1", "invoke" =>
        match st.stack with
        | cont :: sc :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks2 140 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invoke_prog [r, sc, cont] st rest
        | _ => .inr none
      | _, _ => w9fIspHooks2.stepInvokeVirtual st cls method desc }

/-- Level 4 hooks: dispatches `$1$3$1$3.invoke` onto level 3. -/
def w9fIspHooks4 : Jvm.JvmHooks W9fIspExt W9fIspHeap :=
  { w9fIspHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$3", "invoke" =>
        match st.stack with
        | cont :: u :: r@(.heapRef _) :: rest =>
          w9fIspInvoke w9fIspHooks3 170 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_invoke_prog [r, u, cont] st rest
        | _ => .inr none
      | _, _ => w9fIspHooks3.stepInvokeVirtual st cls method desc }

/-! #### Proofs covering all 35 lifted methods of `InlineSettingsPaneKt` & `ComposableSingletons` -/

theorem inlineSettingsPane_main_execute_and_skip_equiv :
    (∃ st, Jvm.runJvmRes w9fIspHooks1 1100 InlineSettingsPaneKt_InlineSettingsPane_prog
        (w9fIspInitState [(0, .ext .prefsHolder), (1, .ext .settingUiCtx), (2, .ext .onSeeMoreFn),
                          (3, .ext .onOpenFn), (4, .null), (5, .null), (6, .ext .composer), (7, .i32 0), (8, .i32 12)]) =
      some (.unit, st) ∧
      st.heap.emittedAnimContent = some false ∧
      st.heap.emittedTextButton = true ∧
      st.heap.disposableEffectCount = 1 ∧
      st.heap.launchedEffectCount = 1 ∧
      st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 250 InlineSettingsPaneKt_InlineSettingsPane_prog
        (w9fIspInitState [(0, .ext .prefsHolder), (1, .ext .settingUiCtx), (2, .ext .onSeeMoreFn),
                          (3, .ext .onOpenFn), (4, .ext (.modifier [])), (5, .ext .scrollState),
                          (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { allChanged := false }) =
      some (.unit, st) ∧ st.heap.skippedGroups = 1 ∧ st.heap.emittedTextButton = false) := by
  jvm_prove

theorem inlineSettingsPane_singletons_and_ui_lambdas_equiv :
    let clsCs := "com/alexvanyo/composelife/ui/settings/ComposableSingletons$InlineSettingsPaneKt"
    let m : W9fIspVal := .ext (.mapObj [(1, true, true), (3, false, false)])
    (∃ st, Jvm.runJvmRes w9fIspHooks0 15 ComposableSingletons_InlineSettingsPaneKt_init_prog
        (w9fIspInitState [(0, .heapRef 0)] {} { objects := #[.instance clsCs []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 25 ComposableSingletons_InlineSettingsPaneKt_getLambda_1333071037_ComposeLife_ui_settings_prog
        (w9fIspInitState [(0, .heapRef 0)]) = some (.ext (.composableLam 1333071037), st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 90 ComposableSingletons_InlineSettingsPaneKt__get_lambda_1333071037__lambda_0_prog
        (w9fIspInitState [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getSeeAll"]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 20 ComposableSingletons_InlineSettingsPaneKt_clinit_prog
        (w9fIspInitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? clsCs "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_1_prog
        (w9fIspInitState [(0, .ext .mutState)]) = some (.ext (.mapObj [(1, true, true)]), st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_2_prog
        (w9fIspInitState [(0, .ext .mutState), (1, m)]) = some (.unit, st) ∧ st.heap.prevMap = [(1, true, true), (3, false, false)]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 30 InlineSettingsPaneKt_access_InlineSettingsPane_lambda_0_2_prog
        (w9fIspInitState [(0, .ext .mutState), (1, m)]) = some (.unit, st) ∧ st.heap.prevMap = [(1, true, true), (3, false, false)]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 120 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_4_0_prog
        (w9fIspInitState [(0, m), (1, .ext (.qaSet [1])), (2, .ext .dispEffectScope)]) =
      some (.heapRef 2, st) ∧ st.heap.targetUpdates = [true, false]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 110 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_5_0_0_0_prog
        (w9fIspInitState [(0, .ext (.qa 1)), (1, .ext .settingUiCtx), (2, .ext .onOpenFn),
                          (3, .ext .animVisScope), (4, .ext .composer), (5, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedSettingUi = [1]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 450 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_5_prog
        (w9fIspInitState [(0, .ext (.listObj [1])), (1, m), (2, .ext .settingUiCtx), (3, .ext .onOpenFn),
                          (4, .ext .animContentScope), (5, .i32 1), (6, .ext .composer), (7, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedTexts = ["getQuickSettingsInfo"]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 450 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_5_prog
        (w9fIspInitState [(0, .ext (.listObj [1])), (1, m), (2, .ext .settingUiCtx), (3, .ext .onOpenFn),
                          (4, .ext .animContentScope), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedAnimVisCount = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 30 InlineSettingsPaneKt_InlineSettingsPane_lambda_1_prog
        (w9fIspInitState [(0, .ext .prefsHolder), (1, .ext .settingUiCtx), (2, .ext .onSeeMoreFn), (3, .ext .onOpenFn),
                          (4, .ext (.modifier [])), (5, .ext .scrollState), (6, .i32 0), (7, .i32 0), (8, .ext .composer), (9, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 15 InlineSettingsPaneKt_InlineSettingsPane_lambda_0__inlined_sortedBy_1_init_prog
        (w9fIspInitState [(0, .heapRef 0)] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$$inlined$sortedBy$1" []] }) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 40 InlineSettingsPaneKt_InlineSettingsPane_lambda_0__inlined_sortedBy_1_compare_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext (.qa 1)), (2, .ext (.qa 3))] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$$inlined$sortedBy$1" []] }) =
      some (.i32 4294967295, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 15 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_4_0__inlined_onDispose_1_init_prog
        (w9fIspInitState [(0, .heapRef 0)] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$4$0$$inlined$onDispose$1" []] }) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 15 InlineSettingsPaneKt_InlineSettingsPane_lambda_0_4_0__inlined_onDispose_1_dispose_prog
        (w9fIspInitState [(0, .heapRef 0)] {} { objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$lambda$0$4$0$$inlined$onDispose$1" []] }) =
      some (.unit, st)) := by
  jvm_prove

theorem inlineSettingsPane_flow_and_coroutines_equiv :
    let c131 := "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1"
    let c1313 := "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$3"
    let cMap := "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1"
    let cMap1 := "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$1"
    let cMap2 := "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2"
    let cMap21 := "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt$InlineSettingsPane$1$3$1$invokeSuspend$$inlined$map$1$2$1"
    let m : W9fIspVal := .ext (.mapObj [(1, true, true), (2, true, false)])
    let jh131 : Jvm.JvmHeap W9fIspExt :=
      { objects := #[.instance c131 [("$animatableQuickAccessSettings", m), ("$previouslyAnimatableQuickAccessSettings$delegate", .ext .mutState), ("label", .i32 0)]] }
    let jh1313 : Jvm.JvmHeap W9fIspExt :=
      { objects := #[.instance c1313 [("$animatableQuickAccessSettings", m), ("$previouslyAnimatableQuickAccessSettings$delegate", .ext .mutState), ("label", .i32 0)]] }
    let jhMap : Jvm.JvmHeap W9fIspExt :=
      { objects := #[.instance cMap [("$this_unsafeTransform$inlined", .ext (.flowObj "src"))],
                     .instance cMap1 [("this$0", .heapRef 0), ("label", .i32 0), ("result", .ext .unitObj)]] }
    let jhMap2 : Jvm.JvmHeap W9fIspExt :=
      { objects := #[.instance cMap2 [("$this_unsafeFlow", .ext .collectorObj)],
                     .instance cMap21 [("this$0", .heapRef 0), ("label", .i32 0), ("result", .ext .unitObj)],
                     .instance "androidx/compose/animation/core/MutableTransitionState" [("isIdle", .i32 1), ("targetState", .boxedBool false)]] }
    (∃ st, Jvm.runJvmRes w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_init_prog
        (w9fIspInitState [(0, .heapRef 0), (1, m), (2, .ext .mutState), (3, .null)] {} { objects := #[.instance c131 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 100 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh131) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 35 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_create_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh131) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks2 140 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invoke_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh131) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks3 160 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invoke_1_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jh131) = some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 90 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend_lambda_0_prog
        (w9fIspInitState [(0, m)]) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 25 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_init_prog
        (w9fIspInitState [(0, .heapRef 0), (1, m), (2, .ext .mutState), (3, .null)] {} { objects := #[.instance c1313 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks2 150 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_invokeSuspend_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh1313) =
      some (.ext .unitObj, st) ∧ st.heap.prevMap = [(1, true, true)]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 35 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_create_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .unitObj), (2, .ext .continuation)] {} jh1313) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks3 180 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_invoke_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .unitObj), (2, .ext .continuation)] {} jh1313) =
      some (.ext .unitObj, st) ∧ st.heap.prevMap = [(1, true, true)]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks4 200 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_3_invoke_1_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .unitObj), (2, .ext .continuation)] {} jh1313) =
      some (.ext .unitObj, st) ∧ st.heap.prevMap = [(1, true, true)]) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_init_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext (.flowObj "src"))] {} { objects := #[.instance cMap []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 130 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_collect_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .collectorObj), (2, .ext .continuation)] {} jhMap) =
      some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_1_init_prog
        (w9fIspInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext .continuation)] {} jhMap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks2 150 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_1_invokeSuspend_prog
        (w9fIspInitState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhMap) =
      some (.ext .unitObj, st) ∧ st.heap.flowCollectCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_init_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .ext .collectorObj)] {} { objects := #[.instance cMap2 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks1 140 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_emit_prog
        (w9fIspInitState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext .continuation)] {} jhMap2) =
      some (.ext .unitObj, st) ∧ st.heap.collectorEmitCount = 1) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks0 20 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_1_init_prog
        (w9fIspInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext .continuation)] {} jhMap2) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fIspHooks2 160 InlineSettingsPaneKt_InlineSettingsPane_1_3_1_invokeSuspend__inlined_map_1_2_1_invokeSuspend_prog
        (w9fIspInitState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhMap2) =
      some (.ext .unitObj, st) ∧ st.heap.collectorEmitCount = 1) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
