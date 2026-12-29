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
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    Wave 9F — Part 1: `InteractiveCellUniverseKt` + `CellUniverseActionCardKt`
    + `CellUniverseActionCardKt$...$$inlined$Layout$1`
    + `CellUniverseActionCard_desktopKt`
    + `CellUniverseActionCardState` + `$DefaultImpls` (32 progs)
    ============================================================================ -/

private inductive W9F1NavKind where
  | speed
  | edit
  | settings
  | unknown
  deriving DecidableEq, Repr, Inhabited

private inductive W9F1Ext where
  | arg (tag : Nat) (id : Nat)
  | temporalState (id : Nat)
  | icuState (id : Nat)
  | actionCardState (id : Nat)
  | editingState (id : Nat)
  | actionControlRowState (id : Nat)
  | inlineNavState (id : Nat)
  | expandedTargetState (id : Nat)
  | viewportState (id : Nat)
  | interactionState (id : Nat)
  | scrollState (id : Nat)
  | scrollMap (id : Nat)
  | entry (id : Nat) (nav : W9F1NavKind)
  | navObj (nav : W9F1NavKind)
  | uuid (id : Nat)
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compLocalMap
  | scopeUpdateScope
  | unitObj
  | modCompanion
  | mod (id : Nat)
  | alignCompanion
  | align (id : Nat)
  | arrangement
  | boxScope
  | colScope
  | uiNodeCompanion
  | uiNodeFn (id : Nat)
  | measurePolicy (id : Nat)
  | sealedEnum (id : Nat)
  | sealedEnumComp
  | sealedEnumPolicy (id : Nat)
  | layoutIdActionControlRow
  | layoutIdNavContainer
  | windowInsetsComp
  | windowInsets (id : Nat)
  | cardDefaults
  | cardColors (id : Nat)
  | colorBox (val : UInt64)
  | bgColorLocal
  | providedVal (val : UInt64)
  | composableLam (key : UInt32) (lam : W9F1Ext)
  | mutableState (id : Nat)
  | stateBox (id : Nat)
  | focusState (hasFocus : Bool)
  | navDispOwner
  | navDisp
  | navHistoryFlow
  | navTransFlow
  | navHistory (idx : UInt32)
  | navEventInfo (key : Nat)
  | navEventState
  | navTransIdle
  | navTransActive
  | sceneState (curKey : Nat) (prevCount : Nat)
  | scene (key : Nat)
  | kclass (id : Nat)
  | pair (a b : W9F1Ext)
  | springSpec
  | listObj (items : List W9F1Ext)
  | iterObj (items : List W9F1Ext)
  | mapObj (entries : List (W9F1Ext × W9F1Ext))
  | measurable (layoutId : W9F1Ext)
  | measureScope (id : Nat)
  | measureResult (count : Nat) (constraints : UInt64)
  | intrinsicScope (id : Nat)
  | lam (kind : Nat) (arity : Nat)
  | recomposeLam (arity : Nat)
  deriving Repr, Inhabited

private abbrev W9F1Val := Jvm.JvmVal W9F1Ext

private structure W9F1Heap where
  paramChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  rememberEmpty : Bool := true
  focusStateVal : Bool := false
  canScrollBack : Bool := false
  canNavBack : Bool := true
  imeAnimating : Bool := false
  dispOwnerNull : Bool := false
  matchNavHistory : Bool := false
  prevSceneCount : Nat := 0
  targetSteps : Float := Float.ofBits 0
  genPerStep : UInt32 := 1
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  launchedEffects : Nat := 0
  mutableCellWindowCalls : Nat := 0
  overlayCalls : Nat := 0
  rememberIcuStateCalls : Nat := 0
  setFocusCalls : List Bool := []
  setTargetStepsCalls : List Float := []
  setGenPerStepCalls : List UInt32 := []
  elevatedCardCalls : Nat := 0
  compLocalProvCalls : Nat := 0
  actionControlRowCalls : Nat := 0
  navBackHandlerCalls : List Bool := []
  animatedContentCalls : List Bool := []
  crossfadeNavCalls : Nat := 0
  navBarCalls : List Bool := []
  speedPaneCalls : Nat := 0
  editPaneCalls : Nat := 0
  settingsPaneCalls : Nat := 0
  recomposeCalls : List Nat := []
  actionCardClicks : List (Nat × Option Nat) := []
  sealedMeasureCalls : List (Nat × UInt64) := []
  deriving Repr, Inhabited

private abbrev W9F1State := Jvm.JvmState W9F1Ext W9F1Heap

private def w9f1InitState (slots : List (Nat × W9F1Val))
    (hp : W9F1Heap := {}) (jh : Jvm.JvmHeap W9F1Ext := {}) : W9F1State :=
  Jvm.initJvmState slots .null hp jh

private def w9f1BeqRefExt : W9F1Ext → W9F1Ext → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | .layoutIdActionControlRow, .layoutIdActionControlRow => some true
  | .layoutIdNavContainer, .layoutIdNavContainer => some true
  | .layoutIdActionControlRow, .layoutIdNavContainer => some false
  | .layoutIdNavContainer, .layoutIdActionControlRow => some false
  | .pair (.kclass a1) (.arg t1 i1), .pair (.kclass a2) (.arg t2 i2) =>
    some (a1 == a2 && t1 == t2 && i1 == i2)
  | .pair _ _, .pair _ _ => some false
  | .navEventInfo a, .navEventInfo b => some (a == b)
  | _, _ => none

private def w9f1ExtInstanceOf (cls : String) (e : W9F1Ext) : Bool :=
  match cls with
  | "androidx/compose/runtime/Applier" =>
    match e with | .applier => true | _ => false
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo" =>
    match e with | .navEventInfo _ => true | _ => false
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed" =>
    match e with | .navObj .speed => true | _ => false
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit" =>
    match e with | .navObj .edit => true | _ => false
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings" =>
    match e with | .navObj .settings => true | _ => false
  | _ => true

private def w9f1ExtCheckCast (_cls : String) (e : W9F1Ext) : Option W9F1Val :=
  some (.ext e)

private def w9f1PeelToScope : List W9F1Val → Nat → Option (Nat × List W9F1Val)
  | .ext .scopeUpdateScope :: rest, n => some (n, .ext .scopeUpdateScope :: rest)
  | _ :: xs, n => w9f1PeelToScope xs (n + 1)
  | _, _ => none

private def w9f1ClsLayout1 : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$lambda$3$0$$inlined$Layout$1"

private def w9f1ClsNavInfo : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo"

private def w9f1MapPut : List (W9F1Ext × W9F1Ext) → W9F1Ext → W9F1Ext → List (W9F1Ext × W9F1Ext)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if w9f1BeqRefExt k' k == some true then (k, v) :: rest
    else (k', v') :: w9f1MapPut rest k v

private def w9f1IsSubtypeOf (sub sup : String) : Bool :=
  if sub == sup || sup == "java/lang/Object" then true
  else match sub, sup with
  | "java/util/LinkedHashMap", "java/util/Map" => true
  | "java/util/ArrayList", "java/util/Collection" => true
  | "java/util/ArrayList", "java/util/List" => true
  | "java/util/ArrayList", "java/lang/Iterable" => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$1$1",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$3$1",
    "kotlin/jvm/functions/Function1" => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1",
    "kotlin/reflect/KFunction" => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1",
    "kotlin/jvm/functions/Function1" => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1",
    "kotlin/jvm/functions/Function0" => true
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy",
    "com/alexvanyo/composelife/navigation3/scene/SceneStrategy" => true
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo",
    "androidx/navigationevent/NavigationEventInfo" => true
  | c, "androidx/compose/ui/layout/MeasurePolicy" => c == w9f1ClsLayout1
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def w9f1BeqExt : W9F1Ext → W9F1Ext → Bool
  | .pair (.kclass a1) (.arg t1 i1), .pair (.kclass a2) (.arg t2 i2) => a1 == a2 && t1 == t2 && i1 == i2
  | .navEventInfo a, .navEventInfo b => a == b
  | _, _ => false

private def w9f1Hooks0 : Jvm.JvmHooks W9F1Ext W9F1Heap where
  beqExt := w9f1BeqExt
  beqRefExt := w9f1BeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9f1IsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9f1ExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9f1ExtCheckCast
  resolveStatic st cls field _desc :=
    match field with
    | "$stable" => some (.i32 0)
    | "INSTANCE" =>
      match cls with
      | "kotlin/Unit" => some (.ext .unitObj)
      | "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScope)
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => some (.ext .colScope)
      | "androidx/compose/foundation/layout/Arrangement" => some (.ext .arrangement)
      | "androidx/compose/material3/CardDefaults" => some (.ext .cardDefaults)
      | "androidx/navigationevent/NavigationEventTransitionState$Idle" => some (.ext .navTransIdle)
      | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" => some (.ext .navDispOwner)
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1" =>
        some (.ext (.sealedEnumPolicy 1))
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow" =>
        some (.ext .layoutIdActionControlRow)
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer" =>
        some (.ext .layoutIdNavContainer)
      | _ => st.jvmHeap.getStatic? cls field
    | "Companion" =>
      match cls with
      | "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
      | "androidx/compose/ui/Modifier" => some (.ext .modCompanion)
      | "androidx/compose/ui/Alignment" => some (.ext .alignCompanion)
      | "androidx/compose/ui/node/ComposeUiNode" => some (.ext .uiNodeCompanion)
      | "androidx/compose/foundation/layout/WindowInsets" => some (.ext .windowInsetsComp)
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes" =>
        some (.ext .sealedEnumComp)
      | _ => st.jvmHeap.getStatic? cls field
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let fields : List (String × W9F1Val) :=
      if cls == w9f1ClsLayout1 then [("$layoutIdTypes", .null), ("$measurePolicy", .null)]
      else if cls == w9f1ClsNavInfo then [("sceneKey", .null)]
      else if cls == "java/util/LinkedHashMap" then [("entries", .ext (.mapObj []))]
      else if cls == "java/util/ArrayList" then [("items", .ext (.listObj []))]
      else []
    let (addr, h') := st.jvmHeap.allocFast (.instance cls fields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match method with
    | "<init>" =>
      match cls, st.stack with
      | "java/lang/Object", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/ui/focus/FocusRequester", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/KotlinNothingValueException", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/util/ArrayList", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/util/LinkedHashMap", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/lang/IllegalArgumentException", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/lang/IllegalStateException", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/lang/UnsupportedOperationException", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo",
        keyVal :: .heapRef addr :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             jvmHeap := st.jvmHeap.writeField addr "sceneKey" keyVal })
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$1$1",
        _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$3$1",
        _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1",
        _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1",
        _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | c, mp :: se :: .heapRef addr :: rest =>
        if c == w9f1ClsLayout1 then
          let h1 := st.jvmHeap.writeField addr "$layoutIdTypes" se
          let h2 := h1.writeField addr "$measurePolicy" mp
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        else .inr none
      | _, _ => .inr none
    | "minIntrinsicWidth" =>
      match st.stack with
      | .i32 h :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (h + 1) :: rest })
      | _ => .inr none
    | "minIntrinsicHeight" =>
      match st.stack with
      | .i32 w :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (w + 2) :: rest })
      | _ => .inr none
    | "maxIntrinsicWidth" =>
      match st.stack with
      | .i32 h :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (h + 3) :: rest })
      | _ => .inr none
    | "maxIntrinsicHeight" =>
      match st.stack with
      | .i32 w :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (w + 4) :: rest })
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic st _cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match method with
      | "fillMaxSize$default" =>
        match st.stack with
        | _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "fillMaxWidth$default" =>
        match st.stack with
        | _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "widthIn-VpY3zN4$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "focusable$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "focusRequester" | "onFocusChanged" | "onKeyEvent" | "layoutId" | "testTag" | "windowInsetsPadding" =>
        match st.stack with
        | _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "maybeCachedBoxMeasurePolicy" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy 1) :: rest })
        | _ => .inr none
      | "columnMeasurePolicy" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy 2) :: rest })
        | _ => .inr none
      | "rememberComposableLambda" =>
        match st.stack with
        | _ :: _ :: .ext lam :: _ :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key lam) :: rest })
        | _ => .inr none
      | "mutableStateOf$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState 1) :: rest })
        | _ => .inr none
      | "collectAsState" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: .ext .navHistoryFlow :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateBox 1) :: rest })
        | _ :: _ :: _ :: _ :: _ :: .ext .navTransFlow :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateBox 2) :: rest })
        | _ => .inr none
      | "LaunchedEffect" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with launchedEffects := st.heap.launchedEffects + 1 } })
        | _ => .inr none
      | "box-impl" =>
        match st.stack with
        | .i64 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.colorBox v) :: rest })
        | _ => .inr none
      | "constructor-impl" =>
        match st.stack with
        | v :: rest => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | _ => .inr none
      | "spring$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .springSpec :: rest })
        | _ => .inr none
      | "getSafeDrawing" =>
        match st.stack with
        | _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets 1) :: rest })
        | _ => .inr none
      | "WindowInsets-0680j_4" =>
        match st.stack with
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets 2) :: rest })
        | _ => .inr none
      | "add" =>
        match st.stack with
        | _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets 3) :: rest })
        | _ => .inr none
      | "isImeAnimating" =>
        match st.stack with
        | _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.imeAnimating then 1 else 0) :: rest })
        | _ => .inr none
      | "getLocalBackgroundColor" =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .bgColorLocal :: st.stack })
      | "CompositionLocalProvider" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with compLocalProvCalls := st.heap.compLocalProvCalls + 1 } })
        | _ => .inr none
      | "ElevatedCard" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with elevatedCardCalls := st.heap.elevatedCardCalls + 1 } })
        | _ => .inr none
      | "getLayoutId" =>
        match st.stack with
        | .ext (.measurable lid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext lid :: rest })
        | _ => .inr none
      | "collectionSizeOrDefault" =>
        match st.stack with
        | .i32 _ :: .ext (.listObj xs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
        | _ => .inr none
      | "mapCapacity" =>
        match st.stack with
        | .i32 n :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
        | _ => .inr none
      | "coerceAtLeast" =>
        match st.stack with
        | .i32 lo :: .i32 v :: rest =>
          let r := if v.toNat < lo.toNat then lo else v
          .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
        | _ => .inr none
      | "getOrNull" =>
        match st.stack with
        | .i32 idx :: .ext (.listObj xs) :: rest =>
          let v := match xs[idx.toNat]? with | some e => .ext e | none => .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | _ => .inr none
      | "getValue" =>
        match st.stack with
        | _ :: .ext (.scrollMap id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollState id) :: rest })
        | _ => .inr none
      | "getOrCreateKotlinClass" =>
        match st.stack with
        | .ext (.kclass id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass id) :: rest })
        | _ => .inr none
      | "to" =>
        match st.stack with
        | .ext b :: .ext a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pair a b) :: rest })
        | _ => .inr none
      | "throwNoWhenBranchMatchedException" =>
        match st.stack with
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | _ => .inr none
      | "rememberInteractiveCellUniverseStateInternal" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.icuState 99) :: rest,
                               heap := { st.heap with rememberIcuStateCalls := st.heap.rememberIcuStateCalls + 1 } })
        | _ => .inr none
      | "MutableCellWindow" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with mutableCellWindowCalls := st.heap.mutableCellWindowCalls + 1 } })
        | _ => .inr none
      | "InteractiveCellUniverseOverlay" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with overlayCalls := st.heap.overlayCalls + 1 } })
        | _ => .inr none
      | "InteractiveCellUniverse$lambda$1" =>
        match st.stack with
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.focusStateVal then 1 else 0) :: rest })
        | _ => .inr none
      | "InteractiveCellUniverse$lambda$2" =>
        match st.stack with
        | .i32 v :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with focusStateVal := v != 0,
                                                      setFocusCalls := st.heap.setFocusCalls ++ [v != 0] } })
        | _ => .inr none
      | "InteractiveCellUniverse" =>
        if st.stack.length >= 16 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 16,
                               heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [1] } })
        else .inr none
      | "CellUniverseActionCard" =>
        match st.stack with
        | .i32 _ :: .i32 _ :: .i32 _ :: .ext .composer :: rest =>
          if rest.length >= 11 then
            .inl (some { st with pc := st.pc + 1, stack := rest.drop 11,
                                 heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [15] } })
          else .inr none
        | .i32 _ :: .i32 _ :: .ext .composer :: rest =>
          if rest.length >= 8 then
            .inl (some { st with pc := st.pc + 1, stack := rest.drop 8,
                                 heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [11] } })
          else .inr none
        | _ => .inr none
      | "CellUniverseActionCard$lambda$3$0$0$2" =>
        match st.stack with
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.navHistory 0) :: rest })
        | _ => .inr none
      | "getSealedEnum" | "get_sealedEnum" =>
        match st.stack with
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sealedEnum 1) :: rest })
        | _ => .inr none
      | "ActionControlRow" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with actionControlRowCalls := st.heap.actionControlRowCalls + 1 } })
        | _ => .inr none
      | "rememberDecoratedNavEntries" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.listObj []) :: rest })
        | _ => .inr none
      | "rememberSceneState" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sceneState 7 st.heap.prevSceneCount) :: rest })
        | _ => .inr none
      | "rememberNavigationEventState" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .navEventState :: rest })
        | _ => .inr none
      | "NavigationBackHandler" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: .i32 en :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with navBackHandlerCalls := st.heap.navBackHandlerCalls ++ [en != 0] } })
        | _ => .inr none
      | "AnimatedContent" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: .i32 clip :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with animatedContentCalls := st.heap.animatedContentCalls ++ [clip != 0] } })
        | _ => .inr none
      | "CrossfadePredictiveNavDisplay" =>
        if st.stack.length >= 9 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 9,
                               heap := { st.heap with crossfadeNavCalls := st.heap.crossfadeNavCalls + 1 } })
        else .inr none
      | "ActionCardNavigationBar" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: .i32 elev :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with navBarCalls := st.heap.navBarCalls ++ [elev != 0] } })
        | _ => .inr none
      | "InlineSpeedPane" =>
        if st.stack.length >= 9 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 9,
                               heap := { st.heap with speedPaneCalls := st.heap.speedPaneCalls + 1 } })
        else .inr none
      | "InlineEditPane" =>
        if st.stack.length >= 7 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 7,
                               heap := { st.heap with editPaneCalls := st.heap.editPaneCalls + 1 } })
        else .inr none
      | "InlineSettingsPane" =>
        if st.stack.length >= 6 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 6,
                               heap := { st.heap with settingsPaneCalls := st.heap.settingsPaneCalls + 1 } })
        else .inr none
      | "onSpeedClicked$default" | "onEditClicked$default" | "onSettingsClicked$default" | "inlineOnBackPressed$default" =>
        match st.stack with
        | _ :: .i32 mask :: uuidVal :: _ :: rest =>
          let tag := if method == "onSpeedClicked$default" then 1
                     else if method == "onEditClicked$default" then 2
                     else if method == "onSettingsClicked$default" then 3
                     else 4
          let uid := if (mask &&& 1) != 0 then none
                     else match uuidVal with | .ext (.uuid u) => some u | _ => none
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with actionCardClicks := st.heap.actionCardClicks ++ [(tag, uid)] } })
        | _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                             heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
      | "startReplaceGroup", .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "shouldExecute", .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | "endRestartGroup", .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        let v := if st.heap.rememberEmpty then .ext .composerEmpty else .ext (.arg 0 0)
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "startReusableNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "useNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes + 1 } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState" =>
      match method, st.stack with
      | "getActionControlRowState", .ext (.actionCardState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.actionControlRowState id) :: rest })
      | "getInlineNavigationState", .ext (.actionCardState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.inlineNavState id) :: rest })
      | "getEditingState", .ext (.actionCardState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.editingState id) :: rest })
      | "getExpandedTargetState", .ext (.actionCardState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.expandedTargetState id) :: rest })
      | "getContentScrollStateMap", .ext (.actionCardState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollMap id) :: rest })
      | "getCanNavigateBack", .ext (.actionCardState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.canNavBack then 1 else 0) :: rest })
      | "onSpeedClicked", uuidVal :: .ext (.actionCardState _) :: rest =>
        let u := match uuidVal with | .ext (.uuid id) => some id | _ => none
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actionCardClicks := st.heap.actionCardClicks ++ [(1, u)] } })
      | "onEditClicked", uuidVal :: .ext (.actionCardState _) :: rest =>
        let u := match uuidVal with | .ext (.uuid id) => some id | _ => none
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actionCardClicks := st.heap.actionCardClicks ++ [(2, u)] } })
      | "onSettingsClicked", uuidVal :: .ext (.actionCardState _) :: rest =>
        let u := match uuidVal with | .ext (.uuid id) => some id | _ => none
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actionCardClicks := st.heap.actionCardClicks ++ [(3, u)] } })
      | "inlineOnBackPressed", uuidVal :: .ext (.actionCardState _) :: rest =>
        let u := match uuidVal with | .ext (.uuid id) => some id | _ => none
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actionCardClicks := st.heap.actionCardClicks ++ [(4, u)] } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" =>
      match method, st.stack with
      | "getCellWindowInteractionState", .ext (.icuState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.interactionState id) :: rest })
      | "getMutableCellWindowViewportState", .ext (.icuState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.viewportState id) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState" =>
      match method, st.stack with
      | "getTargetStepsPerSecond", .ext (.temporalState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 st.heap.targetSteps :: rest })
      | "getGenerationsPerStep", .ext (.temporalState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.genPerStep :: rest })
      | "setTargetStepsPerSecond", .f64 v :: .ext (.temporalState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with setTargetStepsCalls := st.heap.setTargetStepsCalls ++ [v] } })
      | "setGenerationsPerStep", .i32 v :: .ext (.temporalState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with setGenPerStepCalls := st.heap.setGenPerStepCalls ++ [v] } })
      | _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.mutableState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.focusStateVal :: rest })
      | "getValue", .ext (.stateBox 1) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navHistory 0) :: rest })
      | "getValue", .ext (.stateBox 2) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .navTransActive :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "setValue", .boxedBool b :: .ext (.mutableState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with focusStateVal := b,
                                                    setFocusCalls := st.heap.setFocusCalls ++ [b] } })
      | _, _ => .inr none
    | "androidx/compose/ui/focus/FocusState" =>
      match method, st.stack with
      | "getHasFocus", .ext (.focusState b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
      | _, _ => .inr none
    | "androidx/compose/foundation/layout/ColumnScope" =>
      match method, st.stack with
      | "weight", _ :: _ :: m :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := m :: rest })
      | _, _ => .inr none
    | "androidx/navigationevent/NavigationEventDispatcherOwner" =>
      match method, st.stack with
      | "getNavigationEventDispatcher", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .navDisp :: rest })
      | _, _ => .inr none
    | "androidx/navigation3/scene/Scene" =>
      match method, st.stack with
      | "getKey", .ext (.scene k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arg 5 k) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/navigation/NavigationState" =>
      match method, st.stack with
      | "getCurrentEntryId", .ext (.inlineNavState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid id) :: rest })
      | _, _ => .inr none
    | "com/livefront/sealedenum/SealedEnum" =>
      match method, st.stack with
      | "getValues", .ext (.sealedEnum _) :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.listObj [.layoutIdActionControlRow, .layoutIdNavContainer]) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy" =>
      match method, st.stack with
      | "measure-3p2s80s", .i64 c :: .heapRef mapAddr :: _ :: _ :: rest =>
        let cnt := match st.jvmHeap.readField? (.heapRef mapAddr) "entries" with
                   | some (.ext (.mapObj es)) => es.length
                   | _ => 0
        .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult cnt c) :: rest,
                             heap := { st.heap with sealedMeasureCalls := st.heap.sealedMeasureCalls ++ [(cnt, c)] } })
      | _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, st.stack with
      | "iterator", .ext (.listObj xs) :: rest =>
        let (addr, h') := st.jvmHeap.allocFast (.instance "iter" [("rem", .ext (.iterObj xs))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/util/Iterator" =>
      match method, st.stack with
      | "hasNext", .heapRef addr :: rest =>
        let b := match st.jvmHeap.readField? (.heapRef addr) "rem" with
                 | some (.ext (.iterObj (_ :: _))) => 1
                 | _ => 0
        .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
      | "next", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "rem" with
        | some (.ext (.iterObj (x :: xs))) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext x :: rest,
                               jvmHeap := st.jvmHeap.writeField addr "rem" (.ext (.iterObj xs)) })
        | _ => .inr none
      | _, _ => .inr none
    | "java/util/List" =>
      match method, st.stack with
      | "size", .ext (.listObj xs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
      | _, _ => .inr none
    | "java/util/Collection" =>
      match method, st.stack with
      | "add", _ :: .heapRef addr :: rest =>
        let xs := match st.jvmHeap.readField? (.heapRef addr) "items" with
                  | some (.ext (.listObj l)) => l
                  | _ => []
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest,
                             jvmHeap := st.jvmHeap.writeField addr "items" (.ext (.listObj (xs ++ [.navEventInfo 1]))) })
      | _, _ => .inr none
    | "java/util/Map" =>
      match method, st.stack with
      | "put", .ext v :: .ext k :: .heapRef addr :: rest =>
        let es := match st.jvmHeap.readField? (.heapRef addr) "entries" with
                  | some (.ext (.mapObj l)) => l
                  | _ => []
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest,
                             jvmHeap := st.jvmHeap.writeField addr "entries" (.ext (.mapObj (w9f1MapPut es k v))) })
      | "size", .heapRef addr :: rest =>
        let n := match st.jvmHeap.readField? (.heapRef addr) "entries" with
                 | some (.ext (.mapObj l)) => l.length
                 | _ => 0
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat n) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match method with
    | "getEmpty" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    | "getTopStart" | "getBottomCenter" | "getCenterHorizontally" | "getTop" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.align 1) :: rest })
      | _ => .inr none
    | "getConstructor" | "getSetMeasurePolicy" | "getSetResolvedCompositionLocals"
    | "getSetCompositeKeyHash" | "getApplyOnDeactivatedNodeAssertion" | "getSetModifier" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn 1) :: rest })
      | _ => .inr none
    | "booleanValue" =>
      match st.stack with
      | .i32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | "elevatedCardColors" =>
      match st.stack with
      | _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cardColors 1) :: rest })
      | _ => .inr none
    | "getContainerColor-0d7_KjU" =>
      match st.stack with
      | .ext (.cardColors id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (UInt64.ofNat id) :: rest })
      | _ => .inr none
    | "provides" =>
      match st.stack with
      | .ext (.colorBox v) :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.providedVal v) :: rest })
      | _ => .inr none
    | "getCanScrollBackward" =>
      match st.stack with
      | _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.canScrollBack then 1 else 0) :: rest })
      | _ => .inr none
    | "getCurrent" =>
      match st.stack with
      | _ :: _ :: _ :: rest =>
        let v := if st.heap.dispOwnerNull then .null else .ext .navDispOwner
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "getHistory" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .navHistoryFlow :: rest })
      | _ => .inr none
    | "getTransitionState" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .navTransFlow :: rest })
      | _ => .inr none
    | "getMergedHistory" =>
      match st.stack with
      | _ :: rest =>
        let items := if st.heap.matchNavHistory then [.navEventInfo 7] else []
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listObj items) :: rest })
      | _ => .inr none
    | "getCurrentIndex" =>
      match st.stack with
      | .ext (.navHistory idx) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest })
      | _ => .inr none
    | "getSceneKey" =>
      match st.stack with
      | .ext (.navEventInfo k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.pair (.kclass 1) (.arg 5 k)) :: rest })
      | _ => .inr none
    | "getCurrentScene" =>
      match st.stack with
      | .ext (.sceneState cur _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.scene cur) :: rest })
      | _ => .inr none
    | "getPreviousScenes" =>
      match st.stack with
      | .ext (.sceneState _ cnt) :: rest =>
        let items := List.replicate cnt (.scene 2)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listObj items) :: rest })
      | _ => .inr none
    | "getClass" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass 1) :: rest })
      | _ => .inr none
    | "toString" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .str "err" :: rest })
      | _ => .inr none
    | "getId" =>
      match st.stack with
      | .ext (.entry id _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid id) :: rest })
      | _ => .inr none
    | "getValue" =>
      match st.stack with
      | .ext (.entry _ nav) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navObj nav) :: rest })
      | _ => .inr none
    | _ =>
      let _ := cls
      .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .ext (.mutableState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 1 1))
      | .ext (.temporalState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 2 1))
      | .ext (.actionCardState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 3 1))
      | .ext (.scrollState _) :: .ext (.actionCardState _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 4 (fun _ => .ext (.lam 4 4))
      | .ext (.scrollState _) :: _ =>
        -- Distinguish `lambda$3` (13 captures, pc=284 in ActionCard_1) vs `lambda$3$0` (12 captures, pc=52 in lambda$3)
        let arity := if st.pc < 100 then 12 else 13
        Jvm.stepInvokeDynamicPopN st arity (fun _ => .ext (.lam 5 arity))
      | .ext (.arg 9 _) :: _ =>
        -- `lambda$3$0$0$1`: 11 captures
        Jvm.stepInvokeDynamicPopN st 11 (fun _ => .ext (.lam 6 11))
      | .i32 _ :: _ =>
        match w9f1PeelToScope st.stack 0 with
        | some (n, rest) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam n) :: rest })
        | none => .inr none
      | _ => .inr none
    else .inr none

/-! ### Section 1: `InteractiveCellUniverseKt` (5 progs) -/

theorem interactiveCellUniverse_lambda1_reads_focus_state (b : Bool) :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      InteractiveCellUniverseKt_InteractiveCellUniverse_lambda_1_prog
      (w9f1InitState [(0, .ext (.mutableState 1))] { focusStateVal := b }) =
      some (.i32 (if b then 1 else 0), endSt) := by
  cases b <;> jvm_prove

theorem interactiveCellUniverse_lambda2_writes_focus_state (b : Bool) :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      InteractiveCellUniverseKt_InteractiveCellUniverse_lambda_2_prog
      (w9f1InitState [(0, .ext (.mutableState 1)), (1, .i32 (if b then 1 else 0))]) =
      some (.unit, endSt) ∧ endSt.heap.focusStateVal = b ∧ endSt.heap.setFocusCalls = [b] := by
  cases b <;> jvm_prove

theorem interactiveCellUniverse_lambda5_0_updates_focus_from_focusState (b : Bool) :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      InteractiveCellUniverseKt_InteractiveCellUniverse_lambda_5_0_prog
      (w9f1InitState [(0, .ext (.mutableState 1)), (1, .ext (.focusState b))]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.focusStateVal = b ∧ endSt.heap.setFocusCalls = [b] := by
  cases b <;> jvm_prove

theorem interactiveCellUniverse_lambda8_recomposes :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 50
      InteractiveCellUniverseKt_InteractiveCellUniverse_lambda_8_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.arg 2 1)), (3, .ext (.arg 3 1)),
        (4, .ext (.arg 4 1)), (5, .ext (.temporalState 1)), (6, .ext (.arg 6 1)),
        (7, .ext (.arg 7 1)), (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)),
        (10, .ext (.mod 1)), (11, .ext (.icuState 1)),
        (12, .i32 0), (13, .i32 0), (14, .i32 0), (15, .ext .composer), (16, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [1] := by
  jvm_prove

private def w9f1IcuSlots (stateVal : W9F1Val) (defMask : UInt32) : List (Nat × W9F1Val) :=
  [ (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.arg 2 1)), (3, .ext (.arg 3 1)),
    (4, .ext (.arg 4 1)), (5, .ext (.temporalState 1)), (6, .ext (.arg 6 1)),
    (7, .ext (.arg 7 1)), (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)),
    (10, .ext (.mod 1)), (11, stateVal), (12, .ext .composer),
    (13, .i32 0), (14, .i32 0), (15, .i32 defMask) ]

theorem interactiveCellUniverse_active_explicit_state_unfocused :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 1000
      InteractiveCellUniverseKt_InteractiveCellUniverse_prog
      (w9f1InitState (w9f1IcuSlots (.ext (.icuState 1)) 0) { focusStateVal := false }) =
      some (.unit, endSt) ∧
      endSt.heap.rememberIcuStateCalls = 0 ∧
      endSt.heap.launchedEffects = 1 ∧
      endSt.heap.mutableCellWindowCalls = 1 ∧
      endSt.heap.overlayCalls = 1 ∧
      endSt.heap.updatedScopes = 1 ∧
      endSt.heap.skippedGroups = 0 := by
  jvm_prove

theorem interactiveCellUniverse_active_default_state_focused :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 1000
      InteractiveCellUniverseKt_InteractiveCellUniverse_prog
      (w9f1InitState (w9f1IcuSlots .null 3072) { focusStateVal := true }) =
      some (.unit, endSt) ∧
      endSt.heap.rememberIcuStateCalls = 1 ∧
      endSt.heap.launchedEffects = 0 ∧
      endSt.heap.mutableCellWindowCalls = 1 ∧
      endSt.heap.overlayCalls = 1 ∧
      endSt.heap.updatedScopes = 1 := by
  jvm_prove

theorem interactiveCellUniverse_skipped_branch :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 500
      InteractiveCellUniverseKt_InteractiveCellUniverse_prog
      (w9f1InitState (w9f1IcuSlots (.ext (.icuState 1)) 0) { paramChanged := false, inserting := false }) =
      some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧
      endSt.heap.mutableCellWindowCalls = 0 ∧
      endSt.heap.overlayCalls = 0 := by
  jvm_prove

/-! ### Section 2: `CellUniverseActionCard_desktopKt`, `CellUniverseActionCardState`, `$DefaultImpls` (9 progs) -/

theorem cellUniverseActionCard_desktop_get_sealedEnum :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCard_desktopKt_get_sealedEnum_prog
      (w9f1InitState [(0, .ext .sealedEnumComp)]) =
      some (.ext (.sealedEnum 1), endSt) := by
  jvm_prove

theorem cellUniverseActionCardState_onSpeedClicked_default_behavior :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_onSpeedClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 42)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(1, some 42)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_onSpeedClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 42)), (2, .i32 1), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(1, none)]) ∧
    (∃ endSt, Jvm.runJvmResWithHandlers w9f1Hooks0 [] (fun _ _ => none) 30
      CellUniverseActionCardState_onSpeedClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .null), (2, .i32 0), (3, .ext .unitObj)]) =
      some (.thrown (.heapRef 0), endSt)) := by
  jvm_prove

theorem cellUniverseActionCardState_onEditClicked_default_behavior :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_onEditClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 43)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(2, some 43)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_onEditClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 43)), (2, .i32 1), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(2, none)]) ∧
    (∃ endSt, Jvm.runJvmResWithHandlers w9f1Hooks0 [] (fun _ _ => none) 30
      CellUniverseActionCardState_onEditClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .null), (2, .i32 0), (3, .ext .unitObj)]) =
      some (.thrown (.heapRef 0), endSt)) := by
  jvm_prove

theorem cellUniverseActionCardState_onSettingsClicked_default_behavior :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_onSettingsClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 44)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(3, some 44)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_onSettingsClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 44)), (2, .i32 1), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(3, none)]) ∧
    (∃ endSt, Jvm.runJvmResWithHandlers w9f1Hooks0 [] (fun _ _ => none) 30
      CellUniverseActionCardState_onSettingsClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .null), (2, .i32 0), (3, .ext .unitObj)]) =
      some (.thrown (.heapRef 0), endSt)) := by
  jvm_prove

theorem cellUniverseActionCardState_inlineOnBackPressed_default_behavior :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_inlineOnBackPressed_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 45)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(4, some 45)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardState_inlineOnBackPressed_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 45)), (2, .i32 1), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(4, none)]) ∧
    (∃ endSt, Jvm.runJvmResWithHandlers w9f1Hooks0 [] (fun _ _ => none) 30
      CellUniverseActionCardState_inlineOnBackPressed_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .null), (2, .i32 0), (3, .ext .unitObj)]) =
      some (.thrown (.heapRef 0), endSt)) := by
  jvm_prove

theorem cellUniverseActionCardState_defaultImpls_delegation :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardState_DefaultImpls_onSpeedClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 11)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(1, some 11)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardState_DefaultImpls_onEditClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 12)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(2, some 12)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardState_DefaultImpls_onSettingsClicked_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 13)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(3, some 13)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardState_DefaultImpls_inlineOnBackPressed_default_prog
      (w9f1InitState [(0, .ext (.actionCardState 1)), (1, .ext (.uuid 14)), (2, .i32 0), (3, .null)]) =
      some (.unit, endSt) ∧ endSt.heap.actionCardClicks = [(4, some 14)]) := by
  jvm_prove

/-! ### Section 3: `CellUniverseActionCardKt$...$$inlined$Layout$1` (6 progs) -/

private def w9f1Layout1Heap : Jvm.JvmHeap W9F1Ext :=
  let (_, h) := ({} : Jvm.JvmHeap W9F1Ext).allocFast
    (.instance w9f1ClsLayout1 [
      ("$layoutIdTypes", .ext (.sealedEnum 1)),
      ("$measurePolicy", .ext (.sealedEnumPolicy 1))
    ])
  h

theorem cellUniverseActionCard_inlinedLayout1_init_and_intrinsics :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_init_prog
      (w9f1InitState [(0, .heapRef 0), (1, .ext (.sealedEnum 1)), (2, .ext (.sealedEnumPolicy 1))] {} w9f1Layout1Heap) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$layoutIdTypes" = some (.ext (.sealedEnum 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$measurePolicy" = some (.ext (.sealedEnumPolicy 1))) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_minIntrinsicWidth_prog
      (w9f1InitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 1)), (2, .ext (.listObj [])), (3, .i32 100)] {} w9f1Layout1Heap) =
      some (.i32 101, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_minIntrinsicHeight_prog
      (w9f1InitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 1)), (2, .ext (.listObj [])), (3, .i32 100)] {} w9f1Layout1Heap) =
      some (.i32 102, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_maxIntrinsicWidth_prog
      (w9f1InitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 1)), (2, .ext (.listObj [])), (3, .i32 100)] {} w9f1Layout1Heap) =
      some (.i32 103, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_maxIntrinsicHeight_prog
      (w9f1InitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 1)), (2, .ext (.listObj [])), (3, .i32 100)] {} w9f1Layout1Heap) =
      some (.i32 104, endSt)) := by
  jvm_prove

theorem cellUniverseActionCard_inlinedLayout1_measure_valid_and_mismatch :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 200
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_measure_prog
      (w9f1InitState [
        (0, .heapRef 0), (1, .ext (.measureScope 1)),
        (2, .ext (.listObj [.measurable .layoutIdActionControlRow, .measurable .layoutIdNavContainer])),
        (3, .i64 0x0000010000000200)
      ] {} w9f1Layout1Heap) =
      some (.ext (.measureResult 2 0x0000010000000200), endSt) ∧
      endSt.heap.sealedMeasureCalls = [(2, 0x0000010000000200)]) ∧
    (∃ endSt, Jvm.runJvmResWithHandlers w9f1Hooks0 [] (fun _ _ => none) 200
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0__inlined_Layout_1_measure_prog
      (w9f1InitState [
        (0, .heapRef 0), (1, .ext (.measureScope 1)),
        (2, .ext (.listObj [.measurable .layoutIdActionControlRow])),
        (3, .i64 0)
      ] {} w9f1Layout1Heap) =
      some (.thrown (.heapRef 3), endSt)) := by
  jvm_prove

/-! ### Section 4: `CellUniverseActionCardKt` Small Lambdas (6 progs) -/

theorem cellUniverseActionCard_small_lambdas (d : Float) :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_0_0_prog
      (w9f1InitState [(0, .ext (.temporalState 1)), (1, .f64 d)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.setTargetStepsCalls = [d]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_1_0_prog
      (w9f1InitState [(0, .ext (.temporalState 1)), (1, .i32 4)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.setGenPerStepCalls = [4]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 30
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_2_prog
      (w9f1InitState [(0, .ext (.stateBox 1))]) =
      some (.ext (.navHistory 0), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 20
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_5_0_prog
      (w9f1InitState [(0, .ext (.actionCardState 77))]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actionCardClicks = [(4, some 77)]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 40
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_2_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.temporalState 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.arg 5 1)),
        (6, .ext (.actionCardState 1)), (7, .ext (.mod 1)),
        (8, .i32 0), (9, .i32 0), (10, .ext .composer), (11, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [11]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 40
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_4_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .f64 d),
        (4, .ext (.arg 4 1)), (5, .i32 1), (6, .ext (.arg 6 1)),
        (7, .ext (.arg 7 1)), (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)),
        (10, .ext (.actionCardState 1)), (11, .ext (.mod 1)),
        (12, .i32 0), (13, .i32 0), (14, .i32 0), (15, .ext .composer), (16, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [15]) := by
  jvm_prove

/-! ### Section 5: `CellUniverseActionCardKt` Composable Entrypoints & Content Lambdas (6 progs) -/

theorem cellUniverseActionCard_overload1_active_and_skipped :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 500
      CellUniverseActionCardKt_CellUniverseActionCard_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.temporalState 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.arg 5 1)),
        (6, .ext (.actionCardState 1)), (7, .ext (.mod 1)),
        (8, .ext .composer), (9, .i32 0), (10, .i32 0)
      ]) = some (.unit, endSt) ∧
      endSt.heap.recomposeCalls = [15] ∧ endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 500
      CellUniverseActionCardKt_CellUniverseActionCard_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.temporalState 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.arg 5 1)),
        (6, .ext (.actionCardState 1)), (7, .ext (.mod 1)),
        (8, .ext .composer), (9, .i32 0), (10, .i32 0)
      ] { paramChanged := false, inserting := false }) = some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.recomposeCalls = []) := by
  jvm_prove

theorem cellUniverseActionCard_overload2_active_and_skipped (d : Float) :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 500
      CellUniverseActionCardKt_CellUniverseActionCard_1_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .f64 d),
        (4, .ext (.arg 4 1)), (5, .i32 1), (6, .ext (.arg 6 1)),
        (7, .ext (.arg 7 1)), (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)),
        (10, .ext (.actionCardState 1)), (11, .ext (.mod 1)),
        (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0)
      ]) = some (.unit, endSt) ∧
      endSt.heap.elevatedCardCalls = 1 ∧ endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 500
      CellUniverseActionCardKt_CellUniverseActionCard_1_prog
      (w9f1InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .f64 d),
        (4, .ext (.arg 4 1)), (5, .i32 1), (6, .ext (.arg 6 1)),
        (7, .ext (.arg 7 1)), (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)),
        (10, .ext (.actionCardState 1)), (11, .ext (.mod 1)),
        (12, .ext .composer), (13, .i32 0), (14, .i32 0), (15, .i32 0)
      ] { paramChanged := false, inserting := false }) = some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.elevatedCardCalls = 0) := by
  jvm_prove

theorem cellUniverseActionCard_lambda3_active_and_skipped (d : Float) :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 150
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_prog
      (w9f1InitState [
        (0, .ext (.cardColors 5)), (1, .ext (.actionCardState 1)), (2, .ext (.scrollMap 1)),
        (3, .f64 d), (5, .ext (.arg 5 1)), (6, .i32 1), (7, .ext (.arg 7 1)),
        (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)), (10, .ext (.arg 10 1)), (11, .ext (.arg 11 1)),
        (12, .ext (.arg 12 1)), (13, .ext (.scrollState 1)),
        (14, .ext .colScope), (15, .ext .composer), (16, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.compLocalProvCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 150
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_prog
      (w9f1InitState [
        (0, .ext (.cardColors 5)), (1, .ext (.actionCardState 1)), (2, .ext (.scrollMap 1)),
        (3, .f64 d), (5, .ext (.arg 5 1)), (6, .i32 1), (7, .ext (.arg 7 1)),
        (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)), (10, .ext (.arg 10 1)), (11, .ext (.arg 11 1)),
        (12, .ext (.arg 12 1)), (13, .ext (.scrollState 1)),
        (14, .ext .colScope), (15, .ext .composer), (16, .i32 16)
      ] { inserting := false }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.compLocalProvCalls = 0) := by
  jvm_prove

private def w9f1Lambda3001Slots (d : Float) (nav : W9F1NavKind) (changed : UInt32 := 0) : List (Nat × W9F1Val) :=
  [ (0, .ext (.scrollMap 1)), (1, .f64 d), (3, .ext (.arg 3 1)),
    (4, .i32 1), (5, .ext (.arg 5 1)), (6, .ext (.arg 6 1)),
    (7, .ext (.actionCardState 1)), (8, .ext (.arg 8 1)), (9, .ext (.arg 9 1)),
    (10, .ext (.arg 10 1)), (11, .ext (.arg 11 1)),
    (12, .ext (.entry 1 nav)), (13, .ext .composer), (14, .i32 changed) ]

theorem cellUniverseActionCard_lambda3_0_0_1_nav_branches (d : Float) :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 600
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_1_prog
      (w9f1InitState (w9f1Lambda3001Slots d .speed)) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.speedPaneCalls = 1 ∧ endSt.heap.editPaneCalls = 0 ∧ endSt.heap.settingsPaneCalls = 0) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 600
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_1_prog
      (w9f1InitState (w9f1Lambda3001Slots d .edit)) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.speedPaneCalls = 0 ∧ endSt.heap.editPaneCalls = 1 ∧ endSt.heap.settingsPaneCalls = 0) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 600
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_1_prog
      (w9f1InitState (w9f1Lambda3001Slots d .settings)) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.speedPaneCalls = 0 ∧ endSt.heap.editPaneCalls = 0 ∧ endSt.heap.settingsPaneCalls = 1) ∧
    (Jvm.runJvmRes w9f1Hooks0 600
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_1_prog
      (w9f1InitState (w9f1Lambda3001Slots d .unknown)) = none) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 150
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_1_prog
      (w9f1InitState (w9f1Lambda3001Slots d .speed 16) { paramChanged := false, inserting := false }) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 1) := by
  jvm_prove

theorem cellUniverseActionCard_lambda3_0_0_6_expanded_and_collapsed :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 600
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_6_prog
      (w9f1InitState [
        (0, .ext (.sceneState 7 0)), (1, .ext .navTransIdle),
        (2, .ext (.actionCardState 1)), (3, .ext (.scrollState 1)),
        (4, .i32 1), (5, .ext .composer), (6, .i32 0)
      ] { canScrollBack := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.crossfadeNavCalls = 1 ∧ endSt.heap.navBarCalls = [true]) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 200
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_6_prog
      (w9f1InitState [
        (0, .ext (.sceneState 7 0)), (1, .ext .navTransIdle),
        (2, .ext (.actionCardState 1)), (3, .ext (.scrollState 1)),
        (4, .i32 0), (5, .ext .composer), (6, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.crossfadeNavCalls = 0 ∧ endSt.heap.navBarCalls = []) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 150
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_0_6_prog
      (w9f1InitState [
        (0, .ext (.sceneState 7 0)), (1, .ext .navTransIdle),
        (2, .ext (.actionCardState 1)), (3, .ext (.scrollState 1)),
        (4, .i32 1), (5, .ext .composer), (6, .i32 16)
      ] { paramChanged := false, inserting := false }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 1) := by
  jvm_prove

private def w9f1Lambda30Slots (d : Float) (changed : UInt32 := 0) : List (Nat × W9F1Val) :=
  [ (0, .ext (.actionCardState 1)), (1, .ext (.scrollMap 1)),
    (2, .f64 d), (4, .ext (.arg 4 1)), (5, .i32 1),
    (6, .ext (.arg 6 1)), (7, .ext (.arg 7 1)), (8, .ext (.arg 8 1)),
    (9, .ext (.arg 9 1)), (10, .ext (.arg 10 1)), (11, .ext (.arg 9 2)),
    (12, .ext (.scrollState 1)), (13, .ext .composer), (14, .i32 changed) ]

theorem cellUniverseActionCard_lambda3_0_active_idle_transition (d : Float) :
    ∃ endSt, Jvm.runJvmRes w9f1Hooks0 1200
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_prog
      (w9f1InitState (w9f1Lambda30Slots d 0)
        { matchNavHistory := false, prevSceneCount := 1, canNavBack := true, imeAnimating := false }) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actionControlRowCalls = 1 ∧
      endSt.heap.navBackHandlerCalls = [true] ∧
      endSt.heap.animatedContentCalls = [true] := by
  jvm_prove

theorem cellUniverseActionCard_lambda3_0_active_matched_history_and_skipped (d : Float) :
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 1200
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_prog
      (w9f1InitState (w9f1Lambda30Slots d 0)
        { matchNavHistory := true, prevSceneCount := 0, canNavBack := false, imeAnimating := true }) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actionControlRowCalls = 1 ∧
      endSt.heap.navBackHandlerCalls = [false] ∧
      endSt.heap.animatedContentCalls = [false]) ∧
    (∃ endSt, Jvm.runJvmResWithHandlers w9f1Hooks0 [] (fun _ _ => none) 1000
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_prog
      (w9f1InitState (w9f1Lambda30Slots d 0) { dispOwnerNull := true }) =
      some (.thrown (.heapRef 1), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f1Hooks0 150
      CellUniverseActionCardKt_CellUniverseActionCard_lambda_3_0_prog
      (w9f1InitState (w9f1Lambda30Slots d 2) { inserting := false }) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 1) := by
  jvm_prove

end UiApp.KotlinJvmVerification
