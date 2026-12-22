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

import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.UiApp.InteractiveUniverseModel
import ComposeLife.Navigation.Model
import ComposeLife.UiCells.Model

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeLife.UiApp.InteractiveUniverseModel
open Navigation.Model
open ComposeLife.UiCells.Model

set_option maxRecDepth 4000
set_option maxHeartbeats 400000

/-! ### Domain extension & heap for `CellUniverseActionCardState`, `ActionControlRowState`,
    `CellUniverseActionCardNavigationEventInfo`, and `CellUniverseActionCardKt` -/

/-- Exact pure model of `TargetState<Boolean, *>`: either settled (`single`) or animating
    (`inProgress`). -/
inductive AcsTargetState where
  | single (current : Bool)
  | inProgress (current target : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `TargetState` is currently transitioning (`TargetStateKt.isInProgress`). -/
def AcsTargetState.isInProgress : AcsTargetState → Bool
  | .single _ => false
  | .inProgress _ _ => true

/-- Current boolean value of a `TargetState` (`TargetState.getCurrent`). -/
def AcsTargetState.current : AcsTargetState → Bool
  | .single c => c
  | .inProgress c _ => c

/-- Model of `TemporalGameOfLifeState.EvolutionStatus`. -/
inductive AcsEvolutionStatus where
  | paused
  | running (genId : Nat)
  | unknown (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Function1 callbacks captured by `rememberCellUniverseActionCardState`. -/
inductive AcsLam1 where
  | setIsExpanded
  | setIsViewportTracking
  | setIsImmersiveMode
  | setIsFullSpaceMode
  | onBackPressed
  deriving DecidableEq, Repr, Inhabited

/-- Function2 lambdas created via `LambdaMetafactory` inside `rememberCellUniverseActionCardState$3$1`. -/
inductive AcsLam2 where
  | onSpeedClicked
  | onEditClicked
  | onSettingsClicked
  deriving DecidableEq, Repr, Inhabited

/-- Decode an `EntryId` back to an `InlineTab` when it matches one of the 3 canonical tabs. -/
def acsInlineTabOfEntryId : EntryId → Option InlineTab
  | 0 => some .speed
  | 1 => some .edit
  | 2 => some .settings
  | _ => none

/-- Domain extension values for Wave 3C (`ActionCardStateEquiv`).
    Reuses `ComposeLife.UiApp.InteractiveUniverseModel`, `ComposeLife.Navigation.Model`,
    and `ComposeLife.UiCells.Model` directly. -/
inductive AcsExt where
  | sceneKeyPair (id : Nat) (label : String) (hash : UInt32)
  | targetState (ts : AcsTargetState)
  | scrollState (scrollPos : UInt32) (canScrollForward : Bool)
  | temporalState (stateId : Nat)
  | evolutionStatus (status : AcsEvolutionStatus)
  | editingState
  | selectionState (sel : SelectionStateModel)
  | cellState (cells : List ComposeLife.Algorithm.Model.Coord)
  | coroutineScope (scopeId : Nat)
  | job (scopeId : Nat) (stateId : Nat)
  | uuid (id : EntryId)
  | inlineNavObj (tab : InlineTab)
  | inlineNavSurrogate (tab : InlineTab)
  | backstackEntry (entryId : EntryId) (tab : InlineTab)
  | backstackMap (mapId : Nat)
  | mutableEntryIdState
  | scrollStateMap (mapId : Nat)
  | fn1 (lam : AcsLam1)
  | fn2 (lam : AcsLam2)
  | intCompanion
  | intSerializer
  | serialDescriptor (serialName : String) (elemName : String)
  | encoder
  | decoder
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev AcsVal := Jvm.JvmVal AcsExt

/-- Domain heap holding live inline navigation state, action control row callback targets,
    `UniverseEditingState` (reused from `InteractiveUniverseModel`), coroutine step launches,
    `withExpectedActor` dispatch, and the `ScrollState` serializer int buffer. -/
structure AcsHeap where
  currentEntryId : EntryId := InlineTab.speed.entryId
  isExpanded : Bool := false
  isViewportTracking : Bool := false
  isImmersiveMode : Bool := false
  isFullSpaceMode : Bool := false
  evolutionStatus : AcsEvolutionStatus := .paused
  editing : UniverseEditingState := ⟨[], .noSelection, false, none⟩
  pasteOffset : Int × Int := (0, 0)
  stepLaunchCount : Nat := 0
  lastStepTarget : Option (Nat × Nat) := none
  dispatchedActor : Option (AcsLam2 × EntryId) := none
  encodedInts : List UInt32 := []
  deriving DecidableEq, Repr, Inhabited

abbrev AcsState := Jvm.JvmState AcsExt AcsHeap

/-! ### Internal JVM class names -/

private def acsClsCardState : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState"
private def acsClsCardStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1"
private def acsClsActionControlRow : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowState"
private def acsClsActionControlRowImpl : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1"
private def acsClsOnStepLambda : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1$onStep$1"
private def acsClsInlineNavStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1"
private def acsClsInlineBackstackMapRef : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineBackstackMap$1"
private def acsClsScrollStateSerializer : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1"
private def acsClsCardNavEventInfo : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo"
private def acsClsSceneStateBackRef : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1"
private def acsClsNavEntriesSelectRef : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1"

private def acsClsNavState : String :=
  "com/alexvanyo/composelife/navigation/NavigationState"
private def acsClsScrollState : String :=
  "androidx/compose/foundation/ScrollState"
private def acsClsTargetState : String :=
  "com/alexvanyo/composelife/ui/util/TargetState"
private def acsClsTargetStateSingle : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$Single"
private def acsClsEditingState : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState"
private def acsClsCellState : String :=
  "com/alexvanyo/composelife/model/CellState"
private def acsClsInlineNav : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation"
private def acsClsInlineNavSpeed : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed"
private def acsClsInlineNavEdit : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit"
private def acsClsInlineNavSettings : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings"
private def acsClsEvoPaused : String :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused"
private def acsClsEvoRunning : String :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"

private def acsBsmOnSpeed : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1.onSpeedClicked$lambda$0:(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lkotlin/Unit;"
private def acsBsmOnEdit : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1.onEditClicked$lambda$1:(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lkotlin/Unit;"
private def acsBsmOnSettings : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1.onSettingsClicked$lambda$2:(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lkotlin/Unit;"

/-! ### Hook helpers & live-classpath-aligned JVM hooks -/

private def acsIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1",
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1",
      "com/alexvanyo/composelife/ui/app/action/ActionControlRowState"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1$onStep$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1",
      "com/alexvanyo/composelife/navigation/NavigationState"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineBackstackMap$1",
      "kotlin/jvm/internal/PropertyReference1Impl"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo",
      "androidx/navigationevent/NavigationEventInfo"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1",
      "kotlin/jvm/internal/AdaptedFunctionReference"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1",
      "kotlin/jvm/functions/Function0"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1",
      "kotlin/jvm/internal/FunctionReferenceImpl"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1",
      "kotlin/jvm/functions/Function1" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def acsExtInstanceOf (cls : String) (e : AcsExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .sceneKeyPair _ _ _ => cls == "kotlin/Pair"
  | .targetState (.single _) => cls == acsClsTargetState || cls == acsClsTargetStateSingle
  | .targetState (.inProgress _ _) => cls == acsClsTargetState
  | .scrollState _ _ => cls == acsClsScrollState
  | .temporalState _ => cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState"
  | .evolutionStatus .paused =>
      cls == acsClsEvoPaused ||
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | .evolutionStatus (.running _) =>
      cls == acsClsEvoRunning ||
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | .evolutionStatus (.unknown _) =>
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | .editingState => cls == acsClsEditingState
  | .selectionState _ => cls == "com/alexvanyo/composelife/ui/cells/SelectionState"
  | .cellState _ => cls == acsClsCellState
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .job _ _ => cls == "kotlinx/coroutines/Job"
  | .uuid _ => cls == "kotlin/uuid/Uuid"
  | .inlineNavObj .speed => cls == acsClsInlineNav || cls == acsClsInlineNavSpeed
  | .inlineNavObj .edit => cls == acsClsInlineNav || cls == acsClsInlineNavEdit
  | .inlineNavObj .settings => cls == acsClsInlineNav || cls == acsClsInlineNavSettings
  | .inlineNavSurrogate _ =>
      cls == "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate"
  | .backstackEntry _ _ =>
      cls == "com/alexvanyo/composelife/navigation/BackstackEntry" ||
      cls == "com/alexvanyo/composelife/navigation/NavigationEntry"
  | .backstackMap _ => cls == "java/util/Map"
  | .mutableEntryIdState => cls == "androidx/compose/runtime/MutableState"
  | .scrollStateMap _ =>
      cls == "androidx/compose/runtime/snapshots/SnapshotStateMap" || cls == "java/util/Map"
  | .fn1 _ => cls == "kotlin/jvm/functions/Function1"
  | .fn2 _ => cls == "kotlin/jvm/functions/Function2"
  | .intCompanion => cls == "kotlin/jvm/internal/IntCompanionObject"
  | .intSerializer => cls == "kotlinx/serialization/KSerializer"
  | .serialDescriptor _ _ => cls == "kotlinx/serialization/descriptors/SerialDescriptor"
  | .encoder => cls == "kotlinx/serialization/encoding/Encoder"
  | .decoder => cls == "kotlinx/serialization/encoding/Decoder"
  | .otherObj _ => false

private def acsExtCheckCast (cls : String) (e : AcsExt) : Option AcsVal :=
  if acsExtInstanceOf cls e then some (.ext e) else none

private def acsFormatConcatArg (_jh : Jvm.JvmHeap AcsExt) (_hp : AcsHeap) : AcsVal → Option String
  | .ext (.sceneKeyPair _ label _) => some label
  | _ => none

private def acsResolveStatic (st : AcsState) (cls field _desc : String) : Option AcsVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some .unit
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", "INSTANCE" =>
    some (.ext (.inlineNavObj .speed))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit", "INSTANCE" =>
    some (.ext (.inlineNavObj .edit))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings", "INSTANCE" =>
    some (.ext (.inlineNavObj .settings))
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused", "INSTANCE" =>
    some (.ext (.evolutionStatus .paused))
  | "kotlin/jvm/internal/IntCompanionObject", "INSTANCE" =>
    some (.ext .intCompanion)
  | _, _ => st.jvmHeap.getStatic? cls field

private def acsStepNewClass : AcsState → String → Option AcsState ⊕ Option AcsVal
  | ⟨pc, stack, locals, jh, hp⟩, cls =>
    let (addr, jh') := jh.alloc (.instance cls [])
    .inl (some ⟨pc + 1, .heapRef addr :: stack, locals, jh', hp⟩)

/-- Exact model of `rememberCellUniverseActionCardState`'s `onBackPressed` lambda
    (`CellUniverseActionCardState.kt:146-158`): respects `withExpectedActor` and applies
    `InteractiveUniverseModel.inlineOnBackPressed`. -/
private def acsPerformInlineBack (hp : AcsHeap) (actorIdVal : AcsVal) : Option AcsHeap :=
  let isExpected : Bool :=
    match actorIdVal with
    | .null => true
    | .ext (.uuid aid) => aid == hp.currentEntryId
    | _ => false
  if !isExpected then some hp
  else
    match acsInlineTabOfEntryId hp.currentEntryId with
    | some .edit | some .settings =>
      some { hp with currentEntryId := InlineTab.speed.entryId }
    | some .speed | none => none

private def acsStepInvokeDynamic (st : AcsState) (bsmKind bsmArg desc : String) :
    Option AcsState ⊕ Option AcsVal :=
  if bsmKind != "LambdaMetafactory" then .inr none
  else if desc == "()Lkotlin/jvm/functions/Function2;" then
    if bsmArg == acsBsmOnSpeed then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 .onSpeedClicked) :: st.stack })
    else if bsmArg == acsBsmOnEdit then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 .onEditClicked) :: st.stack })
    else if bsmArg == acsBsmOnSettings then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 .onSettingsClicked) :: st.stack })
    else .inr none
  else .inr none

private def acsStepInvokeSpecial (st : AcsState) (cls method desc : String) :
    Option AcsState ⊕ Option AcsVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest
  | "androidx/navigationevent/NavigationEventInfo", "<init>", "()V", .heapRef addr :: rest
  | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1",
      "<init>",
      "(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/foundation/ScrollState;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;ZLkotlin/jvm/functions/Function1;ZLkotlin/jvm/functions/Function1;ZZLkotlin/jvm/functions/Function1;ZZLkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState;Lkotlinx/coroutines/CoroutineScope;)V",
      vScope :: vEdit :: vSetFull :: vIsFull :: vShowFull :: vSetImm :: vIsImm :: vShowImm ::
        vSetVt :: vIsVt :: vSetExp :: vIsExp :: vTemp :: vScroll :: vTarget :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == acsClsActionControlRowImpl then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance objCls
            [("$coroutineScope", vScope),
             ("$editingState", vEdit),
             ("$setIsFullSpaceMode", vSetFull),
             ("$isFullSpaceMode", vIsFull),
             ("$showFullSpaceModeControl", vShowFull),
             ("$setIsImmersiveMode", vSetImm),
             ("$isImmersiveMode", vIsImm),
             ("$showImmersiveModeControl", vShowImm),
             ("$setIsViewportTracking", vSetVt),
             ("$isViewportTracking", vIsVt),
             ("$setIsExpanded", vSetExp),
             ("$isExpanded", vIsExp),
             ("$temporalGameOfLifeState", vTemp),
             ("$currentScrollState", vScroll),
             ("$expandedTargetState", vTarget)])
        })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1$onStep$1",
      "<init>",
      "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lkotlin/coroutines/Continuation;)V",
      _cont :: vTemp :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == acsClsOnStepLambda then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance objCls [("$temporalGameOfLifeState", vTemp)])
        })
      else .inr none
    | _ => .inr none
  | "kotlin/jvm/internal/PropertyReference1Impl", "<init>",
      "(Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
      .i32 flags :: .str sig :: .str name :: .classRef owner :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance objCls
          [("owner", .classRef owner), ("name", .str name), ("signature", .str sig), ("flags", .i32 flags)])
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineBackstackMap$1",
      "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == acsClsInlineBackstackMapRef then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance objCls
            [("owner", .classRef acsClsInlineNav),
             ("name", .str "surrogate"),
             ("signature", .str "getSurrogate()Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate;"),
             ("flags", .i32 0)])
        })
      else .inr none
    | _ => .inr none
  | "androidx/compose/foundation/ScrollState", "<init>", "(I)V",
      .i32 v :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == acsClsScrollState then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance acsClsScrollState [("value", .i32 v)])
        })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo",
      "<init>", "(Lkotlin/Pair;)V", sceneKeyVal :: .heapRef addr :: rest =>
    if sceneKeyVal.isNull then .inr none
    else
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance acsClsCardNavEventInfo [("sceneKey", sceneKeyVal)])
        })
      | _ => .inr none
  | "kotlin/jvm/internal/AdaptedFunctionReference", "<init>",
      "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
      .i32 flags :: .str sig :: .str name :: .classRef owner :: recv :: .i32 arity :: .heapRef addr :: rest
  | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
      "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
      .i32 flags :: .str sig :: .str name :: .classRef owner :: recv :: .i32 arity :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance objCls
          [("arity", .i32 arity), ("receiver", recv), ("owner", .classRef owner),
           ("name", .str name), ("signature", .str sig), ("flags", .i32 flags)])
      })
    | _ => .inr none
  | _, _, _, _ => .inr none

private def acsStepInvokeStatic (st : AcsState) (cls method desc : String) :
    Option AcsState ⊕ Option AcsVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "withExpectedActor",
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z",
      .ext (.fn2 lam) :: actorIdVal :: .heapRef navAddr :: rest =>
    match st.jvmHeap.get? navAddr with
    | some (.instance objCls _) =>
      if objCls == acsClsInlineNavStateImpl then
        let isExpected : Bool :=
          match actorIdVal with
          | .null => true
          | .ext (.uuid aid) => aid == st.heap.currentEntryId
          | _ => false
        if isExpected then
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .i32 1 :: rest
            heap := { st.heap with dispatchedActor := some (lam, st.heap.currentEntryId) }
          })
        else
          .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/util/TargetStateKt", "isInProgress",
      "(Lcom/alexvanyo/composelife/ui/util/TargetState;)Z",
      .ext (.targetState ts) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if ts.isInProgress then 1 else 0) :: rest })
  | "kotlinx/coroutines/BuildersKt", "launch$default",
      "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;",
      .null :: .i32 _mask :: .heapRef lamAddr :: .null :: .null :: .ext (.coroutineScope scopeId) :: rest =>
    match st.jvmHeap.get? lamAddr with
    | some (.instance objCls fields) =>
      if objCls == acsClsOnStepLambda then
        match fields.lookup "$temporalGameOfLifeState" with
        | some (.ext (.temporalState stateId)) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.job scopeId stateId) :: rest
            heap := {
              st.heap with
              stepLaunchCount := st.heap.stepLaunchCount + 1
              lastStepTarget := some (scopeId, stateId)
            }
          })
        | _ => .inr none
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt",
      "access$rememberCellUniverseActionCardState$lambda$1",
      "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;",
      .ext .mutableEntryIdState :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.currentEntryId) :: rest })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt",
      "access$rememberCellUniverseActionCardState$lambda$2",
      "(Landroidx/compose/runtime/MutableState;Lkotlin/uuid/Uuid;)V",
      .ext (.uuid newId) :: .ext .mutableEntryIdState :: rest =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with currentEntryId := newId }
    })
  | "kotlinx/serialization/builtins/BuiltinSerializersKt", "serializer",
      "(Lkotlin/jvm/internal/IntCompanionObject;)Lkotlinx/serialization/KSerializer;",
      .ext .intCompanion :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .intSerializer :: rest })
  | "kotlinx/serialization/descriptors/SerialDescriptorsKt", "SerialDescriptor",
      "(Ljava/lang/String;Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/descriptors/SerialDescriptor;",
      .ext (.serialDescriptor _ elemName) :: .str serialName :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor serialName elemName) :: rest })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState",
      "inlineOnBackPressed$default",
      "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V",
      .null :: .i32 mask :: actorIdVal :: .heapRef cardAddr :: rest =>
    match st.jvmHeap.get? cardAddr with
    | some (.instance objCls _) =>
      if objCls == acsClsCardStateImpl then
        let effectiveActor : AcsVal := if (mask &&& 1) != 0 then .null else actorIdVal
        match acsPerformInlineBack st.heap effectiveActor with
        | some hp' => .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | none => .inr none
      else .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

private def acsExtractScrollValue (jh : Jvm.JvmHeap AcsExt) : AcsVal → Option UInt32
  | .ext (.scrollState v _) => some v
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "androidx/compose/foundation/ScrollState" fields) =>
      match fields.lookup "value" with
      | some (.i32 v) => some v
      | _ => none
    | _ => none
  | _ => none

private def acsStepInvokeVirtual (st : AcsState) (cls method desc : String) :
    Option AcsState ⊕ Option AcsVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1",
      "getCurrentEntryId", "()Lkotlin/uuid/Uuid;", .heapRef navAddr :: rest =>
    match st.jvmHeap.get? navAddr with
    | some (.instance objCls _) =>
      if objCls == acsClsInlineNavStateImpl then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.currentEntryId) :: rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1",
      "setCurrentEntryId", "(Lkotlin/uuid/Uuid;)V", .ext (.uuid newId) :: .heapRef navAddr :: rest =>
    match st.jvmHeap.get? navAddr with
    | some (.instance objCls _) =>
      if objCls == acsClsInlineNavStateImpl then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with currentEntryId := newId }
        })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed",
      "getEntryId", "()Lkotlin/uuid/Uuid;", .ext (.inlineNavObj .speed) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid InlineTab.speed.entryId) :: rest })
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit",
      "getEntryId", "()Lkotlin/uuid/Uuid;", .ext (.inlineNavObj .edit) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid InlineTab.edit.entryId) :: rest })
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings",
      "getEntryId", "()Lkotlin/uuid/Uuid;", .ext (.inlineNavObj .settings) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid InlineTab.settings.entryId) :: rest })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1",
      "getInlineNavigationState",
      "()Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1;",
      .heapRef cardAddr :: rest =>
    match st.jvmHeap.get? cardAddr with
    | some (.instance objCls fields) =>
      if objCls == acsClsCardStateImpl then
        match fields.lookup "$inlineNavigationState" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1",
      "getContentScrollStateMap",
      "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;",
      .heapRef cardAddr :: rest =>
    match st.jvmHeap.get? cardAddr with
    | some (.instance objCls fields) =>
      if objCls == acsClsCardStateImpl then
        match fields.lookup "$contentScrollStateMap" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/util/TargetState$Single", "getCurrent", "()Ljava/lang/Object;",
      .ext (.targetState (.single b)) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
  | "androidx/compose/foundation/ScrollState", "getCanScrollForward", "()Z",
      .ext (.scrollState _ canScroll) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if canScroll then 1 else 0) :: rest })
  | "androidx/compose/foundation/ScrollState", "getValue", "()I",
      scrollVal :: rest =>
    match acsExtractScrollValue st.jvmHeap scrollVal with
    | some v => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1",
      "serialize",
      "(Lkotlinx/serialization/encoding/Encoder;Landroidx/compose/foundation/ScrollState;)V",
      scrollVal :: .ext .encoder :: .heapRef serAddr :: rest =>
    match st.jvmHeap.get? serAddr, acsExtractScrollValue st.jvmHeap scrollVal with
    | some (.instance objCls _), some v =>
      if objCls == acsClsScrollStateSerializer then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with encodedInts := st.heap.encodedInts ++ [v] }
        })
      else .inr none
    | _, _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1",
      "deserialize",
      "(Lkotlinx/serialization/encoding/Decoder;)Landroidx/compose/foundation/ScrollState;",
      .ext .decoder :: .heapRef serAddr :: rest =>
    match st.jvmHeap.get? serAddr, st.heap.encodedInts with
    | some (.instance objCls _), v :: tailInts =>
      if objCls == acsClsScrollStateSerializer then
        let (addr, jh') := st.jvmHeap.alloc (.instance acsClsScrollState [("value", .i32 v)])
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .heapRef addr :: rest
          jvmHeap := jh'
          heap := { st.heap with encodedInts := tailInts }
        })
      else .inr none
    | _, _ => .inr none
  | "kotlin/Pair", "hashCode", "()I", .ext (.sceneKeyPair _ _ h) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo", "copy",
      "(Lkotlin/Pair;)Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo;",
      sceneKeyVal :: .heapRef _selfAddr :: rest =>
    if sceneKeyVal.isNull then .inr none
    else
      let (newAddr, jh') := st.jvmHeap.alloc (.instance acsClsCardNavEventInfo [("sceneKey", sceneKeyVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1",
      "invoke", "()V", .heapRef refAddr :: rest =>
    match st.jvmHeap.get? refAddr with
    | some (.instance objCls fields) =>
      if objCls == acsClsSceneStateBackRef then
        match fields.lookup "receiver" with
        | some (.heapRef cardAddr) =>
          match st.jvmHeap.get? cardAddr with
          | some (.instance cardCls _) =>
            if cardCls == acsClsCardStateImpl then
              match acsPerformInlineBack st.heap .null with
              | some hp' => .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
              | none => .inr none
            else .inr none
          | _ => .inr none
        | _ => .inr none
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1",
      "invoke", "(Lcom/alexvanyo/composelife/model/CellState;)V",
      .ext (.cellState cells) :: .heapRef refAddr :: rest =>
    match st.jvmHeap.get? refAddr with
    | some (.instance objCls fields) =>
      if objCls == acsClsNavEntriesSelectRef then
        match fields.lookup "receiver" with
        | some (.ext .editingState) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := {
              st.heap with
              editing := editingSetSelectionToCellState st.heap.editing cells st.heap.pasteOffset
            }
          })
        | _ => .inr none
      else .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

private def acsStepInvokeInterface (st : AcsState) (cls method desc : String) :
    Option AcsState ⊕ Option AcsVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/ui/util/TargetState", "getCurrent", "()Ljava/lang/Object;",
      .ext (.targetState ts) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .boxedBool ts.current :: rest })
  | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
      arg :: .ext (.fn1 lam) :: rest =>
    match lam, arg with
    | .setIsExpanded, .boxedBool b =>
      .inl (some { st with pc := st.pc + 1, stack := .unit :: rest, heap := { st.heap with isExpanded := b } })
    | .setIsViewportTracking, .boxedBool b =>
      .inl (some { st with pc := st.pc + 1, stack := .unit :: rest, heap := { st.heap with isViewportTracking := b } })
    | .setIsImmersiveMode, .boxedBool b =>
      .inl (some { st with pc := st.pc + 1, stack := .unit :: rest, heap := { st.heap with isImmersiveMode := b } })
    | .setIsFullSpaceMode, .boxedBool b =>
      .inl (some { st with pc := st.pc + 1, stack := .unit :: rest, heap := { st.heap with isFullSpaceMode := b } })
    | .onBackPressed, actorVal =>
      match acsPerformInlineBack st.heap actorVal with
      | some hp' => .inl (some { st with pc := st.pc + 1, stack := .unit :: rest, heap := hp' })
      | none => .inr none
    | _, _ => .inr none
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", "getStatus",
      "()Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus;",
      .ext (.temporalState _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.evolutionStatus st.heap.evolutionStatus) :: rest })
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", "setIsRunning", "(Z)V",
      .i32 v :: .ext (.temporalState _) :: rest =>
    let b := v != 0
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := {
        st.heap with
        evolutionStatus := if b then .running 0 else .paused
        editing := { st.heap.editing with isRunning := b }
      }
    })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "getSelectionState",
      "()Lcom/alexvanyo/composelife/ui/cells/SelectionState;",
      .ext .editingState :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.selectionState st.heap.editing.selection) :: rest })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "onClearSelection", "()V",
      .ext .editingState :: rest =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with editing := editingOnClearSelection st.heap.editing }
    })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "onCopy", "()Z",
      .ext .editingState :: rest =>
    let (ok, ed') := editingOnCopy st.heap.editing
    .inl (some {
      st with
      pc := st.pc + 1
      stack := .i32 (if ok then 1 else 0) :: rest
      heap := { st.heap with editing := ed' }
    })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "onCut", "()Z",
      .ext .editingState :: rest =>
    let (ok, ed') := editingOnCut st.heap.editing
    .inl (some {
      st with
      pc := st.pc + 1
      stack := .i32 (if ok then 1 else 0) :: rest
      heap := { st.heap with editing := ed' }
    })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "onPaste", "()V",
      .ext .editingState :: rest =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with editing := editingOnPaste st.heap.editing st.heap.pasteOffset }
    })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "onApplyPaste", "()Z",
      .ext .editingState :: rest =>
    let (ok, ed') := editingOnApplyPaste st.heap.editing
    .inl (some {
      st with
      pc := st.pc + 1
      stack := .i32 (if ok then 1 else 0) :: rest
      heap := { st.heap with editing := ed' }
    })
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState", "setSelectionToCellState",
      "(Lcom/alexvanyo/composelife/model/CellState;)V",
      .ext (.cellState cells) :: .ext .editingState :: rest =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := {
        st.heap with
        editing := editingSetSelectionToCellState st.heap.editing cells st.heap.pasteOffset
      }
    })
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation", "getSurrogate",
      "()Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate;",
      .ext (.inlineNavObj tab) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.inlineNavSurrogate tab) :: rest })
  | "kotlinx/serialization/KSerializer", "getDescriptor",
      "()Lkotlinx/serialization/descriptors/SerialDescriptor;",
      .ext .intSerializer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor "kotlin.Int" "kotlin.Int") :: rest })
  | "kotlinx/serialization/encoding/Encoder", "encodeInt", "(I)V",
      .i32 v :: .ext .encoder :: rest =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with encodedInts := st.heap.encodedInts ++ [v] }
    })
  | "kotlinx/serialization/encoding/Decoder", "decodeInt", "()I",
      .ext .decoder :: rest =>
    match st.heap.encodedInts with
    | v :: tailInts =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 v :: rest
        heap := { st.heap with encodedInts := tailInts }
      })
    | [] => .inr none
  | _, _, _, _ => .inr none

/-- JVM execution hooks for `ActionCardStateEquiv` proofs. -/
def acsHooks : Jvm.JvmHooks AcsExt AcsHeap where
  isSubtypeOf := acsIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf acsExtInstanceOf
  checkCast := Jvm.defaultCheckCast acsExtCheckCast
  resolveStatic := acsResolveStatic
  stepNewClass := acsStepNewClass
  stepInvokeDynamic := acsStepInvokeDynamic
  stepInvokeSpecial := acsStepInvokeSpecial
  stepInvokeStatic := acsStepInvokeStatic
  stepInvokeVirtual := acsStepInvokeVirtual
  stepInvokeInterface := acsStepInvokeInterface
  formatConcatArgExt := acsFormatConcatArg

local instance : Jvm.HasDefaultIsZero acsHooks := ⟨rfl⟩

def initAcsSt (slots : List (Nat × AcsVal)) (jh : Jvm.JvmHeap AcsExt := {})
    (hp : AcsHeap := {}) : AcsState :=
  Jvm.initJvmState slots .null hp jh

/-- Canonical `CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1` heap:
    - address 0: `$3$1` card state implementation
    - address 1: `$inlineNavigationState$1$1`
    - address 2: `$actionControlRowState$1` -/
def mkAcsCardStateHeap (ts : AcsTargetState) (enableBackHandler : Bool)
    (scrollMapId backstackMapId : Nat) : Jvm.JvmHeap AcsExt :=
  { objects := #[
      .instance acsClsCardStateImpl
        [("actionControlRowState", .heapRef 2),
         ("$onBackPressed", .ext (.fn1 .onBackPressed)),
         ("$contentScrollStateMap", .ext (.scrollStateMap scrollMapId)),
         ("$enableBackHandler", .i32 (if enableBackHandler then 1 else 0)),
         ("$inlineNavigationState", .heapRef 1),
         ("$expandedTargetState", .ext (.targetState ts)),
         ("$editingState", .ext .editingState)],
      .instance acsClsInlineNavStateImpl
        [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
         ("$inlineBackstackMap", .ext (.backstackMap backstackMapId))],
      .instance acsClsActionControlRowImpl []
    ] }

/-- Canonical `ActionControlRowState` (`$actionControlRowState$1`) heap at address `0`. -/
def mkAcsControlRowHeap (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    Jvm.JvmHeap AcsExt :=
  { objects := #[
      .instance acsClsActionControlRowImpl
        [("$coroutineScope", .ext (.coroutineScope scopeId)),
         ("$editingState", .ext .editingState),
         ("$setIsFullSpaceMode", .ext (.fn1 .setIsFullSpaceMode)),
         ("$isFullSpaceMode", .i32 (if isFull then 1 else 0)),
         ("$showFullSpaceModeControl", .i32 (if showFull then 1 else 0)),
         ("$setIsImmersiveMode", .ext (.fn1 .setIsImmersiveMode)),
         ("$isImmersiveMode", .i32 (if isImm then 1 else 0)),
         ("$showImmersiveModeControl", .i32 (if showImm then 1 else 0)),
         ("$setIsViewportTracking", .ext (.fn1 .setIsViewportTracking)),
         ("$isViewportTracking", .i32 (if isVt then 1 else 0)),
         ("$setIsExpanded", .ext (.fn1 .setIsExpanded)),
         ("$isExpanded", .i32 (if isExp then 1 else 0)),
         ("$temporalGameOfLifeState", .ext (.temporalState stateId)),
         ("$currentScrollState", .ext (.scrollState scrollPos canScrollForward)),
         ("$expandedTargetState", .ext (.targetState ts))]
    ] }

/-! ### Private helper lemmas -/

private theorem acsNarrowBool (b : Bool) :
    ((if b then (1 : UInt32) else 0) &&& 1) = (if b then 1 else 0) := by
  cases b <;> rfl

private theorem acsExt_equalsModeled (jh : Jvm.JvmHeap AcsExt) (e : AcsExt) :
    (Jvm.JvmVal.ext e).equalsModeled jh (fun x => acsHooks.beqExt x x) = true := by
  simp [Jvm.JvmVal.equalsModeled, acsHooks]

private theorem acsExt_beqVal_eq (e1 e2 : AcsExt) :
    Jvm.JvmVal.beqVal acsHooks.beqExt (.ext e1) (.ext e2) = decide (e1 = e2) := rfl

private theorem acsStatic_withExpectedActor (st : AcsState) :
    Jvm.stepInvokeStaticGeneric acsHooks st
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" =
    acsStepInvokeStatic st
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" := rfl

private theorem acsInterface_fn1 (st : AcsState) :
    Jvm.stepInvokeInterfaceGeneric acsHooks st
      "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    acsStepInvokeInterface st
      "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" := rfl

private theorem acsStep_withExpectedActor_null
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {lam : AcsLam2}
    {stk : List AcsVal} {locs : Nat → AcsVal} {jh : Jvm.JvmHeap AcsExt} {hp : AcsHeap}
    {navAddr : Nat} {fields : List (String × AcsVal)}
    (hnav : jh.get? navAddr = some (.instance acsClsInlineNavStateImpl fields)) :
    Jvm.runJvmResFast acsHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "withExpectedActor"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" ::
        rest)
      ⟨pc0, .ext (.fn2 lam) :: .null :: .heapRef navAddr :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast acsHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 1 :: stk, locs, jh, { hp with dispatchedActor := some (lam, hp.currentEntryId) }⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step acsHooks
  rw [acsStatic_withExpectedActor]
  have h : acsStepInvokeStatic
      ⟨pc, .ext (.fn2 lam) :: .null :: .heapRef navAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" =
      (match jh.get? navAddr with
       | some (.instance objCls _) =>
         if objCls == acsClsInlineNavStateImpl then
           .inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, { hp with dispatchedActor := some (lam, hp.currentEntryId) }⟩)
         else .inr none
       | _ => .inr none) := rfl
  rw [h, hnav]
  simp [acsClsInlineNavStateImpl]

private theorem acsStep_withExpectedActor_match
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {lam : AcsLam2}
    {stk : List AcsVal} {locs : Nat → AcsVal} {jh : Jvm.JvmHeap AcsExt} {hp : AcsHeap}
    {navAddr : Nat} {fields : List (String × AcsVal)}
    (hnav : jh.get? navAddr = some (.instance acsClsInlineNavStateImpl fields)) :
    Jvm.runJvmResFast acsHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "withExpectedActor"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" ::
        rest)
      ⟨pc0, .ext (.fn2 lam) :: .ext (.uuid hp.currentEntryId) :: .heapRef navAddr :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast acsHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 1 :: stk, locs, jh, { hp with dispatchedActor := some (lam, hp.currentEntryId) }⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step acsHooks
  rw [acsStatic_withExpectedActor]
  have h : acsStepInvokeStatic
      ⟨pc, .ext (.fn2 lam) :: .ext (.uuid hp.currentEntryId) :: .heapRef navAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" =
      (match jh.get? navAddr with
       | some (.instance objCls _) =>
         if objCls == acsClsInlineNavStateImpl then
           if (hp.currentEntryId == hp.currentEntryId) then
             .inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, { hp with dispatchedActor := some (lam, hp.currentEntryId) }⟩)
           else .inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩)
         else .inr none
       | _ => .inr none) := rfl
  rw [h, hnav, beq_self_eq_true]
  simp [acsClsInlineNavStateImpl]

private theorem acsStep_withExpectedActor_mismatch
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {lam : AcsLam2} {actorId : EntryId}
    {stk : List AcsVal} {locs : Nat → AcsVal} {jh : Jvm.JvmHeap AcsExt} {hp : AcsHeap}
    {navAddr : Nat} {fields : List (String × AcsVal)}
    (hnav : jh.get? navAddr = some (.instance acsClsInlineNavStateImpl fields))
    (hne : actorId ≠ hp.currentEntryId) :
    Jvm.runJvmResFast acsHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "withExpectedActor"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" ::
        rest)
      ⟨pc0, .ext (.fn2 lam) :: .ext (.uuid actorId) :: .heapRef navAddr :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast acsHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step acsHooks
  rw [acsStatic_withExpectedActor]
  have h : acsStepInvokeStatic
      ⟨pc, .ext (.fn2 lam) :: .ext (.uuid actorId) :: .heapRef navAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" =
      (match jh.get? navAddr with
       | some (.instance objCls _) =>
         if objCls == acsClsInlineNavStateImpl then
           if (actorId == hp.currentEntryId) then
             .inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, { hp with dispatchedActor := some (lam, hp.currentEntryId) }⟩)
           else .inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩)
         else .inr none
       | _ => .inr none) := rfl
  have hbeq : (actorId == hp.currentEntryId) = false := decide_eq_false hne
  rw [h, hnav, hbeq]
  simp [acsClsInlineNavStateImpl]

private theorem acsStep_onBackPressed_mismatch
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {actorId : EntryId}
    {stk : List AcsVal} {locs : Nat → AcsVal} {jh : Jvm.JvmHeap AcsExt} {hp : AcsHeap}
    (hne : actorId ≠ hp.currentEntryId) :
    Jvm.runJvmResFast acsHooks (f + 1) prog pc
      (.invokeinterface "kotlin/jvm/functions/Function1" "invoke"
        "(Ljava/lang/Object;)Ljava/lang/Object;" :: rest)
      ⟨pc0, .ext (.uuid actorId) :: .ext (.fn1 .onBackPressed) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast acsHooks f prog (pc + 1) rest
      ⟨pc + 1, .unit :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokeinterface_step acsHooks
  rw [acsInterface_fn1]
  have h : acsStepInvokeInterface
      ⟨pc, .ext (.uuid actorId) :: .ext (.fn1 .onBackPressed) :: stk, locs, jh, hp⟩
      "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" =
      (match acsPerformInlineBack hp (.ext (.uuid actorId)) with
       | some hp' => .inl (some ⟨pc + 1, .unit :: stk, locs, jh, hp'⟩)
       | none => .inr none) := rfl
  have hbeq : (actorId == hp.currentEntryId) = false := decide_eq_false hne
  have hperf : acsPerformInlineBack hp (.ext (.uuid actorId)) = some hp := by
    simp [acsPerformInlineBack, hbeq]
  rw [h, hperf]

/-! ### Group 1: `CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1` (16 progs) -/

theorem acsCardState_init_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId scrollMapId backstackMapId : Nat)
    (isExp isVt showImm isImm showFull isFull enableBackHandler : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 60
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_init_prog
        (initAcsSt
          [(0, .heapRef 0),
           (1, .ext .editingState),
           (2, .ext (.targetState ts)),
           (3, .ext (.scrollState scrollPos canScrollForward)),
           (4, .ext (.temporalState stateId)),
           (5, .i32 (if isExp then 1 else 0)),
           (6, .ext (.fn1 .setIsExpanded)),
           (7, .i32 (if isVt then 1 else 0)),
           (8, .ext (.fn1 .setIsViewportTracking)),
           (9, .i32 (if showImm then 1 else 0)),
           (10, .i32 (if isImm then 1 else 0)),
           (11, .ext (.fn1 .setIsImmersiveMode)),
           (12, .i32 (if showFull then 1 else 0)),
           (13, .i32 (if isFull then 1 else 0)),
           (14, .ext (.fn1 .setIsFullSpaceMode)),
           (15, .ext (.coroutineScope scopeId)),
           (16, .heapRef 1),
           (17, .i32 (if enableBackHandler then 1 else 0)),
           (18, .ext (.scrollStateMap scrollMapId)),
           (19, .ext (.fn1 .onBackPressed))]
          { objects := #[
              .instance acsClsCardStateImpl [],
              .instance acsClsInlineNavStateImpl
                [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
                 ("$inlineBackstackMap", .ext (.backstackMap backstackMapId))]
            ] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance acsClsCardStateImpl
        [("actionControlRowState", .heapRef 2),
         ("$onBackPressed", .ext (.fn1 .onBackPressed)),
         ("$contentScrollStateMap", .ext (.scrollStateMap scrollMapId)),
         ("$enableBackHandler", .i32 (if enableBackHandler then 1 else 0)),
         ("$inlineNavigationState", .heapRef 1),
         ("$expandedTargetState", .ext (.targetState ts)),
         ("$editingState", .ext .editingState)]) ∧
      endSt.jvmHeap.get? 2 = some (.instance acsClsActionControlRowImpl
        [("$coroutineScope", .ext (.coroutineScope scopeId)),
         ("$editingState", .ext .editingState),
         ("$setIsFullSpaceMode", .ext (.fn1 .setIsFullSpaceMode)),
         ("$isFullSpaceMode", .i32 (if isFull then 1 else 0)),
         ("$showFullSpaceModeControl", .i32 (if showFull then 1 else 0)),
         ("$setIsImmersiveMode", .ext (.fn1 .setIsImmersiveMode)),
         ("$isImmersiveMode", .i32 (if isImm then 1 else 0)),
         ("$showImmersiveModeControl", .i32 (if showImm then 1 else 0)),
         ("$setIsViewportTracking", .ext (.fn1 .setIsViewportTracking)),
         ("$isViewportTracking", .i32 (if isVt then 1 else 0)),
         ("$setIsExpanded", .ext (.fn1 .setIsExpanded)),
         ("$isExpanded", .i32 (if isExp then 1 else 0)),
         ("$temporalGameOfLifeState", .ext (.temporalState stateId)),
         ("$currentScrollState", .ext (.scrollState scrollPos canScrollForward)),
         ("$expandedTargetState", .ext (.targetState ts))]) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl, Jvm.setLocal]; jvm_auto_step))
  refine ⟨?_, ?_⟩
  · cases enableBackHandler <;> rfl
  · rfl

theorem acsCardState_getEditingState_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getEditingState_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.ext .editingState, endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsCardState_getActionControlRowState_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getActionControlRowState_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.heapRef 2, endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsCardState_getExpandedTargetState_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getExpandedTargetState_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.ext (.targetState ts), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsCardState_getInlineNavigationState_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getInlineNavigationState_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.heapRef 1, endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-- Exact equivalence of `CellUniverseActionCardState.getCanNavigateBack` with
    `ComposeLife.UiApp.InteractiveUniverseModel.actionCardCanNavigateBack` across all
    `(enableBackHandler, expandedCurrent, tab)` combinations and both settled and in-progress
    `TargetState`s. -/
theorem acsCardState_getCanNavigateBack_equiv
    (c : InteractiveCardsState) (ts : AcsTargetState) (hts : ts.current = c.isActionCardExpanded)
    (scrollMapId backstackMapId : Nat) (hp : AcsHeap)
    (htab : hp.currentEntryId = c.inlineTab.entryId) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 30
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getCanNavigateBack_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsCardStateHeap ts c.isActionCardTopCard scrollMapId backstackMapId) hp) =
        some (.i32 (if actionCardCanNavigateBack c then 1 else 0), endSt) := by
  cases c with
  | mk infoExp actExp topCard tab =>
    dsimp only [actionCardCanNavigateBack] at hts htab ⊢
    cases ts with
    | single cur =>
      dsimp only [AcsTargetState.current] at hts
      subst hts
      cases topCard <;> cases cur <;> cases tab <;>
        (dsimp only [InlineTab.entryId] at htab;
         cases hp; dsimp only at htab; subst htab;
         jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)
    | inProgress cur tgt =>
      dsimp only [AcsTargetState.current] at hts
      subst hts
      cases topCard <;> cases cur <;> cases tab <;>
        (dsimp only [InlineTab.entryId] at htab;
         cases hp; dsimp only at htab; subst htab;
         jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsCardState_getContentScrollStateMap_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getContentScrollStateMap_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.ext (.scrollStateMap scrollMapId), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsCardState_onSpeedClicked_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat)
    (hp : AcsHeap) (otherId : EntryId) (hne : otherId ≠ hp.currentEntryId) :
    let jh0 := mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSpeedClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .null)] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onSpeedClicked, hp.currentEntryId)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSpeedClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid hp.currentEntryId))] jh0 hp) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onSpeedClicked, hp.currentEntryId)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSpeedClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid otherId))] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap = hp) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_null rfl]
                     jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_match rfl]
                     jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_mismatch rfl hne]
                     jvm_auto_step))
    rfl

theorem acsCardState_onEditClicked_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat)
    (hp : AcsHeap) (otherId : EntryId) (hne : otherId ≠ hp.currentEntryId) :
    let jh0 := mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onEditClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .null)] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onEditClicked, hp.currentEntryId)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onEditClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid hp.currentEntryId))] jh0 hp) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onEditClicked, hp.currentEntryId)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onEditClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid otherId))] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap = hp) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_null rfl]
                     jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_match rfl]
                     jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_mismatch rfl hne]
                     jvm_auto_step))
    rfl

theorem acsCardState_onSettingsClicked_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat)
    (hp : AcsHeap) (otherId : EntryId) (hne : otherId ≠ hp.currentEntryId) :
    let jh0 := mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSettingsClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .null)] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onSettingsClicked, hp.currentEntryId)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSettingsClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid hp.currentEntryId))] jh0 hp) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onSettingsClicked, hp.currentEntryId)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSettingsClicked_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid otherId))] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap = hp) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_null rfl]
                     jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_match rfl]
                     jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
                     jvm_step_n 5; dsimp only; simp only [Jvm.setLocal, ↓reduceIte]
                     rw [acsStep_withExpectedActor_mismatch rfl hne]
                     jvm_auto_step))
    rfl

/-- `CellUniverseActionCardState.inlineOnBackPressed` delegates to `$onBackPressed`:
    - When called with `null` or matching actor on `Edit` or `Settings`, transitions to `Speed`
      (matching `InteractiveUniverseModel.inlineOnBackPressed`).
    - When called with `null` or matching actor on `Speed`, traps (matching `inlineOnBackPressed = none`).
    - When called with a mismatched actor ID, leaves the state unchanged. -/
theorem acsCardState_inlineOnBackPressed_equiv
    (c : InteractiveCardsState) (ts : AcsTargetState) (enableBackHandler : Bool)
    (scrollMapId backstackMapId : Nat) (hp : AcsHeap)
    (htab : hp.currentEntryId = c.inlineTab.entryId)
    (otherId : EntryId) (hne : otherId ≠ hp.currentEntryId) :
    let jh0 := mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId
    (match inlineOnBackPressed c with
     | some c' =>
       (∃ endSt,
         Jvm.runJvmRes acsHooks 15
           CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_inlineOnBackPressed_prog
           (initAcsSt [(0, .heapRef 0), (1, .null)] jh0 hp) = some (.unit, endSt) ∧
         endSt.heap.currentEntryId = c'.inlineTab.entryId) ∧
       (∃ endSt,
         Jvm.runJvmRes acsHooks 15
           CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_inlineOnBackPressed_prog
           (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid hp.currentEntryId))] jh0 hp) =
           some (.unit, endSt) ∧
         endSt.heap.currentEntryId = c'.inlineTab.entryId)
     | none =>
       Jvm.runJvmRes acsHooks 15
         CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_inlineOnBackPressed_prog
         (initAcsSt [(0, .heapRef 0), (1, .null)] jh0 hp) = none) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_inlineOnBackPressed_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid otherId))] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap = hp) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · cases c with
    | mk infoExp actExp topCard tab =>
      dsimp only [inlineOnBackPressed] at htab ⊢
      cases tab with
      | speed =>
        dsimp only [InlineTab.entryId] at htab ⊢
        cases hp; dsimp only at htab; subst htab
        rfl
      | edit =>
        dsimp only [InlineTab.entryId] at htab ⊢
        cases hp; dsimp only at htab; subst htab
        refine ⟨?_, ?_⟩
        · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
          rfl
        · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
          rfl
      | settings =>
        dsimp only [InlineTab.entryId] at htab ⊢
        cases hp; dsimp only at htab; subst htab
        refine ⟨?_, ?_⟩
        · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
          rfl
        · (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
          rfl
  · jvm_to_fast
    · dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]
      jvm_step_n 3
      dsimp only
      simp only [Jvm.setLocal, ↓reduceIte]
      rw [acsStep_onBackPressed_mismatch hne]
      jvm_auto_step
    · rfl

theorem acsCardState_onSpeedClicked_lambda_0_equiv
    (c : InteractiveCardsState) (entryId : EntryId) (entryTab : InlineTab)
    (backstackMapId : Nat) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSpeedClicked_lambda_0_prog
        (initAcsSt
          [(0, .heapRef 0), (1, .ext (.backstackEntry entryId entryTab))]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap backstackMapId))]] }
          hp) =
        some (.unit, endSt) ∧
      endSt.heap.currentEntryId = (setInlineTab c .speed).inlineTab.entryId := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsCardState_onEditClicked_lambda_1_equiv
    (c : InteractiveCardsState) (entryId : EntryId) (entryTab : InlineTab)
    (backstackMapId : Nat) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onEditClicked_lambda_1_prog
        (initAcsSt
          [(0, .heapRef 0), (1, .ext (.backstackEntry entryId entryTab))]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap backstackMapId))]] }
          hp) =
        some (.unit, endSt) ∧
      endSt.heap.currentEntryId = (setInlineTab c .edit).inlineTab.entryId := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsCardState_onSettingsClicked_lambda_2_equiv
    (c : InteractiveCardsState) (entryId : EntryId) (entryTab : InlineTab)
    (backstackMapId : Nat) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_onSettingsClicked_lambda_2_prog
        (initAcsSt
          [(0, .heapRef 0), (1, .ext (.backstackEntry entryId entryTab))]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap backstackMapId))]] }
          hp) =
        some (.unit, endSt) ∧
      endSt.heap.currentEntryId = (setInlineTab c .settings).inlineTab.entryId := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsCardState_getInlineNavigationState_bridge_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getInlineNavigationState_1_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.heapRef 1, endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsCardState_getContentScrollStateMap_bridge_equiv
    (ts : AcsTargetState) (enableBackHandler : Bool) (scrollMapId backstackMapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_getContentScrollStateMap_1_prog
        (initAcsSt [(0, .heapRef 0)] (mkAcsCardStateHeap ts enableBackHandler scrollMapId backstackMapId)) =
        some (.ext (.scrollStateMap scrollMapId), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsCardStateHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-! ### Group 2: `CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1` (21 progs) -/

theorem acsControlRow_init_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 60
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_init_prog
        (initAcsSt
          [(0, .heapRef 0),
           (1, .ext (.targetState ts)),
           (2, .ext (.scrollState scrollPos canScrollForward)),
           (3, .ext (.temporalState stateId)),
           (4, .i32 (if isExp then 1 else 0)),
           (5, .ext (.fn1 .setIsExpanded)),
           (6, .i32 (if isVt then 1 else 0)),
           (7, .ext (.fn1 .setIsViewportTracking)),
           (8, .i32 (if showImm then 1 else 0)),
           (9, .i32 (if isImm then 1 else 0)),
           (10, .ext (.fn1 .setIsImmersiveMode)),
           (11, .i32 (if showFull then 1 else 0)),
           (12, .i32 (if isFull then 1 else 0)),
           (13, .ext (.fn1 .setIsFullSpaceMode)),
           (14, .ext .editingState),
           (15, .ext (.coroutineScope scopeId))]
          { objects := #[.instance acsClsActionControlRowImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
        isExp isVt showImm isImm showFull isFull := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  dsimp only
  simp [mkAcsControlRowHeap, Jvm.setLocal, Jvm.narrowForFieldDesc, Jvm.JvmVal.asI32?, acsNarrowBool]

/-- Exact equivalence of `ActionControlRowState.isElevated` with
    `ComposeLife.UiApp.InteractiveUniverseModel.actionControlRowIsElevated`.
    Crucially, when `ts = .inProgress _ _`, `isInProgress` short-circuits before
    `checkcast TargetState$Single`. -/
theorem acsControlRow_isElevated_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 30
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isElevated_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if actionControlRowIsElevated ts.isInProgress ts.current canScrollForward then 1 else 0),
          endSt) := by
  cases ts with
  | single cur =>
    cases cur <;> cases canScrollForward <;>
      (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)
  | inProgress cur tgt =>
    cases cur <;> cases canScrollForward <;>
      (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-- `ActionControlRowState.isRunning`:
    - `EvolutionStatus.Paused` → `false` (`0`)
    - `EvolutionStatus.Running` → `true` (`1`)
    - Unmatched status → throws `NoWhenBranchMatchedException` (`none`). -/
theorem acsControlRow_isRunning_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId genId badTag : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    let jh0 := mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
      isExp isVt showImm isImm showFull isFull
    (∃ endSt,
      Jvm.runJvmRes acsHooks 30
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isRunning_prog
        (initAcsSt [(0, .heapRef 0)] jh0 { hp with evolutionStatus := .paused }) =
        some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 30
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isRunning_prog
        (initAcsSt [(0, .heapRef 0)] jh0 { hp with evolutionStatus := .running genId }) =
        some (.i32 1, endSt)) ∧
    (Jvm.runJvmRes acsHooks 30
      CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isRunning_prog
      (initAcsSt [(0, .heapRef 0)] jh0 { hp with evolutionStatus := .unknown badTag }) = none) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)
  · jvm_to_fast
    dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 6
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr acsHooks rfl (by simp)
      (Jvm.stepInstr_areEqual acsHooks (acsExt_equalsModeled _ _) (acsExt_equalsModeled _ _)) rfl]
    rw [acsExt_beqVal_eq, decide_eq_false (by simp)]
    jvm_auto_step
  · have hstep6 :
      Jvm.runJvmRes acsHooks 30
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isRunning_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)
          { hp with evolutionStatus := .unknown badTag }) =
      Jvm.runJvmRes acsHooks 24
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isRunning_prog
        ⟨6,
         [.ext (.evolutionStatus .paused), .ext (.evolutionStatus (.unknown badTag))],
         Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (.evolutionStatus (.unknown badTag))),
         mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
           isExp isVt showImm isImm showFull isFull,
         { hp with evolutionStatus := .unknown badTag }⟩ := rfl
    rw [hstep6]
    rw [Jvm.runJvmRes_nonbranch acsHooks 23 _ _
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl]
    rw [Jvm.stepInstr_areEqual acsHooks (acsExt_equalsModeled _ _) (acsExt_equalsModeled _ _)]
    rw [acsExt_beqVal_eq, decide_eq_false (by simp)]
    rfl

theorem acsControlRow_setRunning_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull runVal : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_setRunning_prog
        (initAcsSt [(0, .heapRef 0), (1, .i32 (if runVal then 1 else 0))]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing.isRunning = runVal ∧
      endSt.heap.evolutionStatus = (if runVal then .running 0 else .paused) := by
  cases runVal <;>
    ((jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step));
     exact ⟨rfl, rfl⟩)

theorem acsControlRow_isExpanded_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isExpanded_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if isExp then 1 else 0), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_setExpanded_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull newExp : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_setExpanded_prog
        (initAcsSt [(0, .heapRef 0), (1, .i32 (if newExp then 1 else 0))]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.isExpanded = newExp := by
  cases newExp <;>
    ((jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step));
     rfl)

theorem acsControlRow_isViewportTracking_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isViewportTracking_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if isVt then 1 else 0), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_setViewportTracking_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull newVt : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_setViewportTracking_prog
        (initAcsSt [(0, .heapRef 0), (1, .i32 (if newVt then 1 else 0))]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.isViewportTracking = newVt := by
  cases newVt <;>
    ((jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step));
     rfl)

theorem acsControlRow_getShowImmersiveModeControl_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_getShowImmersiveModeControl_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if showImm then 1 else 0), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_isImmersiveMode_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isImmersiveMode_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if isImm then 1 else 0), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_setImmersiveMode_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull newImm : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_setImmersiveMode_prog
        (initAcsSt [(0, .heapRef 0), (1, .i32 (if newImm then 1 else 0))]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.isImmersiveMode = newImm := by
  cases newImm <;>
    ((jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step));
     rfl)

theorem acsControlRow_getShowFullSpaceModeControl_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_getShowFullSpaceModeControl_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if showFull then 1 else 0), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_isFullSpaceMode_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_isFullSpaceMode_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull)) =
        some (.i32 (if isFull then 1 else 0), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_setFullSpaceMode_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull newFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_setFullSpaceMode_prog
        (initAcsSt [(0, .heapRef 0), (1, .i32 (if newFull then 1 else 0))]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.isFullSpaceMode = newFull := by
  cases newFull <;>
    ((jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step));
     rfl)

theorem acsControlRow_getSelectionState_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_getSelectionState_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.ext (.selectionState hp.editing.selection), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsControlRow_onStep_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 25
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.stepLaunchCount = hp.stepLaunchCount + 1 ∧
      endSt.heap.lastStepTarget = some (scopeId, stateId) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  exact ⟨rfl, rfl⟩

theorem acsControlRow_onClearSelection_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onClearSelection_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingOnClearSelection hp.editing := by
  (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsControlRow_onCopy_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onCopy_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = (editingOnCopy hp.editing).2 := by
  (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsControlRow_onCut_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onCut_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = (editingOnCut hp.editing).2 := by
  (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsControlRow_onPaste_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onPaste_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingOnPaste hp.editing hp.pasteOffset := by
  (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsControlRow_onApplyPaste_equiv
    (ts : AcsTargetState) (scrollPos : UInt32) (canScrollForward : Bool)
    (stateId scopeId : Nat) (isExp isVt showImm isImm showFull isFull : Bool)
    (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onApplyPaste_prog
        (initAcsSt [(0, .heapRef 0)]
          (mkAcsControlRowHeap ts scrollPos canScrollForward stateId scopeId
            isExp isVt showImm isImm showFull isFull) hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = (editingOnApplyPaste hp.editing).2 := by
  (jvm_to_fast; · (dsimp only [initAcsSt, mkAcsControlRowHeap, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

/-! ### Group 3: `...$inlineNavigationState$1$1` (4 progs) -/

theorem acsInlineNavState_init_equiv (mapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_init_prog
        (initAcsSt
          [(0, .heapRef 0), (1, .ext (.backstackMap mapId)), (2, .ext .mutableEntryIdState)]
          { objects := #[.instance acsClsInlineNavStateImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance acsClsInlineNavStateImpl
        [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
         ("$inlineBackstackMap", .ext (.backstackMap mapId))]) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsInlineNavState_getEntryMap_equiv (mapId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_getEntryMap_prog
        (initAcsSt [(0, .heapRef 0)]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap mapId))]] }) =
        some (.ext (.backstackMap mapId), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsInlineNavState_getCurrentEntryId_equiv (mapId : Nat) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_getCurrentEntryId_prog
        (initAcsSt [(0, .heapRef 0)]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap mapId))]] }
          hp) =
        some (.ext (.uuid hp.currentEntryId), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsInlineNavState_setCurrentEntryId_equiv (mapId : Nat) (newId : EntryId) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_setCurrentEntryId_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid newId))]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap mapId))]] }
          hp) =
        some (.unit, endSt) ∧
      endSt.heap.currentEntryId = newId := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

/-- Write-then-read round-trip on `inlineNavigationState$1$1`:
    calling `setCurrentEntryId(newId)` followed by `getCurrentEntryId()` returns `newId`. -/
theorem acsInlineNavState_set_then_get_roundtrip (mapId : Nat) (newId : EntryId) (hp : AcsHeap) :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[.instance acsClsInlineNavStateImpl
          [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
           ("$inlineBackstackMap", .ext (.backstackMap mapId))]] }
    ∃ endSt1 endSt2,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_setCurrentEntryId_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid newId))] jh0 hp) =
        some (.unit, endSt1) ∧
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_getCurrentEntryId_prog
        (initAcsSt [(0, .heapRef 0)] endSt1.jvmHeap endSt1.heap) =
        some (.ext (.uuid newId), endSt2) := by
  dsimp only
  have h1 : ∃ endSt1,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineNavigationState_1_1_setCurrentEntryId_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.uuid newId))]
          { objects := #[.instance acsClsInlineNavStateImpl
              [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
               ("$inlineBackstackMap", .ext (.backstackMap mapId))]] }
          hp) =
        some (.unit, endSt1) ∧
      endSt1.jvmHeap =
        { objects := #[.instance acsClsInlineNavStateImpl
            [("$currentBackstackEntryId$delegate", .ext .mutableEntryIdState),
             ("$inlineBackstackMap", .ext (.backstackMap mapId))]] } ∧
      endSt1.heap = { hp with currentEntryId := newId } := by
    (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
    exact ⟨rfl, rfl⟩
  obtain ⟨endSt1, h1run, h1jh, h1hp⟩ := h1
  obtain ⟨endSt2, h2run⟩ := acsInlineNavState_getCurrentEntryId_equiv mapId { hp with currentEntryId := newId }
  refine ⟨endSt1, endSt2, h1run, ?_⟩
  rw [h1jh, h1hp]
  exact h2run

/-! ### Group 4: `...$inlineBackstackMap$1` (3 progs) -/

theorem acsInlineBackstackMapRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineBackstackMap_1_init_prog
        (initAcsSt [(0, .heapRef 0)] { objects := #[.instance acsClsInlineBackstackMapRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance acsClsInlineBackstackMapRef
        [("owner", .classRef acsClsInlineNav),
         ("name", .str "surrogate"),
         ("signature", .str "getSurrogate()Lcom/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate;"),
         ("flags", .i32 0)]) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsInlineBackstackMapRef_get_equiv (tab : InlineTab) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineBackstackMap_1_get_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.inlineNavObj tab))]
          { objects := #[.instance acsClsInlineBackstackMapRef []] }) =
        some (.ext (.inlineNavSurrogate tab), endSt) := by
  cases tab <;>
    (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsInlineBackstackMapRef_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_inlineBackstackMap_1_clinit_prog
        (initAcsSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? acsClsInlineBackstackMapRef "INSTANCE" = some (.heapRef 0) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

/-! ### Group 5: `...$contentScrollStateMap$1` — `ScrollState` `KSerializer` (6 progs) -/

theorem acsScrollSerializer_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_init_prog
        (initAcsSt [(0, .heapRef 0)] { objects := #[.instance acsClsScrollStateSerializer []] }) =
        some (.unit, endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsScrollSerializer_getDescriptor_equiv :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_getDescriptor_prog
        (initAcsSt [(0, .heapRef 0)] { objects := #[.instance acsClsScrollStateSerializer []] }) =
        some (.ext (.serialDescriptor "androidx.compose.foundation.ScrollState" "kotlin.Int"), endSt) := by
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsScrollSerializer_serialize_equiv (v : UInt32) (canScroll : Bool) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_serialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .encoder), (2, .ext (.scrollState v canScroll))]
          { objects := #[.instance acsClsScrollStateSerializer []] } hp) =
        some (.unit, endSt) ∧
      endSt.heap.encodedInts = hp.encodedInts ++ [v] := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsScrollSerializer_deserialize_equiv (v : UInt32) (tailInts : List UInt32) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_deserialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .decoder)]
          { objects := #[.instance acsClsScrollStateSerializer []] }
          { hp with encodedInts := v :: tailInts }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance acsClsScrollState [("value", .i32 v)]) ∧
      endSt.heap.encodedInts = tailInts := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  exact ⟨rfl, rfl⟩

theorem acsScrollSerializer_serialize_bridge_equiv (v : UInt32) (canScroll : Bool) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_serialize_1_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .encoder), (2, .ext (.scrollState v canScroll))]
          { objects := #[.instance acsClsScrollStateSerializer []] } hp) =
        some (.unit, endSt) ∧
      endSt.heap.encodedInts = hp.encodedInts ++ [v] := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsScrollSerializer_deserialize_bridge_equiv (v : UInt32) (tailInts : List UInt32) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_deserialize_1_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .decoder)]
          { objects := #[.instance acsClsScrollStateSerializer []] }
          { hp with encodedInts := v :: tailInts }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance acsClsScrollState [("value", .i32 v)]) ∧
      endSt.heap.encodedInts = tailInts := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  exact ⟨rfl, rfl⟩

/-- `ScrollState` serializer round-trip (`deserialize(serialize(v)) = v`):
    serializing `ScrollState(v)` via `serialize_prog` and deserializing via `deserialize_prog`
    recovers a `ScrollState` with exact `value = v`, and re-serializing produces `[v]` again. -/
theorem acsScrollSerializer_roundtrip (v : UInt32) (canScroll : Bool) (hp : AcsHeap) :
    let hp0 := { hp with encodedInts := [] }
    let jh0 : Jvm.JvmHeap AcsExt := { objects := #[.instance acsClsScrollStateSerializer []] }
    ∃ endSt1 endSt2 endSt3,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_serialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .encoder), (2, .ext (.scrollState v canScroll))] jh0 hp0) =
        some (.unit, endSt1) ∧
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_deserialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .decoder)] endSt1.jvmHeap endSt1.heap) =
        some (.heapRef 1, endSt2) ∧
      endSt2.jvmHeap.get? 1 = some (.instance acsClsScrollState [("value", .i32 v)]) ∧
      endSt2.heap.encodedInts = [] ∧
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_serialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .encoder), (2, .heapRef 1)] endSt2.jvmHeap endSt2.heap) =
        some (.unit, endSt3) ∧
      endSt3.heap.encodedInts = [v] := by
  dsimp only
  have h1 : ∃ endSt1,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_serialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .encoder), (2, .ext (.scrollState v canScroll))]
          { objects := #[.instance acsClsScrollStateSerializer []] } { hp with encodedInts := [] }) =
        some (.unit, endSt1) ∧
      endSt1.jvmHeap = { objects := #[.instance acsClsScrollStateSerializer []] } ∧
      endSt1.heap = { hp with encodedInts := [v] } := by
    (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
    exact ⟨rfl, rfl⟩
  have h2 : ∃ endSt2,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_deserialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .decoder)]
          { objects := #[.instance acsClsScrollStateSerializer []] } { hp with encodedInts := [v] }) =
        some (.heapRef 1, endSt2) ∧
      endSt2.jvmHeap =
        { objects := #[.instance acsClsScrollStateSerializer [], .instance acsClsScrollState [("value", .i32 v)]] } ∧
      endSt2.heap = { hp with encodedInts := [] } := by
    (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
    exact ⟨rfl, rfl⟩
  have h3 : ∃ endSt3,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_contentScrollStateMap_1_serialize_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .encoder), (2, .heapRef 1)]
          { objects := #[.instance acsClsScrollStateSerializer [], .instance acsClsScrollState [("value", .i32 v)]] }
          { hp with encodedInts := [] }) =
        some (.unit, endSt3) ∧
      endSt3.heap.encodedInts = [v] := by
    (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
    rfl
  obtain ⟨endSt1, h1run, h1jh, h1hp⟩ := h1
  obtain ⟨endSt2, h2run, h2jh, h2hp⟩ := h2
  obtain ⟨endSt3, h3run, h3enc⟩ := h3
  refine ⟨endSt1, endSt2, endSt3, h1run, ?_, ?_, ?_, ?_, h3enc⟩
  · rw [h1jh, h1hp]; exact h2run
  · rw [h2jh]; rfl
  · rw [h2hp]
  · rw [h2jh, h2hp]; exact h3run

/-! ### Group 6: `CellUniverseActionCardNavigationEventInfo` (8 progs) -/

theorem acsNavEventInfo_init_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AcsVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15 CellUniverseActionCardNavigationEventInfo_init_prog
        (initAcsSt [(0, .heapRef 0), (1, keyVal)] { objects := #[.instance acsClsCardNavEventInfo []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance acsClsCardNavEventInfo [("sceneKey", keyVal)]) := by
  dsimp only
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsNavEventInfo_getSceneKey_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AcsVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10 CellUniverseActionCardNavigationEventInfo_getSceneKey_prog
        (initAcsSt [(0, .heapRef 0)]
          { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", keyVal)]] }) =
        some (keyVal, endSt) := by
  dsimp only
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsNavEventInfo_component1_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AcsVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes acsHooks 10 CellUniverseActionCardNavigationEventInfo_component1_prog
        (initAcsSt [(0, .heapRef 0)]
          { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", keyVal)]] }) =
        some (keyVal, endSt) := by
  dsimp only
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsNavEventInfo_copy_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let k1 : AcsVal := .ext (.sceneKeyPair id1 l1 h1)
    let k2 : AcsVal := .ext (.sceneKeyPair id2 l2 h2)
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15 CellUniverseActionCardNavigationEventInfo_copy_prog
        (initAcsSt [(0, .heapRef 0), (1, k2)]
          { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", k1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance acsClsCardNavEventInfo [("sceneKey", k2)]) := by
  dsimp only
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsNavEventInfo_copy_default_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let k1 : AcsVal := .ext (.sceneKeyPair id1 l1 h1)
    let k2 : AcsVal := .ext (.sceneKeyPair id2 l2 h2)
    let jh0 : Jvm.JvmHeap AcsExt := { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", k1)]] }
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20 CellUniverseActionCardNavigationEventInfo_copy_default_prog
        (initAcsSt [(0, .heapRef 0), (1, .null), (2, .i32 1), (3, .null)] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance acsClsCardNavEventInfo [("sceneKey", k1)])) ∧
    (∃ endSt,
      Jvm.runJvmRes acsHooks 20 CellUniverseActionCardNavigationEventInfo_copy_default_prog
        (initAcsSt [(0, .heapRef 0), (1, k2), (2, .i32 0), (3, .null)] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance acsClsCardNavEventInfo [("sceneKey", k2)])) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
    rfl
  · (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
    rfl

theorem acsNavEventInfo_toString_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AcsVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15 CellUniverseActionCardNavigationEventInfo_toString_prog
        (initAcsSt [(0, .heapRef 0)]
          { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", keyVal)]] }) =
        some (.str ("CellUniverseActionCardNavigationEventInfo(sceneKey=" ++ label ++ ")"), endSt) := by
  dsimp only
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsNavEventInfo_hashCode_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AcsVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15 CellUniverseActionCardNavigationEventInfo_hashCode_prog
        (initAcsSt [(0, .heapRef 0)]
          { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", keyVal)]] }) =
        some (.i32 h, endSt) := by
  dsimp only
  (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem acsNavEventInfo_equals_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let e1 := AcsExt.sceneKeyPair id1 l1 h1
    let e2 := AcsExt.sceneKeyPair id2 l2 h2
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", .ext e1)],
                     .instance acsClsCardNavEventInfo [("sceneKey", .ext e2)],
                     .instance acsClsScrollStateSerializer []] }
    (∃ endSt, Jvm.runJvmRes acsHooks 30 CellUniverseActionCardNavigationEventInfo_equals_prog
        (initAcsSt [(0, .heapRef 0), (1, .heapRef 0)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes acsHooks 30 CellUniverseActionCardNavigationEventInfo_equals_prog
        (initAcsSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes acsHooks 30 CellUniverseActionCardNavigationEventInfo_equals_prog
        (initAcsSt [(0, .heapRef 0), (1, .heapRef 2)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes acsHooks 30 CellUniverseActionCardNavigationEventInfo_equals_prog
        (initAcsSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) =
        some (.i32 (if e1 == e2 then 1 else 0), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)
  · (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)
  · (jvm_to_fast; dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)
  · have hm1 := acsExt_equalsModeled
      { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", .ext (.sceneKeyPair id1 l1 h1))],
                     .instance acsClsCardNavEventInfo [("sceneKey", .ext (.sceneKeyPair id2 l2 h2))],
                     .instance acsClsScrollStateSerializer []] }
      (.sceneKeyPair id1 l1 h1)
    have hm2 := acsExt_equalsModeled
      { objects := #[.instance acsClsCardNavEventInfo [("sceneKey", .ext (.sceneKeyPair id1 l1 h1))],
                     .instance acsClsCardNavEventInfo [("sceneKey", .ext (.sceneKeyPair id2 l2 h2))],
                     .instance acsClsScrollStateSerializer []] }
      (.sceneKeyPair id2 l2 h2)
    by_cases heq : AcsExt.sceneKeyPair id1 l1 h1 = AcsExt.sceneKeyPair id2 l2 h2
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 13
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr acsHooks rfl (by simp)
        (Jvm.stepInstr_areEqual acsHooks
          (acsExt_equalsModeled _ _) (acsExt_equalsModeled _ _)) rfl]
      rw [acsExt_beqVal_eq, decide_eq_true rfl]
      jvm_auto_step
    · have hbeq : (AcsExt.sceneKeyPair id1 l1 h1 == AcsExt.sceneKeyPair id2 l2 h2) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 13
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr acsHooks rfl (by simp)
        (Jvm.stepInstr_areEqual acsHooks hm1 hm2) rfl]
      rw [acsExt_beqVal_eq, decide_eq_false heq]
      jvm_auto_step

/-! ### Group 7: `CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$sceneState$1$1` (3 progs) -/

theorem acsSceneStateBackRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_init_prog
        (initAcsSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[.instance acsClsSceneStateBackRef [], .instance acsClsCardStateImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance acsClsSceneStateBackRef
        [("arity", .i32 0),
         ("receiver", .heapRef 1),
         ("owner", .classRef acsClsCardState),
         ("name", .str "inlineOnBackPressed"),
         ("signature", .str "inlineOnBackPressed(Lkotlin/uuid/Uuid;)V"),
         ("flags", .i32 0)]) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsSceneStateBackRef_invoke_equiv
    (c : InteractiveCardsState) (hp : AcsHeap) (htab : hp.currentEntryId = c.inlineTab.entryId) :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsSceneStateBackRef [("receiver", .heapRef 1)],
          .instance acsClsCardStateImpl []] }
    match inlineOnBackPressed c with
    | some c' =>
      ∃ endSt,
        Jvm.runJvmRes acsHooks 15
          CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_invoke_prog
          (initAcsSt [(0, .heapRef 0)] jh0 hp) = some (.unit, endSt) ∧
        endSt.heap.currentEntryId = c'.inlineTab.entryId
    | none =>
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_invoke_prog
        (initAcsSt [(0, .heapRef 0)] jh0 hp) = none := by
  dsimp only
  cases c with
  | mk infoExp actExp topCard tab =>
    dsimp only [inlineOnBackPressed] at htab ⊢
    cases tab with
    | speed =>
      dsimp only [InlineTab.entryId] at htab ⊢
      cases hp; dsimp only at htab; subst htab
      rfl
    | edit =>
      dsimp only [InlineTab.entryId] at htab ⊢
      cases hp; dsimp only at htab; subst htab
      (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
      rfl
    | settings =>
      dsimp only [InlineTab.entryId] at htab ⊢
      cases hp; dsimp only at htab; subst htab
      (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
      rfl

theorem acsSceneStateBackRef_invoke_bridge_equiv
    (c : InteractiveCardsState) (hp : AcsHeap) (htab : hp.currentEntryId = c.inlineTab.entryId) :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsSceneStateBackRef [("receiver", .heapRef 1)],
          .instance acsClsCardStateImpl []] }
    match inlineOnBackPressed c with
    | some c' =>
      ∃ endSt,
        Jvm.runJvmRes acsHooks 15
          CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_invoke_1_prog
          (initAcsSt [(0, .heapRef 0)] jh0 hp) = some (.unit, endSt) ∧
        endSt.heap.currentEntryId = c'.inlineTab.entryId
    | none =>
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_invoke_1_prog
        (initAcsSt [(0, .heapRef 0)] jh0 hp) = none := by
  dsimp only
  cases c with
  | mk infoExp actExp topCard tab =>
    dsimp only [inlineOnBackPressed] at htab ⊢
    cases tab with
    | speed =>
      dsimp only [InlineTab.entryId] at htab ⊢
      cases hp; dsimp only at htab; subst htab
      rfl
    | edit =>
      dsimp only [InlineTab.entryId] at htab ⊢
      cases hp; dsimp only at htab; subst htab
      (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
      rfl
    | settings =>
      dsimp only [InlineTab.entryId] at htab ⊢
      cases hp; dsimp only at htab; subst htab
      (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
      rfl

theorem acsSceneStateBackRef_invoke_from_nonSpeed_equiv
    (c : InteractiveCardsState) (hp : AcsHeap)
    (htab : hp.currentEntryId = c.inlineTab.entryId)
    (hne : c.inlineTab ≠ .speed) :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsSceneStateBackRef [("receiver", .heapRef 1)],
          .instance acsClsCardStateImpl []] }
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_invoke_prog
        (initAcsSt [(0, .heapRef 0)] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap.currentEntryId = InlineTab.speed.entryId := by
  have h := acsSceneStateBackRef_invoke_equiv c hp htab
  cases c with
  | mk infoExp actExp topCard tab =>
    cases tab with
    | speed => exact False.elim (hne rfl)
    | edit => simpa [inlineOnBackPressed] using h
    | settings => simpa [inlineOnBackPressed] using h

theorem acsSceneStateBackRef_invoke_bridge_from_nonSpeed_equiv
    (c : InteractiveCardsState) (hp : AcsHeap)
    (htab : hp.currentEntryId = c.inlineTab.entryId)
    (hne : c.inlineTab ≠ .speed) :
    let jh0 : Jvm.JvmHeap AcsExt :=
      { objects := #[
          .instance acsClsSceneStateBackRef [("receiver", .heapRef 1)],
          .instance acsClsCardStateImpl []] }
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_sceneState_1_1_invoke_1_prog
        (initAcsSt [(0, .heapRef 0)] jh0 hp) = some (.unit, endSt) ∧
      endSt.heap.currentEntryId = InlineTab.speed.entryId := by
  have h := acsSceneStateBackRef_invoke_bridge_equiv c hp htab
  cases c with
  | mk infoExp actExp topCard tab =>
    cases tab with
    | speed => exact False.elim (hne rfl)
    | edit => simpa [inlineOnBackPressed] using h
    | settings => simpa [inlineOnBackPressed] using h

/-! ### Group 8: `CellUniverseActionCardKt$CellUniverseActionCard$4$1$1$navEntries$1$1$1$1` (3 progs) -/

theorem acsNavEntriesSelectRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_navEntries_1_1_1_1_init_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext .editingState)]
          { objects := #[.instance acsClsNavEntriesSelectRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance acsClsNavEntriesSelectRef
        [("arity", .i32 1),
         ("receiver", .ext .editingState),
         ("owner", .classRef acsClsEditingState),
         ("name", .str "setSelectionToCellState"),
         ("signature", .str "setSelectionToCellState(Lcom/alexvanyo/composelife/model/CellState;)V"),
         ("flags", .i32 0)]) := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsNavEntriesSelectRef_invoke_equiv
    (cells : List ComposeLife.Algorithm.Model.Coord) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_navEntries_1_1_1_1_invoke_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.cellState cells))]
          { objects := #[.instance acsClsNavEntriesSelectRef [("receiver", .ext .editingState)]] }
          hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingSetSelectionToCellState hp.editing cells hp.pasteOffset := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

theorem acsNavEntriesSelectRef_invoke_bridge_equiv
    (cells : List ComposeLife.Algorithm.Model.Coord) (hp : AcsHeap) :
    ∃ endSt,
      Jvm.runJvmRes acsHooks 15
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_1_navEntries_1_1_1_1_invoke_1_prog
        (initAcsSt [(0, .heapRef 0), (1, .ext (.cellState cells))]
          { objects := #[.instance acsClsNavEntriesSelectRef [("receiver", .ext .editingState)]] }
          hp) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingSetSelectionToCellState hp.editing cells hp.pasteOffset := by
  (jvm_to_fast; · (dsimp only [initAcsSt, Jvm.initJvmState, List.foldl]; jvm_auto_step))
  rfl

end UiApp.KotlinJvmVerification
