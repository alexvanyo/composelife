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

/-! ### Domain Model & Hooks for Surrogate Companions, `CellUniverseActionCardStateKt`,
    `ComposableSingletons$InlineEditPaneKt`, `CellUniverseInfoItemContent`, and
    `CellUniverseInfoItemState` -/

/-- Canonical inline action card tabs. -/
inductive AhiiInlineTab where
  | speed
  | edit
  | settings
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `Uuid` entry identifier for each inline action card tab. -/
def AhiiInlineTab.entryId : AhiiInlineTab → Nat
  | .speed => 0
  | .edit => 1
  | .settings => 2

/-- Material icons emitted by `ComposableSingletons$InlineEditPaneKt` lambdas. -/
inductive AhiiEditIcon where
  | panTool
  | draw
  | backspace
  | selectAll
  | cancel
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for `AppHelpersAndInfoItem`. -/
inductive AhiiExt where
  | kclass (cls : String)
  | serializer (tag : String)
  | surrogateObj (tag : String)
  | uuid (id : Nat)
  | inlineNav (tab : AhiiInlineTab)
  | inlineNavOther (tag : Nat)
  | backstackMap (entries : List Nat)
  | backstackEntryList (entries : List Nat)
  | uuidSet (ids : List Nat)
  | uuidIter (iterId : Nat)
  | mutableState (slotId : Nat)
  | scrollStateMap (mapId : Nat)
  | scrollState (initial : UInt32)
  | savedStateConfig
  | serializersModule
  | emptyCoroCtx
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | coroutineSuspended
  | temporalState (id : Nat)
  | editingState (id : Nat)
  | targetState (id : Nat)
  | composer
  | composerEmpty
  | disposableEffectScope
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | fn3 (tag : String)
  | composableLambda (key : UInt32) (tracked : Bool) (tag : String)
  | iconsInstance
  | iconsFilled
  | iconsAutoMirroredFilled
  | imageVector (icon : AhiiEditIcon)
  | unitObj
  | sentinel (id : Nat)
  | otherObj (tag : Nat)
  deriving Repr, Inhabited

/-- Domain heap for `AppHelpersAndInfoItem`. -/
structure AhiiHeap where
  stateSlots : List (Nat × Jvm.JvmVal AhiiExt) := []
  nextSlotId : Nat := 10
  currentEntryId : Nat := 0
  scrollMapEntries : List (Nat × UInt32) := []
  stepSuspends : Bool := false
  stepCount : Nat := 0
  disposableEffectKeys : Option (List Nat) := none
  emittedIcons : List AhiiEditIcon := []
  skipCount : Nat := 0
  composerSkip : Bool := false
  composerChanged : Bool := false
  updatedRememberedCount : Nat := 0
  lastExpectedActorMatch : Option Bool := none
  iterSlots : List (Nat × List Nat) := []
  nextIterId : Nat := 0
  deriving Inhabited

abbrev AhiiVal := Jvm.JvmVal AhiiExt
abbrev AhiiState := Jvm.JvmState AhiiExt AhiiHeap

def ahiiInit (locals : List (Nat × AhiiVal))
    (jh : Jvm.JvmHeap AhiiExt := {})
    (hp : AhiiHeap := {}) : AhiiState :=
  Jvm.initJvmState locals .null hp jh

/-- Look up a `MutableState` slot by id. -/
def ahiiGetSlot (slots : List (Nat × AhiiVal)) (id : Nat) : Option AhiiVal :=
  (slots.find? (fun p => p.1 == id)).map Prod.snd

/-- Update or insert a `MutableState` slot by id. -/
def ahiiSetSlot (slots : List (Nat × AhiiVal)) (id : Nat) (v : AhiiVal) : List (Nat × AhiiVal) :=
  (id, v) :: slots.filter (fun p => p.1 != id)

/-- Remove an entry from a `SnapshotStateMap` entry list by `Uuid` id. -/
def ahiiRemoveScrollKey (entries : List (Nat × UInt32)) (id : Nat) : List (Nat × UInt32) :=
  entries.filter (fun p => p.1 != id)

/-- Insert or replace an entry in a `SnapshotStateMap` entry list. -/
def ahiiPutScrollKey (entries : List (Nat × UInt32)) (id : Nat) (initVal : UInt32) :
    List (Nat × UInt32) :=
  entries.filter (fun p => p.1 != id) ++ [(id, initVal)]

/-! ### Internal JVM class names -/

private def ahiiClsComposeLifeSurrComp : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate$Companion"
private def ahiiClsInlineSurrComp : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate$Companion"
private def ahiiClsCardState : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState"
private def ahiiClsCardStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1"
private def ahiiClsInlineNavStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1"
private def ahiiClsScrollStateSer : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1"
private def ahiiClsOnStep1 : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1$onStep$1"
private def ahiiClsOnDispose1 : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$lambda$7$0$$inlined$onDispose$1"
private def ahiiClsInlineEditSingletons : String :=
  "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt"
private def ahiiClsInfoItemContent : String :=
  "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent"
private def ahiiClsInfoItemState : String :=
  "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState"
private def ahiiClsInfoItemStateComp : String :=
  "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState$Companion"

/-! ### Classpath-aligned JVM Hooks -/

private def ahiiIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/KSerializer"
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer"
  | "androidx/savedstate/compose/serialization/serializers/SnapshotStateMapSerializer",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1",
      "com/alexvanyo/composelife/navigation/NavigationState"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1",
      "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$lambda$7$0$$inlined$onDispose$1",
      "androidx/compose/runtime/DisposableEffectResult"
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1$onStep$1",
      "kotlin/coroutines/Continuation" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ahiiExtInstanceOf (cls : String) (e : AhiiExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .kclass _ => cls == "kotlin/reflect/KClass"
  | .serializer _ => cls == "kotlinx/serialization/KSerializer"
  | .surrogateObj _ => true
  | .uuid _ => cls == "kotlin/uuid/Uuid"
  | .inlineNav _ => cls == "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation"
  | .inlineNavOther _ => cls == "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation"
  | .backstackMap _ => cls == "java/util/Map"
  | .backstackEntryList _ => cls == "java/util/List" || cls == "java/lang/Iterable"
  | .uuidSet _ => cls == "java/util/Set" || cls == "java/lang/Iterable"
  | .uuidIter _ => cls == "java/util/Iterator"
  | .mutableState _ =>
      cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .scrollStateMap _ =>
      cls == "androidx/compose/runtime/snapshots/SnapshotStateMap" || cls == "java/util/Map"
  | .scrollState _ => cls == "androidx/compose/foundation/ScrollState"
  | .savedStateConfig => cls == "androidx/savedstate/serialization/SavedStateConfiguration"
  | .serializersModule => cls == "kotlinx/serialization/modules/SerializersModule"
  | .emptyCoroCtx =>
      cls == "kotlin/coroutines/EmptyCoroutineContext" || cls == "kotlin/coroutines/CoroutineContext"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ => cls == "kotlin/coroutines/Continuation"
  | .coroutineSuspended => false
  | .temporalState _ => cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState"
  | .editingState _ => cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState"
  | .targetState _ => cls == "com/alexvanyo/composelife/ui/util/TargetState"
  | .composer => cls == "androidx/compose/runtime/Composer"
  | .composerEmpty => false
  | .disposableEffectScope => cls == "androidx/compose/runtime/DisposableEffectScope"
  | .fn0 _ => cls == "kotlin/jvm/functions/Function0"
  | .fn1 _ => cls == "kotlin/jvm/functions/Function1"
  | .fn2 _ => cls == "kotlin/jvm/functions/Function2"
  | .fn3 _ => cls == "kotlin/jvm/functions/Function3"
  | .composableLambda _ _ _ =>
      cls == "androidx/compose/runtime/internal/ComposableLambda" ||
      cls == "kotlin/jvm/functions/Function2"
  | .iconsInstance => cls == "androidx/compose/material/icons/Icons"
  | .iconsFilled => cls == "androidx/compose/material/icons/Icons$Filled"
  | .iconsAutoMirroredFilled => cls == "androidx/compose/material/icons/Icons$AutoMirrored$Filled"
  | .imageVector _ => cls == "androidx/compose/ui/graphics/vector/ImageVector"
  | .unitObj => cls == "kotlin/Unit"
  | .sentinel _ => false
  | .otherObj _ => false

private def ahiiExtCheckCast (cls : String) (e : AhiiExt) : Option AhiiVal :=
  if ahiiExtInstanceOf cls e then some (.ext e) else none

private def ahiiBeqExt : AhiiExt → AhiiExt → Bool
  | .inlineNav a, .inlineNav b => a == b
  | .inlineNavOther a, .inlineNavOther b => a == b
  | .uuid a, .uuid b => a == b
  | .composerEmpty, .composerEmpty => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .unitObj, .unitObj => true
  | .otherObj a, .otherObj b => a == b
  | _, _ => false

private def ahiiBeqRefExt : AhiiExt → AhiiExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | _, _ => none

private def ahiiExtractBackstackEntryIds (jh : Jvm.JvmHeap AhiiExt) :
    List AhiiVal → Option (List Nat)
  | [] => some []
  | v :: rest =>
    match jh.readField? v "id", ahiiExtractBackstackEntryIds jh rest with
    | some (.ext (.uuid u)), some tail => some (u :: tail)
    | _, _ => none

private def ahiiResolveStatic (st : AhiiState) (cls field _desc : String) : Option AhiiVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
  | "androidx/compose/runtime/Composer", "Companion" => some (.ext (.sentinel 1))
  | "androidx/compose/material/icons/Icons", "INSTANCE" => some (.ext .iconsInstance)
  | "androidx/compose/material/icons/Icons$AutoMirrored$Filled", "INSTANCE" =>
    some (.ext .iconsAutoMirroredFilled)
  | "androidx/savedstate/serialization/SavedStateConfiguration", "DEFAULT" =>
    some (.ext .savedStateConfig)
  | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext .emptyCoroCtx)
  | "kotlin/uuid/Uuid", "Companion" => some (.ext (.sentinel 2))
  | "kotlinx/serialization/internal/UuidSerializer", "INSTANCE" =>
    some (.ext (.serializer "Uuid"))
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate", "INSTANCE" =>
    some (.ext (.surrogateObj "CellUniverse"))
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$$serializer",
      "INSTANCE" =>
    some (.ext (.serializer "DeserializationInfo$Surrogate"))
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$$serializer",
      "INSTANCE" =>
    some (.ext (.serializer "FullscreenSettingsDetail$Surrogate"))
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$$serializer",
      "INSTANCE" =>
    some (.ext (.serializer "FullscreenSettingsList$Surrogate"))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed", "INSTANCE" =>
    some (.ext (.inlineNav .speed))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit", "INSTANCE" =>
    some (.ext (.inlineNav .edit))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings", "INSTANCE" =>
    some (.ext (.inlineNav .settings))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate",
      "INSTANCE" =>
    some (.ext (.surrogateObj "Edit"))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate",
      "INSTANCE" =>
    some (.ext (.surrogateObj "Settings"))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate",
      "INSTANCE" =>
    some (.ext (.surrogateObj "Speed"))
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate", "Companion" =>
    some (.ext (.sentinel 3))
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineBackstackMap$1",
      "INSTANCE" =>
    some (.ext (.fn1 "inlineBackstackMap$1"))
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt", "lambda$-1805247254"
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt", "lambda$2146446317"
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt", "lambda$914332403"
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt", "lambda$548815909"
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt", "lambda$853891041" =>
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none => some .null
  | _, _ => st.jvmHeap.getStatic? cls field

private def ahiiStepNewClass (st : AhiiState) (cls : String) : Option AhiiState ⊕ Option AhiiVal :=
  let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

private def ahiiStepInvokeDynamic (st : AhiiState) (_bootstrap _name desc : String) :
    Option AhiiState ⊕ Option AhiiVal :=
  match st.stack with
  | .i32 0 :: .i32 2489720042 :: _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn2 "lambda$-1805247254"))
  | .i32 0 :: .i32 2146446317 :: _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn2 "lambda$2146446317"))
  | .i32 0 :: .i32 914332403 :: _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn2 "lambda$914332403"))
  | .i32 0 :: .i32 548815909 :: _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn2 "lambda$548815909"))
  | .i32 0 :: .i32 853891041 :: _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn2 "lambda$853891041"))
  | .ext (.uuidSet _) :: .ext (.scrollStateMap _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.fn1 "lambda$7$0"))
  | .heapRef _ :: [] =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.fn1 "lambda$4$0"))
  | _ =>
    if desc == "()Lkotlin/jvm/functions/Function2;" then
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn2 "lambda$4$0$0"))
    else if desc == "()Lkotlin/jvm/functions/Function0;" then
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn0 "initFn"))
    else .inr none

private def ahiiStepInvokeSpecial (st : AhiiState) (cls _method desc : String) :
    Option AhiiState ⊕ Option AhiiVal :=
  match cls, st.stack with
  | "java/lang/Object", .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "java/lang/IllegalStateException", msg :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls [("message", msg)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "kotlin/NoWhenBranchMatchedException", .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate$Companion",
      .heapRef _ :: rest
  | "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate$Companion",
      .heapRef _ :: rest
  | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$InlineEditPaneKt",
      .heapRef _ :: rest
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$contentScrollStateMap$1",
      .heapRef _ :: rest
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$lambda$7$0$$inlined$onDispose$1",
      .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState$Companion",
      _marker :: .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "kotlinx/serialization/internal/ObjectSerializer",
      anns :: obj :: name :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("serialName", name), ("objectInstance", obj), ("annotations", anns)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "kotlinx/serialization/SealedClassSerializer",
      anns :: subSers :: subClss :: baseCls :: name :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("serialName", name), ("baseClass", baseCls), ("subclasses", subClss),
       ("subclassSerializers", subSers), ("annotations", anns)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/navigation/BackstackEntry",
      id :: prev :: val :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("value", val), ("previous", prev), ("id", id)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "androidx/compose/foundation/ScrollState", initial :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls [("initial", initial)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "androidx/savedstate/compose/serialization/serializers/SnapshotStateMapSerializer",
      vSer :: kSer :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls [("keySerializer", kSer), ("valueSerializer", vSer)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$inlineNavigationState$1$1",
      curIdState :: mapVal :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("$inlineBackstackMap", mapVal), ("$currentEntryId$delegate", curIdState)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1",
      onBack :: scrollMap :: enableBack :: inlineNav :: coroScope ::
      _setFull :: _isFull :: _showFull :: _setImm :: _isImm :: _showImm ::
      _setVp :: _isVp :: _setExp :: _isExp :: temporal :: curScroll :: expTarget :: editing ::
      .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("$editingState", editing), ("$expandedTargetState", expTarget),
       ("currentScrollState", curScroll), ("$temporalGameOfLifeState", temporal),
       ("coroutineScope", coroScope), ("$inlineNavigationState", inlineNav),
       ("$enableBackHandler", enableBack), ("$contentScrollStateMap", scrollMap),
       ("$onBackPressed", onBack)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "kotlin/coroutines/jvm/internal/SuspendLambda", _cont :: _arity :: .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt$rememberCellUniverseActionCardState$3$1$actionControlRowState$1$onStep$1",
      cont :: temporal :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("$temporalGameOfLifeState", temporal), ("completion", cont), ("label", .i32 0)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "kotlin/jvm/internal/MutablePropertyReference0Impl",
      flags :: sig :: name :: owner :: recv :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.setFast addr (.instance cls
      [("receiver", recv), ("owner", owner), ("name", name), ("signature", sig), ("flags", flags)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState", stk =>
    if desc == "(Z)V" then
      match stk with
      | checkedVal :: .heapRef addr :: rest =>
        match checkedVal.asI32? with
        | some b =>
          let slotId := st.heap.nextSlotId
          let hp' := { st.heap with
            stateSlots := ahiiSetSlot st.heap.stateSlots slotId (.boxedBool (b != 0))
            nextSlotId := slotId + 1 }
          let jh' := st.jvmHeap.setFast addr (.instance cls
            [("isChecked$delegate", .ext (.mutableState slotId))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | none => .inr none
      | _ => .inr none
    else
      match stk with
      | _marker :: maskVal :: checkedVal :: .heapRef addr :: rest =>
        match checkedVal.asI32?, maskVal.asI32? with
        | some b, some mask =>
          let effBool := if (mask &&& 1) != 0 then true else (b != 0)
          let slotId := st.heap.nextSlotId
          let hp' := { st.heap with
            stateSlots := ahiiSetSlot st.heap.stateSlots slotId (.boxedBool effBool)
            nextSlotId := slotId + 1 }
          let jh' := st.jvmHeap.setFast addr (.instance cls
            [("isChecked$delegate", .ext (.mutableState slotId))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | _, _ => .inr none
      | _ => .inr none
  | _, _ => .inr none

private def ahiiStepInvokeStatic (st : AhiiState) (_cls method _desc : String) :
    Option AhiiState ⊕ Option AhiiVal :=
  match Jvm.composeStdStaticStep st method <|>
        Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
  | some r => r
  | none =>
    match method, st.stack with
    | "getOrCreateKotlinClass", .classRef c :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass c) :: rest })
    | "valueOf", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (x != 0) :: rest })
      | none => .inr none
    | "toSet", .ext (.uuidSet ids) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuidSet ids) :: rest })
    | "getValue", .ext (.uuid u) :: .ext (.scrollStateMap _) :: rest =>
      match st.heap.scrollMapEntries.find? (fun p => p.1 == u) with
      | some (_, initVal) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollState initVal) :: rest })
      | none => .inr none
    | "serializer", _comp :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "Uuid") :: rest })
    | "BackstackMapSerializer", _valSer :: _fn :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "BackstackMap") :: rest })
    | "rememberBackstackMap", _changed :: _comp :: _ser :: listRef :: rest =>
      match st.jvmHeap.readField? listRef "arr" with
      | some (.heapRef arrAddr) =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          match ahiiExtractBackstackEntryIds st.jvmHeap elems.toList with
          | some ids =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.backstackMap ids) :: rest })
          | none => .inr none
        | _ => .inr none
      | _ => .inr none
    | "mutableStateOf$default", _default :: _mask :: _policy :: initVal :: rest =>
      let slotId := st.heap.nextSlotId
      let hp' := { st.heap with
        stateSlots := ahiiSetSlot st.heap.stateSlots slotId initVal
        nextSlotId := slotId + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState slotId) :: rest, heap := hp' })
    | "mutableStateMapOf", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollStateMap 0) :: rest })
    | "rememberSerializableNullable", _def :: _chg :: _comp :: _initFn :: _cfg :: _ser :: _inputs :: rest =>
      let slotId := st.heap.nextSlotId
      let hp' := { st.heap with
        stateSlots := ahiiSetSlot st.heap.stateSlots slotId (.ext (.uuid AhiiInlineTab.speed.entryId))
        nextSlotId := slotId + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState slotId) :: rest, heap := hp' })
    | "rememberSerializable", _def :: _chg :: _comp :: _initFn :: _cfg :: _ser :: _inputs :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollStateMap 0) :: rest })
    | "DisposableEffect", _chg :: _comp :: _effect :: .ext (.uuidSet ids) :: rest =>
      let hp' := { st.heap with disposableEffectKeys := some ids }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "createCompositionCoroutineScope", _comp :: _ctx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope 0) :: rest })
    | "withExpectedActor", _fn :: actorVal :: _navState :: rest =>
      let matched : Bool := match actorVal with
        | .null => true
        | .ext (.uuid aid) => aid == st.heap.currentEntryId
        | _ => false
      let hp' := { st.heap with lastExpectedActorMatch := some matched }
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if matched then 1 else 0) :: rest, heap := hp' })
    | "rememberCellUniverseActionCardState$lambda$1", .ext (.mutableState slotId) :: rest =>
      match ahiiGetSlot st.heap.stateSlots slotId with
      | some (.ext (.uuid u)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid u) :: rest })
      | _ => .inr none
    | "rememberCellUniverseActionCardState$lambda$2", val :: .ext (.mutableState slotId) :: rest =>
      let hp' := { st.heap with stateSlots := ahiiSetSlot st.heap.stateSlots slotId val }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "composableLambdaInstance", .ext (.fn2 tag) :: trackedVal :: keyVal :: rest =>
      match keyVal.asI32?, trackedVal.asI32? with
      | some k, some tr =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.composableLambda k (tr != 0) tag) :: rest })
      | _, _ => .inr none
    | "getPanTool", .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector .panTool) :: rest })
    | "getDraw", .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector .draw) :: rest })
    | "getBackspace", .ext .iconsAutoMirroredFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector .backspace) :: rest })
    | "getSelectAll", .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector .selectAll) :: rest })
    | "getCancel", .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector .cancel) :: rest })
    | "Icon-ww6aTOc", _def :: _chg :: _comp :: _tint :: _mod :: _desc :: .ext (.imageVector icon) :: rest =>
      let hp' := { st.heap with emittedIcons := st.heap.emittedIcons ++ [icon] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _ => .inr none

private def ahiiStepInvokeVirtual (st : AhiiState) (_cls method _desc : String) :
    Option AhiiState ⊕ Option AhiiVal :=
  match method, st.stack with
  | "getEmpty", _comp :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "booleanValue", .boxedBool b :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
  | "toString", .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
  | "getSerializersModule", .ext .savedStateConfig :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .serializersModule :: rest })
  | "getDefault", .ext .iconsInstance :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .iconsFilled :: rest })
  | "getEntryId", .ext (.inlineNav tab) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid tab.entryId) :: rest })
  | "serializer", _comp :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "InlineActionCardNavigationSurrogate") :: rest })
  | "getValue", entryRef :: rest =>
    match st.jvmHeap.readField? entryRef "value" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "getEntryMap", navRef :: rest =>
    match st.jvmHeap.readField? navRef "$inlineBackstackMap" with
    | some m => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
    | none => .inr none
  | "getCurrentEntryId", navRef :: rest =>
    match st.jvmHeap.readField? navRef "$currentEntryId$delegate" with
    | some (.ext (.mutableState slotId)) =>
      match ahiiGetSlot st.heap.stateSlots slotId with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.currentEntryId) :: rest })
  | "setCurrentEntryId", .ext (.uuid u) :: _navRef :: rest =>
    let hp' := { st.heap with currentEntryId := u }
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
  | "keySet", .ext (.scrollStateMap _) :: rest =>
    let keys := st.heap.scrollMapEntries.map Prod.fst
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuidSet keys) :: rest })
  | "remove", .ext (.uuid u) :: .ext (.scrollStateMap _) :: rest =>
    let hp' := { st.heap with scrollMapEntries := ahiiRemoveScrollKey st.heap.scrollMapEntries u }
    .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp' })
  | "create", cont :: _val :: selfRef :: rest =>
    match st.jvmHeap.readField? selfRef "$temporalGameOfLifeState" with
    | some temporal =>
      let (addr, jh') := st.jvmHeap.allocFast (.instance ahiiClsOnStep1
        [("$temporalGameOfLifeState", temporal), ("completion", cont), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | none => .inr none
  | "invokeSuspend", _res :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.writeField addr "label" (.i32 1)
    let hp' := { st.heap with stepCount := st.heap.stepCount + 1 }
    let retVal := if st.heap.stepSuspends then .ext .coroutineSuspended else .ext .unitObj
    .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := jh', heap := hp' })
  | "invoke", _cont :: _scope :: _selfRef :: rest =>
    let hp' := { st.heap with stepCount := st.heap.stepCount + 1 }
    let retVal := if st.heap.stepSuspends then .ext .coroutineSuspended else .ext .unitObj
    .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := hp' })
  | "isChecked", stateRef :: rest =>
    match st.jvmHeap.readField? stateRef "isChecked$delegate" with
    | some (.ext (.mutableState slotId)) =>
      match ahiiGetSlot st.heap.stateSlots slotId with
      | some (.boxedBool b) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
      | _ => .inr none
    | _ => .inr none
  | "setChecked", checkedVal :: stateRef :: rest =>
    match checkedVal.asI32?, st.jvmHeap.readField? stateRef "isChecked$delegate" with
    | some b, some (.ext (.mutableState slotId)) =>
      let hp' := { st.heap with
        stateSlots := ahiiSetSlot st.heap.stateSlots slotId (.boxedBool (b != 0)) }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _ => .inr none
  | _, _ => .inr none

private def ahiiStepInvokeInterface (st : AhiiState) (_cls method _desc : String) :
    Option AhiiState ⊕ Option AhiiVal :=
  match method, st.stack with
  | "changed", _val :: _comp :: rest =>
    let r : UInt32 := if st.heap.composerChanged then 1 else 0
    .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
  | "changedInstance", _val :: _comp :: rest =>
    let r : UInt32 := if st.heap.composerChanged then 1 else 0
    .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
  | "rememberedValue", _comp :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "updateRememberedValue", _val :: _comp :: rest =>
    let hp' := { st.heap with updatedRememberedCount := st.heap.updatedRememberedCount + 1 }
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
  | "shouldExecute", _flags :: paramChanged :: _comp :: rest =>
    match paramChanged.asI32? with
    | some pcFlag =>
      let exec := (!st.heap.composerSkip) && (pcFlag != 0)
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
    | none => .inr none
  | "skipToGroupEnd", _comp :: rest =>
    let hp' := { st.heap with skipCount := st.heap.skipCount + 1 }
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
  | "getValue", .ext (.mutableState slotId) :: rest =>
    match ahiiGetSlot st.heap.stateSlots slotId with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "setValue", val :: .ext (.mutableState slotId) :: rest =>
    let hp' := { st.heap with stateSlots := ahiiSetSlot st.heap.stateSlots slotId val }
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
  | "step", _cont :: .ext (.temporalState _) :: rest =>
    let hp' := { st.heap with stepCount := st.heap.stepCount + 1 }
    let retVal := if st.heap.stepSuspends then .ext .coroutineSuspended else .ext .unitObj
    .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := hp' })
  | "keySet", .ext (.backstackMap ids) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuidSet ids) :: rest })
  | "containsKey", .ext (.uuid u) :: .ext (.scrollStateMap _) :: rest =>
    let found := st.heap.scrollMapEntries.any (fun p => p.1 == u)
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if found then 1 else 0) :: rest })
  | "put", scrollRef :: .ext (.uuid u) :: .ext (.scrollStateMap _) :: rest =>
    let initVal : UInt32 := match st.jvmHeap.readField? scrollRef "initial" with
      | some (.i32 v) => v
      | _ => 0
    let hp' := { st.heap with scrollMapEntries := ahiiPutScrollKey st.heap.scrollMapEntries u initVal }
    .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp' })
  | "contains", .ext (.uuid u) :: .ext (.uuidSet ids) :: rest =>
    let found := ids.any (fun x => x == u)
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if found then 1 else 0) :: rest })
  | "iterator", .ext (.uuidSet ids) :: rest =>
    let itId := st.heap.nextIterId
    let hp' := { st.heap with
      iterSlots := (itId, ids) :: st.heap.iterSlots.filter (fun p => p.1 != itId)
      nextIterId := itId + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuidIter itId) :: rest, heap := hp' })
  | "hasNext", .ext (.uuidIter itId) :: rest =>
    match (st.heap.iterSlots.find? (fun p => p.1 == itId)).map Prod.snd with
    | some [] =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | some (_ :: _) =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
    | none => .inr none
  | "next", .ext (.uuidIter itId) :: rest =>
    match (st.heap.iterSlots.find? (fun p => p.1 == itId)).map Prod.snd with
    | some (u :: us) =>
      let hp' := { st.heap with
        iterSlots := (itId, us) :: st.heap.iterSlots.filter (fun p => p.1 != itId) }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid u) :: rest, heap := hp' })
    | _ => .inr none
  | _, _ => .inr none

/-- JVM hooks for all 47 programs in `AppHelpersAndInfoItem`. -/
def ahiiHooks : Jvm.JvmHooks AhiiExt AhiiHeap where
  isSubtypeOf := ahiiIsSubtypeOf
  beqExt := ahiiBeqExt
  beqRefExt := ahiiBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf ahiiExtInstanceOf
  checkCast := Jvm.defaultCheckCast ahiiExtCheckCast
  resolveStatic := ahiiResolveStatic
  stepNewClass := ahiiStepNewClass
  stepInvokeDynamic := ahiiStepInvokeDynamic
  stepInvokeSpecial := ahiiStepInvokeSpecial
  stepInvokeStatic := ahiiStepInvokeStatic
  stepInvokeVirtual := ahiiStepInvokeVirtual
  stepInvokeInterface := ahiiStepInvokeInterface

local instance : Jvm.HasDefaultIsZero ahiiHooks := ⟨rfl⟩

/-! ### 1. `ComposeLifeNavigationSurrogate$Companion` (3 programs) -/

theorem ahii_composeLifeNavSurrogate_companion_init_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsComposeLifeSurrComp []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 ComposeLifeNavigationSurrogate_Companion_init_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ahii_composeLifeNavSurrogate_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 ComposeLifeNavigationSurrogate_Companion_clinit_prog
        (ahiiInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsComposeLifeSurrComp "$$INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance ahiiClsComposeLifeSurrComp []) := by
  jvm_prove

theorem ahii_composeLifeNavSurrogate_companion_serializer_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsComposeLifeSurrComp []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 80 ComposeLifeNavigationSurrogate_Companion_serializer_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.app.ComposeLifeNavigationSurrogate") ∧
      endSt.jvmHeap.readField? (.heapRef 1) "baseClass" =
        some (.ext (.kclass "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate")) ∧
      endSt.jvmHeap.get? 2 = some (.objArray "kotlin/reflect/KClass" #[
        .ext (.kclass "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate"),
        .ext (.kclass "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate"),
        .ext (.kclass "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate"),
        .ext (.kclass "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate")]) ∧
      endSt.jvmHeap.get? 3 = some (.objArray "kotlinx/serialization/KSerializer" #[
        .heapRef 4,
        .ext (.serializer "DeserializationInfo$Surrogate"),
        .ext (.serializer "FullscreenSettingsDetail$Surrogate"),
        .ext (.serializer "FullscreenSettingsList$Surrogate")]) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.CellUniverse.Surrogate") := by
  jvm_prove

/-! ### 2. `InlineActionCardNavigationSurrogate$Companion` (3 programs) -/

theorem ahii_inlineNavSurrogate_companion_init_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInlineSurrComp []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 InlineActionCardNavigationSurrogate_Companion_init_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ahii_inlineNavSurrogate_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 InlineActionCardNavigationSurrogate_Companion_clinit_prog
        (ahiiInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineSurrComp "$$INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance ahiiClsInlineSurrComp []) := by
  jvm_prove

theorem ahii_inlineNavSurrogate_companion_serializer_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInlineSurrComp []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 80 InlineActionCardNavigationSurrogate_Companion_serializer_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.app.action.InlineActionCardNavigationSurrogate") ∧
      endSt.jvmHeap.readField? (.heapRef 1) "baseClass" =
        some (.ext (.kclass "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate")) ∧
      endSt.jvmHeap.get? 2 = some (.objArray "kotlin/reflect/KClass" #[
        .ext (.kclass "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Edit$Surrogate"),
        .ext (.kclass "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Settings$Surrogate"),
        .ext (.kclass "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation$Speed$Surrogate")]) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.app.action.InlineActionCardNavigation.Edit.Surrogate") ∧
      endSt.jvmHeap.readField? (.heapRef 6) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.app.action.InlineActionCardNavigation.Settings.Surrogate") ∧
      endSt.jvmHeap.readField? (.heapRef 8) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.app.action.InlineActionCardNavigation.Speed.Surrogate") := by
  jvm_prove

/-! ### 3. `CellUniverseActionCardStateKt` (10 programs) -/

theorem ahii_rememberActionCardState_lambda_1_equiv (entryId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_1_prog
        (ahiiInit [(0, .ext (.mutableState 7))] {} { stateSlots := [(7, .ext (.uuid entryId))] }) =
      some (.ext (.uuid entryId), endSt) := by
  jvm_to_fast
  dsimp only [ahiiInit, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem ahii_rememberActionCardState_lambda_2_equiv (oldId newId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 25
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_2_prog
        (ahiiInit [(0, .ext (.mutableState 7)), (1, .ext (.uuid newId))] {}
          { stateSlots := [(7, .ext (.uuid oldId))] }) =
        some (.unit, endSt) ∧
      ahiiGetSlot endSt.heap.stateSlots 7 = some (.ext (.uuid newId)) := by
  jvm_prove

theorem ahii_access_rememberActionCardState_lambda_1_equiv (entryId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10
        CellUniverseActionCardStateKt_access_rememberCellUniverseActionCardState_lambda_1_prog
        (ahiiInit [(0, .ext (.mutableState 7))] {} { stateSlots := [(7, .ext (.uuid entryId))] }) =
      some (.ext (.uuid entryId), endSt) := by
  jvm_to_fast
  dsimp only [ahiiInit, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem ahii_access_rememberActionCardState_lambda_2_equiv (oldId newId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10
        CellUniverseActionCardStateKt_access_rememberCellUniverseActionCardState_lambda_2_prog
        (ahiiInit [(0, .ext (.mutableState 7)), (1, .ext (.uuid newId))] {}
          { stateSlots := [(7, .ext (.uuid oldId))] }) =
        some (.unit, endSt) ∧
      ahiiGetSlot endSt.heap.stateSlots 7 = some (.ext (.uuid newId)) := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_0_0_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_0_0_prog
        (ahiiInit []) = some (.ext (.mutableState 10), endSt) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.ext (.uuid AhiiInlineTab.speed.entryId)) := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_4_0_0_edit_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInlineNavStateImpl [],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntry"
            [("value", .ext (.inlineNav .edit))]] }
    let hp0 : AhiiHeap := { currentEntryId := AhiiInlineTab.edit.entryId }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 50
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_0_prog
        (ahiiInit [(0, .heapRef 0), (1, .heapRef 1)] jh0 hp0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.currentEntryId = AhiiInlineTab.speed.entryId := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_4_0_0_settings_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInlineNavStateImpl [],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntry"
            [("value", .ext (.inlineNav .settings))]] }
    let hp0 : AhiiHeap := { currentEntryId := AhiiInlineTab.settings.entryId }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 50
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_0_prog
        (ahiiInit [(0, .heapRef 0), (1, .heapRef 1)] jh0 hp0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.currentEntryId = AhiiInlineTab.speed.entryId := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_4_0_0_speed_throws :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInlineNavStateImpl [],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntry"
            [("value", .ext (.inlineNav .speed))]] }
    Jvm.runJvmRes ahiiHooks 50
      CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_0_prog
      (ahiiInit [(0, .heapRef 0), (1, .heapRef 1)] jh0) = none := by
  dsimp only [ahiiInit, Jvm.initJvmState, List.foldl]
  jvm_rfl

theorem ahii_rememberActionCardState_lambda_4_0_match_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInlineNavStateImpl []] }
    let hp0 : AhiiHeap := { currentEntryId := AhiiInlineTab.edit.entryId }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext (.uuid AhiiInlineTab.edit.entryId))] jh0 hp0) =
        some (.i32 1, endSt) ∧
      endSt.heap.lastExpectedActorMatch = some true := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_4_0_mismatch_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInlineNavStateImpl []] }
    let hp0 : AhiiHeap := { currentEntryId := AhiiInlineTab.edit.entryId }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_4_0_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext (.uuid AhiiInlineTab.settings.entryId))] jh0 hp0) =
        some (.i32 0, endSt) ∧
      endSt.heap.lastExpectedActorMatch = some false := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_5_0_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_5_0_prog
        (ahiiInit []) = some (.ext (.scrollStateMap 0), endSt) := by
  jvm_prove

theorem ahii_rememberActionCardState_lambda_7_0_equiv :
    let hp0 : AhiiHeap := { scrollMapEntries := [(0, 10), (1, 20), (99, 30)] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 120
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_7_0_prog
        (ahiiInit [
          (0, .ext (.scrollStateMap 0)),
          (1, .ext (.uuidSet [0, 1, 2])),
          (2, .ext .disposableEffectScope)] {} hp0) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.scrollMapEntries = [(0, 10), (1, 20)] ∧
      endSt.jvmHeap.get? 0 = some (.instance ahiiClsOnDispose1 []) := by
  jvm_prove

theorem ahii_rememberCellUniverseActionCardState_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 1200
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_prog
        (ahiiInit [
          (0, .i32 1),
          (1, .i32 0),
          (2, .ext (.fn1 "setIsViewportTracking")),
          (3, .i32 1),
          (4, .i32 0),
          (5, .ext (.fn1 "setIsImmersiveMode")),
          (6, .i32 1),
          (7, .i32 0),
          (8, .ext (.fn1 "setIsFullSpaceMode")),
          (9, .i32 1),
          (10, .ext (.fn1 "setIsExpanded")),
          (11, .ext (.targetState 1)),
          (12, .ext (.temporalState 1)),
          (13, .ext (.editingState 1)),
          (14, .ext .composer),
          (15, .i32 0),
          (16, .i32 0)]) =
        some (.heapRef 14, endSt) ∧
      endSt.heap.scrollMapEntries = [(0, 2147483647), (1, 2147483647), (2, 2147483647)] ∧
      endSt.heap.disposableEffectKeys = some [0, 1, 2] ∧
      endSt.heap.updatedRememberedCount = 7 ∧
      endSt.jvmHeap.readField? (.heapRef 14) "$editingState" = some (.ext (.editingState 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 14) "$expandedTargetState" = some (.ext (.targetState 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 14) "currentScrollState" = some (.ext (.scrollState 2147483647)) ∧
      endSt.jvmHeap.readField? (.heapRef 14) "$enableBackHandler" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 14) "$contentScrollStateMap" = some (.ext (.scrollStateMap 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 14) "$onBackPressed" = some (.ext (.fn1 "lambda$4$0")) := by
  jvm_prove

/-! ### 4. `...$actionControlRowState$1$onStep$1` (5 programs) -/

theorem ahii_onStep_1_init_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsOnStep1 [("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_init_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext (.temporalState 5)), (2, .ext (.continuation 1))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$temporalGameOfLifeState" = some (.ext (.temporalState 5)) := by
  jvm_prove

theorem ahii_onStep_1_invokeSuspend_start_complete_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsOnStep1
          [("$temporalGameOfLifeState", .ext (.temporalState 5)), ("label", .i32 0)]] }
    let hp0 : AhiiHeap := { stepSuspends := false, stepCount := 0 }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 40
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_invokeSuspend_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0 hp0) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.stepCount = 1 := by
  jvm_prove

theorem ahii_onStep_1_invokeSuspend_start_suspend_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsOnStep1
          [("$temporalGameOfLifeState", .ext (.temporalState 5)), ("label", .i32 0)]] }
    let hp0 : AhiiHeap := { stepSuspends := true, stepCount := 0 }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 40
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_invokeSuspend_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0 hp0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.stepCount = 1 := by
  jvm_prove

theorem ahii_onStep_1_invokeSuspend_resume_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsOnStep1
          [("$temporalGameOfLifeState", .ext (.temporalState 5)), ("label", .i32 1)]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 40
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_invokeSuspend_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.stepCount = 0 := by
  jvm_prove

theorem ahii_onStep_1_create_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsOnStep1
          [("$temporalGameOfLifeState", .ext (.temporalState 5)), ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_create_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext (.coroutineScope 2)), (2, .ext (.continuation 3))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$temporalGameOfLifeState" = some (.ext (.temporalState 5)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation 3)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

theorem ahii_onStep_1_invoke_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsOnStep1
          [("$temporalGameOfLifeState", .ext (.temporalState 5)), ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_invoke_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext (.coroutineScope 2)), (2, .ext (.continuation 3))] jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.stepCount = 1 := by
  jvm_prove

theorem ahii_onStep_1_invoke_1_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsOnStep1
          [("$temporalGameOfLifeState", .ext (.temporalState 5)), ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_3_1_actionControlRowState_1_onStep_1_invoke_1_prog
        (ahiiInit [(0, .heapRef 0), (1, .ext (.coroutineScope 2)), (2, .ext (.continuation 3))] jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.stepCount = 1 := by
  jvm_prove

/-! ### 5. `...$lambda$7$0$$inlined$onDispose$1` (2 programs) -/

theorem ahii_onDispose_1_init_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsOnDispose1 []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_7_0__inlined_onDispose_1_init_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ahii_onDispose_1_dispose_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsOnDispose1 []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10
        CellUniverseActionCardStateKt_rememberCellUniverseActionCardState_lambda_7_0__inlined_onDispose_1_dispose_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

/-! ### 6. `ComposableSingletons$InlineEditPaneKt` (12 programs) -/

theorem ahii_inlineEditSingletons_init_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInlineEditSingletons []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 ComposableSingletons_InlineEditPaneKt_init_prog
        (ahiiInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ahii_inlineEditSingletons_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 50 ComposableSingletons_InlineEditPaneKt_clinit_prog
        (ahiiInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$-1805247254" = none ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$2146446317" = none ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$914332403" = none ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$548815909" = none ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$853891041" = none := by
  jvm_prove

private def ahiiInlineEditClinitHeap : Jvm.JvmHeap AhiiExt :=
  { objects := #[.instance ahiiClsInlineEditSingletons []]
    statics := [(ahiiClsInlineEditSingletons, "INSTANCE", .heapRef 0)] }

theorem ahii_inlineEditSingletons_getLambda_panTool_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20
        ComposableSingletons_InlineEditPaneKt_getLambda__1805247254_ComposeLife_ui_app_prog
        (ahiiInit [(0, .heapRef 0)] ahiiInlineEditClinitHeap) =
      some (.ext (.composableLambda 2489720042 false "lambda$-1805247254"), endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$-1805247254" =
        some (.ext (.composableLambda 2489720042 false "lambda$-1805247254")) := by
  jvm_prove

theorem ahii_inlineEditSingletons_getLambda_draw_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20
        ComposableSingletons_InlineEditPaneKt_getLambda_2146446317_ComposeLife_ui_app_prog
        (ahiiInit [(0, .heapRef 0)] ahiiInlineEditClinitHeap) =
      some (.ext (.composableLambda 2146446317 false "lambda$2146446317"), endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$2146446317" =
        some (.ext (.composableLambda 2146446317 false "lambda$2146446317")) := by
  jvm_prove

theorem ahii_inlineEditSingletons_getLambda_backspace_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20
        ComposableSingletons_InlineEditPaneKt_getLambda_914332403_ComposeLife_ui_app_prog
        (ahiiInit [(0, .heapRef 0)] ahiiInlineEditClinitHeap) =
      some (.ext (.composableLambda 914332403 false "lambda$914332403"), endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$914332403" =
        some (.ext (.composableLambda 914332403 false "lambda$914332403")) := by
  jvm_prove

theorem ahii_inlineEditSingletons_getLambda_selectAll_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20
        ComposableSingletons_InlineEditPaneKt_getLambda_548815909_ComposeLife_ui_app_prog
        (ahiiInit [(0, .heapRef 0)] ahiiInlineEditClinitHeap) =
      some (.ext (.composableLambda 548815909 false "lambda$548815909"), endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$548815909" =
        some (.ext (.composableLambda 548815909 false "lambda$548815909")) := by
  jvm_prove

theorem ahii_inlineEditSingletons_getLambda_cancel_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20
        ComposableSingletons_InlineEditPaneKt_getLambda_853891041_ComposeLife_ui_app_prog
        (ahiiInit [(0, .heapRef 0)] ahiiInlineEditClinitHeap) =
      some (.ext (.composableLambda 853891041 false "lambda$853891041"), endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInlineEditSingletons "lambda$853891041" =
        some (.ext (.composableLambda 853891041 false "lambda$853891041")) := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_panTool_exec_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda__1805247254__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [.panTool] ∧
      endSt.heap.skipCount = 0 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_panTool_skip_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda__1805247254__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 2)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [] ∧
      endSt.heap.skipCount = 1 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_draw_exec_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_2146446317__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [.draw] ∧
      endSt.heap.skipCount = 0 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_draw_skip_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_2146446317__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 2)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [] ∧
      endSt.heap.skipCount = 1 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_backspace_exec_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_914332403__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [.backspace] ∧
      endSt.heap.skipCount = 0 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_backspace_skip_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_914332403__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 2)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [] ∧
      endSt.heap.skipCount = 1 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_selectAll_exec_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_548815909__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [.selectAll] ∧
      endSt.heap.skipCount = 0 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_selectAll_skip_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_548815909__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 2)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [] ∧
      endSt.heap.skipCount = 1 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_cancel_exec_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_853891041__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [.cancel] ∧
      endSt.heap.skipCount = 0 := by
  jvm_prove

theorem ahii_inlineEditSingletons_lambda_cancel_skip_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 60
        ComposableSingletons_InlineEditPaneKt__get_lambda_853891041__lambda_0_prog
        (ahiiInit [(0, .ext .composer), (1, .i32 2)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedIcons = [] ∧
      endSt.heap.skipCount = 1 := by
  jvm_prove

/-! ### 7. `CellUniverseInfoItemContent` (6 programs) -/

theorem ahii_infoItemContent_init_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInfoItemContent [],
          .instance ahiiClsInfoItemState [("isChecked$delegate", .ext (.mutableState 10))]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 25 CellUniverseInfoItemContent_init_prog
        (ahiiInit [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.fn3 "infoText"))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellUniverseInfoCardState" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "text" = some (.ext (.fn3 "infoText")) := by
  jvm_prove

theorem ahii_infoItemContent_getText_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsInfoItemContent [("text", .ext (.fn3 "infoText"))]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 CellUniverseInfoItemContent_getText_prog
        (ahiiInit [(0, .heapRef 0)] jh0) =
      some (.ext (.fn3 "infoText"), endSt) := by
  jvm_prove

theorem ahii_infoItemContent_isChecked_equiv (b : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInfoItemContent [("cellUniverseInfoCardState", .heapRef 1)],
          .instance ahiiClsInfoItemState [("isChecked$delegate", .ext (.mutableState 10))]] }
    let hp0 : AhiiHeap := { stateSlots := [(10, .boxedBool b)] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 CellUniverseInfoItemContent_isChecked_prog
        (ahiiInit [(0, .heapRef 0)] jh0 hp0) =
      some (.i32 (if b then 1 else 0), endSt) := by
  jvm_prove [b]

theorem ahii_infoItemContent_setChecked_equiv (oldB newB : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInfoItemContent [("cellUniverseInfoCardState", .heapRef 1)],
          .instance ahiiClsInfoItemState [("isChecked$delegate", .ext (.mutableState 10))]] }
    let hp0 : AhiiHeap := { stateSlots := [(10, .boxedBool oldB)] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 CellUniverseInfoItemContent_setChecked_prog
        (ahiiInit [(0, .heapRef 0), (1, .i32 (if newB then 1 else 0))] jh0 hp0) =
        some (.unit, endSt) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.boxedBool newB) := by
  cases oldB <;> cases newB <;> jvm_prove

theorem ahii_infoItemContent_isChecked_delegate_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[
          .instance ahiiClsInfoItemContent [("cellUniverseInfoCardState", .heapRef 1)],
          .instance ahiiClsInfoItemState [("isChecked$delegate", .ext (.mutableState 10))]] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20 CellUniverseInfoItemContent_isChecked_delegate_prog
        (ahiiInit [(0, .heapRef 0)] jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "receiver" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "owner" = some (.classRef ahiiClsInfoItemState) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "name" = some (.str "isChecked") ∧
      endSt.jvmHeap.readField? (.heapRef 2) "signature" = some (.str "isChecked()Z") ∧
      endSt.jvmHeap.readField? (.heapRef 2) "flags" = some (.i32 0) := by
  jvm_prove

theorem ahii_infoItemContent_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 10 CellUniverseInfoItemContent_clinit_prog
        (ahiiInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInfoItemContent "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### 8. `CellUniverseInfoItemState` (6 programs) -/

theorem ahii_infoItemState_init_equiv (b : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInfoItemState []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20 CellUniverseInfoItemState_init_prog
        (ahiiInit [(0, .heapRef 0), (1, .i32 (if b then 1 else 0))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isChecked$delegate" = some (.ext (.mutableState 10)) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.boxedBool b) := by
  cases b <;> jvm_prove

theorem ahii_infoItemState_init_1_explicit_equiv (b : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInfoItemState []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20 CellUniverseInfoItemState_init_1_prog
        (ahiiInit [(0, .heapRef 0), (1, .i32 (if b then 1 else 0)), (2, .i32 0), (3, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isChecked$delegate" = some (.ext (.mutableState 10)) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.boxedBool b) := by
  cases b <;> jvm_prove

theorem ahii_infoItemState_init_1_default_equiv (b : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInfoItemState []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 20 CellUniverseInfoItemState_init_1_prog
        (ahiiInit [(0, .heapRef 0), (1, .i32 (if b then 1 else 0)), (2, .i32 1), (3, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isChecked$delegate" = some (.ext (.mutableState 10)) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.boxedBool true) := by
  cases b <;> jvm_prove

theorem ahii_infoItemState_init_2_equiv :
    let jh0 : Jvm.JvmHeap AhiiExt := { objects := #[.instance ahiiClsInfoItemState []] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15 CellUniverseInfoItemState_init_2_prog
        (ahiiInit [(0, .heapRef 0)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isChecked$delegate" = some (.ext (.mutableState 10)) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.boxedBool true) := by
  jvm_prove

theorem ahii_infoItemState_isChecked_equiv (b : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsInfoItemState
          [("isChecked$delegate", .ext (.mutableState 10))]] }
    let hp0 : AhiiHeap := { stateSlots := [(10, .boxedBool b)] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 25 CellUniverseInfoItemState_isChecked_prog
        (ahiiInit [(0, .heapRef 0)] jh0 hp0) =
      some (.i32 (if b then 1 else 0), endSt) := by
  jvm_prove [b]

theorem ahii_infoItemState_setChecked_equiv (oldB newB : Bool) :
    let jh0 : Jvm.JvmHeap AhiiExt :=
      { objects := #[.instance ahiiClsInfoItemState
          [("isChecked$delegate", .ext (.mutableState 10))]] }
    let hp0 : AhiiHeap := { stateSlots := [(10, .boxedBool oldB)] }
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 25 CellUniverseInfoItemState_setChecked_prog
        (ahiiInit [(0, .heapRef 0), (1, .i32 (if newB then 1 else 0))] jh0 hp0) =
        some (.unit, endSt) ∧
      ahiiGetSlot endSt.heap.stateSlots 10 = some (.boxedBool newB) := by
  cases oldB <;> cases newB <;> jvm_prove

theorem ahii_infoItemState_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes ahiiHooks 15 CellUniverseInfoItemState_clinit_prog
        (ahiiInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ahiiClsInfoItemState "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance ahiiClsInfoItemStateComp []) := by
  jvm_prove

end UiApp.KotlinJvmVerification
