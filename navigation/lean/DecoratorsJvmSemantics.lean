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
import models.NavEntryDecoratorsModel

namespace Navigation.DecoratorsJvmSemantics

export Jvm (JvmInstr setLocal)

open Navigation.DecoratorsModel

/-- Content key payload carried by a modeled `NavEntry`: either a generic key or a `kotlin.uuid.Uuid`. -/
inductive DecKey where
  | key (k : Nat)
  | uuid (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for Navigation3 decorators and `DecoratedNavEntries` in `:navigation`. -/
inductive DecExt where
  | unitObj
  | composer (id : Nat)
  | composerEmpty
  | companion (name : String)
  | keyVal (k : Nat)
  | uuid (id : Nat)
  | backstackEntry (eid : Nat)
  | navEntry (eid : Nat) (ck : DecKey) (metadata : List (String × Nat))
  | metaMap (entries : List (String × Nat))
  | keySet (keys : List Nat)
  | slotMapRef (mapId : Nat)
  | movableSlot (slotId : Nat)
  | registryRef (regId : Nat)
  | stateObj (entries : List (Nat × Nat))
  | entryList (entries : List (Nat × Nat))
  | backstackList (eids : List Nat)
  | navEntryList (entries : List (Nat × DecKey × List (String × Nat)))
  | mutListRef (listId : Nat)
  | navMapRef (mapId : Nat)
  | iterRef (iterId : Nat)
  | navigationState (allEids : List Nat) (chainEids : List Nat)
  | navEntryValues (allEids : List Nat)
  | saveableDecorator
  | decoratorList (id : Nat)
  | lifecycleState (s : LifecycleState)
  | lifecycleOwner (maxState : LifecycleState)
  | compositionLocal (tag : String)
  | providedValue (localTag : String) (maxState : LifecycleState)
  | modifier (sharedKey : Option Nat)
  | alignment
  | measurePolicy
  | compositionLocalMap
  | applier
  | boxScopeInstance
  | uiNodeFn (name : String)
  | uninitAlloc (cls : String)
  | lambda0 (tag : String)
  | lambda1 (tag : String) (arg0 : Nat)
  | lambda2 (tag : String) (arg0 : Nat)
  | lambda3 (tag : String) (arg0 : Option Nat)
  | paneFn (id : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev DecVal := Jvm.JvmVal DecExt

/-- Simulated heap and Compose/Lifecycle observation trace for decorator bytecode verification. -/
structure DecHeap where
  /-- Mutable `movableContentMap` instances indexed by `slotMapRef`. -/
  slotMaps : Array (List (Nat × Nat)) := #[]
  nextSlotId : Nat := 1
  /-- Mutable `RetainedValuesStoreRegistry` child stores indexed by `registryRef`. -/
  registries : Array (List (Nat × Nat)) := #[]
  /-- Mutable `ArrayList` instances allocated during `rememberDecoratedNavEntries`. -/
  mutLists : Array (List DecVal) := #[]
  /-- Mutable `LinkedHashMap` instances allocated during `rememberDecoratedNavEntries`. -/
  navMaps : Array (List (Nat × DecVal)) := #[]
  /-- Active iterators storing remaining elements. -/
  iters : Array (List DecVal) := #[]
  /-- Value returned by `Composer.rememberedValue()` (`.ext .composerEmpty` on cache miss). -/
  rememberedVal : DecVal := .ext .composerEmpty
  /-- Last value passed to `Composer.updateRememberedValue`. -/
  updatedRememberedVal : Option DecVal := none
  /-- Value returned by `Composer.consume(LocalEntriesToExcludeFromCurrentScene)`. -/
  entriesToExclude : List Nat := []
  /-- Control flags for Compose runtime queries. -/
  shouldExecute : Bool := true
  changedFlag : Bool := false
  insertingNode : Bool := true
  /-- Observable side effects recorded during execution. -/
  contentRendered : Option Nat := none
  skippedToGroupEnd : Bool := false
  usedMovableSlot : Option Nat := none
  movableGroupKey : Option Nat := none
  lastMaxLifecycle : Option LifecycleState := none
  lastProvidedLifecycle : Option LifecycleState := none
  lastSharedElementKey : Option Nat := none
  nodeCreated : Bool := false
  nodeReused : Bool := false
  nodeEnded : Bool := false
  lastRetainedProviderKey : Option Nat := none
  lastPaneEntry : Option Nat := none
  lastFn2Invoked : Option String := none
  lastDecoratedCount : Option Nat := none
  deriving Inhabited

abbrev DecState := Jvm.JvmState DecExt DecHeap

def initDecJvmState (slots : List (Nat × DecVal))
    (hp : DecHeap := {}) (jh : Jvm.JvmHeap DecExt := {}) : DecState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def getDecField? (jh : Jvm.JvmHeap DecExt) (addr : Nat) (field : String) : Option DecVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def decIsSubtypeOf (a b : String) : Bool :=
  match a, b with
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator",
      "androidx/navigation3/runtime/NavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator",
      "androidx/navigation3/runtime/NavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator",
      "androidx/navigation3/runtime/NavEntryDecorator" => true
  | "androidx/navigation3/runtime/NavEntryDecorator",
      "androidx/navigation3/runtime/NavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator",
      "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator",
      "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator",
      "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt",
      "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt" => true
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt",
      "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt" => true
  | _, _ => Jvm.defaultIsSubtypeOf a b

def decBeqExt : DecExt → DecExt → Bool
  | .keyVal a, .keyVal b => a == b
  | .uuid a, .uuid b => a == b
  | .unitObj, .unitObj => true
  | .lifecycleState a, .lifecycleState b => a == b
  | _, _ => false

def decBeqRefExt : DecExt → DecExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

def decExtDisjointFromHeap : DecExt → Bool
  | .composerEmpty => true
  | _ => false

def decCheckInstanceOf (cls : String) (v : DecVal) : Bool :=
  match cls, v with
  | "kotlin/Unit", .ext .unitObj => true
  | "androidx/compose/runtime/Composer", .ext (.composer _) => true
  | "androidx/navigation3/runtime/NavEntry", .ext (.navEntry _ _ _) => true
  | "androidx/navigation3/runtime/NavEntryDecorator", .ext .saveableDecorator => true
  | "com/alexvanyo/composelife/navigation/BackstackEntry", .ext (.backstackEntry _) => true
  | "kotlin/uuid/Uuid", .ext (.uuid _) => true
  | "java/util/Map", .ext (.slotMapRef _) => true
  | "java/util/Map", .ext (.metaMap _) => true
  | "java/util/Map", .ext (.navMapRef _) => true
  | "java/util/Set", .ext (.keySet _) => true
  | "java/util/List", .ext (.entryList _) => true
  | "java/util/List", .ext (.backstackList _) => true
  | "java/util/List", .ext (.navEntryList _) => true
  | "java/util/List", .ext (.mutListRef _) => true
  | "java/util/List", .ext (.decoratorList _) => true
  | "java/util/Collection", .ext (.entryList _) => true
  | "java/util/Collection", .ext (.backstackList _) => true
  | "java/util/Collection", .ext (.navEntryList _) => true
  | "java/util/Collection", .ext (.mutListRef _) => true
  | "java/util/Collection", .ext (.navEntryValues _) => true
  | "java/lang/Iterable", .ext (.entryList _) => true
  | "java/lang/Iterable", .ext (.backstackList _) => true
  | "java/lang/Iterable", .ext (.navEntryList _) => true
  | "java/lang/Iterable", .ext (.mutListRef _) => true
  | "java/lang/Iterable", .ext (.navEntryValues _) => true
  | "java/lang/Iterable", .ext (.backstackEntry _) => true
  | "androidx/compose/runtime/CompositionLocal", .ext (.compositionLocal _) => true
  | "androidx/compose/runtime/ProvidableCompositionLocal", .ext (.compositionLocal _) => true
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => true
  | "androidx/compose/runtime/Applier", .ext .applier => true
  | "androidx/compose/foundation/layout/BoxScope", .ext .boxScopeInstance => true
  | "kotlin/jvm/functions/Function0", .ext (.lambda0 _) => true
  | "kotlin/jvm/functions/Function0", .ext (.uiNodeFn _) => true
  | "kotlin/jvm/functions/Function1", .ext (.lambda1 _ _) => true
  | "kotlin/jvm/functions/Function1", .ext (.uiNodeFn _) => true
  | "kotlin/jvm/functions/Function2", .ext (.lambda2 _ _) => true
  | "kotlin/jvm/functions/Function2", .ext (.uiNodeFn _) => true
  | "kotlin/jvm/functions/Function3", .ext (.lambda3 _ _) => true
  | "kotlin/jvm/functions/Function3", .ext (.movableSlot _) => true
  | "kotlin/jvm/functions/Function3", .ext (.paneFn _) => true
  | "java/lang/Object", .ext _ => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

def decCheckCast (cls : String) (v : DecVal) : Option DecVal :=
  if decCheckInstanceOf cls v then some v
  else Jvm.defaultCheckCast (fun _ _ => none) cls v

def decResolveStatic (st : DecState) (cls field _desc : String) : Option DecVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
  | "androidx/lifecycle/Lifecycle$State", "RESUMED" => some (.ext (.lifecycleState .resumed))
  | "androidx/lifecycle/Lifecycle$State", "CREATED" => some (.ext (.lifecycleState .created))
  | "androidx/compose/runtime/Composer", "Companion" =>
    some (.ext (.companion "androidx/compose/runtime/Composer$Companion"))
  | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier none))
  | "androidx/compose/ui/Alignment", "Companion" =>
    some (.ext (.companion "androidx/compose/ui/Alignment$Companion"))
  | "androidx/compose/ui/node/ComposeUiNode", "Companion" =>
    some (.ext (.companion "androidx/compose/ui/node/ComposeUiNode$Companion"))
  | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" =>
    some (.ext .boxScopeInstance)
  | "androidx/compose/runtime/retain/RetainedValuesStoreRegistry", "$stable" =>
    some (.i32 8)
  | _, _ => st.jvmHeap.getStatic? cls field

def decKeyToVal : DecKey → DecVal
  | .key k => .ext (.keyVal k)
  | .uuid id => .ext (.uuid id)

def decValToNatKey? : DecVal → Option Nat
  | .ext (.keyVal k) => some k
  | .ext (.uuid id) => some id
  | _ => none

def assignLinearLocals (idx : Nat) : List DecVal → List (Nat × DecVal)
  | [] => []
  | v :: vs => (idx, v) :: assignLinearLocals (idx + 1) vs

def isVoidDesc (desc : String) : Bool :=
  desc.toList.getLast? == some 'V'

def setInstanceFields (jh : Jvm.JvmHeap DecExt) (addr : Nat) (updates : List (String × DecVal)) :
    Option (Jvm.JvmHeap DecExt) :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    let merged := updates.foldl
      (fun acc (k, v) => (k, v) :: acc.filter (fun (f, _) => f != k)) fields
    some (jh.set addr (.instance cls merged))
  | _ => none

def decBaseHooks : Jvm.JvmHooks DecExt DecHeap where
  beqExt := decBeqExt
  beqRefExt := decBeqRefExt
  extDisjointFromHeap := decExtDisjointFromHeap
  isSubtypeOf := decIsSubtypeOf
  checkInstanceOf := decCheckInstanceOf
  checkCast := decCheckCast
  resolveStatic := decResolveStatic
  stepNewClass st cls :=
    match cls with
    | "java/util/ArrayList"
    | "java/util/LinkedHashMap"
    | "java/util/HashSet"
    | "androidx/navigation3/runtime/NavEntry" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uninitAlloc cls) :: st.stack })
    | _ =>
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "androidx/navigation3/runtime/NavEntryDecorator", "<init>",
        "(Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function3;)V",
        decorateFn :: onPopFn :: .heapRef addr :: rest =>
      match setInstanceFields st.jvmHeap addr [("onPop", onPopFn), ("decorate", decorateFn)] with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/navigation3/runtime/NavEntryDecorator", "<init>",
        "(Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function3;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: maskVal :: decorateFn :: onPopFn :: .heapRef addr :: rest =>
      match maskVal.asI32? with
      | some _ =>
        match setInstanceFields st.jvmHeap addr [("onPop", onPopFn), ("decorate", decorateFn)] with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "java/util/HashSet", "<init>", "()V",
        .ext (.uninitAlloc "java/util/HashSet") :: .ext (.uninitAlloc "java/util/HashSet") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.keySet []) :: rest })
    | "java/util/ArrayList", "<init>", "(I)V",
        capVal :: .ext (.uninitAlloc "java/util/ArrayList") :: .ext (.uninitAlloc "java/util/ArrayList") :: rest =>
      match capVal.asI32? with
      | some _ =>
        let lid := st.heap.mutLists.size
        let hp' := { st.heap with mutLists := st.heap.mutLists.push [] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutListRef lid) :: rest, heap := hp' })
      | none => .inr none
    | "java/util/LinkedHashMap", "<init>", "(I)V",
        capVal :: .ext (.uninitAlloc "java/util/LinkedHashMap") :: .ext (.uninitAlloc "java/util/LinkedHashMap") :: rest =>
      match capVal.asI32? with
      | some _ =>
        let mid := st.heap.navMaps.size
        let hp' := { st.heap with navMaps := st.heap.navMaps.push [] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navMapRef mid) :: rest, heap := hp' })
      | none => .inr none
    | "androidx/navigation3/runtime/NavEntry", "<init>",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/util/Map;Lkotlin/jvm/functions/Function3;)V",
        _contentFn :: .ext (.metaMap md) :: .ext (.uuid cid) :: .ext (.backstackEntry eid) ::
          .ext (.uninitAlloc "androidx/navigation3/runtime/NavEntry") ::
          .ext (.uninitAlloc "androidx/navigation3/runtime/NavEntry") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEntry eid (.uuid cid) md) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V",
        .str _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
        .str _ :: vKey :: .ext (.composer _) :: rest =>
      match vKey.asI32? with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := rest })
      | none => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: v3 :: v2 :: v1 :: rest =>
      match v1.asI32?, v2.asI32?, v3.asI32? with
      | some _, some _, some _ => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/SnapshotStateKt", "rememberUpdatedState",
        "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
        vCh :: .ext (.composer _) :: .ext (.entryList xs) :: rest =>
      match vCh.asI32? with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.stateObj xs) :: rest })
      | none => .inr none
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateMapOf",
        "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;", rest =>
      let mid := st.heap.slotMaps.size
      let hp' := { st.heap with slotMaps := st.heap.slotMaps.push [] }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.slotMapRef mid) :: rest, heap := hp' })
    | "androidx/compose/runtime/internal/ComposableLambdaKt", "rememberComposableLambda",
        "(IZLjava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/internal/ComposableLambda;",
        vCh :: .ext (.composer _) :: fnObj :: vTracked :: vKey :: rest =>
      match vKey.asI32?, vTracked.asI32?, vCh.asI32? with
      | some _, some _, some _ => .inl (some { st with pc := st.pc + 1, stack := fnObj :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/internal/ComposableLambdaKt", "composableLambdaInstance",
        "(IZLjava/lang/Object;)Landroidx/compose/runtime/internal/ComposableLambda;",
        fnObj :: vTracked :: vKey :: rest =>
      match vKey.asI32?, vTracked.asI32? with
      | some _, some _ => .inl (some { st with pc := st.pc + 1, stack := fnObj :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/MovableContentKt", "movableContentOf",
        "(Lkotlin/jvm/functions/Function3;)Lkotlin/jvm/functions/Function3;",
        .ext (.lambda3 _ _) :: rest =>
      let sid := st.heap.nextSlotId
      let hp' := { st.heap with nextSlotId := sid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.movableSlot sid) :: rest, heap := hp' })
    | "androidx/compose/runtime/CompositionLocalKt", "compositionLocalOf$default",
        "(Landroidx/compose/runtime/SnapshotMutationPolicy;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
        _obj :: vMask :: .ext (.lambda0 tag) :: _policy :: rest =>
      match vMask.asI32? with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal tag) :: rest })
      | none => .inr none
    | "androidx/lifecycle/compose/RememberLifecycleOwnerKt", "rememberLifecycleOwner",
        "(Landroidx/lifecycle/Lifecycle$State;Landroidx/lifecycle/LifecycleOwner;Landroidx/compose/runtime/Composer;II)Landroidx/lifecycle/LifecycleOwner;",
        vDef :: vCh :: .ext (.composer _) :: _parent :: .ext (.lifecycleState maxSt) :: rest =>
      match vCh.asI32?, vDef.asI32? with
      | some _, some _ =>
        let hp' := { st.heap with lastMaxLifecycle := some maxSt }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lifecycleOwner maxSt) :: rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/lifecycle/compose/LocalLifecycleOwnerKt", "getLocalLifecycleOwner",
        "()Landroidx/compose/runtime/ProvidableCompositionLocal;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositionLocal "LocalLifecycleOwner") :: rest })
    | "androidx/compose/runtime/CompositionLocalKt", "CompositionLocalProvider",
        "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        vCh :: .ext (.composer _) :: .ext (.lambda2 _ eid) :: .ext (.providedValue _ maxSt) :: rest =>
      match vCh.asI32? with
      | some _ =>
        let hp' := { st.heap with lastProvidedLifecycle := some maxSt, contentRendered := some eid }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt", "trySharedElement",
        "(Landroidx/compose/ui/Modifier;Ljava/lang/Object;Landroidx/compose/animation/BoundsTransform;Landroidx/compose/animation/SharedTransitionScope$PlaceholderSize;ZFLandroidx/compose/animation/SharedTransitionScope$OverlayClip;Landroidx/compose/runtime/Composer;II)Landroidx/compose/ui/Modifier;",
        vDef :: vCh :: .ext (.composer _) :: _clip :: _zIdx :: _renderOverlay :: _ph :: _bt :: keyVal :: .ext (.modifier _) :: rest =>
      match vCh.asI32?, vDef.asI32?, decValToNatKey? keyVal with
      | some _, some _, some k =>
        let hp' := { st.heap with lastSharedElementKey := some k }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (some k)) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "androidx/compose/foundation/layout/BoxKt", "maybeCachedBoxMeasurePolicy",
        "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;",
        vProp :: .ext .alignment :: rest =>
      match vProp.asI32? with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
      | none => .inr none
    | "androidx/compose/runtime/ComposablesKt", "getCurrentCompositeKeyHashCode",
        "(Landroidx/compose/runtime/Composer;I)J",
        vCh :: .ext (.composer _) :: rest =>
      match vCh.asI32? with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
      | none => .inr none
    | "androidx/compose/runtime/ComposablesKt", "invalidApplier", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/ComposedModifierKt", "materializeModifier",
        "(Landroidx/compose/runtime/Composer;Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .ext (.modifier mk) :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier mk) :: rest })
    | "androidx/compose/runtime/Updater", "constructor-impl",
        "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;",
        .ext (.composer cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.composer cid) :: rest })
    | "androidx/compose/runtime/Updater", "set-impl",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V",
        .ext (.uiNodeFn _) :: _val :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Updater", "reconcile-impl",
        "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V",
        .ext (.uiNodeFn _) :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/retain/RetainedValuesStoreRegistryKt", "retainRetainedValuesStoreRegistry",
        "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;",
        vCh :: .ext (.composer _) :: rest =>
      match vCh.asI32? with
      | some _ =>
        let rid := st.heap.registries.size
        let hp' := { st.heap with registries := st.heap.registries.push [] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.registryRef rid) :: rest, heap := hp' })
      | none => .inr none
    | "androidx/navigation3/runtime/SaveableStateHolderNavEntryDecoratorKt", "rememberSaveableStateHolderNavEntryDecorator",
        "(Landroidx/compose/runtime/saveable/SaveableStateHolder;Landroidx/compose/runtime/Composer;II)Landroidx/navigation3/runtime/SaveableStateHolderNavEntryDecorator;",
        vDef :: vCh :: .ext (.composer _) :: _holder :: rest =>
      match vCh.asI32?, vDef.asI32? with
      | some _, some _ => .inl (some { st with pc := st.pc + 1, stack := .ext .saveableDecorator :: rest })
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault",
        "(Ljava/lang/Iterable;I)I",
        vDef :: colVal :: rest =>
      match vDef.asI32? with
      | some d =>
        let sz : UInt32 := match colVal with
          | .ext (.navEntryValues xs) => UInt32.ofNat xs.length
          | .ext (.backstackList xs) => UInt32.ofNat xs.length
          | .ext (.navEntryList xs) => UInt32.ofNat xs.length
          | .ext (.mutListRef lid) =>
            match st.heap.mutLists[lid]? with
            | some xs => UInt32.ofNat xs.length
            | none => d
          | _ => d
        .inl (some { st with pc := st.pc + 1, stack := .i32 sz :: rest })
      | none => .inr none
    | "kotlin/collections/MapsKt", "mapCapacity", "(I)I", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | none => .inr none
    | "kotlin/ranges/RangesKt", "coerceAtLeast", "(II)I", minVal :: v :: rest =>
      match v.asI32?, minVal.asI32? with
      | some x, some m =>
        let res := if x.toBitVec.slt m.toBitVec then m else x
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "kotlin/TuplesKt", "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;",
        v :: k :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair k v :: rest })
    | "kotlin/collections/MapsKt", "mapOf", "(Lkotlin/Pair;)Ljava/util/Map;",
        .pair (.str k) (.ext (.backstackEntry eid)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.metaMap [(k, eid)]) :: rest })
    | "androidx/navigation3/runtime/DecoratedNavEntriesKt", "rememberDecoratedNavEntries",
        "(Ljava/util/List;Ljava/util/List;Landroidx/compose/runtime/Composer;II)Ljava/util/List;",
        vDef :: vCh :: .ext (.composer _) :: _decs :: .ext (.mutListRef lid) :: rest =>
      match vCh.asI32?, vDef.asI32?, st.heap.mutLists[lid]? with
      | some _, some _, some xs =>
        let hp' := { st.heap with lastDecoratedCount := some xs.length }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutListRef lid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/navigation/NavigationStateKt", "getCurrentEntry",
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;",
        .ext (.navigationState _ chainEids) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.backstackList chainEids) :: rest })
    | "kotlin/collections/CollectionsKt", "toList",
        "(Ljava/lang/Iterable;)Ljava/util/List;",
        .ext (.backstackList chainEids) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.backstackList chainEids) :: rest })
    | "kotlin/collections/CollectionsKt", "reversed",
        "(Ljava/lang/Iterable;)Ljava/util/List;",
        .ext (.backstackList chainEids) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.backstackList chainEids.reverse) :: rest })
    | "kotlin/collections/MapsKt", "getValue",
        "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.uuid k) :: .ext (.navMapRef mid) :: rest =>
      match st.heap.navMaps[mid]? with
      | some m =>
        match assocLookup m k with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/navigation3/runtime/NavEntry", "getContentKey", "()Ljava/lang/Object;",
        .ext (.navEntry _ ck _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := decKeyToVal ck :: rest })
    | "androidx/navigation3/runtime/NavEntry", "getMetadata", "()Ljava/util/Map;",
        .ext (.navEntry _ _ md) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.metaMap md) :: rest })
    | "androidx/navigation3/runtime/NavEntry", "Content", "(Landroidx/compose/runtime/Composer;I)V",
        vCh :: .ext (.composer _) :: .ext (.navEntry eid _ _) :: rest =>
      match vCh.asI32? with
      | some _ =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with contentRendered := some eid } })
      | none => .inr none
    | "com/alexvanyo/composelife/navigation/BackstackEntry", "getId", "()Lkotlin/uuid/Uuid;",
        .ext (.backstackEntry eid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid eid) :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext (.companion "androidx/compose/runtime/Composer$Companion") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/compose/runtime/ProvidableCompositionLocal", "provides",
        "(Ljava/lang/Object;)Landroidx/compose/runtime/ProvidedValue;",
        .ext (.lifecycleOwner maxSt) :: .ext (.compositionLocal tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.providedValue tag maxSt) :: rest })
    | "androidx/compose/ui/Alignment$Companion", "getTopStart", "()Landroidx/compose/ui/Alignment;",
        .ext (.companion "androidx/compose/ui/Alignment$Companion") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alignment :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", m, _,
        .ext (.companion "androidx/compose/ui/node/ComposeUiNode$Companion") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn m) :: rest })
    | "androidx/compose/runtime/retain/RetainedValuesStoreRegistry", "clearChild",
        "(Ljava/lang/Object;)V",
        keyVal :: .ext (.registryRef rid) :: rest =>
      match decValToNatKey? keyVal with
      | some k =>
        if h : rid < st.heap.registries.size then
          let reg' := retainedValuesOnPop st.heap.registries[rid] k
          let hp' := { st.heap with registries := st.heap.registries.set rid reg' h }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        else .inr none
      | none => .inr none
    | "androidx/compose/runtime/retain/RetainedValuesStoreRegistry", "LocalRetainedValuesStoreProvider",
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        vCh :: .ext (.composer _) :: .ext (.lambda2 _ eid) :: keyVal :: .ext (.registryRef _) :: rest =>
      match vCh.asI32?, decValToNatKey? keyVal with
      | some _, some k =>
        let hp' := { st.heap with lastRetainedProviderKey := some k, contentRendered := some eid }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;",
        .ext (.stateObj xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList xs) :: rest })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
        _obj :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.changedFlag :: rest })
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z",
        _obj :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.changedFlag :: rest })
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        vFlags :: vParam :: .ext (.composer _) :: rest =>
      match vParam.asI32?, vFlags.asI32? with
      | some _, some _ =>
        .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.shouldExecute :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skippedToGroupEnd := true } })
    | "androidx/compose/runtime/Composer", "consume",
        "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
        .ext (.compositionLocal _) :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.keySet st.heap.entriesToExclude) :: rest })
    | "androidx/compose/runtime/Composer", "startReplaceGroup", "(I)V",
        vKey :: .ext (.composer _) :: rest =>
      match vKey.asI32? with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := rest })
      | none => .inr none
    | "androidx/compose/runtime/Composer", "endReplaceGroup", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "startMovableGroup", "(ILjava/lang/Object;)V",
        keyVal :: vKey :: .ext (.composer _) :: rest =>
      match vKey.asI32?, decValToNatKey? keyVal with
      | some _, some k =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with movableGroupKey := some k } })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer", "endMovableGroup", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.rememberedVal :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with updatedRememberedVal := some v } })
    | "androidx/compose/runtime/Composer", "getCurrentCompositionLocalMap",
        "()Landroidx/compose/runtime/CompositionLocalMap;",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .compositionLocalMap :: rest })
    | "androidx/compose/runtime/Composer", "getApplier", "()Landroidx/compose/runtime/Applier;",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
    | "androidx/compose/runtime/Composer", "startReusableNode", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "getInserting", "()Z",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.insertingNode :: rest })
    | "androidx/compose/runtime/Composer", "createNode", "(Lkotlin/jvm/functions/Function0;)V",
        .ext (.uiNodeFn _) :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with nodeCreated := true } })
    | "androidx/compose/runtime/Composer", "useNode", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with nodeReused := true } })
    | "androidx/compose/runtime/Composer", "endNode", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with nodeEnded := true } })
    | "java/util/Set", "contains", "(Ljava/lang/Object;)Z",
        keyVal :: .ext (.keySet ks) :: rest =>
      match decValToNatKey? keyVal with
      | some k => .inl (some { st with pc := st.pc + 1, stack := .bool (ks.contains k) :: rest })
      | none => .inr none
    | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
        keyVal :: .ext (.slotMapRef mid) :: rest =>
      match decValToNatKey? keyVal, st.heap.slotMaps[mid]? with
      | some k, some m =>
        let res : DecVal := match assocLookup m k with | some sid => .ext (.movableSlot sid) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _, _ => .inr none
    | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .str k :: .ext (.metaMap md) :: rest =>
      let res : DecVal := match assocLookup md k with | some eid => .ext (.backstackEntry eid) | none => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.movableSlot sid) :: keyVal :: .ext (.slotMapRef mid) :: rest =>
      match decValToNatKey? keyVal with
      | some k =>
        if h : mid < st.heap.slotMaps.size then
          let m := st.heap.slotMaps[mid]
          let prev : DecVal := match assocLookup m k with | some s0 => .ext (.movableSlot s0) | none => .null
          let hp' := { st.heap with slotMaps := st.heap.slotMaps.set mid (assocPut m k sid) h }
          .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
        else .inr none
      | none => .inr none
    | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        v :: .ext (.uuid k) :: .ext (.navMapRef mid) :: rest =>
      if h : mid < st.heap.navMaps.size then
        let m := st.heap.navMaps[mid]
        let prev : DecVal := match assocLookup m k with | some v0 => v0 | none => .null
        let hp' := { st.heap with navMaps := st.heap.navMaps.set mid (assocPut m k v) h }
        .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
      else .inr none
    | "java/util/Map", "remove", "(Ljava/lang/Object;)Ljava/lang/Object;",
        keyVal :: .ext (.slotMapRef mid) :: rest =>
      match decValToNatKey? keyVal with
      | some k =>
        if h : mid < st.heap.slotMaps.size then
          let m := st.heap.slotMaps[mid]
          let prev : DecVal := match assocLookup m k with | some s0 => .ext (.movableSlot s0) | none => .null
          let hp' := { st.heap with slotMaps := st.heap.slotMaps.set mid (sceneSetupOnPop m k) h }
          .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
        else .inr none
      | none => .inr none
    | "java/util/Map", "values", "()Ljava/util/Collection;",
        .ext (.navEntryValues eids) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEntryValues eids) :: rest })
    | "com/alexvanyo/composelife/navigation/NavigationState", "getEntryMap", "()Ljava/util/Map;",
        .ext (.navigationState allEids _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEntryValues allEids) :: rest })
    | "java/util/Collection", "isEmpty", "()Z",
        .ext (.entryList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool xs.isEmpty :: rest })
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z",
        elem :: .ext (.mutListRef lid) :: rest =>
      if h : lid < st.heap.mutLists.size then
        let xs := st.heap.mutLists[lid]
        let hp' := { st.heap with mutLists := st.heap.mutLists.set lid (xs ++ [elem]) h }
        .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, heap := hp' })
      else .inr none
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", colVal :: rest =>
      let elems? : Option (List DecVal) :=
        match colVal with
        | .ext (.entryList xs) => some (xs.map fun (eid, ck) => .ext (.navEntry eid (.key ck) []))
        | .ext (.navEntryValues eids) => some (eids.map fun eid => .ext (.backstackEntry eid))
        | .ext (.backstackList eids) => some (eids.map fun eid => .ext (.backstackEntry eid))
        | .ext (.mutListRef lid) => st.heap.mutLists[lid]?
        | _ => none
      match elems? with
      | some elems =>
        let itId := st.heap.iters.size
        let hp' := { st.heap with iters := st.heap.iters.push elems }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef itId) :: rest, heap := hp' })
      | none => .inr none
    | "java/util/Iterator", "hasNext", "()Z", .ext (.iterRef itId) :: rest =>
      match st.heap.iters[itId]? with
      | some elems => .inl (some { st with pc := st.pc + 1, stack := .bool (!elems.isEmpty) :: rest })
      | none => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .ext (.iterRef itId) :: rest =>
      if h : itId < st.heap.iters.size then
        match st.heap.iters[itId] with
        | hd :: tl =>
          let hp' := { st.heap with iters := st.heap.iters.set itId tl h }
          .inl (some { st with pc := st.pc + 1, stack := hd :: rest, heap := hp' })
        | [] => .inr none
      else .inr none
    | "kotlin/jvm/functions/Function2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedInt _ :: .ext (.composer _) :: .ext (.lambda2 tag _) :: rest =>
      let hp' := { st.heap with lastFn2Invoked := some tag }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function3", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedInt _ :: .ext (.composer _) :: .ext (.lambda2 _ eid) :: .ext (.movableSlot sid) :: rest =>
      let hp' := { st.heap with usedMovableSlot := some sid, contentRendered := some eid }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function3", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedInt _ :: .ext (.composer _) :: .ext (.backstackEntry eid) :: .ext (.paneFn _) :: rest =>
      let hp' := { st.heap with lastPaneEntry := some eid }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm bsmArg desc :=
    if bsm != "LambdaMetafactory" then .inr none
    else
      match bsmArg, desc, st.stack with
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt.rememberBackStackAwareLifecycleNavEntryDecorator$lambda$1:(Landroidx/compose/runtime/State;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function3;",
          .ext (.stateObj _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda3 bsmArg none) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt.rememberBackStackAwareLifecycleNavEntryDecorator$lambda$1$1:(Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Landroidx/navigation3/runtime/NavEntry;)Lkotlin/jvm/functions/Function2;",
          .ext (.navEntry eid _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda2 bsmArg eid) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt._get_lambda_1959066646_$lambda$0:(Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "()Lkotlin/jvm/functions/Function3;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda3 bsmArg none) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt._get_lambda__252068992_$lambda$0:(Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "()Lkotlin/jvm/functions/Function3;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda3 bsmArg none) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator._init_$lambda$0:(Ljava/util/Map;Ljava/lang/Object;)Lkotlin/Unit;",
          "(Ljava/util/Map;)Lkotlin/jvm/functions/Function1;",
          .ext (.slotMapRef mid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda1 bsmArg mid) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator._init_$lambda$1:(Ljava/util/Map;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Ljava/util/Map;)Lkotlin/jvm/functions/Function3;",
          .ext (.slotMapRef mid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda3 bsmArg (some mid)) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator._init_$lambda$1$1:(Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Landroidx/navigation3/runtime/NavEntry;)Lkotlin/jvm/functions/Function2;",
          .ext (.navEntry eid _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda2 bsmArg eid) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt.LocalEntriesToExcludeFromCurrentScene$lambda$0:()Ljava/util/Set;",
          "()Lkotlin/jvm/functions/Function0;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda0 bsmArg) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation/DecoratedNavEntriesKt.rememberDecoratedNavEntries$lambda$0$0:(Lkotlin/jvm/functions/Function3;Lcom/alexvanyo/composelife/navigation/BackstackEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Lkotlin/jvm/functions/Function3;)Lkotlin/jvm/functions/Function3;",
          .ext (.paneFn pid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda3 bsmArg (some pid)) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$0:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Ljava/lang/Object;)Lkotlin/Unit;",
          "(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;)Lkotlin/jvm/functions/Function1;",
          .ext (.registryRef rid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda1 bsmArg rid) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$1:(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Landroidx/compose/runtime/retain/RetainedValuesStoreRegistry;)Lkotlin/jvm/functions/Function3;",
          .ext (.registryRef rid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda3 bsmArg (some rid)) :: rest })
      | "REF_invokeStatic com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator._init_$lambda$1$0:(Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
          "(Landroidx/navigation3/runtime/NavEntry;)Lkotlin/jvm/functions/Function2;",
          .ext (.navEntry eid _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda2 bsmArg eid) :: rest })
      | _, _, _ => .inr none

def isNavLocalClass : String → Bool
  | "com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt" => true
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt" => true
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SharedEntryInSceneNavEntryDecoratorKt" => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt" => true
  | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecoratorKt" => true
  | "com/alexvanyo/composelife/navigation/DecoratedNavEntriesKt" => true
  | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator" => true
  | "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecoratorKt" => true
  | _ => false

/-- Recursive cross-method hook builder for lifted `:navigation` decorator programs. -/
def mkDecHooks (resolveProg : String → Option (List JvmInstr)) (depth subFuel : Nat) :
    Jvm.JvmHooks DecExt DecHeap :=
  match depth with
  | 0 => decBaseHooks
  | d + 1 =>
    let subHooks := mkDecHooks resolveProg d subFuel
    let dispatch (st : DecState) (isInstance : Bool) (cls method desc : String) :
        Option (Option DecState) :=
      if !isNavLocalClass cls then none
      else
        let key := cls ++ "." ++ method ++ ":" ++ desc
        match resolveProg key with
        | none => none
        | some prog =>
          let nArgs := (Jvm.parseMethodParamTags desc).length + (if isInstance then 1 else 0)
          if st.stack.length < nArgs then some none
          else
            let args := (st.stack.take nArgs).reverse
            let rest := st.stack.drop nArgs
            let subSt := initDecJvmState (assignLinearLocals 0 args) st.heap st.jvmHeap
            match Jvm.runJvmRes subHooks subFuel prog subSt with
            | some (rv, endSt) =>
              let stk' := if isVoidDesc desc then rest else rv :: rest
              some (some { st with pc := st.pc + 1, stack := stk', heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => some none
    { decBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match dispatch st true cls method desc with
        | some (some st') => .inl (some st')
        | some none => .inr none
        | none => decBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match dispatch st true cls method desc with
        | some (some st') => .inl (some st')
        | some none => .inr none
        | none => decBaseHooks.stepInvokeVirtual st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match dispatch st false cls method desc with
        | some (some st') => .inl (some st')
        | some none => .inr none
        | none => decBaseHooks.stepInvokeStatic st cls method desc }

end Navigation.DecoratorsJvmSemantics
