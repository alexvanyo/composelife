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
import ComposeJvmSemantics
import models.SceneStrategiesModel

namespace UiMobile.SceneStrategiesJvmSemantics
open ComposeJvm
open UiMobile.SceneStrategiesModel

/-! ### Class Names & Domain Extension Types -/

def dialogSceneClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogScene"

def dialogSceneStrategyClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy"

def listDetailPaneSceneClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene"

def listDetailSceneStrategyClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy"

def composableSingletonsListDetailClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$ListDetailSceneStrategyKt"

def dialogableEntryInterfaceName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogableEntry"

def listEntryInterfaceName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListEntry"

def detailEntryInterfaceName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DetailEntry"

def navEntryClassName : String :=
  "androidx/navigation3/runtime/NavEntry"

def backstackEntryClassName : String :=
  "com/alexvanyo/composelife/navigation/BackstackEntry"

def sceneInterfaceName : String :=
  "androidx/navigation3/scene/Scene"

def overlaySceneInterfaceName : String :=
  "androidx/navigation3/scene/OverlayScene"

def sceneStrategyInterfaceName : String :=
  "com/alexvanyo/composelife/navigation3/scene/SceneStrategy"

def sceneStrategyScopeClassName : String :=
  "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope"

/-- Minimal fail-closed extension values for `DialogScene`, `DialogSceneStrategy`,
    `ListDetailPaneScene`, `ListDetailSceneStrategy`, and
    `ComposableSingletons$ListDetailSceneStrategyKt`. -/
inductive SceneUserExt where
  | navEntry (e : NavEntryModel)
  | backstackEntry (e : NavEntryModel)
  | entryValue (e : NavEntryModel)
  | entryList (entries : List NavEntryModel)
  | scene (s : SceneModel)
  | sceneContentFn (s : SceneModel)
  | wrappedStrategy (result : Option SceneModel)
  | chainedStrategy (firstTag secondTag : String)
  | strategyScope (onBackTag : String)
  | onBackFn (tag : String)
  | continuation (tag : String)
  | metadataMap (tag : String)
  | compositionLocal (name : String)
  | providedValue (localName : String) (valTag : String)
  | sharedTransitionScope
  | targetStateSingle (e : NavEntryModel)
  | composableSingletonsListDetail
  deriving DecidableEq, Repr, Inhabited

abbrev SceneExt := ComposeExt SceneUserExt
abbrev SceneHeap := ComposeHeap SceneUserExt Unit
abbrev SceneVal := Jvm.JvmVal SceneExt
abbrev SceneState := Jvm.JvmState SceneExt Unit

/-! ### Deterministic `hashCode` & `toString` Formatting Helpers -/

def sceneHashString (s : String) : UInt32 :=
  s.utf8ByteSize.toUInt32

def sceneHashEntry (e : NavEntryModel) : UInt32 :=
  sceneHashString e.contentKey * 31 + sceneHashString e.contentTag

def sceneHashEntries (es : List NavEntryModel) : UInt32 :=
  es.foldl (fun acc e => acc * 31 + sceneHashEntry e) 1

def sceneHashScene (s : SceneModel) : UInt32 :=
  (sceneHashString s.key * 31 + sceneHashEntries s.entries) * 31 + sceneHashEntries s.previousEntries

def sceneHashOnBack (tag : String) : UInt32 :=
  sceneHashString tag

def sceneFormatEntry (e : NavEntryModel) : String :=
  s!"NavEntry({e.contentKey})"

def sceneFormatEntries (es : List NavEntryModel) : String :=
  "[" ++ String.intercalate ", " (es.map sceneFormatEntry) ++ "]"

def sceneFormatScene (s : SceneModel) : String :=
  s!"Scene({s.key})"

def sceneFormatOnBack (tag : String) : String :=
  s!"OnBack({tag})"

/-! ### Heap Allocation & Extraction Helpers -/

def navEntryIteratorClassName : String :=
  "com/alexvanyo/composelife/ui/mobile/component/NavEntryListIterator"

/-- Subtype relation for scene/strategy JVM heap instances. -/
def sceneIsSubtypeOf (sub sup : String) : Bool :=
  if sub == sup || sup == "java/lang/Object" then true
  else match sub, sup with
  | c, "androidx/navigation3/scene/OverlayScene"
  | c, "androidx/navigation3/scene/Scene" =>
    c == dialogSceneClassName || (c == listDetailPaneSceneClassName && sup == sceneInterfaceName)
  | c, "com/alexvanyo/composelife/navigation3/scene/SceneStrategy" =>
    c == dialogSceneStrategyClassName || c == listDetailSceneStrategyClassName
  | c, "java/util/Iterator" =>
    c == navEntryIteratorClassName
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

/-- Allocate an uninitialized `DialogScene` object on `jh`. -/
def allocUninitDialogScene (jh : Jvm.JvmHeap SceneExt) : Nat × Jvm.JvmHeap SceneExt :=
  jh.alloc (.instance dialogSceneClassName
    [("key", .null),
     ("wrappedScene", .null),
     ("onBackButtonPressed", .null),
     ("entries", .null),
     ("previousEntries", .null),
     ("overlaidEntries", .null),
     ("content", .null)])

/-- Allocate a fully initialized `DialogScene` object on `jh`. -/
def allocDialogScene (jh : Jvm.JvmHeap SceneExt) (s : DialogSceneModel)
    (contentVal : SceneVal := .null) : Nat × Jvm.JvmHeap SceneExt :=
  jh.alloc (.instance dialogSceneClassName
    [("key", .str s.key),
     ("wrappedScene", .ext (.user (.scene s.wrappedScene))),
     ("onBackButtonPressed", .ext (.user (.onBackFn s.onBackButtonPressed))),
     ("entries", .ext (.user (.entryList s.entries))),
     ("previousEntries", .ext (.user (.entryList s.previousEntries))),
     ("overlaidEntries", .ext (.user (.entryList s.overlaidEntries))),
     ("content", contentVal)])

/-- Read a `DialogSceneModel` and its derived `entries`, `previousEntries`, `overlaidEntries`
    fields from a `DialogScene` instance at `addr`. -/
def readDialogScene? (jh : Jvm.JvmHeap SceneExt) (addr : Nat) :
    Option (DialogSceneModel × List NavEntryModel × List NavEntryModel × List NavEntryModel) :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == dialogSceneClassName then
      match (fields.find? (fun p => p.1 == "key")).map Prod.snd,
            (fields.find? (fun p => p.1 == "wrappedScene")).map Prod.snd,
            (fields.find? (fun p => p.1 == "onBackButtonPressed")).map Prod.snd,
            (fields.find? (fun p => p.1 == "entries")).map Prod.snd,
            (fields.find? (fun p => p.1 == "previousEntries")).map Prod.snd,
            (fields.find? (fun p => p.1 == "overlaidEntries")).map Prod.snd with
      | some (.str k), some (.ext (.user (.scene ws))), some (.ext (.user (.onBackFn ob))),
        some (.ext (.user (.entryList es))), some (.ext (.user (.entryList prev))),
        some (.ext (.user (.entryList ov))) =>
        some ({ key := k, wrappedScene := ws, onBackButtonPressed := ob }, es, prev, ov)
      | _, _, _, _, _, _ => none
    else none
  | _ => none

/-- Allocate a `DialogSceneStrategy` object on `jh`. -/
def allocDialogSceneStrategy (jh : Jvm.JvmHeap SceneExt) (wrappedResult : Option SceneModel) :
    Nat × Jvm.JvmHeap SceneExt :=
  jh.alloc (.instance dialogSceneStrategyClassName
    [("wrappedSceneStrategy", .ext (.user (.wrappedStrategy wrappedResult)))])

/-- Allocate an uninitialized `ListDetailPaneScene` object on `jh`. -/
def allocUninitListDetailPaneScene (jh : Jvm.JvmHeap SceneExt) : Nat × Jvm.JvmHeap SceneExt :=
  jh.alloc (.instance listDetailPaneSceneClassName
    [("key", .null),
     ("listEntry", .null),
     ("detailEntry", .null),
     ("previousEntries", .null),
     ("onBackButtonPressed", .null),
     ("entries", .null),
     ("content", .null)])

/-- Allocate a fully initialized `ListDetailPaneScene` object on `jh`. -/
def allocListDetailPaneScene (jh : Jvm.JvmHeap SceneExt) (s : ListDetailPaneSceneModel)
    (contentVal : SceneVal := .null) : Nat × Jvm.JvmHeap SceneExt :=
  jh.alloc (.instance listDetailPaneSceneClassName
    [("key", .str s.key),
     ("listEntry", .ext (.user (.navEntry s.listEntry))),
     ("detailEntry", .ext (.user (.navEntry s.detailEntry))),
     ("previousEntries", .ext (.user (.entryList s.previousEntries))),
     ("onBackButtonPressed", .ext (.user (.onBackFn s.onBackButtonPressed))),
     ("entries", .ext (.user (.entryList s.entries))),
     ("content", contentVal)])

/-- Extract a `List NavEntryModel` from either an abstract `.entryList` value or a real heap
    `java/util/List` / `java/util/ArrayList` backed by an `objArray` (as allocated by native
    `CollectionsKt.listOf`). -/
def extractNavEntryList? (jh : Jvm.JvmHeap SceneExt) : SceneVal → Option (List NavEntryModel)
  | .ext (.user (.entryList es)) => some es
  | .heapRef listAddr =>
    match jh.get? listAddr with
    | some (.instance cls fields) =>
      if cls == "java/util/List" || cls == "java/util/ArrayList" then
        match (fields.find? (fun p => p.1 == "arr")).map Prod.snd with
        | some (.heapRef arrAddr) =>
          match jh.get? arrAddr with
          | some (.objArray _ elems) =>
            elems.toList.mapM fun (v : SceneVal) =>
              match v with
              | .ext (.user (.navEntry e)) => some e
              | _ => none
          | _ => none
        | _ => none
      else none
    | _ => none
  | _ => none

/-- Read a `ListDetailPaneSceneModel` and its `entries` field from a `ListDetailPaneScene`
    instance at `addr`. -/
def readListDetailPaneScene? (jh : Jvm.JvmHeap SceneExt) (addr : Nat) :
    Option (ListDetailPaneSceneModel × List NavEntryModel) :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == listDetailPaneSceneClassName then
      match (fields.find? (fun p => p.1 == "key")).map Prod.snd,
            (fields.find? (fun p => p.1 == "listEntry")).map Prod.snd,
            (fields.find? (fun p => p.1 == "detailEntry")).map Prod.snd,
            (fields.find? (fun p => p.1 == "previousEntries")).map Prod.snd,
            (fields.find? (fun p => p.1 == "onBackButtonPressed")).map Prod.snd,
            (fields.find? (fun p => p.1 == "entries")).map Prod.snd with
      | some (.str k), some (.ext (.user (.navEntry le))), some (.ext (.user (.navEntry de))),
        some prevVal, some (.ext (.user (.onBackFn ob))), some esVal =>
        match extractNavEntryList? jh prevVal, extractNavEntryList? jh esVal with
        | some prev, some es =>
          some ({ key := k, listEntry := le, detailEntry := de,
                  previousEntries := prev, onBackButtonPressed := ob }, es)
        | _, _ => none
      | _, _, _, _, _, _ => none
    else none
  | _ => none

/-- Allocate a `ListDetailSceneStrategy` object on `jh`. -/
def allocListDetailSceneStrategy (jh : Jvm.JvmHeap SceneExt) : Nat × Jvm.JvmHeap SceneExt :=
  jh.alloc (.instance listDetailSceneStrategyClassName [])

/-- Active-group `SceneHeap` for standalone `@Composable` lambda execution. -/
def sceneLambdaInitHeap : SceneHeap :=
  { composer := Compose.startRestartGroup {} 0, user := () }

/-! ### Cross-Method Dispatch Table & Fail-Closed `JvmHooks` -/

/-- Callbacks for cross-method dispatch between lifted scene/strategy `*_prog`s. -/
structure SceneDispatch where
  runDialogSceneInit : Nat → SceneVal → SceneVal → SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ _ _ _ => none
  runDialogSceneGetPreviousEntries : SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (SceneVal × Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ => none
  runDialogSceneCopy : SceneVal → SceneVal → SceneVal → SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (SceneVal × Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ _ _ _ => none
  runListDetailPaneSceneInit : Nat → SceneVal → SceneVal → SceneVal → SceneVal → SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ _ _ _ _ _ => none
  runListDetailPaneSceneCopy : SceneVal → SceneVal → SceneVal → SceneVal → SceneVal → SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (SceneVal × Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ _ _ _ _ _ => none
  runGetSingletonLambda : Jvm.JvmHeap SceneExt → SceneHeap →
    Option (SceneVal × Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ => none
  runContentKeyLambda : String → List SceneVal → SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (SceneVal × Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ _ _ => none
  invokeComposable : String → List SceneVal → List SceneVal →
    Jvm.JvmHeap SceneExt → SceneHeap →
    Option (Jvm.JvmHeap SceneExt × SceneHeap) := fun _ _ _ _ _ => none

/-- Run a composable lambda (`Function2` or `Function3`) on a fresh child-tree `SceneHeap`,
    returning its emitted child `UiNode`s while threading `composer`, `lambdas`, and `jvmHeap`. -/
private def runChildComposableLambda
    (disp : SceneDispatch)
    (lamVal : SceneVal) (extraArgs : List SceneVal)
    (jh : Jvm.JvmHeap SceneExt) (hp : SceneHeap) :
    Option (List UiNode × Jvm.JvmHeap SceneExt × SceneHeap) :=
  match lamVal with
  | .ext (.composableLambda _ target capId arity) | .ext (.lambda target capId arity) =>
    if arity != extraArgs.length then none
    else
      match getLambda? hp capId with
      | some (storedTarget, caps) =>
        if storedTarget == target then
          let childHp : SceneHeap := { hp with frameStack := [], rootNodes := [] }
          match disp.invokeComposable target caps extraArgs jh childHp with
          | some (jh', childHp') =>
            let mergedHp : SceneHeap :=
              { hp with
                composer := childHp'.composer
                lambdas := childHp'.lambdas
                nextLambdaId := childHp'.nextLambdaId
                nextInteractionSourceId := childHp'.nextInteractionSourceId }
            some (childHp'.rootNodes, jh', mergedHp)
          | none => none
        else none
      | none => none
  | _ => none

/-- Compact O(1) descriptor-arity table for the methods and `LambdaMetafactory` sites used by
    `DialogScene`, `DialogSceneStrategy`, `ListDetailPaneScene`, `ListDetailSceneStrategy`, and
    `ComposableSingletons$ListDetailSceneStrategyKt`. -/
def sceneDescArity (cls method desc : String) : Option Nat :=
  if cls == "<invokedynamic-packed>" then
    match desc with
    | "()Lkotlin/jvm/functions/Function1;" => some 1
    | "()Lkotlin/jvm/functions/Function3;" => some 3
    | "(Lcom/alexvanyo/composelife/ui/mobile/component/DialogScene;)Lkotlin/jvm/functions/Function2;" => some 18
    | "(Lcom/alexvanyo/composelife/ui/mobile/component/DialogScene;)Lkotlin/jvm/functions/Function3;" => some 19
    | "(Lcom/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene;)Lkotlin/jvm/functions/Function2;" => some 18
    | _ => none
  else match method with
  | "isTraceInProgress" | "traceEventEnd" | "rememberedValue" | "skipToGroupEnd" | "getEmpty"
  | "getContentKey" | "hashCode" | "getMetadata" | "getContent" | "getEntries" | "getKey"
  | "getPreviousEntries" | "getValue" | "getOnBack" | "getLambda$-1588483373$ComposeLife_ui_mobile"
  | "isDetailVisible" | "isDialog" | "isListVisible" | "getLocalSharedTransitionScope"
  | "iterator" | "isEmpty" | "hasNext" | "next" | "size" => some 0
  | "changed" | "updateRememberedValue" | "sourceInformationMarkerEnd" | "provides"
  | "onRemove" | "getNavigationEntry" | "then" | "valueOf" | "lastOrNull" | "listOf" => some 1
  | "shouldExecute" | "sourceInformation" | "Content" | "calculateScene"
  | "dropLast" | "getOrNull" | "invoke" | "areEqual" | "checkNotNull" | "checkNotNullParameter" => some 2
  | "sourceInformationMarkerStart" | "composableLambdaInstance" => some 3
  | "traceEventStart" | "CompositionLocalProvider" => some 4
  | "SharedTransitionLayout" | "rememberComposableLambda" => some 5
  | "PlatformEdgeToEdgeDialog" => some 6
  | "ListDetailPaneScaffold" => some 9
  | "AnimatedContent" => some 13
  | "<init>" =>
    if cls == dialogSceneClassName then some 3
    else if cls == listDetailPaneSceneClassName then some 5
    else if cls == "com/alexvanyo/composelife/ui/util/TargetState$Single" then some 1
    else some 0
  | "copy" =>
    if cls == dialogSceneClassName then some 3
    else if cls == listDetailPaneSceneClassName then some 5
    else none
  | _ => none

/-- Fail-closed Compose + Navigation3 JVM hooks for scene strategy verification. -/
def mkSceneHooks
    (descArity : String → String → String → Option Nat := sceneDescArity)
    (disp : SceneDispatch := {}) :
    Jvm.JvmHooks SceneExt SceneHeap :=
  let base : Jvm.JvmHooks SceneExt SceneHeap := mkComposeHooks
    (isSubtypeOf := sceneIsSubtypeOf)
    (descArity := descArity)
    (userEqualsModeled := fun
      | .navEntry _ | .entryList _ | .scene _ | .onBackFn _ | .composableSingletonsListDetail => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .composableSingletonsListDetail, .composableSingletonsListDetail => some true
      | _, _ => none)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .navEntry _, "androidx/navigation3/runtime/NavEntry" => true
      | .backstackEntry _, "com/alexvanyo/composelife/navigation/BackstackEntry" => true
      | .entryValue e, c =>
        (c == dialogableEntryInterfaceName && e.dialogable.isSome) ||
        (c == listEntryInterfaceName && e.listVisible.isSome) ||
        (c == detailEntryInterfaceName && e.detailVisible.isSome)
      | .entryList _, "java/util/List"
      | .entryList _, "java/util/Collection"
      | .entryList _, "java/lang/Iterable" => true
      | .scene _, "androidx/navigation3/scene/Scene" => true
      | .wrappedStrategy _, "com/alexvanyo/composelife/navigation3/scene/SceneStrategy" => true
      | .chainedStrategy _ _, "com/alexvanyo/composelife/navigation3/scene/SceneStrategy" => true
      | .strategyScope _, "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope" => true
      | .onBackFn _, "kotlin/jvm/functions/Function0" => true
      | .sceneContentFn _, "kotlin/jvm/functions/Function2" => true
      | .targetStateSingle _, "com/alexvanyo/composelife/ui/util/TargetState$Single"
      | .targetStateSingle _, "com/alexvanyo/composelife/ui/util/TargetState" => true
      | .composableSingletonsListDetail, c => c == composableSingletonsListDetailClassName
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .navEntry _, "androidx/navigation3/runtime/NavEntry"
      | .backstackEntry _, "com/alexvanyo/composelife/navigation/BackstackEntry"
      | .entryList _, "java/util/List"
      | .entryList _, "java/util/Collection"
      | .entryList _, "java/lang/Iterable"
      | .scene _, "androidx/navigation3/scene/Scene"
      | .wrappedStrategy _, "com/alexvanyo/composelife/navigation3/scene/SceneStrategy"
      | .chainedStrategy _ _, "com/alexvanyo/composelife/navigation3/scene/SceneStrategy"
      | .strategyScope _, "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope"
      | .onBackFn _, "kotlin/jvm/functions/Function0"
      | .sceneContentFn _, "kotlin/jvm/functions/Function2"
      | .sharedTransitionScope, "androidx/compose/animation/SharedTransitionScope"
      | .targetStateSingle _, "com/alexvanyo/composelife/ui/util/TargetState$Single"
      | .targetStateSingle _, "com/alexvanyo/composelife/ui/util/TargetState" =>
        some (.ext (.user u))
      | .entryValue e, c =>
        if (c == dialogableEntryInterfaceName && e.dialogable.isSome) ||
           (c == listEntryInterfaceName && e.listVisible.isSome) ||
           (c == detailEntryInterfaceName && e.detailVisible.isSome) then
          some (.ext (.user u))
        else none
      | .composableSingletonsListDetail, c =>
        if c == composableSingletonsListDetailClassName then some (.ext (.user u)) else none
      | _, _ => none)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "androidx/compose/runtime/ProvidedValue", "$stable" => some (.i32 8)
      | "com/alexvanyo/composelife/ui/util/TargetState$Single", "$stable" => some (.i32 8)
      | c, "INSTANCE" =>
        if c == composableSingletonsListDetailClassName then
          some (.ext (.user .composableSingletonsListDetail))
        else none
      | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | c, "<init>", [.allocRef c'] =>
        if c == composableSingletonsListDetailClassName && c' == composableSingletonsListDetailClassName then
          some (some (.ext (.user .composableSingletonsListDetail)), st.jvmHeap, st.heap)
        else none
      | c, "<init>", [.allocRef c', k, ws, ob] =>
        if c == dialogSceneClassName && c' == dialogSceneClassName then
          let (addr, jh1) := allocUninitDialogScene st.jvmHeap
          (disp.runDialogSceneInit addr k ws ob jh1 st.heap).map fun (jh2, hp2) =>
            (some (.heapRef addr), jh2, hp2)
        else none
      | c, "<init>", [.allocRef c', k, le, de, prev, ob] =>
        if c == listDetailPaneSceneClassName && c' == listDetailPaneSceneClassName then
          let (addr, jh1) := allocUninitListDetailPaneScene st.jvmHeap
          (disp.runListDetailPaneSceneInit addr k le de prev ob jh1 st.heap).map fun (jh2, hp2) =>
            (some (.heapRef addr), jh2, hp2)
        else none
      | "com/alexvanyo/composelife/ui/util/TargetState$Single", "<init>",
          [.allocRef "com/alexvanyo/composelife/ui/util/TargetState$Single", .ext (.user (.navEntry e))] =>
        some (some (.ext (.user (.targetStateSingle e))), st.jvmHeap, st.heap)
      | "androidx/navigation3/scene/OverlayScene", "onRemove",
          [.heapRef addr, .ext (.user (.continuation _))] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if sceneIsSubtypeOf c overlaySceneInterfaceName then
            some (some (.ext .unitObj), st.jvmHeap, st.heap)
          else none
        | _ => none
      | "androidx/navigation3/scene/OverlayScene", "getMetadata", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if sceneIsSubtypeOf c overlaySceneInterfaceName then
            some (some (.ext (.user (.metadataMap "empty"))), st.jvmHeap, st.heap)
          else none
        | _ => none
      | "androidx/navigation3/scene/Scene", "getMetadata", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if sceneIsSubtypeOf c sceneInterfaceName then
            some (some (.ext (.user (.metadataMap "empty"))), st.jvmHeap, st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", "then",
          [.heapRef addr, .ext (.user (.wrappedStrategy _))] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if sceneIsSubtypeOf c sceneStrategyInterfaceName then
            some (some (.ext (.user (.chainedStrategy c "other"))), st.jvmHeap, st.heap)
          else none
        | _ => none
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "java/lang/Object", "hashCode", [.str s] =>
        some (some (.i32 (sceneHashString s)), st.jvmHeap, st.heap)
      | "java/lang/Object", "hashCode", [.ext (.user (.scene s))] =>
        some (some (.i32 (sceneHashScene s)), st.jvmHeap, st.heap)
      | "java/lang/Object", "hashCode", [.ext (.user (.onBackFn tag))] =>
        some (some (.i32 (sceneHashOnBack tag)), st.jvmHeap, st.heap)
      | "java/lang/Object", "hashCode", [.ext (.user (.entryList es))] =>
        some (some (.i32 (sceneHashEntries es)), st.jvmHeap, st.heap)
      | "androidx/navigation3/runtime/NavEntry", "hashCode", [.ext (.user (.navEntry e))] =>
        some (some (.i32 (sceneHashEntry e)), st.jvmHeap, st.heap)
      | "androidx/navigation3/runtime/NavEntry", "getContentKey", [.ext (.user (.navEntry e))] =>
        some (some (.str e.contentKey), st.jvmHeap, st.heap)
      | "androidx/navigation3/runtime/NavEntry", "Content",
          [.ext (.user (.navEntry e)), .ext .composer, .i32 _] =>
        let hp' := e.contentUi.foldl emitNode st.heap
        some (none, st.jvmHeap, hp')
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue",
          [.ext (.user (.backstackEntry e))] =>
        some (some (.ext (.user (.entryValue e))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope", "getOnBack",
          [.ext (.user (.strategyScope tag))] =>
        some (some (.ext (.user (.onBackFn tag))), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/ProvidableCompositionLocal", "provides",
          [.ext (.user (.compositionLocal name)), val] =>
        let tag? : Option String :=
          match val with
          | .null => some "null"
          | .str s => some s
          | _ => none
        tag?.map fun tag =>
          (some (.ext (.user (.providedValue name tag))), st.jvmHeap, st.heap)
      | c, "getPreviousEntries", [recv] =>
        if c == dialogSceneClassName then
          (disp.runDialogSceneGetPreviousEntries recv st.jvmHeap st.heap).map fun (v, jh', hp') =>
            (some v, jh', hp')
        else none
      | c, "copy", [recv, k, ws, ob] =>
        if c == dialogSceneClassName then
          (disp.runDialogSceneCopy recv k ws ob st.jvmHeap st.heap).map fun (v, jh', hp') =>
            (some v, jh', hp')
        else none
      | c, "copy", [recv, k, le, de, prev, ob] =>
        if c == listDetailPaneSceneClassName then
          (disp.runListDetailPaneSceneCopy recv k le de prev ob st.jvmHeap st.heap).map fun (v, jh', hp') =>
            (some v, jh', hp')
        else none
      | c, "getLambda$-1588483373$ComposeLife_ui_mobile", [.ext (.user .composableSingletonsListDetail)] =>
        if c == composableSingletonsListDetailClassName then
          (disp.runGetSingletonLambda st.jvmHeap st.heap).map fun (v, jh', hp') =>
            (some v, jh', hp')
        else none
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/navigation3/scene/Scene", "getKey", [.ext (.user (.scene s))] =>
        some (some (.str s.key), st.jvmHeap, st.heap)
      | "androidx/navigation3/scene/Scene", "getEntries", [.ext (.user (.scene s))] =>
        some (some (.ext (.user (.entryList s.entries))), st.jvmHeap, st.heap)
      | "androidx/navigation3/scene/Scene", "getPreviousEntries", [.ext (.user (.scene s))] =>
        some (some (.ext (.user (.entryList s.previousEntries))), st.jvmHeap, st.heap)
      | "androidx/navigation3/scene/Scene", "getContent", [.ext (.user (.scene s))] =>
        some (some (.ext (.user (.sceneContentFn s))), st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function2", "invoke",
          [.ext (.user (.sceneContentFn s)), .ext .composer, .boxedInt _] =>
        let hp' := s.contentUi.foldl emitNode st.heap
        some (some (.ext .unitObj), st.jvmHeap, hp')
      | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", "calculateScene",
          [.ext (.user (.wrappedStrategy res)), .ext (.user (.strategyScope _)), .ext (.user (.entryList _))] =>
        let ret : SceneVal := match res with
          | some s => .ext (.user (.scene s))
          | none => .null
        some (some ret, st.jvmHeap, st.heap)
      | "java/util/Collection", "isEmpty", [.ext (.user (.entryList es))] =>
        some (some (.i32 (if es.isEmpty then 1 else 0)), st.jvmHeap, st.heap)
      | "java/lang/Iterable", "iterator", [.ext (.user (.entryList es))] =>
        let (iterAddr, jh') := st.jvmHeap.alloc (.instance navEntryIteratorClassName
          [("remaining", .ext (.user (.entryList es)))])
        some (some (.heapRef iterAddr), jh', st.heap)
      | "java/util/Iterator", "hasNext", [.heapRef iterAddr] =>
        match st.jvmHeap.get? iterAddr with
        | some (.instance cls [("remaining", .ext (.user (.entryList rem)))]) =>
          if cls == navEntryIteratorClassName then
            some (some (.i32 (if rem.isEmpty then 0 else 1)), st.jvmHeap, st.heap)
          else none
        | _ => none
      | "java/util/Iterator", "next", [.heapRef iterAddr] =>
        match st.jvmHeap.get? iterAddr with
        | some (.instance cls [("remaining", .ext (.user (.entryList (e :: rest))))]) =>
          if cls == navEntryIteratorClassName then
            let jh' := st.jvmHeap.set iterAddr
              (.instance navEntryIteratorClassName [("remaining", .ext (.user (.entryList rest)))])
            some (some (.ext (.user (.navEntry e))), jh', st.heap)
          else none
        | _ => none
      | c, "isDialog", [.ext (.user (.entryValue e))] =>
        if c == dialogableEntryInterfaceName then
          e.dialogable.map fun b => (some (.i32 (if b then 1 else 0)), st.jvmHeap, st.heap)
        else none
      | c, "isListVisible", [.ext (.user (.entryValue e))] =>
        if c == listEntryInterfaceName then
          e.listVisible.map fun b => (some (.i32 (if b then 1 else 0)), st.jvmHeap, st.heap)
        else none
      | c, "isDetailVisible", [.ext (.user (.entryValue e))] =>
        if c == detailEntryInterfaceName then
          e.detailVisible.map fun b => (some (.i32 (if b then 1 else 0)), st.jvmHeap, st.heap)
        else none
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/navigation/DecoratedNavEntriesKt", "getNavigationEntry",
          [.ext (.user (.navEntry e))] =>
        some (some (.ext (.user (.backstackEntry e))), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "listOf", [.heapRef arrAddr] =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          (elems.toList.mapM fun (v : SceneVal) =>
            match v with
            | .ext (.user (.navEntry e)) => some e
            | _ => none).map fun es =>
            (some (.ext (.user (.entryList es))), st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/collections/CollectionsKt", "lastOrNull", [.ext (.user (.entryList es))] =>
        let ret : SceneVal := match es.getLast? with
          | some e => .ext (.user (.navEntry e))
          | none => .null
        some (some ret, st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "getOrNull",
          [.ext (.user (.entryList es)), .i32 idx] =>
        let ret : SceneVal :=
          if idx.toBitVec.slt 0#32 then .null
          else match es[idx.toNat]? with
          | some e => .ext (.user (.navEntry e))
          | none => .null
        some (some ret, st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "dropLast",
          [.ext (.user (.entryList es)), .i32 n] =>
        if n.toBitVec.slt 0#32 then none
        else some (some (.ext (.user (.entryList (dropLastEntries es n.toNat)))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt",
          "getLocalSharedTransitionScope", [] =>
        some (some (.ext (.user (.compositionLocal "LocalSharedTransitionScope"))), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/CompositionLocalKt", "CompositionLocalProvider",
          [.ext (.user (.providedValue localName valTag)), contentLam, .ext .composer, .i32 _] =>
        (runChildComposableLambda disp contentLam [.ext .composer, .i32 0] st.jvmHeap st.heap).map
          fun (children, jh', hp') =>
            let node := UiNode.custom "CompositionLocalProvider" [(localName, valTag)] [] children
            (none, jh', emitNode hp' node)
      | "androidx/compose/animation/SharedTransitionScopeKt", "SharedTransitionLayout",
          [_, contentLam, .ext .composer, .i32 _, .i32 _] =>
        (runChildComposableLambda disp contentLam
            [.ext (.user .sharedTransitionScope), .ext .composer, .i32 0] st.jvmHeap st.heap).map
          fun (children, jh', hp') =>
            let node := UiNode.custom "SharedTransitionLayout" [] [] children
            (none, jh', emitNode hp' node)
      | "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt", "PlatformEdgeToEdgeDialog",
          [.ext (.user (.onBackFn onBackTag)), _, contentLam, .ext .composer, .i32 _, .i32 _] =>
        (runChildComposableLambda disp contentLam [.ext .composer, .i32 0] st.jvmHeap st.heap).map
          fun (children, jh', hp') =>
            let node := UiNode.custom "PlatformEdgeToEdgeDialog" [("onDismissRequest", onBackTag)] [] children
            (none, jh', emitNode hp' node)
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetStateSingle detailEntry)), _, _, _, _, _, animVal,
           .ext (.lambda keyTarget keyCapId 1), .str label, contentLam, .ext .composer,
           .i32 _, .i32 _] =>
        match extractBool? animVal, getLambda? st.heap keyCapId with
        | some animBool, some (storedKeyTarget, keyCaps) =>
          if storedKeyTarget == keyTarget then
            match disp.runContentKeyLambda keyTarget keyCaps (.ext (.user (.navEntry detailEntry)))
                st.jvmHeap st.heap with
            | some (.str keyStr, jh1, hp1) =>
              (runChildComposableLambda disp contentLam
                  [.ext (.user (.navEntry detailEntry)), .ext .composer, .i32 0] jh1 hp1).map
                fun (children, jh2, hp2) =>
                  let node := UiNode.custom "AnimatedContent"
                    [ ("targetState", s!"Single({detailEntry.contentKey})"),
                      ("contentKey", keyStr),
                      ("animateInternalContentSizeChanges", if animBool then "true" else "false"),
                      ("label", label) ]
                    [] children
                  (none, jh2, emitNode hp2 node)
            | _ => none
          else none
        | _, _ => none
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt",
          "ListDetailPaneScaffold",
          [showListVal, showDetailVal, listLam, detailLam, .ext (.user (.onBackFn onBackTag)),
           _, .ext .composer, .i32 _, .i32 _] =>
        match extractBool? showListVal, extractBool? showDetailVal with
        | some showList, some showDetail =>
          match runChildComposableLambda disp listLam [.ext .composer, .i32 0] st.jvmHeap st.heap with
          | some (listChildren, jh1, hp1) =>
            (runChildComposableLambda disp detailLam [.ext .composer, .i32 0] jh1 hp1).map
              fun (detailChildren, jh2, hp2) =>
                let node := UiNode.custom "ListDetailPaneScaffold"
                  [ ("showList", if showList then "true" else "false"),
                    ("showDetail", if showDetail then "true" else "false"),
                    ("onBackButtonPressed", onBackTag) ]
                  []
                  [ UiNode.custom "ListPane" [] [] listChildren,
                    UiNode.custom "DetailPane" [] [] detailChildren ]
                (none, jh2, emitNode hp2 node)
          | none => none
        | _, _ => none
      | _, _, _ => none)
    (invokeComposableLambda := disp.invokeComposable)
  { base with
    stepInvokeInterface := fun st cls method desc =>
      if cls == "java/util/List" && method == "size" && desc == "()I" then
        match st.stack with
        | .ext (.user (.entryList es)) :: rest =>
          if es.length < 2 ^ 31 then
            .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat es.length) :: rest })
          else .inr none
        | _ => .inr none
      else base.stepInvokeInterface st cls method desc
    formatConcatArgExt := fun _ _ (v : SceneVal) =>
      match v with
      | .ext (.user (.scene s)) => some (sceneFormatScene s)
      | .ext (.user (.onBackFn tag)) => some (sceneFormatOnBack tag)
      | .ext (.user (.navEntry e)) => some (sceneFormatEntry e)
      | .ext (.user (.entryList es)) => some (sceneFormatEntries es)
      | _ => none }

/-! ### Bounded Prefix Stepper Supporting `ifnonnull` -/

/-- Execute `Jvm.runJvmResFast` instructions from `pc` until `pc == stopPc`. -/
def stepSceneUntil {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    Nat → List Jvm.JvmInstr → Nat → List Jvm.JvmInstr → Jvm.JvmState Ext Heap →
    Option (Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, instrs, st =>
    if pc == stopPc then some (fuel + 1, instrs, st)
    else match instrs with
    | [] => none
    | .goto target :: _ =>
      stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target }
    | .ifeq target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | some false => stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .ifne target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | .ifnull target :: rest =>
      match st.stack with
      | v :: srest =>
        if v.isNull then stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        else stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
      | _ => none
    | .ifnonnull target :: rest =>
      match st.stack with
      | v :: srest =>
        if !v.isNull then stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        else stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
      | _ => none
    | .if_icmpeq target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va == vb then stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_icmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va != vb then stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_acmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => stepSceneUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepSceneUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | instr :: rest =>
      if Jvm.isBranchInstr instr then none
      else match instr with
      | .i2l => none
      | _ =>
        match Jvm.stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc == pc + 1 then stepSceneUntil hooks stopPc fuel prog (pc + 1) rest st'
          else none
        | _ => none

theorem runJvmResFast_of_stepSceneUntil {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    ∀ (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
      (st : Jvm.JvmState Ext Heap)
      (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : Jvm.JvmState Ext Heap),
      stepSceneUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc instrs' st'
  | 0, _, _, _, _, _, _, _, h => by simp [stepSceneUntil] at h
  | fuel + 1, prog, pc, instrs, st, rem, instrs', st', h => by
    unfold stepSceneUntil at h
    split at h
    · rename_i heq
      have hpc : pc = stopPc := by simpa using heq
      injection h with h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      subst hpc
      rfl
    · split at h
      · simp at h
      · rename_i target _
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target)
          { st with pc := target } rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          split at h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hn : v.isNull with
          | true =>
            simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
          | false =>
            simp only [hn, Bool.not_false, ↓reduceIte] at h ⊢
            exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i heq; simp only [heq, ↓reduceIte]
                  exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
                · rename_i hne; simp only [hne]
                  exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                by_cases hcmp : (va == vb) = true
                · simp only [bne, hcmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
                · have hcmpF : (va == vb) = false := Bool.eq_false_iff.mpr hcmp
                  simp only [bne, hcmpF, Bool.not_false, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases hr : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
            | none => simp [hr] at h
            | some eq =>
              simp only [hr] at h ⊢
              cases eq with
              | true => exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
              | false => exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i instr rest _ _ _ _ _ _ _ _
        split at h
        · simp at h
        · rename_i hnb
          have hbr : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hnb
          split at h
          · simp at h
          · rename_i hni2l
            cases hs : Jvm.stepInstr hooks instr { st with pc := pc } with
            | inr _ => simp [hs] at h
            | inl o =>
              cases o with
              | none => simp [hs] at h
              | some st1 =>
                simp only [hs] at h
                split at h
                · rename_i hpc1
                  have hpc1' : st1.pc = pc + 1 := by simpa using hpc1
                  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) hbr (fun h2 => hni2l h2.1) hs hpc1']
                  exact runJvmResFast_of_stepSceneUntil hooks stopPc fuel prog (pc + 1) rest st1 rem instrs' st' h
                · simp at h

theorem stepSceneUntil_add_fuel {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    ∀ (k extra : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
      (st : Jvm.JvmState Ext Heap) (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : Jvm.JvmState Ext Heap),
      stepSceneUntil hooks stopPc k prog pc instrs st = some (rem, instrs', st') →
      stepSceneUntil hooks stopPc (extra + k) prog pc instrs st = some (extra + rem, instrs', st')
  | 0, _, _, _, _, _, _, _, _, h => by simp [stepSceneUntil] at h
  | k + 1, extra, prog, pc, instrs, st, rem, instrs', st', h => by
    have hEq : extra + (k + 1) = (extra + k) + 1 := by omega
    rw [hEq]
    unfold stepSceneUntil at h ⊢
    split at h
    · rename_i hpc
      simp only [hpc, ↓reduceIte]
      injection h with h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      simp [Nat.add_assoc]
    · rename_i hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split at h
      · simp at h
      · exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b <;> exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b <;> exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hn : v.isNull with
          | true =>
            simp only [hn, ↓reduceIte] at h ⊢
            exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
          | false =>
            simp only [hn, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hn : v.isNull with
          | true =>
            simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
          | false =>
            simp only [hn, Bool.not_false, ↓reduceIte] at h ⊢
            exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i hc; simp only [hc, ↓reduceIte]
                  exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
                · rename_i hc; simp only [hc]
                  exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i hc; simp only [hc, ↓reduceIte]
                  exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
                · rename_i hc; simp only [hc]
                  exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases hr : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
            | none => simp [hr] at h
            | some eq =>
              simp only [hr] at h ⊢
              cases eq <;> exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
      · rename_i instr rest _ _ _ _ _ _ _ _
        split at h
        · simp at h
        · rename_i hnb
          simp only [hnb]
          split at h
          · simp at h
          · cases hs : Jvm.stepInstr hooks instr { st with pc := pc } with
            | inr _ => simp [hs] at h
            | inl o =>
              cases o with
              | none => simp [hs] at h
              | some st1 =>
                simp only [hs] at h ⊢
                split at h
                · rename_i hpc1; simp only [hpc1, ↓reduceIte]
                  exact stepSceneUntil_add_fuel hooks stopPc k extra prog _ _ _ rem instrs' st' h
                · simp at h

end UiMobile.SceneStrategiesJvmSemantics
