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
import ComposeLife.UiApp.ComposeLifeAppMasterModel
import ComposeLife.UiApp.NavigationModel
import ComposeLife.UiSettings.Model
import ComposeLife.Preferences.Model
import ComposeLife.ResourceState.Model

namespace UiApp.KotlinJvmVerification

open UiApp.KotlinJvmBytecode
open ComposeLife.UiApp.MasterModel
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiSettings.Model
open Preferences.Model
open ResourceState.Model

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ### Domain Extension & Heap for `ComposeLifeAppUi*`, `ComposeLifeAppUiWithLoadedPreferences*`, and `ComposeLifeAppKt` -/

structure CaeScene where
  clsTag : String
  keyTag : String
  deriving DecidableEq, Repr

structure CaeNavEventInfo where
  sceneCls : String
  sceneKey : String
  deriving DecidableEq, Repr

inductive CaeTransitionState where
  | idle
  | inProgress (progress : UInt32)
  deriving DecidableEq, Repr

inductive CaeSceneStrategy where
  | singlePane
  | listDetail
  | chain (first second : CaeSceneStrategy)
  | dialog (inner : CaeSceneStrategy)
  deriving DecidableEq, Repr

inductive CaeUiEvent where
  | surface (modifierTag : String) (bodyTag : String)
  | lookaheadScope (bodyTag : String)
  | updateTransition (label : String)
  | crossfade (hasContentKey : Bool) (bodyTag : String)
  | circularProgressIndicator
  | reportDrawn
  | composeLifeAppUiWithLoadedPrefs (loadedStateId : Nat)
  | composeLifeAppUiDelegated (hasExplicitState : Bool) (modifierTag : String)
  | composeLifeAppUiWithLoadedPrefsDelegated (modifierTag : String)
  | sharedTransitionLayout (modifierTag : String)
  | compositionLocalProvider (providedScope : String)
  | cellUniversePane (wscId : Nat)
  | fullscreenSettingsListPane
      (category : SettingsCategoryModel)
      (isListVisible isDetailVisible isDialog : Bool)
  | fullscreenSettingsDetailPane
      (category : SettingsCategoryModel)
      (scrollTarget : Option SettingModel)
      (isListVisible isDetailVisible isDialog : Bool)
  | deserializationInfoPane (resultId : Nat) (isDialog : Bool)
  | rememberSceneState (strategy : CaeSceneStrategy)
  | navigationBackHandler
      (currentInfo : CaeNavEventInfo)
      (backInfo : List CaeNavEventInfo)
      (isBackEnabled : Bool)
  | materialPredictiveNavDisplay
      (transitionState : CaeTransitionState)
      (clipUsingWindowShape : Bool)
  | rememberComposeLifeAppStateCalled
  | rememberMutableBackstack (initDestIsCellUniverse : Bool) (initPrevIsNull : Bool)
  deriving DecidableEq, Repr

inductive CaeExt where
  | prefs (res : ResourceState LoadedPreferencesModel)
  | resFailure (t : ThrowableModel)
  | resLoading
  | resSuccess (p : LoadedPreferencesModel)
  | loadedPrefs (p : LoadedPreferencesModel)
  | prefsHolder (p : LoadedPreferencesModel)
  | statePrefs (p : LoadedPreferencesModel)
  | uiGraph (id : Nat)
  | uiWithLoadedGraph (p : LoadedPreferencesModel)
  | windowSizeClass (id : Nat)
  | appError
  | appLoading
  | appLoaded (id : Nat) (canNavigateBack : Bool)
  | cellUniversePane (id : Nat)
  | detailPane (id : Nat)
  | appUiWithLoadedObj (id : Nat)
  | navBackstackState (id : Nat)
  | navController (currentEntryId : Nat)
  | uuid (id : Nat)
  | serializer (tag : String)
  | entryList (entryAddr : Nat)
  | uiNavDest (dest : AppUiNavDest)
  | backstackEntry (dest : AppUiNavDest)
  | navEntriesList
  | navCellUniverse
  | navSurrogateFun
  | sceneStrategy (s : CaeSceneStrategy)
  | scene (s : CaeScene)
  | sceneList (xs : List CaeScene)
  | sceneIter (xs : List CaeScene)
  | sceneState (current : CaeScene) (previous : List CaeScene)
  | navEventDispatcherOwner
      (id : Nat)
      (history : List CaeNavEventInfo)
      (currentIndex : UInt32)
      (trans : CaeTransitionState)
  | navEventDispatcher
      (id : Nat)
      (history : List CaeNavEventInfo)
      (currentIndex : UInt32)
      (trans : CaeTransitionState)
  | historyFlow (history : List CaeNavEventInfo) (currentIndex : UInt32)
  | transFlow (trans : CaeTransitionState)
  | stateHistory (history : List CaeNavEventInfo) (currentIndex : UInt32)
  | stateTrans (trans : CaeTransitionState)
  | navEventHistory (history : List CaeNavEventInfo) (currentIndex : UInt32)
  | navEventInfo (info : CaeNavEventInfo)
  | navEventInfoList (xs : List CaeNavEventInfo)
  | navEventState (cur : CaeNavEventInfo) (back : List CaeNavEventInfo)
  | transState (t : CaeTransitionState)
  | kclass (name : String)
  | transitionObj (label : String)
  | sharedTransScope (tag : String)
  | provCompLocal (tag : String)
  | providedVal (tag : String)
  | modifier (tag : String)
  | alignment (tag : String)
  | measurePolicy (tag : String)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | fn3 (tag : String)
  | provider (kind : String) (id : Nat)
  | composer
  | composerEmpty
  | applier
  | compLocalMap
  | scopeUpdateScope
  | boxScopeInstance
  | unitObj
  | sentinel (id : Nat)

structure CaeHeap where
  uiEvents : List CaeUiEvent := []
  updateScopeRegistered : Bool := false
  rememberedAppState : Option (Jvm.JvmVal CaeExt) := none
  lastSurfaceAppState : Option (Jvm.JvmVal CaeExt) := none
  dispatcherOwner : Option (Jvm.JvmVal CaeExt) := none
  defaultScene : CaeScene := { clsTag := "SinglePaneScene", keyTag := "CellUniverse" }
  defaultPreviousScenes : List CaeScene := []
  deriving Inhabited

abbrev CaeVal := Jvm.JvmVal CaeExt
abbrev CaeState := Jvm.JvmState CaeExt CaeHeap

def caeInit (locals : List (Nat × CaeVal))
    (jh : Jvm.JvmHeap CaeExt := {})
    (hp : CaeHeap := {}) : CaeState :=
  Jvm.initJvmState locals .null hp jh

private def caeClsAppUi : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi"
private def caeClsAppUiFactory : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi$MetroFactory"
private def caeClsAppUiFactoryComp : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi$MetroFactory$Companion"
private def caeClsAppUiLoaded : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences"
private def caeClsAppUiLoadedFactory : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences$MetroFactory"
private def caeClsAppUiLoadedFactoryComp : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences$MetroFactory$Companion"
private def caeClsNavEventInfo : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo"
private def caeClsPrefsHolderAnon : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$preferencesHolder$1$1"
private def caeClsAppStateAnon : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$3$1"
private def caeClsDialogStrategy : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy"
private def caeClsListDetailStrategy : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy"
private def caeClsSinglePaneStrategy : String :=
  "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy"
private def caeClsRef1111 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$1$1"
private def caeClsRef1121 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$2$1"
private def caeClsRef1131 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$3$1"
private def caeClsRef121 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$2$1"
private def caeClsRef131 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$3$1"
private def caeClsRef141 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$4$1"
private def caeClsRef151 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$5$1"
private def caeClsRefScene11 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$sceneState$1$1"
private def caeClsRefBack21 : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$2$1"

private def caeIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "java/util/List" => sub == "java/util/ArrayList" || sub == "java/util/List"
  | "java/util/Collection" =>
    sub == "java/util/ArrayList" || sub == "java/util/Collection" || sub == "java/util/List"
  | "java/lang/Iterable" =>
    sub == "java/util/ArrayList" || sub == "java/lang/Iterable" ||
    sub == "java/util/Collection" || sub == "java/util/List"
  | "androidx/navigationevent/NavigationEventInfo" =>
    sub == caeClsNavEventInfo || sub == sup
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy" =>
    sub == caeClsDialogStrategy || sub == caeClsListDetailStrategy ||
    sub == caeClsSinglePaneStrategy || sub == sup
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
    sub == caeClsPrefsHolderAnon || sub == sup
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState" =>
    sub == caeClsAppStateAnon || sub == sup
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences" =>
    sub == caeClsAppStateAnon || sub == sup
  | "kotlin/reflect/KFunction" =>
    sub == caeClsRef1111 || sub == caeClsRef1121 || sub == caeClsRef1131 ||
    sub == caeClsRef121 || sub == caeClsRef131 || sub == caeClsRef141 ||
    sub == caeClsRef151 || sub == caeClsRefScene11 || sub == caeClsRefBack21
  | "kotlin/jvm/functions/Function0" =>
    sub == caeClsRef1111 || sub == caeClsRef131 || sub == caeClsRef141 ||
    sub == caeClsRef151 || sub == caeClsRefScene11 || sub == caeClsRefBack21
  | "kotlin/jvm/functions/Function1" =>
    sub == caeClsRef1121 || sub == caeClsRef1131 || sub == caeClsRef121
  | _ => sub == sup

private def caeExtInstanceOf (cls : String) (ext : CaeExt) : Bool :=
  match cls, ext with
  | "java/lang/Object", _ => true
  | "androidx/compose/runtime/Applier", .applier => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure", .resFailure _ => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", .resSuccess _ => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo", .navEventInfo _ => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences", .appLoaded _ _ => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse", .uiNavDest .cellUniverse => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
    .uiNavDest (.fullscreenSettingsList _ _ _ _) => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
    .uiNavDest (.fullscreenSettingsDetail _ _ _ _ _) => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo",
    .uiNavDest (.deserializationInfo _ _) => true
  | _, _ => false

private def caeExtCheckCast (cls : String) (ext : CaeExt) : Option CaeVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "androidx/compose/ui/Modifier", .modifier _ => some (.ext ext)
  | "androidx/compose/foundation/layout/BoxScope", .boxScopeInstance => some (.ext ext)
  | "androidx/navigation3/scene/Scene", .scene _ => some (.ext ext)
  | "androidx/navigationevent/NavigationEventHistory", .navEventHistory _ _ => some (.ext ext)
  | "androidx/navigationevent/NavigationEventInfo", .navEventInfo _ => some (.ext ext)
  | "androidx/navigationevent/NavigationEventTransitionState", .transState _ => some (.ext ext)
  | "com/alexvanyo/composelife/navigation/BackstackState", .navController _ => some (.ext ext)
  | "com/alexvanyo/composelife/navigation/BackstackState", .navBackstackState _ => some (.ext ext)
  | "com/alexvanyo/composelife/navigation/NavigationState", .navBackstackState _ => some (.ext ext)
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", .sceneStrategy _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .prefs _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", .loadedPrefs _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", .prefsHolder _ => some (.ext ext)
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", .resSuccess _ => some (.ext ext)
  | "com/alexvanyo/composelife/scopes/UiGraph", .uiGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/CellUniversePane", .cellUniversePane _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo", .navEventInfo _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState", .appError => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState", .appLoading => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState", .appLoaded _ _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences", .appLoaded _ _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation", .uiNavDest _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo",
    .uiNavDest (.deserializationInfo _ _) => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph", .uiWithLoadedGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph$Factory", .uiGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane", .detailPane _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState",
    .uiNavDest (.fullscreenSettingsDetail _ _ _ _ _) => some (.ext ext)
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState",
    .uiNavDest (.fullscreenSettingsList _ _ _ _) => some (.ext ext)
  | "java/lang/Iterable", .sceneList _ => some (.ext ext)
  | "java/util/List", .sceneList _ => some (.ext ext)
  | "kotlin/jvm/functions/Function0", .fn0 _ => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .fn1 _ => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .navSurrogateFun => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .fn2 _ => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .fn3 _ => some (.ext ext)
  | "kotlin/reflect/KFunction", .fn1 _ => some (.ext ext)
  | "kotlinx/serialization/KSerializer", .serializer _ => some (.ext ext)
  | _, _ => none

private def caeExtractStrategy (jh : Jvm.JvmHeap CaeExt) (v : CaeVal) : Option CaeSceneStrategy :=
  match v with
  | .ext (.sceneStrategy s) => some s
  | .heapRef _ =>
    match jh.readField? v "strat" with
    | some (.ext (.sceneStrategy s)) => some s
    | _ => none
  | _ => none

private def caeExtractNavInfo (jh : Jvm.JvmHeap CaeExt) (v : CaeVal) : Option CaeNavEventInfo :=
  match v with
  | .ext (.navEventInfo info) => some info
  | .heapRef _ =>
    match jh.readField? v "sceneKey" with
    | some (.pair (.ext (.kclass c)) (.str k)) => some { sceneCls := c, sceneKey := k }
    | _ => none
  | _ => none

private def caeExtractBool : CaeVal → Bool
  | .bool b => b
  | .i32 v => v != 0
  | _ => false

private def caeModifierTag : CaeVal → String
  | .ext (.modifier t) => t
  | _ => "default"

private def caeStepInvokeStatic (st : CaeState) (cls method _desc : String) :
    Option CaeState ⊕ Option CaeVal :=
  match Jvm.composeStdStaticStep st method with
  | some res => res
  | none =>
    match method, st.stack with
    | "areEqual", b :: a :: rest =>
      let eq : Bool := match a, b with
        | .ext .resLoading, .ext .resLoading => true
        | .ext .appError, .ext .appError => true
        | .ext .appLoading, .ext .appLoading => true
        | .pair (.ext (.kclass c1)) (.str k1), .pair (.ext (.kclass c2)) (.str k2) =>
          c1 == c2 && k1 == k2
        | _, _ => false
      .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
    | "to", second :: first :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair first second :: rest })
    | "getOrCreateKotlinClass", .classRef cname :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass cname) :: rest })
    | "listOf", .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList addr) :: rest })
    | "collectionSizeOrDefault", _ :: .ext (.sceneList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "getOrNull", .i32 idx :: .ext (.navEventInfoList xs) :: rest =>
      let res : CaeVal := match xs[idx.toNat]? with
        | some info => .ext (.navEventInfo info)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "fillMaxSize$default", _ :: _ :: _ :: .ext (.modifier m) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ ".fillMaxSize")) :: rest })
    | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "boxCenter") :: rest })
    | "rememberComposableLambda", _ :: _ :: fnObj :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := fnObj :: rest })
    | "Surface-T9BRK9s", _ :: _ :: _ :: body :: _ :: _ :: _ :: _ :: _ :: _ :: modVal :: rest =>
      let bTag := match body with | .ext (.fn2 t) => t | _ => "body"
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.surface (caeModifierTag modVal) bTag] } })
    | "LookaheadScope", _ :: _ :: body :: rest =>
      let bTag := match body with | .ext (.fn3 t) => t | _ => "body"
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.lookaheadScope bTag] } })
    | "updateTransition", _ :: _ :: _ :: .str label :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.transitionObj label) :: rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.updateTransition label] } })
    | "Crossfade", _ :: _ :: _ :: content :: contentKey :: _ :: _ :: _ :: rest =>
      let hasKey := match contentKey with | .ext (.fn1 "contentKey") => true | _ => false
      let bTag := match content with | .ext (.fn3 t) => t | _ => "body"
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.crossfade hasKey bTag] } })
    | "CircularProgressIndicator-4lLiAd8", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.circularProgressIndicator] } })
    | "ReportDrawn", _ :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.reportDrawn] } })
    | "ComposeLifeAppUiWithLoadedPreferences", stk =>
      if cls == "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt" then
        match stk with
        | _ :: _ :: .ext (.appLoaded lid _) :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.composeLifeAppUiWithLoadedPrefs lid] } })
        | _ => .inl none
      else
        match stk with
        | _ :: _ :: _ :: modVal :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with
              uiEvents := st.heap.uiEvents ++ [.composeLifeAppUiWithLoadedPrefsDelegated (caeModifierTag modVal)] } })
        | _ => .inl none
    | "ComposeLifeAppUi-V48LIbA", _ :: _ :: _ :: appStateVal :: modVal :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++
            [.composeLifeAppUiDelegated (!appStateVal.isNull) (caeModifierTag modVal)] } })
    | "rememberComposeLifeAppState-qbiQJsE", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      let res := st.heap.rememberedAppState.getD (.ext .appLoading)
      .inl (some { st with
        pc := st.pc + 1
        stack := res :: rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.rememberComposeLifeAppStateCalled] } })
    | "rememberUpdatedState", _ :: _ :: .ext (.loadedPrefs p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.statePrefs p) :: rest })
    | "rememberComposeLifeAppState_qbiQJsE$lambda$0", .ext (.statePrefs p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs p) :: rest })
    | "BackstackMapSerializer", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "BackstackMap") :: rest })
    | "rememberMutableBackstackNavigationController", _ :: _ :: _ :: .ext (.entryList entryAddr) :: rest =>
      let isCell := match st.jvmHeap.readField? (.heapRef entryAddr) "value" with
        | some (.ext .navCellUniverse) => true
        | _ => false
      let isPrevNull := match st.jvmHeap.readField? (.heapRef entryAddr) "previous" with
        | some .null => true
        | _ => false
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.navController 0) :: rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++ [.rememberMutableBackstack isCell isPrevNull] } })
    | "BindToBrowserNavigation",
        _ :: _ :: .ext .composer :: .ext (.fn1 "parseComposeLifeBrowserFragment") ::
          .ext (.fn1 "toBrowserFragment") :: .ext (.serializer "BackstackMap") ::
          .ext (.navController _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "toComposeLifeUiNavigation-FVca1V4", _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navBackstackState 0) :: rest })
    | "collectAsState", _ :: _ :: _ :: _ :: _ :: .ext (.historyFlow h idx) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.stateHistory h idx) :: rest })
    | "collectAsState", _ :: _ :: _ :: _ :: _ :: .ext (.transFlow t) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.stateTrans t) :: rest })
    | "ComposeLifeAppUiWithLoadedPreferences$lambda$0", .ext (.stateHistory h idx) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventHistory h idx) :: rest })
    | "SharedTransitionLayout", _ :: _ :: _ :: _ :: modVal :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++ [.sharedTransitionLayout (caeModifierTag modVal)] } })
    | "getLocalSharedTransitionScope", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.provCompLocal "SharedTransitionScope") :: rest })
    | "CompositionLocalProvider", _ :: _ :: _ :: .ext (.providedVal scopeTag) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.compositionLocalProvider scopeTag] } })
    | "rememberDecoratedNavEntries", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .navEntriesList :: rest })
    | "rememberSceneState", _ :: _ :: _ :: stratVal :: _ :: rest =>
      match caeExtractStrategy st.jvmHeap stratVal with
      | some strat =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.sceneState st.heap.defaultScene st.heap.defaultPreviousScenes) :: rest
          heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.rememberSceneState strat] } })
      | none => .inl none
    | "rememberNavigationEventState", _ :: _ :: _ :: _ :: backListRef :: curInfoRef :: rest =>
      match caeExtractNavInfo st.jvmHeap curInfoRef,
            st.jvmHeap.readField? backListRef "items" with
      | some curInfo, some (.ext (.navEventInfoList backInfos)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventState curInfo backInfos) :: rest })
      | _, _ => .inl none
    | "NavigationBackHandler",
      _ :: _ :: _ :: _ :: _ :: isBackVal :: .ext (.navEventState curInfo backInfos) :: rest =>
      let isBack := caeExtractBool isBackVal
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++ [.navigationBackHandler curInfo backInfos isBack] } })
    | "MaterialPredictiveNavDisplay",
      _ :: _ :: _ :: clipVal :: _ :: _ :: _ :: _ :: .ext (.transState trans) :: _ :: rest =>
      let clip := caeExtractBool clipVal
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++ [.materialPredictiveNavDisplay trans clip] } })
    | "CellUniversePane", _ :: _ :: _ :: _ :: _ :: .ext (.windowSizeClass wscId) :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.cellUniversePane wscId] } })
    | "FullscreenSettingsListPane",
      _ :: _ :: _ :: _ :: _ :: _ :: .ext (.uiNavDest (.fullscreenSettingsList cat l d dlg)) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++ [.fullscreenSettingsListPane cat l d dlg] } })
    | "FullscreenSettingsDetailPane",
      _ :: _ :: _ :: .ext (.uiNavDest (.fullscreenSettingsDetail cat scroll l d dlg)) :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          uiEvents := st.heap.uiEvents ++ [.fullscreenSettingsDetailPane cat scroll l d dlg] } })
    | "DeserializationInfoPane",
      _ :: _ :: _ :: _ :: _ :: .ext (.uiNavDest (.deserializationInfo rid dlg)) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.deserializationInfoPane rid dlg] } })
    | _, _ => .inr none

private def caeStepInvokeVirtual (st : CaeState) (cls method _desc : String) :
    Option CaeState ⊕ Option CaeVal :=
  match method, st.stack with
  | "getEmpty", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "provides", .ext (.sharedTransScope tag) :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.providedVal tag) :: rest })
  | "getCenter", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "Center") :: rest })
  | "getConstructor", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "nodeCtor") :: rest })
  | "getApplyOnDeactivatedNodeAssertion", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "deact") :: rest })
  | "getSetCompositeKeyHash", _ :: rest
  | "getSetMeasurePolicy", _ :: rest
  | "getSetModifier", _ :: rest
  | "getSetResolvedCompositionLocals", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "nodeSetter") :: rest })
  | "getHistory", .ext (.navEventDispatcher _ h idx _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.historyFlow h idx) :: rest })
  | "getTransitionState", .ext (.navEventDispatcher _ _ _ t) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.transFlow t) :: rest })
  | "getCurrentIndex", .ext (.navEventHistory _ idx) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest })
  | "getMergedHistory", .ext (.navEventHistory h _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventInfoList h) :: rest })
  | "getCurrent", _ :: _ :: _ :: rest =>
    let owner := st.heap.dispatcherOwner.getD .null
    .inl (some { st with pc := st.pc + 1, stack := owner :: rest })
  | "getValue", .ext (.backstackEntry dest) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNavDest dest) :: rest })
  | "getValue", .ext (.resSuccess prefs) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs prefs) :: rest })
  | "getCurrentScene", .ext (.sceneState cur _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.scene cur) :: rest })
  | "getPreviousScenes", .ext (.sceneState _ prevs) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.sceneList prevs) :: rest })
  | "getEnableWindowShapeClipping", .ext (.loadedPrefs p) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool p.enableWindowShapeClipping :: rest })
  | "getSceneKey", .ext (.navEventInfo info) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.kclass info.sceneCls)) (.str info.sceneKey) :: rest })
  | "getClass", .ext (.scene s) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .classRef s.clsTag :: rest })
  | "toString", .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
  | "serializer", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "Surrogate") :: rest })
  | "then", secondVal :: firstVal :: rest =>
    match caeExtractStrategy st.jvmHeap firstVal, caeExtractStrategy st.jvmHeap secondVal with
    | some s1, some s2 =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sceneStrategy (.chain s1 s2)) :: rest })
    | _, _ => .inl none
  | "invoke-8HUqYh0", _ :: _ :: _ :: appStateVal :: modVal :: _ :: _ :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with
        uiEvents := st.heap.uiEvents ++
          [.composeLifeAppUiDelegated (!appStateVal.isNull) (caeModifierTag modVal)] } })
  | "invoke", stk =>
    if cls == caeClsAppUiLoaded then
      match stk with
      | _ :: _ :: _ :: modVal :: _ :: _ :: _ :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with
            uiEvents := st.heap.uiEvents ++ [.composeLifeAppUiWithLoadedPrefsDelegated (caeModifierTag modVal)] } })
      | _ => .inl none
    else if cls == caeClsAppUiFactory then
      match stk with
      | selfRef :: rest =>
        match st.jvmHeap.readField? selfRef "composeLifePreferences",
              st.jvmHeap.readField? selfRef "uiWithLoadedPreferencesGraphFactory" with
        | some p1, some p2 =>
          let (addr, jh1) := st.jvmHeap.allocFast (.instance caeClsAppUi
            [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
        | _, _ => .inl none
      | _ => .inl none
    else if cls == caeClsAppUiLoadedFactory then
      match stk with
      | selfRef :: rest =>
        match st.jvmHeap.readField? selfRef "preferencesHolder",
              st.jvmHeap.readField? selfRef "$context_CellUniversePane",
              st.jvmHeap.readField? selfRef "$context_FullscreenSettingsDetailPane" with
        | some p1, some p2, some p3 =>
          let (addr, jh1) := st.jvmHeap.allocFast (.instance caeClsAppUiLoaded
            [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
             ("$context_FullscreenSettingsDetailPane", p3)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
        | _, _, _ => .inl none
      | _ => .inl none
    else .inr none
  | "create", stk =>
    if cls == caeClsAppUiFactoryComp then
      match stk with
      | p2 :: p1 :: _ :: rest =>
        let (addr, jh1) := st.jvmHeap.allocFast (.instance caeClsAppUiFactory
          [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
      | _ => .inl none
    else if cls == caeClsAppUiLoadedFactoryComp then
      match stk with
      | p3 :: p2 :: p1 :: _ :: rest =>
        let (addr, jh1) := st.jvmHeap.allocFast (.instance caeClsAppUiLoadedFactory
          [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
           ("$context_FullscreenSettingsDetailPane", p3)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
      | _ => .inl none
    else .inr none
  | "newInstance", stk =>
    if cls == caeClsAppUiFactoryComp then
      match stk with
      | p2 :: p1 :: _ :: rest =>
        let (addr, jh1) := st.jvmHeap.allocFast (.instance caeClsAppUi
          [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
      | _ => .inl none
    else if cls == caeClsAppUiLoadedFactoryComp then
      match stk with
      | p3 :: p2 :: p1 :: _ :: rest =>
        let (addr, jh1) := st.jvmHeap.allocFast (.instance caeClsAppUiLoaded
          [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
           ("$context_FullscreenSettingsDetailPane", p3)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
      | _ => .inl none
    else .inr none
  | _, _ => .inr none

private def caeStepInvokeInterface (st : CaeState) (_cls method _desc : String) :
    Option CaeState ⊕ Option CaeVal :=
  match method, st.stack with
  | "startRestartGroup", _ :: c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := c :: rest })
  | "endRestartGroup", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
  | "startReplaceGroup", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "endReplaceGroup", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "rememberedValue", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "updateRememberedValue", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "changed", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
  | "changedInstance", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
  | "shouldExecute", _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
  | "skipToGroupEnd", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getCurrentCompositionLocalMap", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
  | "getApplier", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
  | "startReusableNode", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getInserting", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
  | "createNode", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "useNode", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "endNode", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "updateScope", _ :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with updateScopeRegistered := true } })
  | "getValue", .ext (.statePrefs p) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs p) :: rest })
  | "getValue", .ext (.stateHistory h idx) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventHistory h idx) :: rest })
  | "getValue", .ext (.stateTrans t) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.transState t) :: rest })
  | "getKey", .ext (.scene s) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str s.keyTag :: rest })
  | "getNavigationEventDispatcher", .ext (.navEventDispatcherOwner id h idx t) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventDispatcher id h idx t) :: rest })
  | "getCurrentEntryId", .ext (.navController cid) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid cid) :: rest })
  | "getLoadedPreferencesState", .ext (.prefs res) :: rest =>
    let rv : CaeVal := match res with
      | .failure t => .ext (.resFailure t)
      | .loading => .ext .resLoading
      | .success p => .ext (.resSuccess p)
    .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
  | "getPreferences", .ext (.prefsHolder p) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs p) :: rest })
  | "getCanNavigateBack", .ext (.appLoaded _ canBack) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool canBack :: rest })
  | "getComposeLifeAppUiWithLoadedPreferences", .ext (.appLoaded id _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.appUiWithLoadedObj id) :: rest })
  | "getNavigationState", .ext (.appLoaded id _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.navBackstackState id) :: rest })
  | "create", argsRef :: .ext (.uiGraph _) :: rest =>
    match st.jvmHeap.readField? argsRef "loadedComposeLifePreferencesHolder" with
    | some holderRef =>
      match st.jvmHeap.readField? holderRef "$currentLoadedPreferences$delegate" with
      | some (.ext (.statePrefs p)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uiWithLoadedGraph p) :: rest })
      | _ => .inl none
    | none => .inl none
  | "invoke", .ext (.provider kind id) :: rest =>
    let v : CaeVal := match kind with
      | "prefs" => .ext (.prefs .loading)
      | "uiGraph" => .ext (.uiGraph id)
      | "prefsHolder" => .ext (.prefsHolder default)
      | "cellPane" => .ext (.cellUniversePane id)
      | "detailPane" => .ext (.detailPane id)
      | _ => .ext (.sentinel id)
    .inl (some { st with pc := st.pc + 1, stack := v :: rest })
  | "iterator", .ext (.sceneList xs) :: rest =>
    let (itAddr, jh1) := st.jvmHeap.allocFast (.instance "cae/Iter" [("rem", .ext (.sceneIter xs))])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := jh1 })
  | "hasNext", .heapRef itAddr :: rest =>
    match st.jvmHeap.readField? (.heapRef itAddr) "rem" with
    | some (.ext (.sceneIter [])) =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | some (.ext (.sceneIter (_ :: _))) =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
    | _ => .inl none
  | "next", .heapRef itAddr :: rest =>
    match st.jvmHeap.readField? (.heapRef itAddr) "rem" with
    | some (.ext (.sceneIter (s :: ss))) =>
      let jh1 := st.jvmHeap.writeField itAddr "rem" (.ext (.sceneIter ss))
      .inl (some { st with pc := st.pc + 1, stack := .ext (.scene s) :: rest, jvmHeap := jh1 })
    | _ => .inl none
  | "add", elemRef :: .heapRef listAddr :: rest =>
    match caeExtractNavInfo st.jvmHeap elemRef,
          st.jvmHeap.readField? (.heapRef listAddr) "items" with
    | some info, some (.ext (.navEventInfoList xs)) =>
      let jh1 := st.jvmHeap.writeField listAddr "items" (.ext (.navEventInfoList (xs ++ [info])))
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh1 })
    | _, _ => .inl none
  | _, _ => .inr none

private def caeStepInvokeSpecial (st : CaeState) (cls _method desc : String) :
    Option CaeState ⊕ Option CaeVal :=
  match cls, st.stack with
  | "java/lang/Object", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "java/lang/IllegalArgumentException", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "kotlin/NoWhenBranchMatchedException", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "java/util/ArrayList", _ :: .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.writeField addr "items" (.ext (.navEventInfoList []))
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/navigation/BackstackEntry",
    _ :: _ :: _ :: prev :: val :: .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls [("value", val), ("previous", prev)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy", .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls [("strat", .ext (.sceneStrategy .singlePane))])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy", .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls [("strat", .ext (.sceneStrategy .listDetail))])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy", innerVal :: .heapRef addr :: rest =>
    match caeExtractStrategy st.jvmHeap innerVal with
    | some innerStrat =>
      let jh1 := st.jvmHeap.setFast addr (.instance cls [("strat", .ext (.sceneStrategy (.dialog innerStrat)))])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
    | none => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo", pairVal :: .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls [("sceneKey", pairVal)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraphArguments", holderVal :: .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls [("loadedComposeLifePreferencesHolder", holderVal)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$preferencesHolder$1$1",
    stateVal :: .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls [("$currentLoadedPreferences$delegate", stateVal)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$3$1",
    curId :: navCtrl :: navUi :: graph :: .heapRef addr :: rest =>
    let jh1 := st.jvmHeap.setFast addr (.instance cls
      [("$uiWithLoadedPreferencesGraph", graph),
       ("$navigationUiState", navUi),
       ("$navController", navCtrl),
       ("$currentEntryId", curId)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi", stk =>
    if desc == "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" then
      match stk with
      | p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUi
          [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
    else
      match stk with
      | _ :: p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUi
          [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi$MetroFactory", stk =>
    if desc == "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" then
      match stk with
      | p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUiFactory
          [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
    else
      match stk with
      | _ :: p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUiFactory
          [("composeLifePreferences", p1), ("uiWithLoadedPreferencesGraphFactory", p2)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi$MetroFactory$Companion", stk =>
    if desc == "()V" then
      match stk with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inl none
    else
      match stk with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences", stk =>
    if desc == "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" then
      match stk with
      | p3 :: p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUiLoaded
          [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
           ("$context_FullscreenSettingsDetailPane", p3)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
    else
      match stk with
      | _ :: p3 :: p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUiLoaded
          [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
           ("$context_FullscreenSettingsDetailPane", p3)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences$MetroFactory", stk =>
    if desc == "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" then
      match stk with
      | p3 :: p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUiLoadedFactory
          [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
           ("$context_FullscreenSettingsDetailPane", p3)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
    else
      match stk with
      | _ :: p3 :: p2 :: p1 :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.setFast addr (.instance caeClsAppUiLoadedFactory
          [("preferencesHolder", p1), ("$context_CellUniversePane", p2),
           ("$context_FullscreenSettingsDetailPane", p3)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences$MetroFactory$Companion", stk =>
    if desc == "()V" then
      match stk with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inl none
    else
      match stk with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inl none
  | _, recv :: .heapRef addr :: rest =>
    if desc == "(Ljava/lang/Object;)V" then
      let jh1 := st.jvmHeap.setFast addr (.instance cls [("receiver", recv)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
    else .inr none
  | _, _ => .inr none

private def caeStepNewClass (st : CaeState) (cls : String) : Option CaeState ⊕ Option CaeVal :=
  let (addr, jh1) := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })

private def caeStepInvokeDynamic (st : CaeState) (_bootstrap _name _desc : String) :
    Option CaeState ⊕ Option CaeVal :=
  -- Dispatch purely on captured-argument stack shape & ComposableLambda key (zero long-string decEq).
  match st.stack with
  -- ComposeLifeAppUi_V48LIbA$lambda$0$0$0$0 (contentKey, 0 captured args)
  | [] =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn1 "contentKey"))
  -- ComposeLifeAppUi_V48LIbA$lambda$0$0$1 (Crossfade body, 1 captured arg)
  | .ext (.windowSizeClass _) :: .i32 1 :: .i32 1784795188 :: _ =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.fn3 "crossfadeBody"))
  -- ComposeLifeAppUi_V48LIbA$lambda$0 (Surface body, 2 captured args; record resolved appState)
  | .ext (.windowSizeClass _) :: appSt :: .i32 1 :: .i32 2709010411 :: _ =>
    let st' := { st with heap := { st.heap with lastSurfaceAppState := some appSt } }
    Jvm.stepInvokeDynamicPopN st' 2 (fun _ => .ext (.fn2 "surfaceBody"))
  -- ComposeLifeAppUi_V48LIbA$lambda$0$0 (LookaheadScope body, 2 captured args)
  | .ext (.windowSizeClass _) :: _ :: .i32 1 :: .i32 1801272106 :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.fn3 "lookaheadBody"))
  -- ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0$0 (CellUniverse Surface body, 3 captured args)
  | _ :: .ext (.windowSizeClass _) :: .ext (.cellUniversePane _) :: .i32 1 :: .i32 3638291178 :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.fn2 "cellUniverseSurfaceBody"))
  -- ComposeLifeAppUiWithLoadedPreferences$lambda$1$0$0 (navEntries body, 4 captured args)
  | .ext (.windowSizeClass _) :: .ext (.cellUniversePane _) :: .ext (.detailPane _) :: _ ::
      .i32 1 :: .i32 1738902365 :: _ =>
    Jvm.stepInvokeDynamicPopN st 4 (fun _ => .ext (.fn3 "navEntries"))
  -- ComposeLifeAppUiWithLoadedPreferences$lambda$1 (SharedTransitionLayout body, 7 captured args)
  | .ext (.windowSizeClass _) :: .ext (.cellUniversePane _) :: .ext (.detailPane _) :: _ :: _ :: _ :: _ ::
      .i32 1 :: .i32 3886067372 :: _ =>
    Jvm.stepInvokeDynamicPopN st 7 (fun _ => .ext (.fn3 "sharedTransitionBody"))
  -- ComposeLifeAppUiWithLoadedPreferences$lambda$1$0 (CompositionLocalProvider body, 7 captured args)
  | .ext (.windowSizeClass _) :: .ext (.cellUniversePane _) :: .ext (.detailPane _) :: _ :: _ :: _ :: _ ::
      .i32 1 :: .i32 413909484 :: _ =>
    Jvm.stepInvokeDynamicPopN st 7 (fun _ => .ext (.fn2 "compLocalBody"))
  -- ComposeLifeAppUiWithLoadedPreferences.invoke$lambda$0 (6 captured args on ScopeUpdateScope)
  | .i32 _ :: .i32 _ :: _ :: _ :: .ext (.windowSizeClass _) :: .heapRef _ :: .ext .scopeUpdateScope :: _ =>
    Jvm.stepInvokeDynamicPopN st 6 (fun _ => .ext (.fn2 "recomposeLoadedWrapper"))
  -- ComposeLifeAppUi.invoke_8HUqYh0$lambda$0 (7 captured args on ScopeUpdateScope)
  | .i32 _ :: .i32 _ :: _ :: _ :: .i64 _ :: .ext (.windowSizeClass _) :: .heapRef _ :: .ext .scopeUpdateScope :: _ =>
    Jvm.stepInvokeDynamicPopN st 7 (fun _ => .ext (.fn2 "recomposeAppWrapper"))
  -- ComposeLifeAppUi_V48LIbA$lambda$1 / ComposeLifeAppUiWithLoadedPreferences$lambda$2 (8 captured args)
  | .i32 _ :: .i32 _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ext .scopeUpdateScope :: _ =>
    Jvm.stepInvokeDynamicPopN st 8 (fun _ => .ext (.fn2 "recomposeTopLevel"))
  | _ => .inr none

private def caeResolveStatic (st : CaeState) (cls field _desc : String) : Option CaeVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
  | "androidx/compose/runtime/Composer", "Companion" => some (.ext (.sentinel 1))
  | "androidx/compose/runtime/ProvidedValue", "$stable" => some (.i32 8)
  | "androidx/compose/ui/Alignment", "Companion" => some (.ext (.sentinel 2))
  | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Companion"))
  | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext (.sentinel 3))
  | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" => some (.ext .boxScopeInstance)
  | "androidx/navigationevent/NavigationEventTransitionState$Idle", "INSTANCE" =>
    some (.ext (.transState .idle))
  | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner", "INSTANCE" =>
    some (.ext (.sentinel 4))
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", "INSTANCE" =>
    some (.ext .resLoading)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$backstackMapSerializer$1$1",
    "INSTANCE" => some (.ext .navSurrogateFun)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$1$1",
    "INSTANCE" => some (.ext (.fn1 "toBrowserFragment"))
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$2$1",
    "INSTANCE" => some (.ext (.fn1 "parseComposeLifeBrowserFragment"))
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$ErrorLoadingPreferences", "INSTANCE" =>
    some (.ext .appError)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadingPreferences", "INSTANCE" =>
    some (.ext .appLoading)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse", "INSTANCE" =>
    some (.ext .navCellUniverse)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate", "Companion" =>
    some (.ext (.sentinel 5))
  | _, _ => st.jvmHeap.getStatic? cls field

private def caeBeqRefExt : CaeExt → CaeExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | _, _ => none

def caeHooks : Jvm.JvmHooks CaeExt CaeHeap where
  isSubtypeOf := caeIsSubtypeOf
  beqExt := fun _ _ => false
  beqRefExt := caeBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf caeExtInstanceOf
  checkCast := Jvm.defaultCheckCast caeExtCheckCast
  resolveStatic := caeResolveStatic
  stepNewClass := caeStepNewClass
  stepInvokeDynamic := caeStepInvokeDynamic
  stepInvokeSpecial := caeStepInvokeSpecial
  stepInvokeStatic := caeStepInvokeStatic
  stepInvokeVirtual := caeStepInvokeVirtual
  stepInvokeInterface := caeStepInvokeInterface

/-! ### 1. `ComposeLifeAppUi` (5 methods) -/

theorem cae_appUi_init_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUi []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_init_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefs" 1)),
                  (2, .ext (.provider "uiGraph" 2))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUi_invoke_explicit_equiv (winSize : UInt64) :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUi
          [("composeLifePreferences", .ext (.provider "prefs" 1)),
           ("uiWithLoadedPreferencesGraphFactory", .ext (.provider "uiGraph" 2))]] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 160 ComposeLifeAppUi_invoke_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 1)), (2, .i64 winSize),
                  (4, .ext (.modifier "custom")), (5, .ext .appLoading),
                  (6, .ext .composer), (7, .i32 18724), (8, .i32 0)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiDelegated true "custom"] ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

theorem cae_appUi_invoke_defaults_equiv (winSize : UInt64) :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUi
          [("composeLifePreferences", .ext (.provider "prefs" 1)),
           ("uiWithLoadedPreferencesGraphFactory", .ext (.provider "uiGraph" 2))]] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 160 ComposeLifeAppUi_invoke_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 1)), (2, .i64 winSize),
                  (4, .null), (5, .ext .appError),
                  (6, .ext .composer), (7, .i32 18724), (8, .i32 12)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiDelegated false "Companion"] ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

theorem cae_appUi_invoke_recompose_lambda_equiv (winSize : UInt64) :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUi []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 30 ComposeLifeAppUi_invoke_8HUqYh0_lambda_0_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 1)), (2, .i64 winSize),
                  (4, .ext (.modifier "root")), (5, .ext .appLoading),
                  (6, .i32 0), (7, .i32 0), (8, .ext .composer), (9, .i32 0)] jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiDelegated true "root"] := by
  jvm_prove

theorem cae_appUi_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUi []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 15 ComposeLifeAppUi_init_1_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefs" 1)),
                  (2, .ext (.provider "uiGraph" 2)), (3, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUi_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 10 ComposeLifeAppUi_clinit_prog (caeInit []) = some (.unit, endSt) := by
  jvm_prove

/-! ### 2. `ComposeLifeAppUi$MetroFactory` (7 methods) -/

theorem cae_appUiFactory_invoke_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[
          .instance caeClsAppUiFactoryComp [],
          .instance caeClsAppUiFactory
            [("composeLifePreferences", .ext (.provider "prefs" 1)),
             ("uiWithLoadedPreferencesGraphFactory", .ext (.provider "uiGraph" 2))]]
        statics := [(caeClsAppUiFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_MetroFactory_invoke_prog
        (caeInit [(0, .heapRef 1)] jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactory_init_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiFactory []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_MetroFactory_init_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefs" 1)),
                  (2, .ext (.provider "uiGraph" 2))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactory_create_static_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiFactoryComp []]
        statics := [(caeClsAppUiFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_MetroFactory_create_prog
        (caeInit [(0, .ext (.provider "prefs" 1)), (1, .ext (.provider "uiGraph" 2))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactory_newInstance_static_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiFactoryComp []]
        statics := [(caeClsAppUiFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_MetroFactory_newInstance_prog
        (caeInit [(0, .ext (.provider "prefs" 1)), (1, .ext (.provider "uiGraph" 2))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactory_invoke_bridge_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiFactory
          [("composeLifePreferences", .ext (.provider "prefs" 1)),
           ("uiWithLoadedPreferencesGraphFactory", .ext (.provider "uiGraph" 2))]] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_MetroFactory_invoke_1_prog
        (caeInit [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactory_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiFactory []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 15 ComposeLifeAppUi_MetroFactory_init_1_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefs" 1)),
                  (2, .ext (.provider "uiGraph" 2)), (3, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) := by
  jvm_prove

theorem cae_appUiFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUi_MetroFactory_clinit_prog
        (caeInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? caeClsAppUiFactory "Companion" = some (.heapRef 0) := by
  jvm_prove

/-! ### 3. `ComposeLifeAppUi$MetroFactory$Companion` (4 methods) -/

theorem cae_appUiFactoryComp_init_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 10 ComposeLifeAppUi_MetroFactory_Companion_init_prog
        (caeInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem cae_appUiFactoryComp_create_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 30 ComposeLifeAppUi_MetroFactory_Companion_create_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefs" 1)),
                  (2, .ext (.provider "uiGraph" 2))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactoryComp_newInstance_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 30 ComposeLifeAppUi_MetroFactory_Companion_newInstance_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefs" 1)),
                  (2, .ext (.provider "uiGraph" 2))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.provider "prefs" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "uiWithLoadedPreferencesGraphFactory" = some (.ext (.provider "uiGraph" 2)) := by
  jvm_prove

theorem cae_appUiFactoryComp_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 10 ComposeLifeAppUi_MetroFactory_Companion_init_1_prog
        (caeInit [(0, .heapRef 0), (1, .null)] jh0) = some (.unit, endSt) := by
  jvm_prove

/-! ### 4. `ComposeLifeAppUiWithLoadedPreferences` (5 methods) -/

theorem cae_appUiLoaded_init_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoaded []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 25 ComposeLifeAppUiWithLoadedPreferences_init_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefsHolder" 1)),
                  (2, .ext (.provider "cellPane" 2)), (3, .ext (.provider "detailPane" 3))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$context_CellUniversePane" = some (.ext (.provider "cellPane" 2)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$context_FullscreenSettingsDetailPane" =
        some (.ext (.provider "detailPane" 3)) := by
  jvm_prove

theorem cae_appUiLoaded_invoke_explicit_equiv (canBack : Bool) :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiLoaded
          [("preferencesHolder", .ext (.provider "prefsHolder" 1)),
           ("$context_CellUniversePane", .ext (.provider "cellPane" 2)),
           ("$context_FullscreenSettingsDetailPane", .ext (.provider "detailPane" 3))]] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 150 ComposeLifeAppUiWithLoadedPreferences_invoke_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 1)),
                  (2, .ext (.appLoaded 7 canBack)), (3, .ext (.modifier "loadedMod")),
                  (4, .ext .composer), (5, .i32 2340), (6, .i32 0)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiWithLoadedPrefsDelegated "loadedMod"] ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

theorem cae_appUiLoaded_invoke_default_modifier_equiv (canBack : Bool) :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiLoaded
          [("preferencesHolder", .ext (.provider "prefsHolder" 1)),
           ("$context_CellUniversePane", .ext (.provider "cellPane" 2)),
           ("$context_FullscreenSettingsDetailPane", .ext (.provider "detailPane" 3))]] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 150 ComposeLifeAppUiWithLoadedPreferences_invoke_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 1)),
                  (2, .ext (.appLoaded 7 canBack)), (3, .null),
                  (4, .ext .composer), (5, .i32 2340), (6, .i32 4)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiWithLoadedPrefsDelegated "Companion"] ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

theorem cae_appUiLoaded_invoke_recompose_lambda_equiv (canBack : Bool) :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoaded []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 30 ComposeLifeAppUiWithLoadedPreferences_invoke_lambda_0_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 1)),
                  (2, .ext (.appLoaded 7 canBack)), (3, .ext (.modifier "root")),
                  (4, .i32 0), (5, .i32 0), (6, .ext .composer), (7, .i32 0)] jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiWithLoadedPrefsDelegated "root"] := by
  jvm_prove

theorem cae_appUiLoaded_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoaded []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 15 ComposeLifeAppUiWithLoadedPreferences_init_1_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefsHolder" 1)),
                  (2, .ext (.provider "cellPane" 2)), (3, .ext (.provider "detailPane" 3)),
                  (4, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoaded_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 10 ComposeLifeAppUiWithLoadedPreferences_clinit_prog
        (caeInit []) = some (.unit, endSt) := by
  jvm_prove

/-! ### 5. `ComposeLifeAppUiWithLoadedPreferences$MetroFactory` (7 methods) -/

theorem cae_appUiLoadedFactory_invoke_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[
          .instance caeClsAppUiLoadedFactoryComp [],
          .instance caeClsAppUiLoadedFactory
            [("preferencesHolder", .ext (.provider "prefsHolder" 1)),
             ("$context_CellUniversePane", .ext (.provider "cellPane" 2)),
             ("$context_FullscreenSettingsDetailPane", .ext (.provider "detailPane" 3))]]
        statics := [(caeClsAppUiLoadedFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 25 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_invoke_prog
        (caeInit [(0, .heapRef 1)] jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$context_CellUniversePane" = some (.ext (.provider "cellPane" 2)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$context_FullscreenSettingsDetailPane" =
        some (.ext (.provider "detailPane" 3)) := by
  jvm_prove

theorem cae_appUiLoadedFactory_init_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoadedFactory []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 25 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_init_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefsHolder" 1)),
                  (2, .ext (.provider "cellPane" 2)), (3, .ext (.provider "detailPane" 3))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactory_create_static_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiLoadedFactoryComp []]
        statics := [(caeClsAppUiLoadedFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_create_prog
        (caeInit [(0, .ext (.provider "prefsHolder" 1)), (1, .ext (.provider "cellPane" 2)),
                  (2, .ext (.provider "detailPane" 3))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactory_newInstance_static_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiLoadedFactoryComp []]
        statics := [(caeClsAppUiLoadedFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_newInstance_prog
        (caeInit [(0, .ext (.provider "prefsHolder" 1)), (1, .ext (.provider "cellPane" 2)),
                  (2, .ext (.provider "detailPane" 3))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactory_invoke_bridge_equiv :
    let jh0 : Jvm.JvmHeap CaeExt :=
      { objects := #[.instance caeClsAppUiLoadedFactory
          [("preferencesHolder", .ext (.provider "prefsHolder" 1)),
           ("$context_CellUniversePane", .ext (.provider "cellPane" 2)),
           ("$context_FullscreenSettingsDetailPane", .ext (.provider "detailPane" 3))]] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_invoke_1_prog
        (caeInit [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactory_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoadedFactory []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 15 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_init_1_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefsHolder" 1)),
                  (2, .ext (.provider "cellPane" 2)), (3, .ext (.provider "detailPane" 3)),
                  (4, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 20 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_clinit_prog
        (caeInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? caeClsAppUiLoadedFactory "Companion" = some (.heapRef 0) := by
  jvm_prove

/-! ### 6. `ComposeLifeAppUiWithLoadedPreferences$MetroFactory$Companion` (4 methods) -/

theorem cae_appUiLoadedFactoryComp_init_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoadedFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 10 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_Companion_init_prog
        (caeInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem cae_appUiLoadedFactoryComp_create_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoadedFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 35 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_Companion_create_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefsHolder" 1)),
                  (2, .ext (.provider "cellPane" 2)), (3, .ext (.provider "detailPane" 3))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactoryComp_newInstance_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoadedFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 35 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_Companion_newInstance_prog
        (caeInit [(0, .heapRef 0), (1, .ext (.provider "prefsHolder" 1)),
                  (2, .ext (.provider "cellPane" 2)), (3, .ext (.provider "detailPane" 3))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.provider "prefsHolder" 1)) := by
  jvm_prove

theorem cae_appUiLoadedFactoryComp_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CaeExt := { objects := #[.instance caeClsAppUiLoadedFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 10 ComposeLifeAppUiWithLoadedPreferences_MetroFactory_Companion_init_1_prog
        (caeInit [(0, .heapRef 0), (1, .null)] jh0) = some (.unit, endSt) := by
  jvm_prove

/-! ### 7. `ComposeLifeAppKt` — State Resolution, Crossfade, Entry UI & NavDisplay (16 methods) -/

/-- `rememberComposeLifeAppState` Failure branch: `ResourceState.Failure(t)` resolves to
    `ComposeLifeAppState.ErrorLoadingPreferences`, matching `resolveComposeLifeAppPhase (.failure t)`. -/
theorem cae_rememberComposeLifeAppState_failure_equiv (t : ThrowableModel) (winSize : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 80 ComposeLifeAppKt_rememberComposeLifeAppState_prog
        (caeInit [(0, .ext (.prefs (.failure t))), (1, .ext (.uiGraph 1)),
                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                  (5, .ext .composer), (6, .i32 0)]) =
        some (.ext .appError, endSt) ∧
      resolveComposeLifeAppPhase (.failure t) = .errorLoadingPreferences := by
  jvm_prove

/-- `rememberComposeLifeAppState` Loading branch: `ResourceState.Loading` resolves to
    `ComposeLifeAppState.LoadingPreferences`, matching `resolveComposeLifeAppPhase .loading`. -/
theorem cae_rememberComposeLifeAppState_loading_equiv (winSize : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 80 ComposeLifeAppKt_rememberComposeLifeAppState_prog
        (caeInit [(0, .ext (.prefs .loading)), (1, .ext (.uiGraph 1)),
                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                  (5, .ext .composer), (6, .i32 0)]) =
        some (.ext .appLoading, endSt) ∧
      resolveComposeLifeAppPhase .loading = .loadingPreferences := by
  jvm_prove

/-- `rememberComposeLifeAppState` Success branch: `ResourceState.Success(prefs)` creates
    `UiWithLoadedPreferencesGraph` holding `prefs`, initializes the backstack controller with
    `[BackstackEntry(CellUniverse, previous = null)]`, and returns `LoadedPreferences`,
    matching `resolveComposeLifeAppPhase (.success prefs)`. -/
theorem cae_rememberComposeLifeAppState_success_equiv
    (prefs : LoadedPreferencesModel) (winSize : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 450 ComposeLifeAppKt_rememberComposeLifeAppState_prog
        (caeInit [(0, .ext (.prefs (.success prefs))), (1, .ext (.uiGraph 1)),
                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                  (5, .ext .composer), (6, .i32 0)]) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$uiWithLoadedPreferencesGraph" =
        some (.ext (.uiWithLoadedGraph prefs)) ∧
      endSt.heap.uiEvents = [.rememberMutableBackstack true true] ∧
      resolveComposeLifeAppPhase (.success prefs) =
        .loadedPreferences prefs ⟨initialAppBackstack, initialCardsState⟩ := by
  jvm_prove

theorem cae_rememberComposeLifeAppState_delegate_getter_equiv (prefs : LoadedPreferencesModel) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 25 ComposeLifeAppKt_rememberComposeLifeAppState_qbiQJsE_lambda_0_prog
        (caeInit [(0, .ext (.statePrefs prefs))]) =
        some (.ext (.loadedPrefs prefs), endSt) := by
  jvm_prove

theorem cae_access_rememberComposeLifeAppState_delegate_getter_equiv (prefs : LoadedPreferencesModel) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 15 ComposeLifeAppKt_access_rememberComposeLifeAppState_qbiQJsE_lambda_0_prog
        (caeInit [(0, .ext (.statePrefs prefs))]) =
        some (.ext (.loadedPrefs prefs), endSt) := by
  jvm_prove

def caePhaseVal : ComposeLifeAppPhase → CaeVal
  | .errorLoadingPreferences => .ext .appError
  | .loadingPreferences => .ext .appLoading
  | .loadedPreferences _ _ => .ext (.appLoaded 0 false)

/-- Crossfade `contentKey` exact `{0, 1, 2}` bijection for all 3 `ComposeLifeAppPhase` cases:
    `ErrorLoadingPreferences -> 0`, `LoadedPreferences -> 1`, `LoadingPreferences -> 2`,
    matching `appPhaseContentKey`. -/
theorem cae_crossfade_contentKey_matches_model (phase : ComposeLifeAppPhase) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 40 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_0_0_prog
        (caeInit [(0, caePhaseVal phase)]) =
        some (.boxedInt (UInt32.ofNat (appPhaseContentKey phase)), endSt) := by
  cases phase <;> jvm_prove

/-- Crossfade body Error branch: renders `Unit` (zero UI events), matching
    `resolveAppUiBranch .errorLoadingPreferences = .emptyError`. -/
theorem cae_crossfade_body_error_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 80 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_1_prog
        (caeInit [(0, .ext (.windowSizeClass 1)), (1, .ext .appError),
                  (2, .ext .composer), (3, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [] ∧
      resolveAppUiBranch .errorLoadingPreferences = .emptyError := by
  jvm_prove

/-- Crossfade body Loading branch: renders centered `Box` with `CircularProgressIndicator`,
    matching `resolveAppUiBranch .loadingPreferences = .loadingIndicator`. -/
theorem cae_crossfade_body_loading_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 260 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_1_prog
        (caeInit [(0, .ext (.windowSizeClass 1)), (1, .ext .appLoading),
                  (2, .ext .composer), (3, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.circularProgressIndicator] ∧
      resolveAppUiBranch .loadingPreferences = .loadingIndicator := by
  jvm_prove

/-- Crossfade body Loaded branch: calls `ReportDrawn()` and delegates to
    `ComposeLifeAppUiWithLoadedPreferences`, matching `resolveAppUiBranch (.loadedPreferences ...)`. -/
theorem cae_crossfade_body_loaded_equiv
    (loadedId : Nat) (canBack : Bool) (prefs : LoadedPreferencesModel) (back : FullBackState) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 120 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_1_prog
        (caeInit [(0, .ext (.windowSizeClass 1)), (1, .ext (.appLoaded loadedId canBack)),
                  (2, .ext .composer), (3, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.reportDrawn, .composeLifeAppUiWithLoadedPrefs loadedId] ∧
      resolveAppUiBranch (.loadedPreferences prefs back) =
        .drawnLoadedUi prefs prefs.enableWindowShapeClipping := by
  jvm_prove

theorem cae_lookahead_body_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 120 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_prog
        (caeInit [(0, .ext .appLoading), (1, .ext (.windowSizeClass 1)),
                  (2, .ext (.sentinel 10)), (3, .ext .composer), (4, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents =
        [.updateTransition "ComposeLifeAppState Crossfade",
         .crossfade true "crossfadeBody"] := by
  jvm_prove

theorem cae_surface_body_equiv :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 60 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_prog
        (caeInit [(0, .ext .appLoading), (1, .ext (.windowSizeClass 1)),
                  (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.lookaheadScope "lookaheadBody"] := by
  jvm_prove

/-- `ComposeLifeAppUi` with explicit non-null `composeLifeAppState`: bypasses
    `rememberComposeLifeAppState`, forwards the provided state into `Surface(modifier.fillMaxSize())`,
    and registers the recompose scope. -/
theorem cae_composeLifeAppUi_explicit_state_equiv (winSize : UInt64) (loadedId : Nat) (canBack : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 180 ComposeLifeAppKt_ComposeLifeAppUi_prog
        (caeInit [(0, .ext (.prefs .loading)), (1, .ext (.uiGraph 1)),
                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                  (5, .ext (.modifier "root")), (6, .ext (.appLoaded loadedId canBack)),
                  (7, .ext .composer), (8, .i32 149796), (9, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.surface "root.fillMaxSize" "surfaceBody"] ∧
      endSt.heap.lastSurfaceAppState = some (.ext (.appLoaded loadedId canBack)) ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

/-- `ComposeLifeAppUi` with null `composeLifeAppState`: invokes `rememberComposeLifeAppState`,
    forwards the resolved state into `Surface(Modifier.fillMaxSize())`, and registers the recompose scope. -/
theorem cae_composeLifeAppUi_null_state_equiv (winSize : UInt64) :
    let hp0 : CaeHeap := { rememberedAppState := some (.ext .appError) }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 180 ComposeLifeAppKt_ComposeLifeAppUi_prog
        (caeInit [(0, .ext (.prefs .loading)), (1, .ext (.uiGraph 1)),
                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                  (5, .null), (6, .null),
                  (7, .ext .composer), (8, .i32 149796), (9, .i32 12)] {} hp0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents =
        [.rememberComposeLifeAppStateCalled, .surface "Companion.fillMaxSize" "surfaceBody"] ∧
      endSt.heap.lastSurfaceAppState = some (.ext .appError) ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

theorem cae_composeLifeAppUi_recompose_lambda_equiv (winSize : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 30 ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_1_prog
        (caeInit [(0, .ext (.prefs .loading)), (1, .ext (.uiGraph 1)),
                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                  (5, .ext (.modifier "root")), (6, .ext .appLoading),
                  (7, .i32 0), (8, .i32 0), (9, .ext .composer), (10, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiDelegated true "root"] := by
  jvm_prove

theorem cae_loadedUi_history_delegate_getter_equiv
    (history : List CaeNavEventInfo) (idx : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 25 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_0_prog
        (caeInit [(0, .ext (.stateHistory history idx))]) =
        some (.ext (.navEventHistory history idx), endSt) := by
  jvm_prove

theorem cae_composeLifeAppUiWithLoadedPreferences_equiv
    (prefs : LoadedPreferencesModel) (canBack : Bool)
    (info : CaeNavEventInfo) (trans : CaeTransitionState) :
    let hp0 : CaeHeap :=
      { dispatcherOwner := some (.ext (.navEventDispatcherOwner 1 [info] 0 trans)) }
    ∃ endSt,
      Jvm.runJvmRes caeHooks 180 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_prog
        (caeInit [(0, .ext (.prefsHolder prefs)), (1, .ext (.cellUniversePane 1)),
                  (2, .ext (.detailPane 2)), (3, .ext (.windowSizeClass 3)),
                  (4, .ext (.appLoaded 7 canBack)), (5, .ext (.modifier "loadedRoot")),
                  (6, .ext .composer), (7, .i32 149796), (8, .i32 0)] {} hp0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.sharedTransitionLayout "loadedRoot"] ∧
      endSt.heap.updateScopeRegistered = true := by
  jvm_prove

theorem cae_sharedTransitionLayout_body_equiv
    (prefs : LoadedPreferencesModel) (canBack : Bool) (trans : CaeTransitionState) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 80 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .null),
                  (2, .ext (.navEventDispatcher 1 [] 0 trans)), (3, .ext (.prefsHolder prefs)),
                  (4, .ext (.detailPane 2)), (5, .ext (.cellUniversePane 1)),
                  (6, .ext (.windowSizeClass 3)), (7, .ext (.sharedTransScope "rootScope")),
                  (8, .ext .composer), (9, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.compositionLocalProvider "rootScope"] := by
  jvm_prove

theorem cae_cellUniverse_surface_body_equiv (wscId : Nat) (canBack : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 220 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_0_prog
        (caeInit [(0, .ext (.cellUniversePane 1)), (1, .ext (.windowSizeClass wscId)),
                  (2, .ext (.appLoaded 7 canBack)), (3, .ext .composer), (4, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.cellUniversePane wscId] := by
  jvm_prove

/-- `navEntries` destination 1/4 (`CellUniverse`): renders `Surface { CellUniversePane(...) }`. -/
theorem cae_navEntries_cellUniverse_equiv (canBack : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 120 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.detailPane 2)),
                  (2, .ext (.cellUniversePane 1)), (3, .ext (.windowSizeClass 3)),
                  (4, .ext (.backstackEntry .cellUniverse)),
                  (5, .ext .composer), (6, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.surface "default" "cellUniverseSurfaceBody"] := by
  jvm_prove

/-- `navEntries` destination 2/4 (`FullscreenSettingsList`): renders `FullscreenSettingsListPane`
    forwarding exact `category`, `isListVisible`, `isDetailVisible`, `isDialog`. -/
theorem cae_navEntries_settingsList_equiv
    (canBack : Bool) (cat : SettingsCategoryModel) (isList isDetail isDialog : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 200 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.detailPane 2)),
                  (2, .ext (.cellUniversePane 1)), (3, .ext (.windowSizeClass 3)),
                  (4, .ext (.backstackEntry (.fullscreenSettingsList cat isList isDetail isDialog))),
                  (5, .ext .composer), (6, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.fullscreenSettingsListPane cat isList isDetail isDialog] := by
  jvm_prove

/-- `navEntries` destination 3/4 (`FullscreenSettingsDetail`): renders `FullscreenSettingsDetailPane`
    forwarding exact `category`, `scrollTarget`, `isListVisible`, `isDetailVisible`, `isDialog`. -/
theorem cae_navEntries_settingsDetail_equiv
    (canBack : Bool) (cat : SettingsCategoryModel) (scroll : Option SettingModel)
    (isList isDetail isDialog : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 160 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.detailPane 2)),
                  (2, .ext (.cellUniversePane 1)), (3, .ext (.windowSizeClass 3)),
                  (4, .ext (.backstackEntry (.fullscreenSettingsDetail cat scroll isList isDetail isDialog))),
                  (5, .ext .composer), (6, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.fullscreenSettingsDetailPane cat scroll isList isDetail isDialog] := by
  jvm_prove

/-- `navEntries` destination 4/4 (`DeserializationInfo`): renders `DeserializationInfoPane`
    forwarding exact `resultId` and `isDialog`. -/
theorem cae_navEntries_deserializationInfo_equiv
    (canBack : Bool) (rid : Nat) (isDialog : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 160 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.detailPane 2)),
                  (2, .ext (.cellUniversePane 1)), (3, .ext (.windowSizeClass 3)),
                  (4, .ext (.backstackEntry (.deserializationInfo rid isDialog))),
                  (5, .ext .composer), (6, .i32 4)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.deserializationInfoPane rid isDialog] := by
  jvm_prove

/-- `ComposeLifeAppUiWithLoadedPreferences$lambda$1$0` (matching `currentInfo`):
    wires `DialogSceneStrategy(ListDetailSceneStrategy then SinglePaneSceneStrategy)`,
    collects live `dispatcher.transitionState` (matching `currentInfo.sceneKey`),
    maps `previousScenes` to `backInfo` for Layer-4 `NavigationBackHandler(isBackEnabled = canBack)`,
    and forwards `clipUsingWindowShape = preferences.enableWindowShapeClipping` to
    `MaterialPredictiveNavDisplay` (for BOTH `clip = true` and `clip = false`). -/
theorem cae_loadedUi_navDisplay_matching_info_equiv
    (prefs : LoadedPreferencesModel) (canBack : Bool) (clip : Bool) (trans : CaeTransitionState) :
    let curScene : CaeScene := { clsTag := "ListDetailScene", keyTag := "Settings" }
    let prevScene : CaeScene := { clsTag := "SinglePaneScene", keyTag := "CellUniverse" }
    let curInfo : CaeNavEventInfo := { sceneCls := "ListDetailScene", sceneKey := "Settings" }
    let prevInfo : CaeNavEventInfo := { sceneCls := "SinglePaneScene", sceneKey := "CellUniverse" }
    let hp0 : CaeHeap :=
      { defaultScene := curScene, defaultPreviousScenes := [prevScene] }
    let p := setEnableWindowShapeClipping prefs clip
    ∃ endSt,
      Jvm.runJvmRes caeHooks 360 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.navEventInfo curInfo)),
                  (2, .ext (.navEventDispatcher 1 [curInfo] 0 trans)), (3, .ext (.prefsHolder p)),
                  (4, .ext (.detailPane 2)), (5, .ext (.cellUniversePane 1)),
                  (6, .ext (.windowSizeClass 3)), (7, .ext .composer), (8, .i32 0)] {} hp0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents =
        [.rememberSceneState (.dialog (.chain .listDetail .singlePane)),
         .navigationBackHandler curInfo [prevInfo] canBack,
         .materialPredictiveNavDisplay trans clip] := by
  jvm_prove [canBack, clip]

/-- `ComposeLifeAppUiWithLoadedPreferences$lambda$1$0` (non-matching `currentInfo`):
    falls back to `NavigationEventTransitionState.Idle` while preserving `DialogSceneStrategy`,
    Layer-4 `NavigationBackHandler(isBackEnabled = canBack)`, and
    `MaterialPredictiveNavDisplay(clipUsingWindowShape = clip)`. -/
theorem cae_loadedUi_navDisplay_mismatch_info_equiv
    (prefs : LoadedPreferencesModel) (canBack : Bool) (clip : Bool) (trans : CaeTransitionState) :
    let curScene : CaeScene := { clsTag := "ListDetailScene", keyTag := "Settings" }
    let otherInfo : CaeNavEventInfo := { sceneCls := "DialogScene", sceneKey := "Other" }
    let curInfo : CaeNavEventInfo := { sceneCls := "ListDetailScene", sceneKey := "Settings" }
    let hp0 : CaeHeap :=
      { defaultScene := curScene, defaultPreviousScenes := [] }
    let p := setEnableWindowShapeClipping prefs clip
    ∃ endSt,
      Jvm.runJvmRes caeHooks 320 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.navEventInfo otherInfo)),
                  (2, .ext (.navEventDispatcher 1 [otherInfo] 0 trans)), (3, .ext (.prefsHolder p)),
                  (4, .ext (.detailPane 2)), (5, .ext (.cellUniversePane 1)),
                  (6, .ext (.windowSizeClass 3)), (7, .ext .composer), (8, .i32 0)] {} hp0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents =
        [.rememberSceneState (.dialog (.chain .listDetail .singlePane)),
         .navigationBackHandler curInfo [] canBack,
         .materialPredictiveNavDisplay .idle clip] := by
  jvm_prove [canBack, clip]

/-- `ComposeLifeAppUiWithLoadedPreferences$lambda$1$0` (null `currentInfo`):
    falls back to `NavigationEventTransitionState.Idle` while preserving `DialogSceneStrategy`,
    Layer-4 `NavigationBackHandler(isBackEnabled = canBack)`, and
    `MaterialPredictiveNavDisplay(clipUsingWindowShape = clip)`. -/
theorem cae_loadedUi_navDisplay_null_info_equiv
    (prefs : LoadedPreferencesModel) (canBack : Bool) (clip : Bool) (trans : CaeTransitionState) :
    let curScene : CaeScene := { clsTag := "SinglePaneScene", keyTag := "CellUniverse" }
    let curInfo : CaeNavEventInfo := { sceneCls := "SinglePaneScene", sceneKey := "CellUniverse" }
    let hp0 : CaeHeap :=
      { defaultScene := curScene, defaultPreviousScenes := [] }
    let p := setEnableWindowShapeClipping prefs clip
    ∃ endSt,
      Jvm.runJvmRes caeHooks 320 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .null),
                  (2, .ext (.navEventDispatcher 1 [] 0 trans)), (3, .ext (.prefsHolder p)),
                  (4, .ext (.detailPane 2)), (5, .ext (.cellUniversePane 1)),
                  (6, .ext (.windowSizeClass 3)), (7, .ext .composer), (8, .i32 0)] {} hp0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents =
        [.rememberSceneState (.dialog (.chain .listDetail .singlePane)),
         .navigationBackHandler curInfo [] canBack,
         .materialPredictiveNavDisplay .idle clip] := by
  jvm_prove [canBack, clip]

theorem cae_composeLifeAppUiWithLoadedPreferences_recompose_lambda_equiv
    (prefs : LoadedPreferencesModel) (canBack : Bool) :
    ∃ endSt,
      Jvm.runJvmRes caeHooks 30 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_2_prog
        (caeInit [(0, .ext (.prefsHolder prefs)), (1, .ext (.cellUniversePane 1)),
                  (2, .ext (.detailPane 2)), (3, .ext (.windowSizeClass 3)),
                  (4, .ext (.appLoaded 7 canBack)), (5, .ext (.modifier "loadedRoot")),
                  (6, .i32 0), (7, .i32 0), (8, .ext .composer), (9, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.composeLifeAppUiWithLoadedPrefsDelegated "loadedRoot"] := by
  jvm_prove

end UiApp.KotlinJvmVerification
