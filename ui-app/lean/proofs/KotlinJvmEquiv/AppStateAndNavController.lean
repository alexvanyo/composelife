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
import ComposeLife.UiApp.NavigationModel
import ComposeLife.Navigation.Model
import ComposeLife.Navigation.Contract
import ComposeLife.UiSettings.Model
import ComposeLife.Preferences.Model

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeLife.UiApp.NavigationModel
open Navigation.Model
open ComposeLife.Navigation.Contract
open ComposeLife.UiSettings.Model
open Preferences.Model

set_option maxRecDepth 4000
set_option maxHeartbeats 400000

/-! ### Domain extension & heap for `ComposeLifeAppState`, `ComposeLifeAppNavigationEventInfo`,
    and `ComposeLifeAppKt$rememberComposeLifeAppState$*` -/

/-- Exact value predicate matching `onSettingsCategoryClicked$lambda$3$0`:
    `it is ComposeLifeNavigation.FullscreenSettingsList`. -/
def asncIsFullscreenSettingsList : AppNavDest → Bool
  | .fullscreenSettingsList _ _ => true
  | _ => false

/-- Captured `Function1` lambdas created via `LambdaMetafactory` inside `rememberComposeLifeAppState`. -/
inductive AsncLam1 where
  | isFullscreenSettingsList
  deriving DecidableEq, Repr, Inhabited

/-- Captured `Function2` lambdas created via `LambdaMetafactory` inside `rememberComposeLifeAppState$1$1`. -/
inductive AsncLam2 where
  | onBackPressed (uiDest : AppUiNavDest)
  | onSeeMoreSettingsClicked
  | onOpenInSettingsClicked (setting : SettingModel)
  | onSettingsCategoryClicked (category : SettingsCategoryModel)
  | onViewDeserializationInfo (resultId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for `ComposeLifeAppState`, `ComposeLifeAppNavigationEventInfo`,
    `preferencesHolder$1$1`, `navController$1`, and `rememberComposeLifeAppState$1$1`.
    Reuses canonical `:navigation`, `:ui-app`, `:ui-settings`, and `:preferences` models directly. -/
inductive AsncExt where
  | sceneKeyPair (id : Nat) (label : String) (hash : UInt32)
  | prefsState (prefs : LoadedPreferencesModel)
  | loadedPrefs (prefs : LoadedPreferencesModel)
  | uiGraph (uiId : Nat)
  | loadedUi (uiId : Nat)
  | navController
  | uiNavState (currentUiDest : AppUiNavDest)
  | uuid (id : EntryId)
  | navEntry (entryId : EntryId) (entry : BackstackEntry AppNavDest)
  | uiEntry (uiDest : AppUiNavDest)
  | appNavVal (dest : AppNavDest)
  | navListHandle (entryId : EntryId)
  | appNavSurrogate (dest : AppNavDest)
  | uiNavVal (uiDest : AppUiNavDest)
  | settingsCat (cat : SettingsCategoryModel)
  | settingVal (setting : SettingModel)
  | deserResult (resultId : Nat)
  | fn1 (lam : AsncLam1)
  | fn2 (lam : AsncLam2)
  | parsedFragment (fragment : String)
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev AsncVal := Jvm.JvmVal AsncExt

/-- Domain heap holding the live `AppBackstackState` (backed directly by `:navigation`'s
    `Navigation.Model.BackstackMap AppNavDest`), `popBackstack` invocation counter,
    and any `withExpectedActor`-dispatched `Function2` lambda + entry. -/
structure AsncHeap where
  navState : AppBackstackState := initialAppBackstack
  popCount : Nat := 0
  dispatchedActor : Option (AsncLam2 × BackstackEntry AppNavDest) := none
  deriving DecidableEq, Repr, Inhabited

abbrev AsncState := Jvm.JvmState AsncExt AsncHeap

/-! ### Internal JVM class names -/

private def asncClsLoading : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadingPreferences"
private def asncClsError : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$ErrorLoadingPreferences"
private def asncClsAppState : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppState"
private def asncClsLoadedPrefs : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences"
private def asncClsNavEventInfo : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo"
private def asncClsPrefsHolder : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$preferencesHolder$1$1"
private def asncClsNavCtrlRef : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$backstackMapSerializer$1$1"
private def asncClsToBrowserFragRef : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$1$1"
private def asncClsParseBrowserFragRef : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$2$1"
private def asncClsAppStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$3$1"
private def asncClsNavKt : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt"

private def asncClsNav : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
private def asncClsNavCellUniv : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse"
private def asncClsNavList : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
private def asncClsNavDetail : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail"
private def asncClsNavDeser : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo"

private def asncClsUiNav : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
private def asncClsUiCellUniv : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse"
private def asncClsUiList : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList"
private def asncClsUiDetail : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail"
private def asncClsUiDeser : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo"
private def asncClsListDetailInfo : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo"

private def asncClsNavState : String :=
  "com/alexvanyo/composelife/navigation/NavigationState"
private def asncClsBackstackState : String :=
  "com/alexvanyo/composelife/navigation/BackstackState"
private def asncClsMutNavCtrl : String :=
  "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController"
private def asncClsBackstackEntry : String :=
  "com/alexvanyo/composelife/navigation/BackstackEntry"
private def asncClsNavEntry : String :=
  "com/alexvanyo/composelife/navigation/NavigationEntry"

private def asncClsSettingsCat : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory"
private def asncClsSetting : String :=
  "com/alexvanyo/composelife/ui/settings/Setting"
private def asncClsDeserResult : String :=
  "com/alexvanyo/composelife/model/DeserializationResult"

/-! ### Hook helpers & live-classpath-aligned JVM hooks -/

private def asncIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadingPreferences",
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppState"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$ErrorLoadingPreferences",
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppState"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo",
      "androidx/navigationevent/NavigationEventInfo"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$preferencesHolder$1$1",
      "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$backstackMapSerializer$1$1",
      "kotlin/jvm/internal/PropertyReference1Impl"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$1$1",
      "kotlin/jvm/internal/FunctionReferenceImpl"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$2$1",
      "kotlin/jvm/internal/FunctionReferenceImpl"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$3$1",
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$3$1",
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppState"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController",
      "com/alexvanyo/composelife/navigation/BackstackState"
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController",
      "com/alexvanyo/composelife/navigation/NavigationState"
  | "com/alexvanyo/composelife/navigation/BackstackState",
      "com/alexvanyo/composelife/navigation/NavigationState"
  | "com/alexvanyo/composelife/navigation/BackstackEntry",
      "com/alexvanyo/composelife/navigation/NavigationEntry"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def asncExtInstanceOf (cls : String) (e : AsncExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .sceneKeyPair _ _ _ => cls == "kotlin/Pair"
  | .prefsState _ => cls == "androidx/compose/runtime/State"
  | .loadedPrefs _ => cls == "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"
  | .uiGraph _ => cls == "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph"
  | .loadedUi _ => cls == "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences"
  | .navController =>
      cls == asncClsMutNavCtrl || cls == asncClsBackstackState || cls == asncClsNavState
  | .uiNavState _ => cls == asncClsBackstackState || cls == asncClsNavState
  | .uuid _ => cls == "kotlin/uuid/Uuid"
  | .navEntry _ _ => cls == asncClsBackstackEntry || cls == asncClsNavEntry
  | .uiEntry _ => cls == asncClsBackstackEntry || cls == asncClsNavEntry
  | .appNavVal .cellUniverse => cls == asncClsNavCellUniv || cls == asncClsNav
  | .appNavVal (.fullscreenSettingsList _ _) => cls == asncClsNavList || cls == asncClsNav
  | .appNavVal (.fullscreenSettingsDetail _ _) => cls == asncClsNavDetail || cls == asncClsNav
  | .appNavVal (.deserializationInfo _) => cls == asncClsNavDeser || cls == asncClsNav
  | .navListHandle _ => cls == asncClsNavList || cls == asncClsNav
  | .appNavSurrogate _ => cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate"
  | .uiNavVal .cellUniverse => cls == asncClsUiCellUniv || cls == asncClsUiNav
  | .uiNavVal (.fullscreenSettingsList _ _ _ _) =>
      cls == asncClsUiList || cls == asncClsUiNav || cls == asncClsListDetailInfo
  | .uiNavVal (.fullscreenSettingsDetail _ _ _ _ _) =>
      cls == asncClsUiDetail || cls == asncClsUiNav || cls == asncClsListDetailInfo
  | .uiNavVal (.deserializationInfo _ _) => cls == asncClsUiDeser || cls == asncClsUiNav
  | .settingsCat .algorithm =>
      cls == asncClsSettingsCat || cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm"
  | .settingsCat _ => cls == asncClsSettingsCat
  | .settingVal _ => cls == asncClsSetting
  | .deserResult _ => cls == asncClsDeserResult
  | .fn1 _ => cls == "kotlin/jvm/functions/Function1"
  | .fn2 _ => cls == "kotlin/jvm/functions/Function2"
  | .parsedFragment _ => cls == "java/util/List"
  | .otherObj _ => false

private def asncExtCheckCast (cls : String) (e : AsncExt) : Option AsncVal :=
  if asncExtInstanceOf cls e then some (.ext e) else none

private def asncFormatConcatArg (_jh : Jvm.JvmHeap AsncExt) (_hp : AsncHeap) : AsncVal → Option String
  | .ext (.sceneKeyPair _ label _) => some label
  | _ => none

private def asncResolveStatic (st : AsncState) (cls field _desc : String) : Option AsncVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some .unit
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm", "INSTANCE" =>
    some (.ext (.settingsCat .algorithm))
  | _, _ => st.jvmHeap.getStatic? cls field

private def asncStepNewClass : AsncState → String → Option AsncState ⊕ Option AsncVal
  | ⟨pc, stack, locals, jh, hp⟩, cls =>
    let (addr, jh') := jh.alloc (.instance cls [])
    .inl (some ⟨pc + 1, .heapRef addr :: stack, locals, jh', hp⟩)

private def asncExtractNavDestFromHeap (jh : Jvm.JvmHeap AsncExt) (v : AsncVal) (nextFreshId : EntryId) :
    Option (AppNavDest × EntryId × EntryId) :=
  match v with
  | .ext (.appNavVal dest) => some (dest, nextFreshId, nextFreshId + 1)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" fields) =>
      match fields.lookup "settingsCategory" with
      | some (.ext (.settingsCat cat)) =>
        some (.fullscreenSettingsList cat (nextFreshId + 1), nextFreshId, nextFreshId + 2)
      | _ => none
    | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail" fields) =>
      match fields.lookup "settingsCategory", fields.lookup "settingToScrollTo" with
      | some (.ext (.settingsCat cat)), some (.ext (.settingVal setting)) =>
        some (.fullscreenSettingsDetail cat (some setting), nextFreshId, nextFreshId + 1)
      | some (.ext (.settingsCat cat)), some .null =>
        some (.fullscreenSettingsDetail cat none, nextFreshId, nextFreshId + 1)
      | _, _ => none
    | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" fields) =>
      match fields.lookup "deserializationResult" with
      | some (.ext (.deserResult rid)) =>
        some (.deserializationInfo rid, nextFreshId, nextFreshId + 1)
      | _ => none
    | _ => none
  | _ => none

private def asncStepInvokeDynamic (st : AsncState) (bsmKind bsmArg desc : String) :
    Option AsncState ⊕ Option AsncVal :=
  if bsmKind != "LambdaMetafactory" then .inr none
  else
    match st.stack with
    | .ext (.uiNavState uiDest) :: .ext .navController :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 (.onBackPressed uiDest)) :: rest })
    | .ext (.settingVal setting) :: .ext .navController :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 (.onOpenInSettingsClicked setting)) :: rest })
    | .ext (.settingsCat cat) :: .ext .navController :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 (.onSettingsCategoryClicked cat)) :: rest })
    | .ext (.deserResult rid) :: .ext .navController :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 (.onViewDeserializationInfo rid)) :: rest })
    | .ext .navController :: rest =>
      if desc == "()Lkotlin/jvm/functions/Function1;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 .isFullscreenSettingsList) :: .ext .navController :: rest })
      else
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 .onSeeMoreSettingsClicked) :: rest })
    | rest =>
      if desc == "()Lkotlin/jvm/functions/Function1;" && bsmArg != "" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 .isFullscreenSettingsList) :: rest })
      else .inr none

private def asncStepInvokeSpecial (st : AsncState) (cls method desc : String) :
    Option AsncState ⊕ Option AsncVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "androidx/navigationevent/NavigationEventInfo", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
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
  | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
      "(ILjava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
      .i32 flags :: .str sig :: .str name :: .classRef owner :: .i32 arity :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance objCls
          [("arity", .i32 arity), ("owner", .classRef owner), ("name", .str name),
           ("signature", .str sig), ("flags", .i32 flags)])
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadingPreferences", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$ErrorLoadingPreferences", "<init>", "()V",
      .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$backstackMapSerializer$1$1",
      "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance objCls
            [("owner", .classRef asncClsNav),
             ("name", .str "surrogate"),
             ("signature", .str "getSurrogate()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate;"),
             ("flags", .i32 0)])
        })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$1$1",
      "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance objCls
            [("arity", .i32 1),
             ("owner", .classRef asncClsNavKt),
             ("name", .str "toBrowserFragment"),
             ("signature", .str "toBrowserFragment(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/String;"),
             ("flags", .i32 1)])
        })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$2$1",
      "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance objCls
            [("arity", .i32 1),
             ("owner", .classRef asncClsNavKt),
             ("name", .str "parseComposeLifeBrowserFragment"),
             ("signature", .str "parseComposeLifeBrowserFragment(Ljava/lang/String;)Ljava/util/List;"),
             ("flags", .i32 1)])
        })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo", "<init>", "(Lkotlin/Pair;)V",
      sceneKeyVal :: .heapRef addr :: rest =>
    if sceneKeyVal.isNull then .inr none
    else
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance asncClsNavEventInfo [("sceneKey", sceneKeyVal)])
        })
      | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList", "<init>",
      "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)V",
      .ext (.settingsCat cat) :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance asncClsNavList [("settingsCategory", .ext (.settingsCat cat))])
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail", "<init>",
      "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;Lcom/alexvanyo/composelife/ui/settings/Setting;)V",
      settingVal :: .ext (.settingsCat cat) :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail" _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance asncClsNavDetail
          [("settingsCategory", .ext (.settingsCat cat)), ("settingToScrollTo", settingVal)])
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo", "<init>",
      "(Lcom/alexvanyo/composelife/model/DeserializationResult;)V",
      .ext (.deserResult rid) :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" _) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance asncClsNavDeser
          [("deserializationResult", .ext (.deserResult rid))])
      })
    | _ => .inr none
  | _, _, _, _ => .inr none

private def asncStepInvokeStatic (st : AsncState) (cls method desc : String) :
    Option AsncState ⊕ Option AsncVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt",
      "toBrowserFragment",
      "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/String;",
      .ext (.navEntry _ entry) :: rest =>
    let frag : String :=
      match entry.value with
      | .cellUniverse => ""
      | .fullscreenSettingsList _ _ => "settings"
      | .fullscreenSettingsDetail .algorithm _ => "settings/algorithm"
      | .fullscreenSettingsDetail .visual _ => "settings/visual"
      | .fullscreenSettingsDetail .patternCollections _ => "settings/pattern-collections"
      | .fullscreenSettingsDetail .featureFlags _ => "settings/feature-flags"
      | .deserializationInfo _ => "deserialization-info"
    .inl (some { st with pc := st.pc + 1, stack := .str frag :: rest })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt",
      "parseComposeLifeBrowserFragment",
      "(Ljava/lang/String;)Ljava/util/List;",
      .str frag :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.parsedFragment frag) :: rest })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt",
      "access$rememberComposeLifeAppState_qbiQJsE$lambda$0",
      "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;",
      .ext (.prefsState prefs) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs prefs) :: rest })
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "getCanNavigateBack",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;)Z",
      .ext .navController :: rest =>
    let b := canNavigateBackModel st.heap.navState.entryMap st.heap.navState.currentEntryId
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/navigation/NavigationStateKt",
      "getCurrentEntry",
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;",
      .ext .navController :: rest =>
    match currentEntryModel st.heap.navState.entryMap st.heap.navState.currentEntryId with
    | some entry =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.navEntry st.heap.navState.currentEntryId entry) :: rest
      })
    | none => .inr none
  | "com/alexvanyo/composelife/navigation/NavigationStateKt",
      "getCurrentEntry",
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;",
      .ext (.uiNavState uiDest) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uiEntry uiDest) :: rest })
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "withExpectedActor",
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z",
      .ext (.fn2 lam) :: actorIdVal :: .ext .navController :: rest =>
    let isExpected : Bool :=
      match actorIdVal with
      | .null => true
      | .ext (.uuid aid) => aid == st.heap.navState.currentEntryId
      | _ => false
    if isExpected then
      match currentEntryModel st.heap.navState.entryMap st.heap.navState.currentEntryId with
      | some curEntry =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .i32 1 :: rest
          heap := { st.heap with dispatchedActor := some (lam, curEntry) }
        })
      | none => .inr none
    else
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 0 :: rest
      })
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popBackstack",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;)V",
      .ext .navController :: rest =>
    match popBackstackModel st.heap.navState.entryMap st.heap.navState.currentEntryId with
    | .ok m' cur' =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := {
          st.heap with
          navState := { st.heap.navState with entryMap := m', currentEntryId := cur' }
          popCount := st.heap.popCount + 1
        }
      })
    | .error _ => .inr none
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "navigate",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;)V",
      .ext (.uuid explicitId) :: .ext (.appNavVal dest) :: .ext .navController :: rest =>
    match navigateValueModel st.heap.navState.entryMap st.heap.navState.currentEntryId dest explicitId with
    | .ok m' cur' =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := {
          st.heap with
          navState := { st.heap.navState with entryMap := m', currentEntryId := cur' }
        }
      })
    | .error _ => .inr none
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "navigate$default",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V",
      .null :: .i32 mask :: idVal :: destVal :: .ext .navController :: rest =>
    if (mask &&& 2) != 0 then
      match asncExtractNavDestFromHeap st.jvmHeap destVal st.heap.navState.nextFreshId with
      | some (dest, freshId, nextFresh') =>
        match navigateValueModel st.heap.navState.entryMap st.heap.navState.currentEntryId dest freshId with
        | .ok m' cur' =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := {
              st.heap with
              navState := { entryMap := m', currentEntryId := cur', nextFreshId := nextFresh' }
            }
          })
        | .error _ => .inr none
      | none => .inr none
    else
      match idVal, asncExtractNavDestFromHeap st.jvmHeap destVal st.heap.navState.nextFreshId with
      | .ext (.uuid explicitId), some (dest, _, _) =>
        match navigateValueModel st.heap.navState.entryMap st.heap.navState.currentEntryId dest explicitId with
        | .ok m' cur' =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := {
              st.heap with
              navState := { st.heap.navState with entryMap := m', currentEntryId := cur' }
            }
          })
        | .error _ => .inr none
      | _, _ => .inr none
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpToValue$default",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;ZILjava/lang/Object;)V",
      .null :: .i32 mask :: inclVal :: .ext (.fn1 .isFullscreenSettingsList) :: .ext .navController :: rest =>
    let inclusive : Bool :=
      if (mask &&& 2) != 0 then false
      else
        match inclVal.asI32? with
        | some v => v != 0
        | none => false
    match popUpToValueModel st.heap.navState.entryMap st.heap.navState.currentEntryId
        asncIsFullscreenSettingsList inclusive with
    | .ok m' cur' =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := {
          st.heap with
          navState := { st.heap.navState with entryMap := m', currentEntryId := cur' }
        }
      })
    | .error _ => .inr none
  | _, _, _, _ => .inr none

private def asncStepInvokeVirtual (st : AsncState) (cls method desc : String) :
    Option AsncState ⊕ Option AsncVal :=
  match cls, method, desc, st.stack with
  | "kotlin/Pair", "hashCode", "()I", .ext (.sceneKeyPair _ _ h) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo", "copy",
      "(Lkotlin/Pair;)Lcom/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo;",
      sceneKeyVal :: .heapRef _selfAddr :: rest =>
    if sceneKeyVal.isNull then .inr none
    else
      let (newAddr, jh') := st.jvmHeap.alloc (.instance asncClsNavEventInfo [("sceneKey", sceneKeyVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue", "()Ljava/lang/Object;",
      .ext (.navEntry eid entry) :: rest =>
    let val : AsncVal :=
      match entry.value with
      | .fullscreenSettingsList _ _ => .ext (.navListHandle eid)
      | dest => .ext (.appNavVal dest)
    .inl (some { st with pc := st.pc + 1, stack := val :: rest })
  | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue", "()Ljava/lang/Object;",
      .ext (.uiEntry uiDest) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNavVal uiDest) :: rest })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "setSettingsCategory", "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)V",
      .ext (.settingsCat cat) :: .ext (.navListHandle eid) :: rest =>
    match mapLookup st.heap.navState.entryMap eid with
    | some listEntry =>
      let updated := updateListCategoryInEntry cat listEntry
      let m' := mapPut st.heap.navState.entryMap eid updated
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with navState := { st.heap.navState with entryMap := m' } }
      })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "getTransientFullscreenSettingsDetail",
      "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;",
      .ext (.navListHandle eid) :: rest =>
    match mapLookup st.heap.navState.entryMap eid with
    | some listEntry =>
      match listEntry.value with
      | .fullscreenSettingsList cat _ =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.appNavVal (.fullscreenSettingsDetail cat none)) :: rest
        })
      | _ => .inr none
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "getTransientDetailId", "()Lkotlin/uuid/Uuid;",
      .ext (.navListHandle eid) :: rest =>
    match mapLookup st.heap.navState.entryMap eid with
    | some listEntry =>
      match listEntry.value with
      | .fullscreenSettingsList _ tdId =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid tdId) :: rest })
      | _ => .inr none
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$1$1",
      "invoke", "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/String;",
      .ext (.navEntry _ entry) :: .heapRef _ :: rest =>
    let frag : String :=
      match entry.value with
      | .cellUniverse => ""
      | .fullscreenSettingsList _ _ => "settings"
      | .fullscreenSettingsDetail .algorithm _ => "settings/algorithm"
      | .fullscreenSettingsDetail .visual _ => "settings/visual"
      | .fullscreenSettingsDetail .patternCollections _ => "settings/pattern-collections"
      | .fullscreenSettingsDetail .featureFlags _ => "settings/feature-flags"
      | .deserializationInfo _ => "deserialization-info"
    .inl (some { st with pc := st.pc + 1, stack := .str frag :: rest })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$rememberComposeLifeAppState$2$1",
      "invoke", "(Ljava/lang/String;)Ljava/util/List;",
      .str frag :: .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.parsedFragment frag) :: rest })
  | _, _, _, _ => .inr none

private def asncStepInvokeInterface (st : AsncState) (cls method desc : String) :
    Option AsncState ⊕ Option AsncVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation", "getSurrogate",
      "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate;",
      .ext (.appNavVal dest) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.appNavSurrogate dest) :: rest })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph",
      "getComposeLifeAppUiWithLoadedPreferences",
      "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences;",
      .ext (.uiGraph uiId) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedUi uiId) :: rest })
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", "isListVisible", "()Z",
      .ext (.uiNavVal (.fullscreenSettingsList _ l _ _)) :: rest
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", "isListVisible", "()Z",
      .ext (.uiNavVal (.fullscreenSettingsDetail _ _ l _ _)) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if l then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", "isDetailVisible", "()Z",
      .ext (.uiNavVal (.fullscreenSettingsList _ _ d _)) :: rest
  | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", "isDetailVisible", "()Z",
      .ext (.uiNavVal (.fullscreenSettingsDetail _ _ _ d _)) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if d then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/ui/settings/Setting", "getCategory",
      "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;",
      .ext (.settingVal setting) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.settingsCat setting.category) :: rest })
  | _, _, _, _ => .inr none

/-- JVM execution hooks for `AppStateAndNavController` proofs. -/
def asncHooks : Jvm.JvmHooks AsncExt AsncHeap where
  isSubtypeOf := asncIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf asncExtInstanceOf
  checkCast := Jvm.defaultCheckCast asncExtCheckCast
  resolveStatic := asncResolveStatic
  stepNewClass := asncStepNewClass
  stepInvokeDynamic := asncStepInvokeDynamic
  stepInvokeSpecial := asncStepInvokeSpecial
  stepInvokeStatic := asncStepInvokeStatic
  stepInvokeVirtual := asncStepInvokeVirtual
  stepInvokeInterface := asncStepInvokeInterface
  formatConcatArgExt := asncFormatConcatArg

local instance : Jvm.HasDefaultIsZero asncHooks := ⟨rfl⟩

def initAsncSt (slots : List (Nat × AsncVal)) (jh : Jvm.JvmHeap AsncExt := {})
    (hp : AsncHeap := {}) : AsncState :=
  Jvm.initJvmState slots .null hp jh

/-- Canonical `ComposeLifeAppKt$rememberComposeLifeAppState$1$1` heap object at address `0`. -/
def mkAsncAppStateHeap (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) :
    Jvm.JvmHeap AsncExt :=
  { objects := #[.instance asncClsAppStateImpl
      [("$uiWithLoadedPreferencesGraph", .ext (.uiGraph uiId)),
       ("$navigationUiState", .ext (.uiNavState uiDest)),
       ("$navController", .ext .navController),
       ("$currentEntryId", .ext (.uuid actorEntryId))]] }

/-! ### Private helper lemmas -/

private theorem asncMapLookup_mapPut_self {α : Type} (m : BackstackMap α) (k : EntryId)
    (v : BackstackEntry α) :
    mapLookup (mapPut m k v) k = some v := by
  simp [mapLookup, mapPut]

private theorem asncUpdateListCategory_value (cat oldCat : SettingsCategoryModel) (tdId : EntryId)
    (e : BackstackEntry AppNavDest) (hv : e.value = .fullscreenSettingsList oldCat tdId) :
    (updateListCategoryInEntry cat e).value = .fullscreenSettingsList cat tdId := by
  cases e with
  | root v eid =>
    dsimp [BackstackEntry.value] at hv
    subst hv
    rfl
  | node v prev eid =>
    dsimp [BackstackEntry.value] at hv
    subst hv
    rfl

private theorem asncExt_equalsModeled (jh : Jvm.JvmHeap AsncExt) (e : AsncExt) :
    (Jvm.JvmVal.ext e).equalsModeled jh (fun x => asncHooks.beqExt x x) = true := by
  simp [Jvm.JvmVal.equalsModeled, asncHooks]

private theorem asncExt_beqVal_eq (e1 e2 : AsncExt) :
    Jvm.JvmVal.beqVal asncHooks.beqExt (.ext e1) (.ext e2) = decide (e1 = e2) := rfl

private theorem asncStatic_ctrl (st : AsncState) (m d : String) :
    Jvm.stepInvokeStaticGeneric asncHooks st
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt" m d =
    asncStepInvokeStatic st
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt" m d := rfl

private theorem asncStatic_navState (st : AsncState) (m d : String) :
    Jvm.stepInvokeStaticGeneric asncHooks st
      "com/alexvanyo/composelife/navigation/NavigationStateKt" m d =
    asncStepInvokeStatic st
      "com/alexvanyo/composelife/navigation/NavigationStateKt" m d := rfl

private theorem asncVirtual_entry (st : AsncState) (m d : String) :
    Jvm.stepInvokeVirtualGeneric asncHooks st
      "com/alexvanyo/composelife/navigation/BackstackEntry" m d =
    asncStepInvokeVirtual st
      "com/alexvanyo/composelife/navigation/BackstackEntry" m d := rfl

private theorem asncVirtual_list (st : AsncState) (m d : String) :
    Jvm.stepInvokeVirtualGeneric asncHooks st
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" m d =
    asncStepInvokeVirtual st
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" m d := rfl

private theorem asncStep_withExpectedActor_match
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {lam : AsncLam2}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    {head : BackstackEntry AppNavDest}
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "withExpectedActor"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" ::
        rest)
      ⟨pc0, .ext (.fn2 lam) :: .ext (.uuid s.currentEntryId) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 1 :: stk, locs, jh, ⟨s, popCnt, some (lam, head)⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_ctrl]
  have h : asncStepInvokeStatic
      ⟨pc, .ext (.fn2 lam) :: .ext (.uuid s.currentEntryId) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" =
      (if (s.currentEntryId == s.currentEntryId) then
        match mapLookup s.entryMap s.currentEntryId with
        | some curEntry => .inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, ⟨s, popCnt, some (lam, curEntry)⟩⟩)
        | none => .inr none
       else .inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩)) := rfl
  rw [h, beq_self_eq_true, hhead]
  rfl

private theorem asncStep_withExpectedActor_mismatch
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {lam : AsncLam2}
    {actorId : EntryId} {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    (hne : actorId ≠ s.currentEntryId) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "withExpectedActor"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" ::
        rest)
      ⟨pc0, .ext (.fn2 lam) :: .ext (.uuid actorId) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 0 :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_ctrl]
  have h : asncStepInvokeStatic
      ⟨pc, .ext (.fn2 lam) :: .ext (.uuid actorId) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "withExpectedActor"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function2;)Z" =
      (if (actorId == s.currentEntryId) then
        match mapLookup s.entryMap s.currentEntryId with
        | some curEntry => .inl (some ⟨pc + 1, .i32 1 :: stk, locs, jh, ⟨s, popCnt, some (lam, curEntry)⟩⟩)
        | none => .inr none
       else .inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩)) := rfl
  have hbeq : (actorId == s.currentEntryId) = false := decide_eq_false hne
  rw [h, hbeq]
  rfl

private theorem asncStep_getCurrentEntry_nav
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    {head : BackstackEntry AppNavDest}
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt"
        "getCurrentEntry"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;" ::
        rest)
      ⟨pc0, .ext .navController :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, .ext (.navEntry s.currentEntryId head) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_navState]
  have h : asncStepInvokeStatic
      ⟨pc, .ext .navController :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/NavigationStateKt"
      "getCurrentEntry"
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;" =
      (match mapLookup s.entryMap s.currentEntryId with
       | some entry => .inl (some ⟨pc + 1, .ext (.navEntry s.currentEntryId entry) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩)
       | none => .inr none) := rfl
  rw [h, hhead]

private theorem asncStep_popBackstack
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    {m' : BackstackMap AppNavDest} {cur' : EntryId}
    (hpop : popBackstackModel s.entryMap s.currentEntryId = .ok m' cur') :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "popBackstack"
        "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;)V" ::
        rest)
      ⟨pc0, .ext .navController :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, stk, locs, jh, ⟨{ s with entryMap := m', currentEntryId := cur' }, popCnt + 1, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_ctrl]
  have h : asncStepInvokeStatic
      ⟨pc, .ext .navController :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "popBackstack"
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;)V" =
      (match popBackstackModel s.entryMap s.currentEntryId with
       | .ok m' cur' => .inl (some ⟨pc + 1, stk, locs, jh,
           ⟨{ s with entryMap := m', currentEntryId := cur' }, popCnt + 1, disp⟩⟩)
       | .error _ => .inr none) := rfl
  rw [h, hpop]

private theorem asncStep_navigateDefault
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {destVal : AsncVal} {stk : List AsncVal} {locs : Nat → AsncVal}
    {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    {dest : AppNavDest} {freshId nextFresh' cur' : EntryId} {m' : BackstackMap AppNavDest}
    (hextr : asncExtractNavDestFromHeap jh destVal s.nextFreshId = some (dest, freshId, nextFresh'))
    (hnav : navigateValueModel s.entryMap s.currentEntryId dest freshId = .ok m' cur') :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "navigate$default"
        "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V" ::
        rest)
      ⟨pc0, .null :: .i32 2 :: .null :: destVal :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, stk, locs, jh, ⟨{ entryMap := m', currentEntryId := cur', nextFreshId := nextFresh' }, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_ctrl]
  have h : asncStepInvokeStatic
      ⟨pc, .null :: .i32 2 :: .null :: destVal :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "navigate$default"
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V" =
      (match asncExtractNavDestFromHeap jh destVal s.nextFreshId with
       | some (dest, freshId, nextFresh') =>
         match navigateValueModel s.entryMap s.currentEntryId dest freshId with
         | .ok m' cur' => .inl (some ⟨pc + 1, stk, locs, jh,
             ⟨{ entryMap := m', currentEntryId := cur', nextFreshId := nextFresh' }, popCnt, disp⟩⟩)
         | .error _ => .inr none
       | none => .inr none) := rfl
  rw [h, hextr]
  dsimp only
  rw [hnav]

private theorem asncStep_navigate_explicit
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {dest : AppNavDest} {explicitId cur' : EntryId} {m' : BackstackMap AppNavDest}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    (hnav : navigateValueModel s.entryMap s.currentEntryId dest explicitId = .ok m' cur') :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "navigate"
        "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;)V" ::
        rest)
      ⟨pc0, .ext (.uuid explicitId) :: .ext (.appNavVal dest) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, stk, locs, jh, ⟨{ s with entryMap := m', currentEntryId := cur' }, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_ctrl]
  have h : asncStepInvokeStatic
      ⟨pc, .ext (.uuid explicitId) :: .ext (.appNavVal dest) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "navigate"
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;)V" =
      (match navigateValueModel s.entryMap s.currentEntryId dest explicitId with
       | .ok m' cur' => .inl (some ⟨pc + 1, stk, locs, jh,
           ⟨{ s with entryMap := m', currentEntryId := cur' }, popCnt, disp⟩⟩)
       | .error _ => .inr none) := rfl
  rw [h, hnav]

private theorem asncStep_popUpToValueDefault
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    {m' : BackstackMap AppNavDest} {cur' : EntryId}
    (hpop : popUpToValueModel s.entryMap s.currentEntryId
      asncIsFullscreenSettingsList false = .ok m' cur') :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokestatic "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
        "popUpToValue$default"
        "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;ZILjava/lang/Object;)V" ::
        rest)
      ⟨pc0, .null :: .i32 2 :: .i32 0 :: .ext (.fn1 .isFullscreenSettingsList) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, stk, locs, jh, ⟨{ s with entryMap := m', currentEntryId := cur' }, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step asncHooks
  rw [asncStatic_ctrl]
  have h : asncStepInvokeStatic
      ⟨pc, .null :: .i32 2 :: .i32 0 :: .ext (.fn1 .isFullscreenSettingsList) :: .ext .navController :: stk,
        locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
      "popUpToValue$default"
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;ZILjava/lang/Object;)V" =
      (match popUpToValueModel s.entryMap s.currentEntryId asncIsFullscreenSettingsList false with
       | .ok m' cur' => .inl (some ⟨pc + 1, stk, locs, jh,
           ⟨{ s with entryMap := m', currentEntryId := cur' }, popCnt, disp⟩⟩)
       | .error _ => .inr none) := rfl
  rw [h, hpop]

private theorem asncStep_getValue_navEntry
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {eid : EntryId} {entry : BackstackEntry AppNavDest} {v : AsncVal}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt} {hp : AsncHeap}
    (hv : (match entry.value with
           | .fullscreenSettingsList _ _ => Jvm.JvmVal.ext (.navListHandle eid)
           | dest => .ext (.appNavVal dest)) = v) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokevirtual "com/alexvanyo/composelife/navigation/BackstackEntry" "getValue" "()Ljava/lang/Object;" :: rest)
      ⟨pc0, .ext (.navEntry eid entry) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokevirtual_step asncHooks
  rw [asncVirtual_entry]
  have h : asncStepInvokeVirtual
      ⟨pc, .ext (.navEntry eid entry) :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/navigation/BackstackEntry" "getValue" "()Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, (match entry.value with
        | .fullscreenSettingsList _ _ => Jvm.JvmVal.ext (.navListHandle eid)
        | dest => .ext (.appNavVal dest)) :: stk, locs, jh, hp⟩) := rfl
  rw [h, hv]

private theorem asncStep_setSettingsCategory
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {eid : EntryId} {cat : SettingsCategoryModel} {listEntry : BackstackEntry AppNavDest}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    (hlist : mapLookup s.entryMap eid = some listEntry) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokevirtual "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
        "setSettingsCategory" "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)V" :: rest)
      ⟨pc0, .ext (.settingsCat cat) :: .ext (.navListHandle eid) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, stk, locs, jh,
        ⟨{ s with entryMap := mapPut s.entryMap eid (updateListCategoryInEntry cat listEntry) }, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokevirtual_step asncHooks
  rw [asncVirtual_list]
  have h : asncStepInvokeVirtual
      ⟨pc, .ext (.settingsCat cat) :: .ext (.navListHandle eid) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
      "setSettingsCategory" "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)V" =
      (match mapLookup s.entryMap eid with
       | some listEntry => .inl (some ⟨pc + 1, stk, locs, jh,
           ⟨{ s with entryMap := mapPut s.entryMap eid (updateListCategoryInEntry cat listEntry) }, popCnt, disp⟩⟩)
       | none => .inr none) := rfl
  rw [h, hlist]

private theorem asncStep_getTransientDetail
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {eid tdId : EntryId} {cat : SettingsCategoryModel} {listEntry : BackstackEntry AppNavDest}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    (hlist : mapLookup s.entryMap eid = some listEntry)
    (hval : listEntry.value = .fullscreenSettingsList cat tdId) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokevirtual "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
        "getTransientFullscreenSettingsDetail"
        "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;" :: rest)
      ⟨pc0, .ext (.navListHandle eid) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, .ext (.appNavVal (.fullscreenSettingsDetail cat none)) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokevirtual_step asncHooks
  rw [asncVirtual_list]
  have h : asncStepInvokeVirtual
      ⟨pc, .ext (.navListHandle eid) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
      "getTransientFullscreenSettingsDetail"
      "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;" =
      (match mapLookup s.entryMap eid with
       | some listEntry =>
         match listEntry.value with
         | .fullscreenSettingsList cat _ =>
           .inl (some ⟨pc + 1, .ext (.appNavVal (.fullscreenSettingsDetail cat none)) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩)
         | _ => .inr none
       | none => .inr none) := rfl
  rw [h, hlist]
  dsimp only
  rw [hval]

private theorem asncStep_getTransientDetailId
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr}
    {eid tdId : EntryId} {cat : SettingsCategoryModel} {listEntry : BackstackEntry AppNavDest}
    {stk : List AsncVal} {locs : Nat → AsncVal} {jh : Jvm.JvmHeap AsncExt}
    {s : AppBackstackState} {popCnt : Nat} {disp : Option (AsncLam2 × BackstackEntry AppNavDest)}
    (hlist : mapLookup s.entryMap eid = some listEntry)
    (hval : listEntry.value = .fullscreenSettingsList cat tdId) :
    Jvm.runJvmResFast asncHooks (f + 1) prog pc
      (.invokevirtual "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
        "getTransientDetailId" "()Lkotlin/uuid/Uuid;" :: rest)
      ⟨pc0, .ext (.navListHandle eid) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ =
    Jvm.runJvmResFast asncHooks f prog (pc + 1) rest
      ⟨pc + 1, .ext (.uuid tdId) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩ := by
  apply Jvm.runJvmResFast_invokevirtual_step asncHooks
  rw [asncVirtual_list]
  have h : asncStepInvokeVirtual
      ⟨pc, .ext (.navListHandle eid) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
      "getTransientDetailId" "()Lkotlin/uuid/Uuid;" =
      (match mapLookup s.entryMap eid with
       | some listEntry =>
         match listEntry.value with
         | .fullscreenSettingsList _ tdId =>
           .inl (some ⟨pc + 1, .ext (.uuid tdId) :: stk, locs, jh, ⟨s, popCnt, disp⟩⟩)
         | _ => .inr none
       | none => .inr none) := rfl
  rw [h, hlist]
  dsimp only
  rw [hval]

/-! ### Cross-module contract descriptor alignment with `:navigation` -/

theorem asnc_navigation_contract_descriptors_match :
    ComposeLife.Navigation.Contract.controllerClass =
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt" ∧
    ComposeLife.Navigation.Contract.canNavigateBackMethod = "getCanNavigateBack" ∧
    ComposeLife.Navigation.Contract.canNavigateBackDesc =
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;)Z" ∧
    ComposeLife.Navigation.Contract.navigationStateClass =
      "com/alexvanyo/composelife/navigation/NavigationStateKt" ∧
    ComposeLife.Navigation.Contract.currentEntryMethod = "getCurrentEntry" ∧
    ComposeLife.Navigation.Contract.currentEntryDesc =
      "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Group 1: `ComposeLifeAppState$LoadingPreferences` (5 progs) -/

theorem loadingPreferences_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppState_LoadingPreferences_init_prog
        (initAsncSt [(0, .heapRef 0)] { objects := #[.instance asncClsLoading []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem loadingPreferences_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppState_LoadingPreferences_toString_prog
        (initAsncSt [(0, .heapRef 0)]) = some (.str "LoadingPreferences", endSt) := by
  jvm_prove

theorem loadingPreferences_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppState_LoadingPreferences_hashCode_prog
        (initAsncSt [(0, .heapRef 0)]) = some (.i32 1817404723, endSt) := by
  jvm_prove

theorem loadingPreferences_equals_equiv :
    let jh0 : Jvm.JvmHeap AsncExt :=
      { objects := #[.instance asncClsLoading [], .instance asncClsLoading [], .instance asncClsError []] }
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_LoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 0)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_LoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_LoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_LoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 2)] jh0) = some (.i32 0, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    jvm_prove

theorem loadingPreferences_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppState_LoadingPreferences_clinit_prog
        (initAsncSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? asncClsLoading "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-! ### Group 2: `ComposeLifeAppState$ErrorLoadingPreferences` (5 progs) -/

theorem errorLoadingPreferences_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppState_ErrorLoadingPreferences_init_prog
        (initAsncSt [(0, .heapRef 0)] { objects := #[.instance asncClsError []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem errorLoadingPreferences_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppState_ErrorLoadingPreferences_toString_prog
        (initAsncSt [(0, .heapRef 0)]) = some (.str "ErrorLoadingPreferences", endSt) := by
  jvm_prove

theorem errorLoadingPreferences_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppState_ErrorLoadingPreferences_hashCode_prog
        (initAsncSt [(0, .heapRef 0)]) = some (.i32 3180387725, endSt) := by
  jvm_prove

theorem errorLoadingPreferences_equals_equiv :
    let jh0 : Jvm.JvmHeap AsncExt :=
      { objects := #[.instance asncClsError [], .instance asncClsError [], .instance asncClsLoading []] }
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_ErrorLoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 0)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_ErrorLoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_ErrorLoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 20 ComposeLifeAppState_ErrorLoadingPreferences_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 2)] jh0) = some (.i32 0, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    jvm_prove

theorem errorLoadingPreferences_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppState_ErrorLoadingPreferences_clinit_prog
        (initAsncSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? asncClsError "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-! ### Group 3: `ComposeLifeAppNavigationEventInfo` (8 progs) -/

theorem navEventInfo_init_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AsncVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppNavigationEventInfo_init_prog
        (initAsncSt [(0, .heapRef 0), (1, keyVal)] { objects := #[.instance asncClsNavEventInfo []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance asncClsNavEventInfo [("sceneKey", keyVal)]) := by
  dsimp only
  jvm_prove

theorem navEventInfo_getSceneKey_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AsncVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppNavigationEventInfo_getSceneKey_prog
        (initAsncSt [(0, .heapRef 0)]
          { objects := #[.instance asncClsNavEventInfo [("sceneKey", keyVal)]] }) =
        some (keyVal, endSt) := by
  dsimp only
  jvm_prove

theorem navEventInfo_component1_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AsncVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10 ComposeLifeAppNavigationEventInfo_component1_prog
        (initAsncSt [(0, .heapRef 0)]
          { objects := #[.instance asncClsNavEventInfo [("sceneKey", keyVal)]] }) =
        some (keyVal, endSt) := by
  dsimp only
  jvm_prove

theorem navEventInfo_copy_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let k1 : AsncVal := .ext (.sceneKeyPair id1 l1 h1)
    let k2 : AsncVal := .ext (.sceneKeyPair id2 l2 h2)
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppNavigationEventInfo_copy_prog
        (initAsncSt [(0, .heapRef 0), (1, k2)]
          { objects := #[.instance asncClsNavEventInfo [("sceneKey", k1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance asncClsNavEventInfo [("sceneKey", k2)]) := by
  dsimp only
  jvm_prove

theorem navEventInfo_copy_default_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let k1 : AsncVal := .ext (.sceneKeyPair id1 l1 h1)
    let k2 : AsncVal := .ext (.sceneKeyPair id2 l2 h2)
    let jh0 : Jvm.JvmHeap AsncExt := { objects := #[.instance asncClsNavEventInfo [("sceneKey", k1)]] }
    (∃ endSt,
      Jvm.runJvmRes asncHooks 20 ComposeLifeAppNavigationEventInfo_copy_default_prog
        (initAsncSt [(0, .heapRef 0), (1, .null), (2, .i32 1), (3, .null)] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance asncClsNavEventInfo [("sceneKey", k1)])) ∧
    (∃ endSt,
      Jvm.runJvmRes asncHooks 20 ComposeLifeAppNavigationEventInfo_copy_default_prog
        (initAsncSt [(0, .heapRef 0), (1, k2), (2, .i32 0), (3, .null)] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance asncClsNavEventInfo [("sceneKey", k2)])) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · jvm_prove
  · jvm_prove

theorem navEventInfo_toString_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AsncVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppNavigationEventInfo_toString_prog
        (initAsncSt [(0, .heapRef 0)]
          { objects := #[.instance asncClsNavEventInfo [("sceneKey", keyVal)]] }) =
        some (.str ("ComposeLifeAppNavigationEventInfo(sceneKey=" ++ label ++ ")"), endSt) := by
  dsimp only
  jvm_prove

theorem navEventInfo_hashCode_equiv (id : Nat) (label : String) (h : UInt32) :
    let keyVal : AsncVal := .ext (.sceneKeyPair id label h)
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppNavigationEventInfo_hashCode_prog
        (initAsncSt [(0, .heapRef 0)]
          { objects := #[.instance asncClsNavEventInfo [("sceneKey", keyVal)]] }) =
        some (.i32 h, endSt) := by
  dsimp only
  jvm_prove

theorem navEventInfo_equals_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let e1 := AsncExt.sceneKeyPair id1 l1 h1
    let e2 := AsncExt.sceneKeyPair id2 l2 h2
    let jh0 : Jvm.JvmHeap AsncExt :=
      { objects := #[.instance asncClsNavEventInfo [("sceneKey", .ext e1)],
                     .instance asncClsNavEventInfo [("sceneKey", .ext e2)],
                     .instance asncClsLoading []] }
    (∃ endSt, Jvm.runJvmRes asncHooks 30 ComposeLifeAppNavigationEventInfo_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 0)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 30 ComposeLifeAppNavigationEventInfo_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 30 ComposeLifeAppNavigationEventInfo_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 2)] jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes asncHooks 30 ComposeLifeAppNavigationEventInfo_equals_prog
        (initAsncSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) =
        some (.i32 (if e1 == e2 then 1 else 0), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · have hm1 := asncExt_equalsModeled
      { objects := #[.instance asncClsNavEventInfo [("sceneKey", .ext (.sceneKeyPair id1 l1 h1))],
                     .instance asncClsNavEventInfo [("sceneKey", .ext (.sceneKeyPair id2 l2 h2))],
                     .instance asncClsLoading []] }
      (.sceneKeyPair id1 l1 h1)
    have hm2 := asncExt_equalsModeled
      { objects := #[.instance asncClsNavEventInfo [("sceneKey", .ext (.sceneKeyPair id1 l1 h1))],
                     .instance asncClsNavEventInfo [("sceneKey", .ext (.sceneKeyPair id2 l2 h2))],
                     .instance asncClsLoading []] }
      (.sceneKeyPair id2 l2 h2)
    by_cases heq : AsncExt.sceneKeyPair id1 l1 h1 = AsncExt.sceneKeyPair id2 l2 h2
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [initAsncSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 13
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr asncHooks rfl (by simp)
        (Jvm.stepInstr_areEqual asncHooks
          (asncExt_equalsModeled _ _) (asncExt_equalsModeled _ _)) rfl]
      rw [asncExt_beqVal_eq, decide_eq_true rfl]
      jvm_auto_step
    · have hbeq : (AsncExt.sceneKeyPair id1 l1 h1 == AsncExt.sceneKeyPair id2 l2 h2) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [initAsncSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 13
      dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr asncHooks rfl (by simp)
        (Jvm.stepInstr_areEqual asncHooks hm1 hm2) rfl]
      rw [asncExt_beqVal_eq, decide_eq_false heq]
      jvm_auto_step

/-! ### Group 4: `ComposeLifeAppKt$rememberComposeLifeAppState$preferencesHolder$1$1` (2 progs) -/

theorem preferencesHolder_init_equiv (prefs : LoadedPreferencesModel) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_preferencesHolder_1_1_init_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.prefsState prefs))]
          { objects := #[.instance asncClsPrefsHolder []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance asncClsPrefsHolder [("$currentLoadedPreferences$delegate", .ext (.prefsState prefs))]) := by
  jvm_prove

theorem preferencesHolder_getPreferences_equiv (prefs : LoadedPreferencesModel) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15
        ComposeLifeAppKt_rememberComposeLifeAppState_preferencesHolder_1_1_getPreferences_prog
        (initAsncSt [(0, .heapRef 0)]
          { objects := #[.instance asncClsPrefsHolder
              [("$currentLoadedPreferences$delegate", .ext (.prefsState prefs))]] }) =
        some (.ext (.loadedPrefs prefs), endSt) := by
  jvm_prove

/-! ### Group 5: `ComposeLifeAppKt$rememberComposeLifeAppState$navController$1` (3 progs) -/

theorem navControllerRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_backstackMapSerializer_1_1_init_prog
        (initAsncSt [(0, .heapRef 0)] { objects := #[.instance asncClsNavCtrlRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance asncClsNavCtrlRef
        [("owner", .classRef asncClsNav),
         ("name", .str "surrogate"),
         ("signature", .str "getSurrogate()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate;"),
         ("flags", .i32 0)]) := by
  jvm_prove

theorem navControllerRef_get_equiv (dest : AppNavDest) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_backstackMapSerializer_1_1_get_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.appNavVal dest))]
          { objects := #[.instance asncClsNavCtrlRef []] }) =
        some (.ext (.appNavSurrogate dest), endSt) := by
  cases dest with
  | cellUniverse =>
    jvm_prove
  | fullscreenSettingsList cat tdId =>
    jvm_prove
  | fullscreenSettingsDetail cat target =>
    jvm_prove
  | deserializationInfo rid =>
    jvm_prove

theorem navControllerRef_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_backstackMapSerializer_1_1_clinit_prog
        (initAsncSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? asncClsNavCtrlRef "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-! ### Group 5b: `ComposeLifeAppKt$rememberComposeLifeAppState$1$1` (`toBrowserFragment` function ref, 4 progs) -/

private def asncExpectedFragment : AppNavDest → String
  | .cellUniverse => ""
  | .fullscreenSettingsList _ _ => "settings"
  | .fullscreenSettingsDetail .algorithm _ => "settings/algorithm"
  | .fullscreenSettingsDetail .visual _ => "settings/visual"
  | .fullscreenSettingsDetail .patternCollections _ => "settings/pattern-collections"
  | .fullscreenSettingsDetail .featureFlags _ => "settings/feature-flags"
  | .deserializationInfo _ => "deserialization-info"

theorem toBrowserFragmentRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_1_1_init_prog
        (initAsncSt [(0, .heapRef 0)] { objects := #[.instance asncClsToBrowserFragRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance asncClsToBrowserFragRef
        [("arity", .i32 1),
         ("owner", .classRef asncClsNavKt),
         ("name", .str "toBrowserFragment"),
         ("signature", .str "toBrowserFragment(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/String;"),
         ("flags", .i32 1)]) := by
  jvm_prove

theorem toBrowserFragmentRef_invoke_equiv (eid : EntryId) (entry : BackstackEntry AppNavDest) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_1_1_invoke_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.navEntry eid entry))]
          { objects := #[.instance asncClsToBrowserFragRef []] }) =
        some (.str (asncExpectedFragment entry.value), endSt) := by
  cases entry with
  | root val =>
    cases val with
    | cellUniverse => jvm_prove
    | fullscreenSettingsList cat tdId => jvm_prove
    | fullscreenSettingsDetail cat target =>
      cases cat <;> jvm_prove
    | deserializationInfo rid => jvm_prove
  | node val prev =>
    cases val with
    | cellUniverse => jvm_prove
    | fullscreenSettingsList cat tdId => jvm_prove
    | fullscreenSettingsDetail cat target =>
      cases cat <;> jvm_prove
    | deserializationInfo rid => jvm_prove

theorem toBrowserFragmentRef_invoke_bridge_equiv (eid : EntryId) (entry : BackstackEntry AppNavDest) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_1_1_invoke_1_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.navEntry eid entry))]
          { objects := #[.instance asncClsToBrowserFragRef []] }) =
        some (.str (asncExpectedFragment entry.value), endSt) := by
  cases entry with
  | root val =>
    cases val with
    | cellUniverse => jvm_prove
    | fullscreenSettingsList cat tdId => jvm_prove
    | fullscreenSettingsDetail cat target =>
      cases cat <;> jvm_prove
    | deserializationInfo rid => jvm_prove
  | node val prev =>
    cases val with
    | cellUniverse => jvm_prove
    | fullscreenSettingsList cat tdId => jvm_prove
    | fullscreenSettingsDetail cat target =>
      cases cat <;> jvm_prove
    | deserializationInfo rid => jvm_prove

theorem toBrowserFragmentRef_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_1_1_clinit_prog
        (initAsncSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? asncClsToBrowserFragRef "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-! ### Group 5c: `ComposeLifeAppKt$rememberComposeLifeAppState$2$1` (`parseComposeLifeBrowserFragment` function ref, 4 progs) -/

theorem parseBrowserFragmentRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_2_1_init_prog
        (initAsncSt [(0, .heapRef 0)] { objects := #[.instance asncClsParseBrowserFragRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance asncClsParseBrowserFragRef
        [("arity", .i32 1),
         ("owner", .classRef asncClsNavKt),
         ("name", .str "parseComposeLifeBrowserFragment"),
         ("signature", .str "parseComposeLifeBrowserFragment(Ljava/lang/String;)Ljava/util/List;"),
         ("flags", .i32 1)]) := by
  jvm_prove

theorem parseBrowserFragmentRef_invoke_equiv (fragment : String) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_2_1_invoke_prog
        (initAsncSt [(0, .heapRef 0), (1, .str fragment)]
          { objects := #[.instance asncClsParseBrowserFragRef []] }) =
        some (.ext (.parsedFragment fragment), endSt) := by
  jvm_prove

theorem parseBrowserFragmentRef_invoke_bridge_equiv (fragment : String) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_2_1_invoke_1_prog
        (initAsncSt [(0, .heapRef 0), (1, .str fragment)]
          { objects := #[.instance asncClsParseBrowserFragRef []] }) =
        some (.ext (.parsedFragment fragment), endSt) := by
  jvm_prove

theorem parseBrowserFragmentRef_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15 ComposeLifeAppKt_rememberComposeLifeAppState_2_1_clinit_prog
        (initAsncSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? asncClsParseBrowserFragRef "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-! ### Group 6: `ComposeLifeAppKt$rememberComposeLifeAppState$3$1` — fields, getters, & actor dispatch (9 progs) -/

theorem appStateImpl_init_equiv (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25 ComposeLifeAppKt_rememberComposeLifeAppState_3_1_init_prog
        (initAsncSt
          [(0, .heapRef 0),
           (1, .ext (.uiGraph uiId)),
           (2, .ext (.uiNavState uiDest)),
           (3, .ext .navController),
           (4, .ext (.uuid actorEntryId))]
          { objects := #[.instance asncClsAppStateImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance asncClsAppStateImpl
        [("$currentEntryId", .ext (.uuid actorEntryId)),
         ("$navController", .ext .navController),
         ("$navigationUiState", .ext (.uiNavState uiDest)),
         ("$uiWithLoadedPreferencesGraph", .ext (.uiGraph uiId))]) := by
  jvm_prove

theorem appStateImpl_getComposeLifeAppUiWithLoadedPreferences_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_getComposeLifeAppUiWithLoadedPreferences_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest actorEntryId)) =
        some (.ext (.loadedUi uiId), endSt) := by
  jvm_prove

theorem appStateImpl_getNavigationState_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 10
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_getNavigationState_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest actorEntryId)) =
        some (.ext (.uiNavState uiDest), endSt) := by
  jvm_prove

/-- `getCanNavigateBack` returns `1` iff `Navigation.Model.canNavigateBackModel s.entryMap s.currentEntryId = true`. -/
theorem appStateImpl_getCanNavigateBack_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) (s : AppBackstackState) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_getCanNavigateBack_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest actorEntryId) { navState := s }) =
        some (.i32 (if canNavigateBackModel s.entryMap s.currentEntryId then 1 else 0), endSt) := by
  jvm_prove

/-- `getCanNavigateBack` returns `1` iff `canNavigateBackModel` is `true` (explicit biconditional). -/
theorem appStateImpl_getCanNavigateBack_iff
    (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) (s : AppBackstackState) :
    (∃ endSt,
      Jvm.runJvmRes asncHooks 15
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_getCanNavigateBack_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest actorEntryId) { navState := s }) =
        some (.i32 1, endSt)) ↔
    canNavigateBackModel s.entryMap s.currentEntryId = true := by
  obtain ⟨endSt, hrun⟩ := appStateImpl_getCanNavigateBack_equiv uiId uiDest actorEntryId s
  cases hb : canNavigateBackModel s.entryMap s.currentEntryId
  · rw [hb] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    constructor
    · rintro ⟨_, h1⟩
      rw [hrun] at h1
      injection h1 with hpair
      have hval := congrArg Prod.fst hpair
      injection hval with hnum
      exact absurd hnum (by decide)
    · intro h; cases h
  · rw [hb] at hrun
    simp only [↓reduceIte] at hrun
    exact ⟨fun _ => rfl, fun _ => ⟨endSt, hrun⟩⟩

theorem appStateImpl_onBackPressed_dispatch_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest s.currentEntryId) { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onBackPressed uiDest, head) := by
  jvm_to_fast
  · dsimp only [initAsncSt, mkAsncAppStateHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 10
    dsimp only
    rw [asncStep_withExpectedActor_match hhead]
    jvm_auto_step
  · rfl

theorem appStateImpl_onBackPressed_staleActor_noop
    (uiId : Nat) (uiDest : AppUiNavDest) (actorEntryId : EntryId) (s : AppBackstackState)
    (hne : actorEntryId ≠ s.currentEntryId) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest actorEntryId) { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = none ∧
      endSt.heap.navState = s := by
  jvm_to_fast
  · dsimp only [initAsncSt, mkAsncAppStateHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 10
    dsimp only
    rw [asncStep_withExpectedActor_mismatch hne]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem appStateImpl_onSeeMoreSettingsClicked_dispatch_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onSeeMoreSettingsClicked_prog
        (initAsncSt [(0, .heapRef 0)] (mkAsncAppStateHeap uiId uiDest s.currentEntryId) { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onSeeMoreSettingsClicked, head) := by
  jvm_to_fast
  · dsimp only [initAsncSt, mkAsncAppStateHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 8
    dsimp only
    rw [asncStep_withExpectedActor_match hhead]
    jvm_auto_step
  · rfl

theorem appStateImpl_onOpenInSettingsClicked_dispatch_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (setting : SettingModel) (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onOpenInSettingsClicked_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.settingVal setting))]
          (mkAsncAppStateHeap uiId uiDest s.currentEntryId) { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onOpenInSettingsClicked setting, head) := by
  jvm_to_fast
  · dsimp only [initAsncSt, mkAsncAppStateHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 12
    dsimp only
    rw [asncStep_withExpectedActor_match hhead]
    jvm_auto_step
  · rfl

theorem appStateImpl_onSettingsCategoryClicked_dispatch_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (cat : SettingsCategoryModel) (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onSettingsCategoryClicked_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.settingsCat cat))]
          (mkAsncAppStateHeap uiId uiDest s.currentEntryId) { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onSettingsCategoryClicked cat, head) := by
  jvm_to_fast
  · dsimp only [initAsncSt, mkAsncAppStateHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 12
    dsimp only
    rw [asncStep_withExpectedActor_match hhead]
    jvm_auto_step
  · rfl

theorem appStateImpl_onViewDeserializationInfo_dispatch_equiv
    (uiId : Nat) (uiDest : AppUiNavDest) (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (resId : Nat) (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 25
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onViewDeserializationInfo_prog
        (initAsncSt [(0, .heapRef 0), (1, .ext (.deserResult resId))]
          (mkAsncAppStateHeap uiId uiDest s.currentEntryId) { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.dispatchedActor = some (.onViewDeserializationInfo resId, head) := by
  jvm_to_fast
  · dsimp only [initAsncSt, mkAsncAppStateHeap, Jvm.initJvmState, List.foldl]
    jvm_step_n 12
    dsimp only
    rw [asncStep_withExpectedActor_match hhead]
    jvm_auto_step
  · rfl

/-! ### Group 6 (cont.): All 6 inner lambdas of `ComposeLifeAppKt$rememberComposeLifeAppState$1$1` -/

/-! #### Lambda 0: `onBackPressed$lambda$0` — ALL 4 behavioral cases + unified `stepAppNav` theorem -/

private def asncNavEntryVal (eid : EntryId) (d : AppNavDest) : AsncVal :=
  match d with
  | .fullscreenSettingsList _ _ => .ext (.navListHandle eid)
  | dest => .ext (.appNavVal dest)

private def asncBackPressedLocals (uiDest : AppUiNavDest) (eid : EntryId)
    (head : BackstackEntry AppNavDest) (curVal : AsncVal) : Nat → AsncVal :=
  Jvm.setLocal
    (Jvm.setLocal
      (Jvm.setLocal
        (Jvm.setLocal
          (Jvm.setLocal (fun _ => .null) 0 (.ext .navController))
          1 (.ext (.uiNavState uiDest)))
        2 (.ext .navController))
      3 (.ext (.navEntry eid head)))
    4 curVal

private theorem asncOnBackPressed_prefix (fuel : Nat)
    (s : AppBackstackState) (head : BackstackEntry AppNavDest) (uiDest : AppUiNavDest)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    Jvm.runJvmResFast asncHooks (fuel + 15)
      ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog 0
      ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog
      (initAsncSt
        [(0, .ext .navController),
         (1, .ext (.uiNavState uiDest)),
         (2, .ext .navController),
         (3, .ext (.navEntry s.currentEntryId head))]
        {} { navState := s }) =
    Jvm.runJvmResFast asncHooks fuel
      ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog 15
      (ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog.drop 15)
      ⟨15, [.i32 (if canNavigateBackModel s.entryMap s.currentEntryId then 1 else 0)],
        asncBackPressedLocals uiDest s.currentEntryId head (asncNavEntryVal s.currentEntryId head.value),
        {}, { navState := s }⟩ := by
  cases hval : head.value <;>
  · dsimp only [initAsncSt, Jvm.initJvmState, List.foldl, asncNavEntryVal, asncBackPressedLocals]
    jvm_step_n 8
    dsimp only
    rw [asncStep_getCurrentEntry_nav hhead]
    jvm_step_n 1
    dsimp only
    rw [asncStep_getValue_navEntry (by rw [hval])]
    jvm_step_n 4
    rfl

private theorem asncOnBackPressed_listDetail_stepPop1 (fuel : Nat)
    (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (uiDest : AppUiNavDest) (curVal : AsncVal)
    (m1 : BackstackMap AppNavDest) (cur1 : EntryId)
    (hui : (∃ c l d isDlg, uiDest = .fullscreenSettingsList c l d isDlg) ∨
           (∃ c t l d isDlg, uiDest = .fullscreenSettingsDetail c t l d isDlg))
    (hpop1 : popBackstackModel s.entryMap s.currentEntryId = .ok m1 cur1) :
    Jvm.runJvmResFast asncHooks (fuel + 13)
      ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog 15
      (ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog.drop 15)
      ⟨15, [.i32 1], asncBackPressedLocals uiDest s.currentEntryId head curVal, {}, { navState := s }⟩ =
    Jvm.runJvmResFast asncHooks fuel
      ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog 28
      (ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog.drop 28)
      ⟨28, [],
        Jvm.setLocal (asncBackPressedLocals uiDest s.currentEntryId head curVal) 5 (.ext (.uiNavVal uiDest)),
        {}, ⟨{ s with entryMap := m1, currentEntryId := cur1 }, 1, none⟩⟩ := by
  rcases hui with ⟨c, l, d, isDlg, rfl⟩ | ⟨c, t, l, d, isDlg, rfl⟩ <;>
  · dsimp only [asncBackPressedLocals, List.drop, ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
    jvm_step_n 12
    simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
    rw [asncStep_popBackstack hpop1]

/-- Case 1 of `onBackPressed$lambda$0`: when `canNavigateBack = false` (depth 1),
    performs 0 pops and leaves the backstack untouched. -/
theorem onBackPressed_lambda0_case1_cannotNavigateBack
    (s : AppBackstackState) (head : BackstackEntry AppNavDest) (uiDest : AppUiNavDest)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head)
    (hcan : canNavigateBackModel s.entryMap s.currentEntryId = false) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 80
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.uiNavState uiDest)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = s ∧
      endSt.heap.popCount = 0 := by
  jvm_to_fast
  · rw [asncOnBackPressed_prefix 65 s head uiDest hhead, hcan]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [List.drop,
      ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Case 2 of `onBackPressed$lambda$0` (wide-screen double-pop): when `canNavigateBack = true`,
    `uiDest` is a `ListDetailInfo` with `isListVisible = true ∧ isDetailVisible = true`, and
    `currentEntry.value` is `FullscreenSettingsDetail`, performs **2** `popBackstack` calls! -/
theorem onBackPressed_lambda0_case2_wideDetailDoublePop
    (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (cat : SettingsCategoryModel) (target : Option SettingModel)
    (uiDest : AppUiNavDest) (m1 m2 : BackstackMap AppNavDest) (cur1 cur2 : EntryId)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head)
    (hval : head.value = .fullscreenSettingsDetail cat target)
    (hcan : canNavigateBackModel s.entryMap s.currentEntryId = true)
    (hui : (∃ c d, uiDest = .fullscreenSettingsList c true true d) ∨
           (∃ c t d, uiDest = .fullscreenSettingsDetail c t true true d))
    (hpop1 : popBackstackModel s.entryMap s.currentEntryId = .ok m1 cur1)
    (hpop2 : popBackstackModel m1 cur1 = .ok m2 cur2) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 80
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.uiNavState uiDest)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = { s with entryMap := m2, currentEntryId := cur2 } ∧
      endSt.heap.popCount = 2 := by
  rcases hui with ⟨c, isDlg, rfl⟩ | ⟨c, t, isDlg, rfl⟩
  · jvm_to_fast
    · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan, hval]
      simp only [↓reduceIte, asncNavEntryVal]
      rw [asncOnBackPressed_listDetail_stepPop1 52 s head _ _ m1 cur1
        (Or.inl ⟨c, true, true, isDlg, rfl⟩) hpop1]
      dsimp only [asncBackPressedLocals, List.drop,
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
      jvm_step_n 12
      simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [asncStep_popBackstack hpop2]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan, hval]
      simp only [↓reduceIte, asncNavEntryVal]
      rw [asncOnBackPressed_listDetail_stepPop1 52 s head _ _ m1 cur1
        (Or.inr ⟨c, t, true, true, isDlg, rfl⟩) hpop1]
      dsimp only [asncBackPressedLocals, List.drop,
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
      jvm_step_n 12
      simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [asncStep_popBackstack hpop2]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

/-- Case 3 of `onBackPressed$lambda$0` (`ListDetailInfo` single-pop): when `canNavigateBack = true`,
    `uiDest` is a `ListDetailInfo`, and either `!(isListVisible && isDetailVisible)` (compact) OR
    `currentEntry.value` is not `FullscreenSettingsDetail`, performs **1** `popBackstack` call! -/
theorem onBackPressed_lambda0_case3_listDetailSinglePop
    (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (uiDest : AppUiNavDest) (m1 : BackstackMap AppNavDest) (cur1 : EntryId)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head)
    (hcan : canNavigateBackModel s.entryMap s.currentEntryId = true)
    (hui : (∃ c l d isDlg, uiDest = .fullscreenSettingsList c l d isDlg) ∨
           (∃ c t l d isDlg, uiDest = .fullscreenSettingsDetail c t l d isDlg))
    (hnotDouble :
      uiDest.bothListAndDetailVisible = false ∨
      ∀ cat target, head.value ≠ .fullscreenSettingsDetail cat target)
    (hpop1 : popBackstackModel s.entryMap s.currentEntryId = .ok m1 cur1) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 80
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.uiNavState uiDest)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = { s with entryMap := m1, currentEntryId := cur1 } ∧
      endSt.heap.popCount = 1 := by
  rcases hui with ⟨c, l, d, isDlg, rfl⟩ | ⟨c, t, l, d, isDlg, rfl⟩
  · cases l <;> cases d <;> cases hval : head.value with
    | cellUniverse | fullscreenSettingsList _ _ | deserializationInfo _ =>
      jvm_to_fast
      · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan]
        simp only [↓reduceIte]
        rw [asncOnBackPressed_listDetail_stepPop1 52 s head _ _ m1 cur1
          (Or.inl ⟨c, _, _, isDlg, rfl⟩) hpop1]
        rw [hval]
        dsimp only [asncBackPressedLocals, asncNavEntryVal, List.drop,
          ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
        jvm_auto_step
      · exact ⟨rfl, rfl⟩
    | fullscreenSettingsDetail cat target =>
      first
      | (exfalso
         rcases hnotDouble with hboth | hnd
         · simp [AppUiNavDest.bothListAndDetailVisible] at hboth
         · exact hnd cat target hval)
      | (jvm_to_fast
         · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan]
           simp only [↓reduceIte]
           rw [asncOnBackPressed_listDetail_stepPop1 52 s head _ _ m1 cur1
             (Or.inl ⟨c, _, _, isDlg, rfl⟩) hpop1]
           rw [hval]
           dsimp only [asncBackPressedLocals, asncNavEntryVal, List.drop,
             ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
           jvm_auto_step
         · exact ⟨rfl, rfl⟩)
  · cases l <;> cases d <;> cases hval : head.value with
    | cellUniverse | fullscreenSettingsList _ _ | deserializationInfo _ =>
      jvm_to_fast
      · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan]
        simp only [↓reduceIte]
        rw [asncOnBackPressed_listDetail_stepPop1 52 s head _ _ m1 cur1
          (Or.inr ⟨c, t, _, _, isDlg, rfl⟩) hpop1]
        rw [hval]
        dsimp only [asncBackPressedLocals, asncNavEntryVal, List.drop,
          ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
        jvm_auto_step
      · exact ⟨rfl, rfl⟩
    | fullscreenSettingsDetail cat target =>
      first
      | (exfalso
         rcases hnotDouble with hboth | hnd
         · simp [AppUiNavDest.bothListAndDetailVisible] at hboth
         · exact hnd cat target hval)
      | (jvm_to_fast
         · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan]
           simp only [↓reduceIte]
           rw [asncOnBackPressed_listDetail_stepPop1 52 s head _ _ m1 cur1
             (Or.inr ⟨c, t, _, _, isDlg, rfl⟩) hpop1]
           rw [hval]
           dsimp only [asncBackPressedLocals, asncNavEntryVal, List.drop,
             ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
           jvm_auto_step
         · exact ⟨rfl, rfl⟩)

/-- Case 4 of `onBackPressed$lambda$0` (non-`ListDetailInfo` single-pop): when `canNavigateBack = true`
    and `uiDest` is not `ListDetailInfo` (e.g., `DeserializationInfo` or `CellUniverse`), performs **1**
    `popBackstack` call! -/
theorem onBackPressed_lambda0_case4_nonListDetailSinglePop
    (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (uiDest : AppUiNavDest) (m1 : BackstackMap AppNavDest) (cur1 : EntryId)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head)
    (hcan : canNavigateBackModel s.entryMap s.currentEntryId = true)
    (hui : uiDest = .cellUniverse ∨ ∃ rid isDlg, uiDest = .deserializationInfo rid isDlg)
    (hpop1 : popBackstackModel s.entryMap s.currentEntryId = .ok m1 cur1) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 80
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.uiNavState uiDest)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = { s with entryMap := m1, currentEntryId := cur1 } ∧
      endSt.heap.popCount = 1 := by
  rcases hui with rfl | ⟨rid, isDlg, rfl⟩ <;>
  · jvm_to_fast
    · rw [asncOnBackPressed_prefix 65 s head _ hhead, hcan]
      simp only [↓reduceIte]
      dsimp only [asncBackPressedLocals, List.drop,
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog]
      jvm_step_n 12
      simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [asncStep_popBackstack hpop1]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

/-- Unified behavioral equivalence for `onBackPressed$lambda$0` against `NavigationModel.stepAppNav`:
    across ALL 4 cases, executing `onBackPressed$lambda$0` on any `(s, w, head, uiDest)` produces
    the exact `AppBackstackState` computed by `stepAppNav s (.onBackPressed w)`. -/
theorem onBackPressed_lambda0_matches_stepAppNav
    (s s' : AppBackstackState) (w : WindowMetrics)
    (head : BackstackEntry AppNavDest) (uiDest : AppUiNavDest)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head)
    (hproj : projectCurrentUiDest w head = some uiDest)
    (hstep : stepAppNav s (.onBackPressed w) = some s') :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 80
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onBackPressed_lambda_0_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.uiNavState uiDest)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = s' := by
  unfold stepAppNav AppBackstackState.canNavigateBack at hstep
  dsimp only at hstep
  cases hcan : canNavigateBackModel s.entryMap s.currentEntryId
  · rw [hcan] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨endSt, hrun, hst, _⟩ := onBackPressed_lambda0_case1_cannotNavigateBack s head uiDest hhead hcan
    exact ⟨endSt, hrun, hst⟩
  · rw [hcan, hhead] at hstep
    simp only [↓reduceIte] at hstep
    rw [hproj] at hstep
    dsimp only at hstep
    cases hpop1 : popBackstackModel s.entryMap s.currentEntryId with
    | error _ => rw [hpop1] at hstep; cases hstep
    | ok m1 cur1 =>
      rw [hpop1] at hstep
      cases hui : uiDest with
      | cellUniverse =>
        subst hui
        simp only [AppUiNavDest.bothListAndDetailVisible, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        obtain ⟨endSt, hrun, hst, _⟩ :=
          onBackPressed_lambda0_case4_nonListDetailSinglePop s head .cellUniverse m1 cur1
            hhead hcan (Or.inl rfl) hpop1
        exact ⟨endSt, hrun, hst⟩
      | deserializationInfo rid isDlg =>
        subst hui
        simp only [AppUiNavDest.bothListAndDetailVisible, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        obtain ⟨endSt, hrun, hst, _⟩ :=
          onBackPressed_lambda0_case4_nonListDetailSinglePop s head (.deserializationInfo rid isDlg) m1 cur1
            hhead hcan (Or.inr ⟨rid, isDlg, rfl⟩) hpop1
        exact ⟨endSt, hrun, hst⟩
      | fullscreenSettingsList c l d isDlg =>
        subst hui
        cases l <;> cases d <;> cases hval : head.value with
        | fullscreenSettingsDetail cat target =>
          first
          | (simp only [AppUiNavDest.bothListAndDetailVisible, hval, Bool.and_true, ↓reduceIte] at hstep
             cases hpop2 : popBackstackModel m1 cur1 with
             | error _ => rw [hpop2] at hstep; cases hstep
             | ok m2 cur2 =>
               rw [hpop2] at hstep
               injection hstep with hs'
               subst hs'
               obtain ⟨endSt, hrun, hst, _⟩ :=
                 onBackPressed_lambda0_case2_wideDetailDoublePop s head cat target
                   (.fullscreenSettingsList c true true isDlg) m1 m2 cur1 cur2
                   hhead hval hcan (Or.inl ⟨c, isDlg, rfl⟩) hpop1 hpop2
               exact ⟨endSt, hrun, hst⟩)
          | (simp only [AppUiNavDest.bothListAndDetailVisible, hval, Bool.and_false,
               Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
             subst hstep
             refine Exists.imp (fun _ h => ⟨h.1, h.2.1⟩)
               (onBackPressed_lambda0_case3_listDetailSinglePop s head _ m1 cur1 hhead hcan
                 (Or.inl ⟨_, _, _, _, rfl⟩) (Or.inl rfl) hpop1))
        | cellUniverse | fullscreenSettingsList _ _ | deserializationInfo _ =>
          simp only [hval, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨endSt, hrun, hst, _⟩ :=
            onBackPressed_lambda0_case3_listDetailSinglePop s head _ m1 cur1 hhead hcan
              (Or.inl ⟨c, _, _, isDlg, rfl⟩)
              (Or.inr (fun cat target heq => by rw [hval] at heq; cases heq)) hpop1
          exact ⟨endSt, hrun, hst⟩
      | fullscreenSettingsDetail c t l d isDlg =>
        subst hui
        cases l <;> cases d <;> cases hval : head.value with
        | fullscreenSettingsDetail cat target =>
          first
          | (simp only [AppUiNavDest.bothListAndDetailVisible, hval, Bool.and_true, ↓reduceIte] at hstep
             cases hpop2 : popBackstackModel m1 cur1 with
             | error _ => rw [hpop2] at hstep; cases hstep
             | ok m2 cur2 =>
               rw [hpop2] at hstep
               injection hstep with hs'
               subst hs'
               obtain ⟨endSt, hrun, hst, _⟩ :=
                 onBackPressed_lambda0_case2_wideDetailDoublePop s head cat target
                   (.fullscreenSettingsDetail c t true true isDlg) m1 m2 cur1 cur2
                   hhead hval hcan (Or.inr ⟨c, t, isDlg, rfl⟩) hpop1 hpop2
               exact ⟨endSt, hrun, hst⟩)
          | (simp only [AppUiNavDest.bothListAndDetailVisible, hval, Bool.and_false,
               Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
             subst hstep
             refine Exists.imp (fun _ h => ⟨h.1, h.2.1⟩)
               (onBackPressed_lambda0_case3_listDetailSinglePop s head _ m1 cur1 hhead hcan
                 (Or.inr ⟨_, _, _, _, _, rfl⟩) (Or.inl rfl) hpop1))
        | cellUniverse | fullscreenSettingsList _ _ | deserializationInfo _ =>
          simp only [hval, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨endSt, hrun, hst, _⟩ :=
            onBackPressed_lambda0_case3_listDetailSinglePop s head _ m1 cur1 hhead hcan
              (Or.inr ⟨c, t, _, _, isDlg, rfl⟩)
              (Or.inr (fun cat target heq => by rw [hval] at heq; cases heq)) hpop1
          exact ⟨endSt, hrun, hst⟩

/-! #### Lambda 1: `onSeeMoreSettingsClicked$lambda$1` -/

/-- `onSeeMoreSettingsClicked$lambda$1` navigates to `FullscreenSettingsList(SettingsCategory.Algorithm)`,
    matching `NavigationModel.stepAppNav s .onSeeMoreSettings` exactly. -/
theorem onSeeMoreSettingsClicked_lambda1_equiv
    (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt s',
      stepAppNav s .onSeeMoreSettings = some s' ∧
      Jvm.runJvmRes asncHooks 30
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onSeeMoreSettingsClicked_lambda_1_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext .navController),
           (2, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = s' ∧
      mapLookup endSt.heap.navState.entryMap endSt.heap.navState.currentEntryId =
        some (.node (.fullscreenSettingsList .algorithm (s.nextFreshId + 1)) head s.nextFreshId) := by
  have hnav :
      navigateValueModel s.entryMap s.currentEntryId
        (.fullscreenSettingsList .algorithm (s.nextFreshId + 1)) s.nextFreshId =
      .ok (mapPut s.entryMap s.nextFreshId
            (.node (.fullscreenSettingsList .algorithm (s.nextFreshId + 1)) head s.nextFreshId))
          s.nextFreshId := by
    simp [navigateValueModel, navigateModel, hhead]
  let s' : AppBackstackState :=
    { entryMap := mapPut s.entryMap s.nextFreshId
        (.node (.fullscreenSettingsList .algorithm (s.nextFreshId + 1)) head s.nextFreshId)
      currentEntryId := s.nextFreshId
      nextFreshId := s.nextFreshId + 2 }
  have hstep : stepAppNav s .onSeeMoreSettings = some s' := by
    simp [stepAppNav, hnav, s']
  have hrun :
      ∃ endSt,
        Jvm.runJvmRes asncHooks 30
          ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onSeeMoreSettingsClicked_lambda_1_prog
          (initAsncSt
            [(0, .ext .navController),
             (1, .ext .navController),
             (2, .ext (.navEntry s.currentEntryId head))]
            {} { navState := s }) =
          some (.unit, endSt) ∧
        endSt.heap.navState = s' := by
    jvm_to_fast
    · dsimp only [initAsncSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 15
      simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [asncStep_navigateDefault (nextFresh' := s.nextFreshId + 2) _ hnav]
      · jvm_auto_step
      · rfl
    · rfl
  obtain ⟨endSt, hrun, hst⟩ := hrun
  exact ⟨endSt, s', hstep, hrun, hst, by rw [hst]; exact asncMapLookup_mapPut_self _ _ _⟩

/-! #### Lambda 2: `onOpenInSettingsClicked$lambda$2` -/

/-- `onOpenInSettingsClicked$lambda$2` navigates FIRST to `FullscreenSettingsList(setting.category)`
    and SECOND to `FullscreenSettingsDetail(setting.category, initialSettingToScrollTo = setting)`
    for EVERY `setting : SettingModel`, matching `NavigationModel.stepAppNav s (.onOpenInSettings setting)`. -/
theorem onOpenInSettingsClicked_lambda2_equiv
    (s : AppBackstackState) (head : BackstackEntry AppNavDest) (setting : SettingModel)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    let listId := s.nextFreshId
    let tdId := s.nextFreshId + 1
    let detailId := s.nextFreshId + 2
    let listEntry := BackstackEntry.node (.fullscreenSettingsList setting.category tdId) head listId
    let detailEntry := BackstackEntry.node (.fullscreenSettingsDetail setting.category (some setting)) listEntry detailId
    ∃ endSt s',
      stepAppNav s (.onOpenInSettings setting) = some s' ∧
      Jvm.runJvmRes asncHooks 50
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onOpenInSettingsClicked_lambda_2_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.settingVal setting)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = s' ∧
      mapLookup endSt.heap.navState.entryMap endSt.heap.navState.currentEntryId = some detailEntry ∧
      detailEntry.previous = some listEntry := by
  dsimp only
  let listId := s.nextFreshId
  let tdId := s.nextFreshId + 1
  let detailId := s.nextFreshId + 2
  let listEntry := BackstackEntry.node (.fullscreenSettingsList setting.category tdId) head listId
  let m1 := mapPut s.entryMap listId listEntry
  let detailEntry := BackstackEntry.node (.fullscreenSettingsDetail setting.category (some setting)) listEntry detailId
  let m2 := mapPut m1 detailId detailEntry
  have hnav1 :
      navigateValueModel s.entryMap s.currentEntryId
        (.fullscreenSettingsList setting.category tdId) listId = .ok m1 listId := by
    simp [navigateValueModel, navigateModel, hhead, m1, listEntry]
  have hm1_lookup : mapLookup m1 listId = some listEntry :=
    asncMapLookup_mapPut_self s.entryMap listId listEntry
  have hnav2 :
      navigateValueModel m1 listId
        (.fullscreenSettingsDetail setting.category (some setting)) detailId = .ok m2 detailId := by
    simp [navigateValueModel, navigateModel, hm1_lookup, m2, detailEntry]
  let s' : AppBackstackState :=
    { entryMap := m2, currentEntryId := detailId, nextFreshId := s.nextFreshId + 3 }
  have hstep : stepAppNav s (.onOpenInSettings setting) = some s' := by
    simp [stepAppNav, hnav1, hnav2, s', listId, tdId, detailId]
  have hrun :
      ∃ endSt,
        Jvm.runJvmRes asncHooks 50
          ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onOpenInSettingsClicked_lambda_2_prog
          (initAsncSt
            [(0, .ext .navController),
             (1, .ext (.settingVal setting)),
             (2, .ext .navController),
             (3, .ext (.navEntry s.currentEntryId head))]
            {} { navState := s }) =
          some (.unit, endSt) ∧
        endSt.heap.navState = s' := by
    jvm_to_fast
    · dsimp only [initAsncSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 15
      simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [asncStep_navigateDefault (nextFresh' := s.nextFreshId + 2) _ hnav1]
      · jvm_step_n 10
        simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
        rw [asncStep_navigateDefault (nextFresh' := s.nextFreshId + 3) _ hnav2]
        · jvm_auto_step
        · rfl
      · rfl
    · rfl
  obtain ⟨endSt, hrun, hst⟩ := hrun
  exact ⟨endSt, s', hstep, hrun, hst, by rw [hst]; exact asncMapLookup_mapPut_self m1 detailId detailEntry, rfl⟩

/-! #### Lambda 3.0 & Lambda 3: `onSettingsCategoryClicked$lambda$3$0` & `onSettingsCategoryClicked$lambda$3` -/

/-- `onSettingsCategoryClicked$lambda$3$0` is the exact predicate `it is FullscreenSettingsList`
    for EVERY `dest : AppNavDest`. -/
theorem onSettingsCategoryClicked_lambda3_0_equiv (dest : AppNavDest) :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 15
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onSettingsCategoryClicked_lambda_3_0_prog
        (initAsncSt [(0, .ext (.appNavVal dest))]) =
        some (.i32 (if asncIsFullscreenSettingsList dest then 1 else 0), endSt) := by
  cases dest with
  | cellUniverse =>
    jvm_prove
  | fullscreenSettingsList cat tdId =>
    jvm_prove
  | fullscreenSettingsDetail cat target =>
    jvm_prove
  | deserializationInfo rid =>
    jvm_prove

/-- `onSettingsCategoryClicked$lambda$3` executes `popUpToValue` (using `asncIsFullscreenSettingsList`),
    updates `currentEntryValue.settingsCategory = cat`, and navigates to `transientFullscreenSettingsDetail`
    with `id = transientDetailId`, matching `NavigationModel.stepAppNav s (.onSettingsCategoryClicked cat)`. -/
theorem onSettingsCategoryClicked_lambda3_equiv
    (s s' : AppBackstackState) (head : BackstackEntry AppNavDest) (cat : SettingsCategoryModel)
    (hstep : stepAppNav s (.onSettingsCategoryClicked cat) = some s') :
    ∃ endSt,
      Jvm.runJvmRes asncHooks 60
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onSettingsCategoryClicked_lambda_3_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.settingsCat cat)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = s' := by
  unfold stepAppNav at hstep
  dsimp only at hstep
  split at hstep
  · rename_i m1 listId hpop
    split at hstep
    · rename_i listEntry hlist
      split at hstep
      · rename_i oldCat tdId hval
        split at hstep
        · rename_i m3 cur3 hnav
          injection hstep with hs'
          subst hs'
          have hpred :
              (fun e : BackstackEntry AppNavDest =>
                match e.value with
                | .fullscreenSettingsList _ _ => true
                | _ => false) =
              (fun e : BackstackEntry AppNavDest => asncIsFullscreenSettingsList e.value) := by
            funext e
            cases e.value <;> rfl
          have hpopVal :
              popUpToValueModel s.entryMap s.currentEntryId asncIsFullscreenSettingsList false =
              .ok m1 listId := by
            unfold popUpToValueModel
            rw [← hpred]
            exact hpop
          let updatedList := updateListCategoryInEntry cat listEntry
          let m2 := mapPut m1 listId updatedList
          have hm2_lookup : mapLookup m2 listId = some updatedList :=
            asncMapLookup_mapPut_self m1 listId updatedList
          have hupd_val : updatedList.value = .fullscreenSettingsList cat tdId :=
            asncUpdateListCategory_value cat oldCat tdId listEntry hval
          jvm_to_fast
          · dsimp only [initAsncSt, Jvm.initJvmState, List.foldl]
            jvm_step_n 11
            rw [asncStep_popUpToValueDefault hpopVal]
            jvm_step_n 2
            rw [asncStep_getCurrentEntry_nav hlist]
            jvm_step_n 1
            rw [asncStep_getValue_navEntry (by rw [hval])]
            jvm_step_n 7
            simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
            rw [asncStep_setSettingsCategory hlist]
            jvm_step_n 2
            simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
            rw [asncStep_getTransientDetail hm2_lookup hupd_val]
            jvm_step_n 1
            simp only [Jvm.setLocal, ↓reduceIte]
            rw [asncStep_getTransientDetailId hm2_lookup hupd_val]
            rw [asncStep_navigate_explicit hnav]
            jvm_auto_step
          · rfl
        · cases hstep
      · cases hstep
    · cases hstep
  · cases hstep

/-! #### Lambda 4: `onViewDeserializationInfo$lambda$4` -/

/-- `onViewDeserializationInfo$lambda$4` navigates to `DeserializationInfo(deserializationResult)`
    for EVERY `resId : Nat`, matching `NavigationModel.stepAppNav s (.onViewDeserializationInfo resId)`. -/
theorem onViewDeserializationInfo_lambda4_equiv
    (s : AppBackstackState) (head : BackstackEntry AppNavDest) (resId : Nat)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ endSt s',
      stepAppNav s (.onViewDeserializationInfo resId) = some s' ∧
      Jvm.runJvmRes asncHooks 30
        ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onViewDeserializationInfo_lambda_4_prog
        (initAsncSt
          [(0, .ext .navController),
           (1, .ext (.deserResult resId)),
           (2, .ext .navController),
           (3, .ext (.navEntry s.currentEntryId head))]
          {} { navState := s }) =
        some (.unit, endSt) ∧
      endSt.heap.navState = s' ∧
      mapLookup endSt.heap.navState.entryMap endSt.heap.navState.currentEntryId =
        some (.node (.deserializationInfo resId) head s.nextFreshId) := by
  have hnav :
      navigateValueModel s.entryMap s.currentEntryId (.deserializationInfo resId) s.nextFreshId =
      .ok (mapPut s.entryMap s.nextFreshId (.node (.deserializationInfo resId) head s.nextFreshId))
          s.nextFreshId := by
    simp [navigateValueModel, navigateModel, hhead]
  let s' : AppBackstackState :=
    { entryMap := mapPut s.entryMap s.nextFreshId (.node (.deserializationInfo resId) head s.nextFreshId)
      currentEntryId := s.nextFreshId
      nextFreshId := s.nextFreshId + 1 }
  have hstep : stepAppNav s (.onViewDeserializationInfo resId) = some s' := by
    simp [stepAppNav, hnav, s']
  have hrun :
      ∃ endSt,
        Jvm.runJvmRes asncHooks 30
          ComposeLifeAppKt_rememberComposeLifeAppState_3_1_onViewDeserializationInfo_lambda_4_prog
          (initAsncSt
            [(0, .ext .navController),
             (1, .ext (.deserResult resId)),
             (2, .ext .navController),
             (3, .ext (.navEntry s.currentEntryId head))]
            {} { navState := s }) =
          some (.unit, endSt) ∧
        endSt.heap.navState = s' := by
    jvm_to_fast
    · dsimp only [initAsncSt, Jvm.initJvmState, List.foldl]
      jvm_step_n 14
      simp only [Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [asncStep_navigateDefault (nextFresh' := s.nextFreshId + 1) _ hnav]
      · jvm_auto_step
      · rfl
    · rfl
  obtain ⟨endSt, hrun, hst⟩ := hrun
  exact ⟨endSt, s', hstep, hrun, hst, by rw [hst]; exact asncMapLookup_mapPut_self _ _ _⟩

end UiApp.KotlinJvmVerification
