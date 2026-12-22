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
import KotlinJvmBytecode
import ComposeLife.UiSettings.Model
import ComposeLife.Preferences.Model

namespace UiApp.KotlinJvmVerification

open UiApp.KotlinJvmBytecode
open ComposeLife.UiSettings.Model
open Preferences.Model

set_option maxRecDepth 2048

private inductive SpwAction where
  | seeMoreSettings
  | openInSettings (setting : SettingModel)
  | viewDeserializationInfo (resultId : Nat)
  | settingsCategoryClicked (category : SettingsCategoryModel)
  | backPressed
  deriving DecidableEq, Repr

private inductive SpwExt where
  | appState (id : Nat)
  | setting (s : SettingModel)
  | category (c : SettingsCategoryModel)
  | deserResult (id : Nat)
  | prefsHolder (prefs : LoadedPreferencesModel)
  | argsProvider (argsAddr : Nat)
  | unitObj
  deriving DecidableEq, Repr

private structure SpwHeap where
  events : List SpwAction := []
  lastFunRefMeta : Option (UInt32 × String × String × String) := none
  deriving DecidableEq, Repr

private abbrev SpwVal := Jvm.JvmVal SpwExt
private abbrev SpwState := Jvm.JvmState SpwExt SpwHeap

private def spwInit (locals : List (Nat × SpwVal))
    (jh : Jvm.JvmHeap SpwExt := {})
    (hp : SpwHeap := {}) : SpwState :=
  Jvm.initJvmState locals .null hp jh

private def spwReadField (jh : Jvm.JvmHeap SpwExt) (v : SpwVal) (fname : String) :
    Option SpwVal :=
  match v with
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance _ fields) => (fields.find? (fun (f, _) => f == fname)).map Prod.snd
    | _ => none
  | _ => none

private def spwSetField (jh : Jvm.JvmHeap SpwExt) (addr : Nat) (fname : String)
    (v : SpwVal) : Jvm.JvmHeap SpwExt :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    jh.set addr (.instance cls ((fname, v) :: fields.filter (fun (f, _) => f != fname)))
  | _ => jh

private def spwClsArgs : String :=
  "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraphArguments"
private def spwClsBindingsComp : String :=
  "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion"
private def spwClsFactory : String :=
  "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory"
private def spwClsFactoryComp : String :=
  "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory$Companion"

private def spwExtCheckCast (cls : String) (ext : SpwExt) : Option SpwVal :=
  match cls, ext with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences", .appState _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/settings/Setting", .setting _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory", .category _ => some (.ext ext)
  | "com/alexvanyo/composelife/model/DeserializationResult", .deserResult _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", .prefsHolder _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .argsProvider _ => some (.ext ext)
  | "java/lang/Object", _ => some (.ext ext)
  | _, _ => none

private def spwStepInvokeStatic (st : SpwState) (cls method _desc : String) :
    Option SpwState ⊕ Option SpwVal :=
  match cls, method, st.stack with
  | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", _ :: .null :: _ => .inl none
  | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | _, _, _ => .inr none

private def spwStepInvokeVirtual (st : SpwState) (cls method _desc : String) :
    Option SpwState ⊕ Option SpwVal :=
  match cls, method, st.stack with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$1$1",
    "invoke", selfRef :: rest =>
    match spwReadField st.jvmHeap selfRef "receiver" with
    | some (.ext (.appState _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with events := st.heap.events ++ [.seeMoreSettings] } })
    | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$2$1",
    "invoke", .ext (.setting s) :: selfRef :: rest =>
    match spwReadField st.jvmHeap selfRef "receiver" with
    | some (.ext (.appState _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with events := st.heap.events ++ [.openInSettings s] } })
    | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$3$1",
    "invoke", .ext (.deserResult rid) :: selfRef :: rest =>
    match spwReadField st.jvmHeap selfRef "receiver" with
    | some (.ext (.appState _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with events := st.heap.events ++ [.viewDeserializationInfo rid] } })
    | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$2$1",
    "invoke", .ext (.category cat) :: selfRef :: rest =>
    match spwReadField st.jvmHeap selfRef "receiver" with
    | some (.ext (.appState _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with events := st.heap.events ++ [.settingsCategoryClicked cat] } })
    | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$3$1",
    "invoke", selfRef :: rest
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$4$1",
    "invoke", selfRef :: rest
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$5$1",
    "invoke", selfRef :: rest
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$sceneState$1$1",
    "invoke", selfRef :: rest
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$2$1",
    "invoke", selfRef :: rest =>
    match spwReadField st.jvmHeap selfRef "receiver" with
    | some (.ext (.appState _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with events := st.heap.events ++ [.backPressed] } })
    | _ => .inl none
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraphArguments",
    "getLoadedComposeLifePreferencesHolder", argsRef :: rest =>
    match spwReadField st.jvmHeap argsRef "loadedComposeLifePreferencesHolder" with
    | some h => .inl (some { st with pc := st.pc + 1, stack := h :: rest })
    | none => .inl none
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion",
    "providesLoadedComposeLifePreferencesHolder$ComposeLife_ui_app", argsRef :: _ :: rest =>
    match spwReadField st.jvmHeap argsRef "loadedComposeLifePreferencesHolder" with
    | some h => .inl (some { st with pc := st.pc + 1, stack := h :: rest })
    | none => .inl none
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory$Companion",
    "providesLoadedComposeLifePreferencesHolder", argsRef :: _ :: rest =>
    match spwReadField st.jvmHeap argsRef "loadedComposeLifePreferencesHolder" with
    | some h => .inl (some { st with pc := st.pc + 1, stack := h :: rest })
    | none => .inl none
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory$Companion",
    "create", provVal :: _ :: rest =>
    let (addr, jh1) := st.jvmHeap.alloc (.instance spwClsFactory
      [("uiWithLoadedPreferencesGraphArguments", provVal)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory",
    "invoke", selfRef :: rest =>
    match spwReadField st.jvmHeap selfRef "uiWithLoadedPreferencesGraphArguments" with
    | some (.ext (.argsProvider argsAddr)) =>
      match spwReadField st.jvmHeap (.heapRef argsAddr) "loadedComposeLifePreferencesHolder" with
      | some h => .inl (some { st with pc := st.pc + 1, stack := h :: rest })
      | none => .inl none
    | _ => .inl none
  | _, _, _ => .inr none

private def spwStepInvokeInterface (st : SpwState) (cls method _desc : String) :
    Option SpwState ⊕ Option SpwVal :=
  match cls, method, st.stack with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
    "onSeeMoreSettingsClicked", .ext (.appState _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with events := st.heap.events ++ [.seeMoreSettings] } })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
    "onOpenInSettingsClicked", .ext (.setting s) :: .ext (.appState _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with events := st.heap.events ++ [.openInSettings s] } })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
    "onViewDeserializationInfo", .ext (.deserResult rid) :: .ext (.appState _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with events := st.heap.events ++ [.viewDeserializationInfo rid] } })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
    "onSettingsCategoryClicked", .ext (.category cat) :: .ext (.appState _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with events := st.heap.events ++ [.settingsCategoryClicked cat] } })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
    "onBackPressed", .ext (.appState _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with events := st.heap.events ++ [.backPressed] } })
  | "dev/zacsweers/metro/Provider", "invoke", .ext (.argsProvider argsAddr) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .heapRef argsAddr :: rest })
  | _, _, _ => .inr none

private def spwStepInvokeSpecial (st : SpwState) (cls method desc : String) :
    Option SpwState ⊕ Option SpwVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
    "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
    .i32 _ :: .str sig :: .str name :: .classRef targetCls :: recv :: .i32 arity :: .heapRef selfAddr :: rest =>
    let jh' := spwSetField st.jvmHeap selfAddr "receiver" recv
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      jvmHeap := jh'
      heap := { st.heap with lastFunRefMeta := some (arity, targetCls, name, sig) } })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion",
    "<init>", "()V", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory$Companion",
    "<init>", "()V", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory",
    "<init>", "(Ldev/zacsweers/metro/Provider;)V", prov :: .heapRef selfAddr :: rest =>
    let jh' := spwSetField st.jvmHeap selfAddr "uiWithLoadedPreferencesGraphArguments" prov
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory",
    "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
    _ :: prov :: .heapRef selfAddr :: rest =>
    let jh' := spwSetField st.jvmHeap selfAddr "uiWithLoadedPreferencesGraphArguments" prov
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | _, _, _, _ => .inr none

private def spwStepNewClass (st : SpwState) (cls : String) : Option SpwState ⊕ Option SpwVal :=
  let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })

private def spwResolveStatic (st : SpwState) (cls field _desc : String) : Option SpwVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
  | _, _ => st.jvmHeap.getStatic? cls field

private def spwHooks : Jvm.JvmHooks SpwExt SpwHeap where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  checkCast := Jvm.defaultCheckCast spwExtCheckCast
  resolveStatic := spwResolveStatic
  stepNewClass := spwStepNewClass
  stepInvokeSpecial := spwStepInvokeSpecial
  stepInvokeStatic := spwStepInvokeStatic
  stepInvokeVirtual := spwStepInvokeVirtual
  stepInvokeInterface := spwStepInvokeInterface

local instance : Jvm.HasDefaultIsZero spwHooks := ⟨rfl⟩

/-! ### `ComposeLifeAppUiWithLoadedPreferences` Callback Reference Bindings (27 methods) -/

private def spwFunRefHeap (cls : String) (appId : Nat) : Jvm.JvmHeap SpwExt :=
  { objects := #[.instance cls [("receiver", .ext (.appState appId))]] }

private def spwEmptyObjHeap (cls : String) : Jvm.JvmHeap SpwExt :=
  { objects := #[.instance cls []] }

-- 1. CellUniversePane -> onSeeMoreSettingsClicked (`navEntries$1$1$1$1`)
theorem appUi_navEntries_onSeeMoreSettings_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$1$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_1_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onSeeMoreSettingsClicked", "onSeeMoreSettingsClicked()V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_onSeeMoreSettings_invoke_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$1$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_1_1_invoke_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.seeMoreSettings] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_onSeeMoreSettings_invoke_bridge_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$1$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_1_1_invoke_1_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.seeMoreSettings] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 2. CellUniversePane -> onOpenInSettingsClicked (`navEntries$1$1$2$1`)
theorem appUi_navEntries_onOpenInSettings_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$2$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_2_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (1, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onOpenInSettingsClicked", "onOpenInSettingsClicked(Lcom/alexvanyo/composelife/ui/settings/Setting;)V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_onOpenInSettings_invoke_equiv (appId : Nat) (s : SettingModel) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$2$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_2_1_invoke_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.setting s))] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.openInSettings s] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_onOpenInSettings_invoke_bridge_equiv (appId : Nat) (s : SettingModel) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$2$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_2_1_invoke_1_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.setting s))] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.openInSettings s] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 3. CellUniversePane -> onViewDeserializationInfo (`navEntries$1$1$3$1`)
theorem appUi_navEntries_onViewDeserInfo_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$3$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_3_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (1, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onViewDeserializationInfo",
              "onViewDeserializationInfo(Lcom/alexvanyo/composelife/model/DeserializationResult;)V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_onViewDeserInfo_invoke_equiv (appId rid : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$3$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_3_1_invoke_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.deserResult rid))] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.viewDeserializationInfo rid] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_onViewDeserInfo_invoke_bridge_equiv (appId rid : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$1$3$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_1_3_1_invoke_1_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.deserResult rid))] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.viewDeserializationInfo rid] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 4. FullscreenSettingsListPane -> onSettingsCategoryClicked (`navEntries$1$2$1`)
theorem appUi_navEntries_onSettingsCategoryClicked_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$2$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_2_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (1, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onSettingsCategoryClicked",
              "onSettingsCategoryClicked(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_onSettingsCategoryClicked_invoke_equiv (appId : Nat) (cat : SettingsCategoryModel) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$2$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_2_1_invoke_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.category cat))] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.settingsCategoryClicked cat] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_onSettingsCategoryClicked_invoke_bridge_equiv (appId : Nat) (cat : SettingsCategoryModel) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$2$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_2_1_invoke_1_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.category cat))] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.settingsCategoryClicked cat] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 5. FullscreenSettingsListPane -> onBackPressed (`navEntries$1$3$1`)
theorem appUi_navEntries_listBack_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$3$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_3_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onBackPressed", "onBackPressed()V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_listBack_invoke_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$3$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_3_1_invoke_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_listBack_invoke_bridge_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$3$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_3_1_invoke_1_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 6. FullscreenSettingsDetailPane -> onBackPressed (`navEntries$1$4$1`)
theorem appUi_navEntries_detailBack_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$4$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_4_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onBackPressed", "onBackPressed()V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_detailBack_invoke_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$4$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_4_1_invoke_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_detailBack_invoke_bridge_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$4$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_4_1_invoke_1_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 7. DeserializationInfoPane -> onBackPressed (`navEntries$1$5$1`)
theorem appUi_navEntries_deserBack_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$5$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_5_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onBackPressed", "onBackPressed()V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navEntries_deserBack_invoke_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$5$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_5_1_invoke_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navEntries_deserBack_invoke_bridge_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$navEntries$1$5$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_navEntries_1_5_1_invoke_1_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 8. rememberSceneState -> onBack (`sceneState$1$1`)
theorem appUi_sceneState_onBack_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$sceneState$1$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_sceneState_1_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onBackPressed", "onBackPressed()V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_sceneState_onBack_invoke_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$sceneState$1$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_sceneState_1_1_invoke_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_sceneState_onBack_invoke_bridge_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$sceneState$1$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_sceneState_1_1_invoke_1_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

-- 9. Layer-4 NavigationBackHandler -> onBackCompleted (`$1$1$2$1`)
theorem appUi_navBackHandler_onBack_init_equiv (appId : Nat) :
    let cls := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$2$1"
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_2_1_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.appState appId))] (spwEmptyObjHeap cls)) = some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "receiver" = some (.ext (.appState appId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "com/alexvanyo/composelife/ui/app/ComposeLifeAppState$LoadedPreferences",
              "onBackPressed", "onBackPressed()V") := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem appUi_navBackHandler_onBack_invoke_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$2$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_2_1_invoke_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem appUi_navBackHandler_onBack_invoke_bridge_equiv (appId : Nat) :
    let jh0 := spwFunRefHeap
      "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$1$1$2$1" appId
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_1_1_2_1_invoke_1_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.backPressed] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### `UiWithLoadedPreferencesGraphArguments` & Metro Scope Bindings (17 methods) -/

theorem uiWithLoadedPrefsArgs_init_equiv (prefs : LoadedPreferencesModel) :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesGraphArguments_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.prefsHolder prefs))] (spwEmptyObjHeap spwClsArgs)) =
        some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "loadedComposeLifePreferencesHolder" =
        some (.ext (.prefsHolder prefs)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsArgs_getHolder_equiv (prefs : LoadedPreferencesModel) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[.instance spwClsArgs [("loadedComposeLifePreferencesHolder", .ext (.prefsHolder prefs))]] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesGraphArguments_getLoadedComposeLifePreferencesHolder_prog
        (spwInit [(0, .heapRef 0)] jh0) = some (.ext (.prefsHolder prefs), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsArgs_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 10
        UiWithLoadedPreferencesGraphArguments_clinit_prog
        (spwInit []) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsBindings_clinit_equiv :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[.instance spwClsBindingsComp []]
        statics := [(spwClsBindingsComp, "$$INSTANCE", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 10
        UiWithLoadedPreferencesScopeBindings_clinit_prog
        (spwInit [] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic?
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings"
        "Companion" = some (.heapRef 0) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsBindings_companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 10
        UiWithLoadedPreferencesScopeBindings_Companion_init_prog
        (spwInit [(0, .heapRef 0)] (spwEmptyObjHeap spwClsBindingsComp)) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsBindings_companion_provides_equiv (prefs : LoadedPreferencesModel) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[
          .instance spwClsBindingsComp [],
          .instance spwClsArgs [("loadedComposeLifePreferencesHolder", .ext (.prefsHolder prefs))]] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_providesLoadedComposeLifePreferencesHolder_ComposeLife_ui_app_prog
        (spwInit [(0, .heapRef 0), (1, .heapRef 1)] jh0) =
        some (.ext (.prefsHolder prefs), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsBindings_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_clinit_prog
        (spwInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? spwClsBindingsComp "$$INSTANCE" = some (.heapRef 0) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_clinit_prog
        (spwInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? spwClsFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? spwClsFactory "$stable" = some (.i32 8) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem uiWithLoadedPrefsFactory_init_equiv (argsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_init_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.argsProvider argsAddr))] (spwEmptyObjHeap spwClsFactory)) =
        some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "uiWithLoadedPreferencesGraphArguments" =
        some (.ext (.argsProvider argsAddr)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsFactory_init_synthetic_equiv (argsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_init_1_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.argsProvider argsAddr)), (2, .null)] (spwEmptyObjHeap spwClsFactory)) =
        some (.unit, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 0) "uiWithLoadedPreferencesGraphArguments" =
        some (.ext (.argsProvider argsAddr)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsFactory_invoke_equiv (prefs : LoadedPreferencesModel) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[
          .instance spwClsFactoryComp [],
          .instance spwClsArgs [("loadedComposeLifePreferencesHolder", .ext (.prefsHolder prefs))],
          .instance spwClsFactory [("uiWithLoadedPreferencesGraphArguments", .ext (.argsProvider 1))]]
        statics := [(spwClsFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_invoke_prog
        (spwInit [(0, .heapRef 2)] jh0) = some (.ext (.prefsHolder prefs), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsFactory_invoke_bridge_equiv (prefs : LoadedPreferencesModel) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[
          .instance spwClsArgs [("loadedComposeLifePreferencesHolder", .ext (.prefsHolder prefs))],
          .instance spwClsFactory [("uiWithLoadedPreferencesGraphArguments", .ext (.argsProvider 0))]] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_invoke_1_prog
        (spwInit [(0, .heapRef 1)] jh0) = some (.ext (.prefsHolder prefs), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsFactory_create_static_equiv (argsAddr : Nat) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[.instance spwClsFactoryComp []]
        statics := [(spwClsFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_create_prog
        (spwInit [(0, .ext (.argsProvider argsAddr))] jh0) = some (.heapRef 1, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 1) "uiWithLoadedPreferencesGraphArguments" =
        some (.ext (.argsProvider argsAddr)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsFactory_provides_static_equiv (prefs : LoadedPreferencesModel) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[
          .instance spwClsFactoryComp [],
          .instance spwClsArgs [("loadedComposeLifePreferencesHolder", .ext (.prefsHolder prefs))]]
        statics := [(spwClsFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_providesLoadedComposeLifePreferencesHolder_prog
        (spwInit [(0, .heapRef 1)] jh0) = some (.ext (.prefsHolder prefs), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsFactory_companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 10
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_Companion_init_prog
        (spwInit [(0, .heapRef 0)] (spwEmptyObjHeap spwClsFactoryComp)) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem uiWithLoadedPrefsFactory_companion_create_equiv (argsAddr : Nat) :
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_Companion_create_prog
        (spwInit [(0, .heapRef 0), (1, .ext (.argsProvider argsAddr))] (spwEmptyObjHeap spwClsFactoryComp)) =
        some (.heapRef 1, endSt) ∧
      spwReadField endSt.jvmHeap (.heapRef 1) "uiWithLoadedPreferencesGraphArguments" =
        some (.ext (.argsProvider argsAddr)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem uiWithLoadedPrefsFactory_companion_provides_equiv (prefs : LoadedPreferencesModel) :
    let jh0 : Jvm.JvmHeap SpwExt :=
      { objects := #[
          .instance spwClsBindingsComp [],
          .instance spwClsFactoryComp [],
          .instance spwClsArgs [("loadedComposeLifePreferencesHolder", .ext (.prefsHolder prefs))]]
        statics := [(spwClsBindingsComp, "$$INSTANCE", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes spwHooks 20
        UiWithLoadedPreferencesScopeBindings_Companion_ProvidesLoadedComposeLifePreferencesHolderMetroFactory_Companion_providesLoadedComposeLifePreferencesHolder_prog
        (spwInit [(0, .heapRef 1), (1, .heapRef 2)] jh0) =
        some (.ext (.prefsHolder prefs), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

end UiApp.KotlinJvmVerification
