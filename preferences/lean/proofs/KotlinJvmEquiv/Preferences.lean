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

import Jvm.Semantics
import JvmSemantics
import KotlinJvmBytecode
import models.PreferencesModel
import theorems.PreferencesModelTheorems

namespace Preferences.KotlinJvmVerification

open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model

set_option maxRecDepth 4000

def prefResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/preferences/CurrentShapeKt.toResolved:(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;" =>
    some CurrentShapeKt_toResolved_prog
  | "com/alexvanyo/composelife/preferences/CurrentShapeKt.toProto:(Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;)Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;" =>
    some CurrentShapeKt_toProto_prog
  | "com/alexvanyo/composelife/preferences/ToolConfigKt.toProto:(Lcom/alexvanyo/composelife/preferences/ToolConfig;)Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;" =>
    some ToolConfigKt_toProto_prog
  | "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.toResolved:(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)Lkotlinx/datetime/DateTimePeriod;" =>
    some DateTimePeriodExtensionsKt_toResolved_prog
  | "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.toProto:(Lkotlinx/datetime/DateTimePeriod;)Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;" =>
    some DateTimePeriodExtensionsKt_toProto_prog
  | "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.toResolved:(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lkotlin/uuid/Uuid;" =>
    some UUIDExtensionsKt_toResolved_prog
  | "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.toProto:(Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;" =>
    some UUIDExtensionsKt_toProto_prog
  | "com/alexvanyo/composelife/preferences/PreferencesProtoTransform.updateQuickAccessSetting:(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V" =>
    some PreferencesProtoTransform_updateQuickAccessSetting_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.toLoadedComposeLifePreferences:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" =>
    some DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.getRoundRectangleSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.getPatternCollectionsSynchronizationPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.getCellStatePruningPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$toLoadedComposeLifePreferences:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" =>
    some DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$getRoundRectangleSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$getPatternCollectionsSynchronizationPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$getCellStatePruningPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
  | _ => none

def prefHooks : Jvm.JvmHooks PrefExt Unit := mkPrefHooks prefResolveProg 120
def prefHooks2 : Jvm.JvmHooks PrefExt Unit := mkPrefHooks2 prefResolveProg 120
def prefHooks3 : Jvm.JvmHooks PrefExt Unit := mkPrefHooks3 prefResolveProg 120

/-! ### Leaf codecs: `CurrentShapeKt`, `ToolConfigKt`, `DateTimePeriodExtensionsKt`, `UUIDExtensionsKt`, `LoadedComposeLifePreferencesKt` -/

theorem currentShape_toResolved_equiv (or : Option RoundRectangleModel) :
    Jvm.runJvm prefBaseHooks 25 CurrentShapeKt_toResolved_prog
      (initPrefJvmState [(0, optRRToVal or)] {}) =
    some (.ext (.rr (resolveRoundRectangle or))) := by
  cases or <;> rfl

theorem currentShape_toProto_equiv (r : RoundRectangleModel) :
    Jvm.runJvm prefBaseHooks 25 CurrentShapeKt_toProto_prog
      (initPrefJvmState [(0, .ext (.rr r))] {}) =
    some (.ext (.rrProto r)) := by
  rfl

theorem toolConfig_toProto_equiv (t : ToolConfigModel) :
    Jvm.runJvm prefBaseHooks 50 ToolConfigKt_toProto_prog
      (initPrefJvmState [(0, .ext (.tool t))] {}) =
    some (.ext (.toolProto t.toProto)) := by
  cases t <;> rfl

theorem dateTimePeriod_toResolved_some_equiv (s : String) :
    Jvm.runJvm prefBaseHooks 35 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.periodProto (some s)))] {}) =
    some (.ext (.period s)) := by
  rfl

theorem dateTimePeriod_toResolved_null_equiv :
    Jvm.runJvm prefBaseHooks 35 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .null)] {}) =
    some (.ext (.period "PT24H")) := by
  rfl

theorem dateTimePeriod_toProto_equiv (s : String) :
    Jvm.runJvm prefBaseHooks 25 DateTimePeriodExtensionsKt_toProto_prog
      (initPrefJvmState [(0, .ext (.period s))] {}) =
    some (.ext (.periodProto (some s))) := by
  rfl

theorem uuid_toResolved_some_equiv (s : String) :
    Jvm.runJvm prefBaseHooks 30 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.uuidProto (some s)))] {}) =
    some (.ext (.uuid s)) := by
  rfl

theorem uuid_toResolved_null_equiv :
    Jvm.runJvm prefBaseHooks 30 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .null)] {}) =
    some .null := by
  rfl

theorem uuid_toProto_equiv (s : String) :
    Jvm.runJvm prefBaseHooks 25 UUIDExtensionsKt_toProto_prog
      (initPrefJvmState [(0, .ext (.uuid s))] {}) =
    some (.ext (.uuidProto (some s))) := by
  rfl

theorem loadedPrefs_getCurrentShape_equiv (lp : LoadedPrefsModel) :
    Jvm.runJvm prefBaseHooks 25 LoadedComposeLifePreferencesKt_getCurrentShape_prog
      (initPrefJvmState [(0, .ext (.loadedPrefs lp))] {}) =
    some (.ext (.rr lp.roundRectangleSessionValue.value)) := by
  cases lp with
  | mk _ _ cst _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases cst
    rfl

/-! ### `DefaultComposeLifePreferencesKt` session-value getters & `toLoadedComposeLifePreferences` -/

theorem getRoundRectangleSessionValue_equiv (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)) := by
  cases p with
  | mk _ _ rr rrs rrv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp at hsid hvid; subst hsid; subst hvid
    cases rr <;> rfl

theorem getSyncPeriodSessionValue_equiv (p : PreferencesProtoModel) (sp sid vid : String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, sp⟩)) := by
  cases p with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp' sps spv _ _ _ _ =>
    simp at hsp hsid hvid; subst hsp; subst hsid; subst hvid
    rfl

theorem getPruningPeriodSessionValue_equiv (p : PreferencesProtoModel) (pp sid vid : String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, pp⟩)) := by
  cases p with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pp' pps ppv =>
    simp at hpp hsid hvid; subst hpp; subst hsid; subst hvid
    rfl

theorem access_getRoundRectangleSessionValue_equiv (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid) :
    Jvm.runJvm prefHooks2 10 DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)) := by
  cases p with
  | mk _ _ rr rrs rrv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp at hsid hvid; subst hsid; subst hvid
    cases rr <;> rfl

theorem access_getSyncPeriodSessionValue_equiv (p : PreferencesProtoModel) (sp sid vid : String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid) :
    Jvm.runJvm prefHooks2 10 DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, sp⟩)) := by
  cases p with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp' sps spv _ _ _ _ =>
    simp at hsp hsid hvid; subst hsp; subst hsid; subst hvid
    rfl

theorem access_getPruningPeriodSessionValue_equiv (p : PreferencesProtoModel) (pp sid vid : String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid) :
    Jvm.runJvm prefHooks2 10 DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, pp⟩)) := by
  cases p with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pp' pps ppv =>
    simp at hpp hsid hvid; subst hpp; subst hsid; subst hvid
    rfl

private def toLoadedFastHooks (rr : RoundRectangleModel) (sid vid : String) : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
          "getRoundRectangleSessionValue", _, .ext (.prefsProto _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.svRR ⟨sid, vid, rr⟩) :: rest })
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
          "getPatternCollectionsSynchronizationPeriodSessionValue", _, .ext (.prefsProto _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.svPeriod ⟨sid, vid, "PT24H"⟩) :: rest })
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
          "getCellStatePruningPeriodSessionValue", _, .ext (.prefsProto _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.svPeriod ⟨sid, vid, "PT24H"⟩) :: rest })
      | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }

theorem toLoadedComposeLifePreferences_alg_equiv
    (alg : AlgorithmProtoModel) (rr : RoundRectangleModel) (sid vid : String) :
    let p : PreferencesProtoModel := {
      algorithm := alg, currentShapeType := .roundRectangle,
      roundRectangle := some rr, roundRectangleSessionId := some sid, roundRectangleValueId := some vid,
      darkThemeConfig := .system, quickAccessSettings := [],
      touchToolConfig := .pan, stylusToolConfig := .draw, mouseToolConfig := .draw,
      syncPeriod := some "PT24H", syncPeriodSessionId := some sid, syncPeriodValueId := some vid,
      pruningPeriod := some "PT24H", pruningPeriodSessionId := some sid, pruningPeriodValueId := some vid
    }
    Jvm.runJvm (toLoadedFastHooks rr sid vid) 200 DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) =
    some (.ext (.loadedPrefs {
      quickAccessSettings := [],
      algorithmChoice := resolveAlgorithm alg,
      currentShapeType := .roundRectangle,
      roundRectangleSessionValue := ⟨sid, vid, rr⟩,
      darkThemeConfig := .followSystem,
      disableAGSL := false, disableOpenGL := false, doNotKeepProcess := false,
      touchToolConfig := .pan, stylusToolConfig := .draw, mouseToolConfig := .draw,
      completedClipboardWatchingOnboarding := false, enableClipboardWatching := false,
      synchronizePatternCollectionsOnMeteredNetwork := false,
      syncPeriodSessionValue := ⟨sid, vid, "PT24H"⟩,
      enableWindowShapeClipping := false,
      pruningPeriodSessionValue := ⟨sid, vid, "PT24H"⟩
    })) := by
  cases alg <;> rfl

theorem toLoadedComposeLifePreferences_dark_equiv
    (darkCfg : DarkThemeConfigProtoModel) (rr : RoundRectangleModel) (sid vid : String) :
    let p : PreferencesProtoModel := {
      algorithm := .hashLife, currentShapeType := .roundRectangle,
      roundRectangle := some rr, roundRectangleSessionId := some sid, roundRectangleValueId := some vid,
      darkThemeConfig := darkCfg, quickAccessSettings := [],
      touchToolConfig := .pan, stylusToolConfig := .draw, mouseToolConfig := .draw,
      syncPeriod := some "PT24H", syncPeriodSessionId := some sid, syncPeriodValueId := some vid,
      pruningPeriod := some "PT24H", pruningPeriodSessionId := some sid, pruningPeriodValueId := some vid
    }
    Jvm.runJvm (toLoadedFastHooks rr sid vid) 200 DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) =
    some (.ext (.loadedPrefs {
      quickAccessSettings := [],
      algorithmChoice := .hashLife,
      currentShapeType := .roundRectangle,
      roundRectangleSessionValue := ⟨sid, vid, rr⟩,
      darkThemeConfig := resolveDarkThemeConfig darkCfg,
      disableAGSL := false, disableOpenGL := false, doNotKeepProcess := false,
      touchToolConfig := .pan, stylusToolConfig := .draw, mouseToolConfig := .draw,
      completedClipboardWatchingOnboarding := false, enableClipboardWatching := false,
      synchronizePatternCollectionsOnMeteredNetwork := false,
      syncPeriodSessionValue := ⟨sid, vid, "PT24H"⟩,
      enableWindowShapeClipping := false,
      pruningPeriodSessionValue := ⟨sid, vid, "PT24H"⟩
    })) := by
  cases darkCfg <;> rfl

theorem toLoadedComposeLifePreferences_tools_equiv
    (t : ToolConfigProtoModel) (rr : RoundRectangleModel) (sid vid : String) :
    let p : PreferencesProtoModel := {
      algorithm := .hashLife, currentShapeType := .roundRectangle,
      roundRectangle := some rr, roundRectangleSessionId := some sid, roundRectangleValueId := some vid,
      darkThemeConfig := .system, quickAccessSettings := [],
      touchToolConfig := t, stylusToolConfig := t, mouseToolConfig := t,
      syncPeriod := some "PT24H", syncPeriodSessionId := some sid, syncPeriodValueId := some vid,
      pruningPeriod := some "PT24H", pruningPeriodSessionId := some sid, pruningPeriodValueId := some vid
    }
    Jvm.runJvm (toLoadedFastHooks rr sid vid) 200 DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) =
    some (.ext (.loadedPrefs {
      quickAccessSettings := [],
      algorithmChoice := .hashLife,
      currentShapeType := .roundRectangle,
      roundRectangleSessionValue := ⟨sid, vid, rr⟩,
      darkThemeConfig := .followSystem,
      disableAGSL := false, disableOpenGL := false, doNotKeepProcess := false,
      touchToolConfig := resolveTouchToolConfig t,
      stylusToolConfig := resolveStylusOrMouseToolConfig t,
      mouseToolConfig := resolveStylusOrMouseToolConfig t,
      completedClipboardWatchingOnboarding := false, enableClipboardWatching := false,
      synchronizePatternCollectionsOnMeteredNetwork := false,
      syncPeriodSessionValue := ⟨sid, vid, "PT24H"⟩,
      enableWindowShapeClipping := false,
      pruningPeriodSessionValue := ⟨sid, vid, "PT24H"⟩
    })) := by
  cases t <;> rfl

theorem access_toLoadedComposeLifePreferences_equiv (p : PreferencesProtoModel) (lp : LoadedPrefsModel) :
    Jvm.runJvm
      { prefBaseHooks with
        stepInvokeStatic := fun st cls method desc =>
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
              "toLoadedComposeLifePreferences", _, .ext (.prefsProto _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs lp) :: rest })
          | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }
      10 DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.loadedPrefs lp)) := by
  rfl

/-! ### `PreferencesProtoTransform` -/

private def mkTransformHeap (p : PreferencesProtoModel) (lp : Option LoadedPrefsModel := none) :
    Jvm.JvmHeap PrefExt :=
  let baseFields : List (String × PVal) := [("newPreferencesProto", .ext (.prefsProto p))]
  let fields := match lp with
    | some l => ("previousLoadedComposeLifePreferences", .ext (.loadedPrefs l)) :: baseFields
    | none => baseFields
  { objects := #[.instance "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" fields] }

theorem transform_init_equiv (rr : RoundRectangleModel) (sid vid : String) :
    let p : PreferencesProtoModel := {
      algorithm := .hashLife, currentShapeType := .roundRectangle,
      roundRectangle := some rr, roundRectangleSessionId := some sid, roundRectangleValueId := some vid,
      darkThemeConfig := .system, quickAccessSettings := [],
      touchToolConfig := .pan, stylusToolConfig := .draw, mouseToolConfig := .draw,
      syncPeriod := some "PT24H", syncPeriodSessionId := some sid, syncPeriodValueId := some vid,
      pruningPeriod := some "PT24H", pruningPeriodSessionId := some sid, pruningPeriodValueId := some vid
    }
    let jh : Jvm.JvmHeap PrefExt :=
      { prefWhenMappingsHeap with
        objects := prefWhenMappingsHeap.objects.push
          (.instance "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" []) }
    ∃ endSt,
      Jvm.runJvmRes
        { prefBaseHooks with
          stepInvokeStatic := fun st cls method desc =>
            match cls, method, desc, st.stack with
            | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
                "access$toLoadedComposeLifePreferences", _, .ext (.prefsProto _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs default) :: rest })
            | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }
        25 PreferencesProtoTransform_init_prog
        (initPrefJvmState [(0, .heapRef 5), (1, .ext (.prefsProto p))] jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 5 "newPreferencesProto" = some (.ext (.prefsProto p)) := by
  exact ⟨_, rfl, rfl⟩

theorem transform_getNew_equiv (p : PreferencesProtoModel) :
    Jvm.runJvm prefBaseHooks 10 PreferencesProtoTransform_getNewPreferencesProto_prog
      (initPrefJvmState [(0, .heapRef 0)] (mkTransformHeap p)) =
    some (.ext (.prefsProto p)) := by
  rfl

theorem transform_setNew_equiv (p p' : PreferencesProtoModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 15 PreferencesProtoTransform_setNewPreferencesProto_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p'))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto p')) := by
  exact ⟨_, rfl, rfl⟩

theorem transform_getPrev_equiv (p : PreferencesProtoModel) (lp : LoadedPrefsModel) :
    Jvm.runJvm prefBaseHooks 10 PreferencesProtoTransform_getPreviousLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .heapRef 0)] (mkTransformHeap p (some lp))) =
    some (.ext (.loadedPrefs lp)) := by
  rfl

theorem transform_setAlgorithmChoice_equiv (p : PreferencesProtoModel) (a : AlgorithmTypeModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 80 PreferencesProtoTransform_setAlgorithmChoice_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.alg a))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with algorithm := a.toProto })) := by
  cases a <;> exact ⟨_, rfl, rfl⟩

theorem transform_setCurrentShapeType_equiv (p : PreferencesProtoModel) (c : CurrentShapeTypeModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setCurrentShapeType_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.shapeType c))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with currentShapeType := c.toProto })) := by
  cases c; exact ⟨_, rfl, rfl⟩

theorem transform_setDarkThemeConfig_equiv (p : PreferencesProtoModel) (d : DarkThemeConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 80 PreferencesProtoTransform_setDarkThemeConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.dark d))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with darkThemeConfig := d.toProto })) := by
  cases d <;> exact ⟨_, rfl, rfl⟩

theorem transform_setDisabledAGSL_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDisabledAGSL_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with disableAGSL := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_setDisableOpenGL_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDisableOpenGL_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with disableOpenGL := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_setDoNotKeepProcess_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDoNotKeepProcess_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with doNotKeepProcess := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_setTouchToolConfig_equiv (p : PreferencesProtoModel) (t : ToolConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setTouchToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with touchToolConfig := t.toProto })) := by
  cases t <;> exact ⟨_, rfl, rfl⟩

theorem transform_setStylusToolConfig_equiv (p : PreferencesProtoModel) (t : ToolConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setStylusToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with stylusToolConfig := t.toProto })) := by
  cases t <;> exact ⟨_, rfl, rfl⟩

theorem transform_setMouseToolConfig_equiv (p : PreferencesProtoModel) (t : ToolConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setMouseToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with mouseToolConfig := t.toProto })) := by
  cases t <;> exact ⟨_, rfl, rfl⟩

theorem transform_setCompletedOnboarding_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with completedClipboardWatchingOnboarding := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_setEnableClipboardWatching_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setEnableClipboardWatching_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with enableClipboardWatching := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_setSyncMetered_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with synchronizePatternCollectionsOnMeteredNetwork := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_setEnableWindowShapeClipping_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setEnableWindowShapeClipping_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with enableWindowShapeClipping := b })) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem transform_updateQuickAccessSetting_equiv (p : PreferencesProtoModel) (inc : Bool)
    (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 140 PreferencesProtoTransform_updateQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool inc), (2, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings inc q })) := by
  cases inc <;> cases q <;> exact ⟨_, rfl, rfl⟩

theorem transform_addQuickAccessSetting_equiv (p : PreferencesProtoModel) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20 PreferencesProtoTransform_addQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings true q })) := by
  cases q <;> exact ⟨_, rfl, rfl⟩

theorem transform_removeQuickAccessSetting_equiv (p : PreferencesProtoModel) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20 PreferencesProtoTransform_removeQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings false q })) := by
  cases q <;> exact ⟨_, rfl, rfl⟩

theorem transform_setRoundRectangleConfig_cas_none_equiv
    (p : PreferencesProtoModel) (sid vid : String) (newSv : PrefSessionValue RoundRectangleModel)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svRR newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          roundRectangle := some newSv.value,
          roundRectangleSessionId := some newSv.sessionId,
          roundRectangleValueId := some newSv.valueId })) := by
  cases p with
  | mk _ _ rr rrs rrv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp at hsid hvid; subst hsid; subst hvid
    cases rr <;> exact ⟨_, rfl, rfl⟩

private def rrCasFastHooks (rr : RoundRectangleModel) (sid vid : String) : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
          "access$getRoundRectangleSessionValue", _, .ext (.prefsProto _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.svRR ⟨sid, vid, rr⟩) :: rest })
      | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }

theorem transform_setRoundRectangleConfig_cas_mismatch_equiv
    (p : PreferencesProtoModel) (rr : RoundRectangleModel) (sid vid : String)
    (expSv newSv : PrefSessionValue RoundRectangleModel)
    (hne : (expSv == ⟨sid, vid, rr⟩) = false) :
    ∃ endSt,
      Jvm.runJvmRes (rrCasFastHooks rr sid vid) 40 PreferencesProtoTransform_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR expSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto p)) := by
  have hstep :
      Jvm.runJvmRes (rrCasFastHooks rr sid vid) 40 PreferencesProtoTransform_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR expSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)) =
      Jvm.runJvmRes (rrCasFastHooks rr sid vid) 28 PreferencesProtoTransform_setRoundRectangleConfig_prog
        { initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR expSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p) with
          pc := 12, stack := [.bool (prefBeqExt (.svRR expSv) (.svRR ⟨sid, vid, rr⟩))],
          locals := setLocal
            (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR expSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)).locals
            3 (.ext (.svRR ⟨sid, vid, rr⟩)) } := rfl
  have hneq : prefBeqExt (.svRR expSv) (.svRR ⟨sid, vid, rr⟩) = false := by
    simpa [prefBeqExt] using hne
  rw [hstep, hneq]
  exact ⟨_, rfl, rfl⟩

theorem transform_setSyncPeriod_cas_none_equiv
    (p : PreferencesProtoModel) (sp sid vid : String) (newSv : PrefSessionValue String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          syncPeriod := some newSv.value,
          syncPeriodSessionId := some newSv.sessionId,
          syncPeriodValueId := some newSv.valueId })) := by
  cases p with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp' sps spv _ _ _ _ =>
    simp at hsp hsid hvid; subst hsp; subst hsid; subst hvid
    exact ⟨_, rfl, rfl⟩

theorem transform_setPruningPeriod_cas_none_equiv
    (p : PreferencesProtoModel) (pp sid vid : String) (newSv : PrefSessionValue String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          pruningPeriod := some newSv.value,
          pruningPeriodSessionId := some newSv.sessionId,
          pruningPeriodValueId := some newSv.valueId })) := by
  cases p with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pp' pps ppv =>
    simp at hpp hsid hvid; subst hpp; subst hsid; subst hvid
    exact ⟨_, rfl, rfl⟩

end Preferences.KotlinJvmVerification
