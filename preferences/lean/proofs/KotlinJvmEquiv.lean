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

import Jvm.Audit
import ComposeLife.Preferences.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.Preferences
import proofs.KotlinJvmEquiv.PreferencesTraps
import proofs.KotlinJvmEquiv.DomainEnums
import proofs.KotlinJvmEquiv.QuickAccessSettingEnum
import proofs.KotlinJvmEquiv.CurrentShapeAndSerializer
import proofs.KotlinJvmEquiv.LoadedPreferencesData
import proofs.KotlinJvmEquiv.ComposeLifePreferencesExt
import proofs.KotlinJvmEquiv.ProtoEnums
import proofs.KotlinJvmEquiv.ProtoValueMessages
import proofs.KotlinJvmEquiv.PreferencesProtoMessage
import proofs.KotlinJvmEquiv.TestPreferences
import proofs.KotlinJvmEquiv.DefaultPreferencesAndLogger
import proofs.KotlinJvmEquiv.OkioPreferencesDataStore
import proofs.KotlinJvmEquiv.PreferencesCoroutineCancellation

namespace Preferences.KotlinJvmVerification

/-- Bundled cross-module contract discharge for `:preferences` combining
    `LoadedComposeLifePreferences` getters and `PreferencesProtoTransform` mutations. -/
theorem preferences_satisfies_contract :
    ComposeLife.Preferences.Contract.PreferencesCalleeContract
      (ComposeLife.Preferences.Contract.LoadedPreferencesCalleeContract
        IsLoadedPreferencesAt
        (fun v => match v with | .ext (.alg a) => some a | _ => none)
        (fun v => match v with | .ext (.dark d) => some d | _ => none)
        (fun v => match v with | .ext (.tool t) => some t | _ => none)
        (fun v => match v with | .ext (.shapeType c) => some c | _ => none)
        (fun v => match v with | .ext (.qaModelSet xs) => some xs | _ => none)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getAlgorithmChoice_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getDarkThemeConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getDisableAGSL_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getDisableOpenGL_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getDoNotKeepProcess_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getTouchToolConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getStylusToolConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getMouseToolConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getEnableClipboardWatching_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getCompletedClipboardWatchingOnboarding_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getEnableWindowShapeClipping_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getCurrentShapeType_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
        (fun addr jh => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 10
          Preferences.KotlinJvmBytecode.LoadedComposeLifePreferences_getQuickAccessSettings_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst))
      (ComposeLife.Preferences.Contract.ProtoTransformCalleeContract
        extractTransformNewProto?
        (fun p a => { p with algorithm := a })
        (fun p d => { p with darkThemeConfig := d })
        (fun p b => { p with disableAGSL := b })
        (fun p b => { p with disableOpenGL := b })
        (fun p b => { p with doNotKeepProcess := b })
        (fun p t => { p with touchToolConfig := t })
        (fun p t => { p with stylusToolConfig := t })
        (fun p t => { p with mouseToolConfig := t })
        (fun p b => { p with completedClipboardWatchingOnboarding := b })
        (fun p b => { p with enableClipboardWatching := b })
        (fun p b => { p with synchronizePatternCollectionsOnMeteredNetwork := b })
        (fun p b => { p with enableWindowShapeClipping := b })
        (fun p f => { p with quickAccessSettings := f p.quickAccessSettings })
        (fun p a => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 80
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setAlgorithmChoice_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.alg a))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p d => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 80
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setDarkThemeConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.dark d))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setDisabledAGSL_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setDisableOpenGL_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setDoNotKeepProcess_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p t => (Jvm.runJvmRes prefHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setTouchToolConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p t => (Jvm.runJvmRes prefHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setStylusToolConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p t => (Jvm.runJvmRes prefHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setMouseToolConfig_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setEnableClipboardWatching_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p b => (Jvm.runJvmRes Preferences.JvmVerification.prefBaseHooks 60
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setEnableWindowShapeClipping_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .bool b)]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p q => (Jvm.runJvmRes (Preferences.JvmVerification.mkPrefHooks prefResolveProg 140) 20
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_addQuickAccessSetting_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
        (fun p q => (Jvm.runJvmRes (Preferences.JvmVerification.mkPrefHooks prefResolveProg 140) 20
          Preferences.KotlinJvmBytecode.PreferencesProtoTransform_removeQuickAccessSetting_prog
          (Preferences.JvmVerification.initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))]
            (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)) :=
  ⟨loadedPreferences_satisfies_contract, protoTransform_satisfies_contract⟩

end Preferences.KotlinJvmVerification

#audit_jvm_equiv_axioms Preferences.KotlinJvmVerification Preferences.KotlinJvmBytecode
